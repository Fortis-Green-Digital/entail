//! The entail DSL: lexer, parser, and spanned AST.
//!
//! The grammar currently has one form, the ubiquitous EARS requirement:
//!
//! ```text
//! req THERM-001 {
//!   the Thermostat shall "log every reading"
//! }
//! ```
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

use chumsky::error::RichPattern;
use chumsky::input::{Input, ValueInput};
use chumsky::prelude::*;
use logos::Logos;
use serde::Serialize;

/// A byte range in the source text.
pub type Span = Range<usize>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spec {
    pub requirements: Vec<Requirement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Requirement {
    pub id: Text,
    pub system: Text,
    /// The response, without its quotes.
    pub response: Text,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Text {
    pub text: String,
    pub span: Span,
}

/// A problem found in a spec, at a span in its source.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Diagnostic {
    pub message: String,
    /// What to show at the span, such as "expected `shall`".
    pub label: String,
    /// Byte offsets into the UTF-8 source, not character or UTF-16 offsets.
    pub span: Span,
}

#[derive(Logos, Debug, Clone, Copy, PartialEq, Eq)]
#[logos(skip r"[ \t\r\n]+")]
#[logos(skip(r"//[^\n]*", allow_greedy = true))]
enum Token<'src> {
    /// Text the lexer does not recognise, such as `é` or `@`.
    Invalid(&'src str),
    #[token("req")]
    Req,
    #[token("the")]
    The,
    #[token("shall")]
    Shall,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
    #[regex(r"[A-Za-z][A-Za-z0-9_-]*")]
    Name(&'src str),
    #[regex(r#""[^"\n]*""#)]
    Str(&'src str),
    /// A string with no closing quote on its line. Logos prefers the longest
    /// match, so a closed string always lexes as `Str`.
    #[regex(r#""[^"\n]*"#)]
    UnclosedStr(&'src str),
}

impl fmt::Display for Token<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Invalid(text) => write!(f, "character `{text}`"),
            Self::Req => write!(f, "`req`"),
            Self::The => write!(f, "`the`"),
            Self::Shall => write!(f, "`shall`"),
            Self::LBrace => write!(f, "`{{`"),
            Self::RBrace => write!(f, "`}}`"),
            Self::Name(name) => write!(f, "`{name}`"),
            Self::Str(text) | Self::UnclosedStr(text) => write!(f, "{text}"),
        }
    }
}

/// Parses a spec. Parsing continues after a malformed requirement, so the
/// returned spec holds every requirement that parsed, alongside a diagnostic
/// for each one that did not.
pub fn parse(src: &str) -> (Spec, Vec<Diagnostic>) {
    let tokens: Vec<(Token, SimpleSpan)> = Token::lexer(src)
        .spanned()
        .map(|(token, span)| {
            let token = token.unwrap_or(Token::Invalid(&src[span.clone()]));
            (token, span.into())
        })
        .collect();
    let input = tokens
        .as_slice()
        .map((src.len()..src.len()).into(), |(t, s)| (t, s));

    let (requirements, errors) = spec_parser().parse(input).into_output_errors();
    let spec = Spec {
        requirements: requirements.unwrap_or_default(),
    };
    let diagnostics = errors.into_iter().map(to_diagnostic).collect();
    (spec, diagnostics)
}

fn spec_parser<'tok, 'src: 'tok, I>()
-> impl Parser<'tok, I, Vec<Requirement>, extra::Err<Rich<'tok, Token<'src>>>>
where
    I: ValueInput<'tok, Token = Token<'src>, Span = SimpleSpan>,
{
    let name = select! { Token::Name(name) => name }.map_with(|name: &str, e| Text {
        text: name.to_string(),
        span: SimpleSpan::into_range(e.span()),
    });
    let response = select! { Token::Str(text) => text }.map_with(|text: &str, e| Text {
        text: text[1..text.len() - 1].to_string(),
        span: SimpleSpan::into_range(e.span()),
    });

    let body = just(Token::The)
        .ignore_then(name.labelled("system name"))
        .then_ignore(just(Token::Shall))
        .then(response.labelled("quoted response"))
        .map(Some)
        .delimited_by(just(Token::LBrace), just(Token::RBrace))
        // A malformed body skips to its closing brace. It stops early at
        // `req`, which never appears in a body, so an unclosed brace cannot
        // swallow the requirements after it.
        .recover_with(via_parser(
            just(Token::LBrace)
                .then(none_of([Token::RBrace, Token::Req]).repeated())
                .then(just(Token::RBrace).or_not())
                .to(None),
        ));

    let requirement = just(Token::Req)
        .ignore_then(name.labelled("requirement ID"))
        .then(body)
        .map_with(|(id, body), e| {
            body.map(|(system, response)| Requirement {
                id,
                system,
                response,
                span: SimpleSpan::into_range(e.span()),
            })
        })
        // Anything else skips ahead to the next `req`.
        .recover_with(via_parser(
            any().then(none_of([Token::Req]).repeated()).to(None),
        ));

    requirement
        .repeated()
        .collect::<Vec<_>>()
        .map(|requirements| requirements.into_iter().flatten().collect())
}

fn to_diagnostic(error: Rich<Token>) -> Diagnostic {
    if let Some(Token::UnclosedStr(_)) = error.found() {
        return Diagnostic {
            message: "this string is not closed".to_string(),
            label: "add a closing `\"` on the same line".to_string(),
            span: error.span().into_range(),
        };
    }
    let message = match error.found() {
        Some(token) => format!("unexpected {token}"),
        None => "unexpected end of file".to_string(),
    };
    let expected: Vec<String> = error
        .expected()
        .map(|pattern| match pattern {
            // chumsky would wrap our token names in its own quotes.
            RichPattern::Token(token) => token.to_string(),
            RichPattern::EndOfInput => "end of file".to_string(),
            other => other.to_string(),
        })
        .collect();
    let label = if expected.is_empty() {
        "not expected here".to_string()
    } else {
        format!("expected {}", expected.join(" or "))
    };
    Diagnostic {
        message,
        label,
        span: error.span().into_range(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_a_ubiquitous_requirement() {
        let src = r#"
            // Comments are ignored.
            req THERM-001 {
              the Thermostat shall "log every reading"
            }
        "#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        let [req] = spec.requirements.as_slice() else {
            panic!("expected one requirement, got {:?}", spec.requirements);
        };
        assert_eq!(req.id.text, "THERM-001");
        assert_eq!(&src[req.id.span.clone()], "THERM-001");
        assert_eq!(req.system.text, "Thermostat");
        assert_eq!(req.response.text, "log every reading");
        assert_eq!(&src[req.response.span.clone()], "\"log every reading\"");
        assert!(src[req.span.clone()].starts_with("req THERM-001 {"));
        assert!(src[req.span.clone()].ends_with('}'));
    }

    #[test]
    fn reports_a_missing_shall_and_keeps_parsing() {
        let src = r#"
            req A-1 { the Heater "turn on" }
            req A-2 { the Heater shall "turn off" }
        "#;
        let (spec, diagnostics) = parse(src);
        let ids: Vec<&str> = spec
            .requirements
            .iter()
            .map(|r| r.id.text.as_str())
            .collect();
        assert_eq!(ids, ["A-2"]);
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("expected one diagnostic, got {diagnostics:?}");
        };
        assert_eq!(&src[diagnostic.span.clone()], "\"turn on\"");
        assert_eq!(diagnostic.message, "unexpected \"turn on\"");
        assert_eq!(diagnostic.label, "expected `shall`");
    }

    #[test]
    fn recovers_from_text_between_requirements() {
        let src = r#"
            req A-1 { the Heater shall "turn on" }
            stray words here
            req A-2 { the Heater shall "turn off" }
        "#;
        let (spec, diagnostics) = parse(src);
        let ids: Vec<&str> = spec
            .requirements
            .iter()
            .map(|r| r.id.text.as_str())
            .collect();
        assert_eq!(ids, ["A-1", "A-2"]);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(&src[diagnostics[0].span.clone()], "stray");
    }

    #[test]
    fn reports_an_unclosed_requirement_at_end_of_file() {
        let src = r#"req A-1 { the Heater shall "turn on""#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(spec.requirements, []);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].message, "unexpected end of file");
        assert!(diagnostics[0].label.contains("`}`"), "{diagnostics:?}");
    }

    fn ids(spec: &Spec) -> Vec<&str> {
        spec.requirements
            .iter()
            .map(|r| r.id.text.as_str())
            .collect()
    }

    /// Returns the source text under each diagnostic's span.
    fn flagged<'a>(src: &'a str, diagnostics: &[Diagnostic]) -> Vec<&'a str> {
        diagnostics.iter().map(|d| &src[d.span.clone()]).collect()
    }

    #[test]
    fn keeps_valid_requirements_before_a_trailing_error() {
        let valid = "req A-1 { the Heater shall \"on\" }\nreq A-2 { the Heater shall \"off\" }\n";
        for (tail, at) in [
            ("req A-3 { the Heater", ""),
            ("stray", "stray"),
            ("@", "@"),
            ("req", ""),
        ] {
            let src = format!("{valid}{tail}");
            let (spec, diagnostics) = parse(&src);
            assert_eq!(ids(&spec), ["A-1", "A-2"], "tail {tail:?}");
            assert_eq!(flagged(&src, &diagnostics), [at], "tail {tail:?}");
        }
    }

    #[test]
    fn reports_each_of_two_consecutive_broken_requirements() {
        let src = r#"
            req A-1 the Heater shall "on" }
            req A-2 the Heater shall "off" }
            req A-3 { the Heater shall "ok" }
        "#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-3"]);
        let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        let thes: Vec<usize> = src.match_indices("the").take(2).map(|(i, _)| i).collect();
        assert_eq!(starts, thes, "{diagnostics:?}");
    }

    #[test]
    fn an_unclosed_brace_does_not_swallow_later_requirements() {
        let src = r#"
            req A-1 { the Heater shall "on"
            req A-2 { the Heater shall "off" }
            req A-3 { the Heater shall "x" } }
            req A-4 { the Heater shall "y" }
        "#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-2", "A-3", "A-4"]);
        // The missing `}` after A-1, then A-3's extra `}`.
        assert_eq!(flagged(src, &diagnostics), ["req", "}"], "{diagnostics:?}");
        assert_eq!(diagnostics[0].span.start, src.find("req A-2").unwrap());
    }

    #[test]
    fn explains_an_unclosed_string() {
        let src = "req A-1 { the Heater shall \"turn on }\nreq A-2 { the Heater shall \"off\" }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-2"]);
        assert_eq!(flagged(src, &diagnostics), ["\"turn on }"]);
        assert_eq!(diagnostics[0].message, "this string is not closed");
    }

    #[test]
    fn names_an_invalid_character() {
        let src = r#"req A-1 { the Héater shall "on" }"#;
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["é"]);
        assert_eq!(diagnostics[0].message, "unexpected character `é`");
        assert_eq!(diagnostics[0].label, "expected `shall`");
    }

    #[test]
    fn a_comment_may_end_the_file_without_a_newline() {
        let (spec, diagnostics) = parse("req A-1 { the Heater shall \"on\" } // done");
        assert_eq!(diagnostics, []);
        assert_eq!(ids(&spec), ["A-1"]);
    }
}
