//! The chumsky parser from tokens to a [`Spec`].

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use chumsky::error::RichPattern;
use chumsky::input::{Input, ValueInput};
use chumsky::prelude::*;
use logos::Logos;

use crate::ast::{Diagnostic, Import, Requirement, Spec, Text};
use crate::lexer::{Keyword, Token};

/// Parses a spec. Parsing continues after a malformed item, so the returned
/// spec holds every item that parsed, alongside a diagnostic for each one
/// that did not. Diagnostics come in order of where they start.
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

    let (items, errors) = spec_parser().parse(input).into_output_errors();
    let mut diagnostics: Vec<Diagnostic> = errors.into_iter().map(to_diagnostic).collect();
    let mut spec = Spec {
        imports: Vec::new(),
        requirements: Vec::new(),
    };
    // Set by any `req`, even a broken one, so a later import is flagged.
    let mut seen_req = false;
    for item in items.unwrap_or_default() {
        match item {
            Item::Import(import) => {
                // The module's parts must touch: `hvac . sensors` would
                // otherwise read as `hvac.sensors`, away from its source.
                if src.get(import.module.span.clone()) != Some(import.module.text.as_str()) {
                    diagnostics.push(Diagnostic {
                        message: "a module name cannot contain spaces".to_string(),
                        label: format!("write `{}`", import.module.text),
                        span: import.module.span,
                        related: Vec::new(),
                    });
                    continue;
                }
                if seen_req {
                    diagnostics.push(Diagnostic {
                        message: "imports must come first in a file".to_string(),
                        label: "move this above the first requirement".to_string(),
                        span: import.span.clone(),
                        related: Vec::new(),
                    });
                }
                spec.imports.push(import);
            }
            Item::Requirement(requirement) => {
                seen_req = true;
                spec.requirements.push(requirement);
            }
            Item::BrokenRequirement => seen_req = true,
        }
    }
    diagnostics.sort_by_key(|d| d.span.start);
    // Recovery can report one bad token from two parsers, such as a
    // keyword that ends a broken body and then starts no item. The sort is
    // stable, so the first, more specific diagnostic is kept.
    diagnostics.dedup_by_key(|d| d.span.start);
    (spec, diagnostics)
}

/// A top-level item.
#[derive(Clone)]
enum Item {
    Import(Import),
    Requirement(Requirement),
    /// A `req` that did not parse; its diagnostic is already reported.
    BrokenRequirement,
}

fn keyword<'src>(keyword: Keyword) -> Token<'src> {
    Token::Keyword(keyword)
}

/// Tokens that start an item, where recovery stops.
fn item_starts<'src>() -> [Token<'src>; 7] {
    Keyword::ITEM_STARTS.map(Token::Keyword)
}

/// The tokens that start an item, plus `}`.
fn item_starts_or_rbrace<'src>() -> [Token<'src>; 8] {
    let [a, b, c, d, e, f, g] = item_starts();
    [Token::RBrace, a, b, c, d, e, f, g]
}

fn spec_parser<'tok, 'src: 'tok, I>()
-> impl Parser<'tok, I, Vec<Item>, extra::Err<Rich<'tok, Token<'src>>>>
where
    I: ValueInput<'tok, Token = Token<'src>, Span = SimpleSpan>,
{
    let name = select! { Token::Name(name) => name }.map_with(|name: &str, e| Text {
        text: name.to_string(),
        span: SimpleSpan::into_range(e.span()),
    });
    // Parts joined by `.`, such as `hvac.sensors`. Keywords cannot be parts.
    let module = name
        .then(
            just(Token::Dot)
                .ignore_then(name.labelled("module name"))
                .repeated()
                .collect::<Vec<_>>(),
        )
        .map_with(|(first, rest), e| {
            let mut text = first.text;
            for part in rest {
                text.push('.');
                text.push_str(&part.text);
            }
            Text {
                text,
                span: SimpleSpan::into_range(e.span()),
            }
        });
    let response = select! { Token::Str(text) => text }.map_with(|text: &str, e| Text {
        text: text[1..text.len() - 1].to_string(),
        span: SimpleSpan::into_range(e.span()),
    });

    let import = just(keyword(Keyword::Import))
        .ignore_then(module.labelled("module name"))
        .map_with(|module, e| {
            Some(Item::Import(Import {
                module,
                span: SimpleSpan::into_range(e.span()),
            }))
        });

    let body = just(keyword(Keyword::The))
        .ignore_then(name.labelled("system name"))
        .then_ignore(just(keyword(Keyword::Shall)))
        .then(response.labelled("quoted response"))
        .map(Some)
        .delimited_by(just(Token::LBrace), just(Token::RBrace))
        // A malformed body skips to its closing brace. It stops early at a
        // keyword that starts an item, which never appears in a body, so an
        // unclosed brace cannot swallow the items after it.
        .recover_with(via_parser(
            just(Token::LBrace)
                .then(none_of(item_starts_or_rbrace()).repeated())
                .then(just(Token::RBrace).or_not())
                .to(None),
        ));

    let requirement = just(keyword(Keyword::Req))
        .ignore_then(name.labelled("requirement ID"))
        .then(body)
        .map_with(|(id, body), e| {
            Some(body.map_or(Item::BrokenRequirement, |(system, response)| {
                Item::Requirement(Requirement {
                    id,
                    system,
                    response,
                    span: SimpleSpan::into_range(e.span()),
                })
            }))
        });

    choice((import, requirement))
        // Anything else skips ahead to the next item.
        .recover_with(via_parser(
            any()
                .then(none_of(item_starts()).repeated())
                .map(|(first, ())| {
                    let req = first == keyword(Keyword::Req);
                    req.then_some(Item::BrokenRequirement)
                }),
        ))
        .repeated()
        .collect::<Vec<_>>()
        .map(|items| items.into_iter().flatten().collect())
}

fn to_diagnostic(error: Rich<Token>) -> Diagnostic {
    let span = error.span().into_range();
    if let Some(Token::UnclosedStr(_)) = error.found() {
        return Diagnostic {
            message: "this string is not closed".to_string(),
            label: "add a closing `\"` on the same line".to_string(),
            span,
            related: Vec::new(),
        };
    }
    let message = match error.found() {
        Some(token) => format!("unexpected {token}"),
        None => "unexpected end of file".to_string(),
    };
    let expected: Vec<String> = error
        .expected()
        // `none_of` in recovery adds "something else", which tells an
        // author nothing.
        .filter(|&pattern| *pattern != RichPattern::SomethingElse)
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
        span,
        related: Vec::new(),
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
        assert_eq!(ids(&spec), ["A-2"]);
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
        assert_eq!(ids(&spec), ["A-1", "A-2"]);
        assert_eq!(flagged(src, &diagnostics), ["stray"]);
        assert_eq!(diagnostics[0].label, "expected `import` or `req`");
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

    fn modules(spec: &Spec) -> Vec<&str> {
        spec.imports
            .iter()
            .map(|i| i.module.text.as_str())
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
            ("import", ""),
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
    fn every_item_keyword_stops_recovery() {
        // Definitions do not parse yet, but a broken requirement must not
        // swallow one: recovery stops at its keyword and reports it alone.
        for word in ["import", "class", "action", "state", "event", "feature"] {
            let src =
                format!("req A-1 {{ the Heater shall\n{word} X\nreq A-2 {{ the H shall \"y\" }}");
            let (spec, diagnostics) = parse(&src);
            assert_eq!(ids(&spec), ["A-2"], "{word}");
            let at = src.find(&format!("\n{word}")).unwrap() + 1;
            let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
            // The body stops at the keyword, and the item parser fails on
            // the same token, but the author sees one diagnostic.
            assert_eq!(starts, [at], "{word}: {diagnostics:?}");
            assert_eq!(diagnostics[0].label, "expected quoted response", "{word}");
        }
    }

    #[test]
    fn stray_prose_reports_only_what_could_start_an_item() {
        let src = "the state of the event";
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["the", "state", "event"]);
        for d in &diagnostics {
            assert_eq!(d.label, "expected `import` or `req`", "{d:?}");
        }
    }

    #[test]
    fn a_dotted_name_cannot_hide_a_keyword() {
        let src = "req A { the H shall \"x\" }\nHeater.req B { the H shall \"y\" }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A", "B"]);
        assert_eq!(flagged(src, &diagnostics), ["Heater"]);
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
    fn a_reserved_word_cannot_be_a_name() {
        let src = r#"req A-1 { the when shall "on" }"#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(spec.requirements, []);
        assert_eq!(flagged(src, &diagnostics), ["when"]);
        assert_eq!(diagnostics[0].message, "unexpected `when`");
        assert_eq!(diagnostics[0].label, "expected system name");
    }

    #[test]
    fn a_comment_may_end_the_file_without_a_newline() {
        let (spec, diagnostics) = parse("req A-1 { the Heater shall \"on\" } // done");
        assert_eq!(diagnostics, []);
        assert_eq!(ids(&spec), ["A-1"]);
    }

    #[test]
    fn parses_imports_of_plain_and_dotted_modules() {
        let src = "import devices\nimport hvac.sensors\nreq A-1 { the H shall \"on\" }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        assert_eq!(modules(&spec), ["devices", "hvac.sensors"]);
        assert_eq!(&src[spec.imports[1].module.span.clone()], "hvac.sensors");
        assert_eq!(&src[spec.imports[1].span.clone()], "import hvac.sensors");
        assert_eq!(ids(&spec), ["A-1"]);
    }

    #[test]
    fn an_import_after_a_requirement_is_kept_but_flagged() {
        let src = "import a\nreq A-1 { the H shall \"on\" }\nimport b\nimport c";
        let (spec, diagnostics) = parse(src);
        assert_eq!(modules(&spec), ["a", "b", "c"]);
        assert_eq!(flagged(src, &diagnostics), ["import b", "import c"]);
        assert_eq!(diagnostics[0].message, "imports must come first in a file");
        assert_eq!(
            diagnostics[0].label,
            "move this above the first requirement"
        );
    }

    #[test]
    fn an_import_needs_a_module_name() {
        let src = "import \"devices\"\nimport when\nreq A-1 { the H shall \"on\" }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(spec.imports, []);
        assert_eq!(ids(&spec), ["A-1"]);
        assert_eq!(flagged(src, &diagnostics), ["\"devices\"", "when"]);
        assert_eq!(diagnostics[0].label, "expected module name");
    }

    #[test]
    fn a_module_name_takes_no_keywords_or_spaces() {
        // A bad part after `.` ends the name, so the parts before it stay.
        for (src, kept, at, label) in [
            (
                "import hvac.when",
                &["hvac"][..],
                "when",
                "expected module name",
            ),
            ("import hvac.", &["hvac"], "", "expected module name"),
            (
                "import hvac . sensors",
                &[],
                "hvac . sensors",
                "write `hvac.sensors`",
            ),
            (
                "import hvac.\nsensors",
                &[],
                "hvac.\nsensors",
                "write `hvac.sensors`",
            ),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(modules(&spec), kept, "{src:?}");
            assert_eq!(flagged(src, &diagnostics), [at], "{src:?}");
            assert_eq!(diagnostics[0].label, label, "{src:?}");
        }
    }

    #[test]
    fn an_import_after_a_broken_requirement_is_flagged() {
        for (src, first) in [
            ("req A { oops }\nimport b", "oops"),
            ("req A the H\nimport b", "the"),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(modules(&spec), ["b"], "{src:?}");
            assert_eq!(flagged(src, &diagnostics), [first, "import b"], "{src:?}");
        }
        // Stray text is not a requirement, so an import may follow it.
        let src = "stray\nimport b";
        assert_eq!(flagged(src, &parse(src).1), ["stray"]);
    }

    #[test]
    fn diagnostics_come_in_source_order() {
        // The order check runs after parsing, so its diagnostic for the
        // import must be sorted in among the parser's own.
        let src = "req A-1 { the H shall \"on\" }\nimport a\nreq A-2 { oops }";
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["import a", "oops"]);
    }
}
