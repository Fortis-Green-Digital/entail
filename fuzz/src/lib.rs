//! Properties that `entail check` must keep for any one spec file.
//!
//! The `check_file` fuzz target calls [`check_file`] with the real parser.
//! The parser and checker come in as arguments so that tests can pass ones
//! that break each property: the real parser keeps them all, so a test
//! through it could never show a check failing.

use entail_dsl::{Diagnostic, Spec};

pub mod memory;

/// A valid requirement appended to every input. The leading newline ends a
/// trailing comment or unclosed string, so recovery must always reach it.
const SENTINEL: &str = "\nreq FUZZ-OK { the S shall \"x\" }";

/// Checks every property on `data`, given `parse` and `check`, which the
/// fuzz target sets to `entail_dsl::parse` and `entail_check::check_source`.
/// Input that is not UTF-8 passes, because the CLI rejects it before
/// parsing. Returns the first property broken.
pub fn check_file(
    data: &[u8],
    parse: fn(&str) -> (Spec, Vec<Diagnostic>),
    check: fn(&str) -> Vec<Diagnostic>,
) -> Result<(), String> {
    let Ok(src) = std::str::from_utf8(data) else {
        return Ok(());
    };
    let diagnostics = check(src);
    spans_slice_the_source(src, &diagnostics)?;
    in_source_order(&diagnostics)?;
    let (spec, _) = parse(src);
    requirements_match_the_source(src, &spec)?;
    // Parsed directly, so a duplicate `FUZZ-OK` in `src` cannot hide it.
    let (spec, diagnostics) = parse(&format!("{src}{SENTINEL}"));
    recovery_reaches_the_sentinel(src.len(), &spec, &diagnostics)
}

/// Every span is a valid range of `src` that starts and ends on a character
/// boundary, as the CLI's line and column code needs.
fn spans_slice_the_source(src: &str, diagnostics: &[Diagnostic]) -> Result<(), String> {
    for d in diagnostics {
        // `get` also refuses a span that ends before it starts.
        if src.get(d.span.clone()).is_none() {
            return Err(format!(
                "this diagnostic's span cannot slice the source: {d:?}"
            ));
        }
    }
    Ok(())
}

/// Diagnostics come in order of where they start.
fn in_source_order(diagnostics: &[Diagnostic]) -> Result<(), String> {
    for pair in diagnostics.windows(2) {
        if pair[0].span.start > pair[1].span.start {
            return Err(format!("these diagnostics are out of order: {pair:?}"));
        }
    }
    Ok(())
}

/// Each requirement's ID and system are the source text at their spans, its
/// response is the text at its span without the quotes, and each part lies
/// inside the requirement's span.
fn requirements_match_the_source(src: &str, spec: &Spec) -> Result<(), String> {
    for r in &spec.requirements {
        let quoted = format!("\"{}\"", r.response.text);
        let texts = [
            (&r.id.span, r.id.text.as_str()),
            (&r.system.span, r.system.text.as_str()),
            (&r.response.span, quoted.as_str()),
        ];
        for (span, text) in texts {
            let inside = r.span.start <= span.start && span.end <= r.span.end;
            if !inside || src.get(span.clone()) != Some(text) {
                return Err(format!("this requirement does not match its source: {r:?}"));
            }
        }
    }
    Ok(())
}

/// After `src`, `src_len` bytes long, and the sentinel are parsed, the last
/// requirement is the sentinel's, starting at its `req`. A diagnostic may
/// start at that `req`, which a correct parser reports when `src` ends
/// partway through a requirement, but none may start later.
fn recovery_reaches_the_sentinel(
    src_len: usize,
    spec: &Spec,
    diagnostics: &[Diagnostic],
) -> Result<(), String> {
    let req = src_len + 1;
    let last = spec.requirements.last();
    if !last.is_some_and(|r| r.id.text == "FUZZ-OK" && r.span.start == req) {
        return Err(format!(
            "recovery did not reach a requirement appended at byte {req}; the last one is {last:?}"
        ));
    }
    match diagnostics.iter().find(|d| d.span.start > req) {
        Some(d) => Err(format!(
            "a requirement appended at byte {req} has a diagnostic: {d:?}"
        )),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use entail_dsl::{Requirement, Span, Text};

    fn diagnostic(span: Span) -> Diagnostic {
        Diagnostic {
            message: "m".into(),
            label: "l".into(),
            span,
        }
    }

    fn text(text: &str, span: Span) -> Text {
        Text {
            text: text.into(),
            span,
        }
    }

    /// The requirement `req A-1 { the H shall "on" }`, parsed at byte 0.
    fn requirement() -> Requirement {
        Requirement {
            id: text("A-1", 4..7),
            system: text("H", 14..15),
            response: text("on", 22..26),
            span: 0..28,
        }
    }

    const SRC: &str = "req A-1 { the H shall \"on\" }";

    #[test]
    fn spans_must_slice_the_source_on_character_boundaries() {
        // `é` is bytes 1 and 2.
        let src = "aéb";
        let flagged = |span: Span| spans_slice_the_source(src, &[diagnostic(span)]).is_err();
        assert!(!flagged(0..4), "the whole source");
        assert!(!flagged(4..4), "empty at the end");
        assert!(!flagged(1..1), "empty at a boundary");
        assert!(flagged(2..3), "starts inside `é`");
        assert!(flagged(0..2), "ends inside `é`");
        assert!(flagged(Span { start: 3, end: 1 }), "ends before it starts");
        assert!(flagged(3..5), "ends past the source");
        let bad_second = [diagnostic(0..1), diagnostic(0..2)];
        assert!(spans_slice_the_source(src, &bad_second).is_err());
    }

    #[test]
    fn diagnostics_must_be_in_source_order() {
        let ordered = [diagnostic(0..5), diagnostic(3..4), diagnostic(3..3)];
        assert_eq!(in_source_order(&ordered), Ok(()));
        let backwards = [diagnostic(0..1), diagnostic(5..6), diagnostic(4..9)];
        assert!(in_source_order(&backwards).is_err());
    }

    #[test]
    fn requirements_must_match_their_source() {
        let spec = |r: Requirement| Spec {
            requirements: vec![requirement(), r],
        };
        let matches = |r: Requirement| requirements_match_the_source(SRC, &spec(r)).is_ok();
        assert!(matches(requirement()));
        let mut r = requirement();
        r.id.text = "A-2".into();
        assert!(!matches(r), "ID text");
        let mut r = requirement();
        r.system.span = 13..14;
        assert!(!matches(r), "system span");
        let mut r = requirement();
        r.response.span = 23..25;
        assert!(!matches(r), "response span without its quotes");
        let mut r = requirement();
        r.span = 5..28;
        assert!(!matches(r), "ID starts before the requirement");
        let mut r = requirement();
        r.span = 0..25;
        assert!(!matches(r), "response ends after the requirement");
    }

    /// A spec whose last requirement is `id` starting at `start`.
    fn ending_with(id: &str, start: usize) -> Spec {
        let mut last = requirement();
        last.id.text = id.into();
        last.span.start = start;
        Spec {
            requirements: vec![requirement(), last],
        }
    }

    #[test]
    fn recovery_must_reach_the_appended_requirement() {
        // `src` is 2 bytes, so the sentinel's `req` is at byte 3.
        let reached = |spec: &Spec, starts: &[usize]| {
            let diagnostics: Vec<Diagnostic> = starts.iter().map(|&s| diagnostic(s..s)).collect();
            recovery_reaches_the_sentinel(2, spec, &diagnostics).is_ok()
        };
        let ok = ending_with("FUZZ-OK", 3);
        assert!(
            reached(&ok, &[0, 3]),
            "a diagnostic at the sentinel's `req`"
        );
        assert!(!reached(&ok, &[4]), "a diagnostic inside the sentinel");
        assert!(!reached(&ending_with("FUZZ-OK", 2), &[]), "starts early");
        assert!(!reached(&ending_with("FUZZ-OK", 4), &[]), "starts late");
        assert!(!reached(&ending_with("A-1", 3), &[]), "another ID");
        assert!(
            !reached(
                &Spec {
                    requirements: vec![]
                },
                &[]
            ),
            "no requirements"
        );
    }

    /// Every committed seed keeps every property, so `cargo test` replays
    /// what the fuzzer starts from, and any minimised finding added there.
    #[test]
    fn every_seed_keeps_every_property() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/seeds/check_file");
        let mut seeds = 0;
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let data = std::fs::read(&path).unwrap();
            let checked = check_file(&data, entail_dsl::parse, entail_check::check_source);
            assert_eq!(checked, Ok(()), "{}", path.display());
            seeds += 1;
        }
        assert!(seeds >= 13, "found only {seeds} seeds in {dir}");
    }

    #[test]
    fn check_file_checks_each_property_and_skips_input_that_is_not_utf8() {
        let real = |src: &str| {
            check_file(
                src.as_bytes(),
                entail_dsl::parse,
                entail_check::check_source,
            )
        };
        for src in ["", "req", "req A-1 { the H \"é", "// x", SRC] {
            assert_eq!(real(src), Ok(()), "{src:?}");
        }
        let no_spec = |_: &str| {
            (
                Spec {
                    requirements: vec![],
                },
                vec![],
            )
        };
        let bad_span = |_: &str| vec![diagnostic(9..9)];
        let backwards = |_: &str| vec![diagnostic(1..1), diagnostic(0..0)];
        let wrong_id = |src: &str| {
            let mut spec = entail_dsl::parse(src).0;
            spec.requirements.push(requirement());
            (spec, vec![])
        };
        let check = entail_check::check_source;
        let parse = entail_dsl::parse;
        assert!(check_file(b"ab", parse, bad_span).is_err());
        assert!(check_file(b"ab", parse, backwards).is_err());
        assert!(check_file(b"ab", wrong_id, check).is_err());
        assert!(check_file(b"ab", no_spec, check).is_err());
        assert_eq!(check_file(&[0xff], no_spec, bad_span), Ok(()));
    }
}
