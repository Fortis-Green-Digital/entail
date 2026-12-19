//! Properties that `entail check` must keep for any one spec file.
//!
//! The `check_file` fuzz target calls [`check_file`] with the real parser.
//! The parser and checker come in as arguments so that tests can pass ones
//! that break each property: the real parser keeps them all, so a test
//! through it could never show a check failing.

use entail_dsl::{Diagnostic, Span, Spec, Text, Trigger};

pub mod memory;

/// A valid requirement appended to every input. The leading newline ends a
/// trailing comment or unclosed string, so recovery must always reach it.
const SENTINEL: &str = "\nreq FUZZ-OK { the S shall x }";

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
    imports_match_the_source(src, &spec)?;
    requirements_match_the_source(src, &spec)?;
    // Parsed directly, so a duplicate `FUZZ-OK` in `src` cannot hide it.
    let (spec, diagnostics) = parse(&format!("{src}{SENTINEL}"));
    recovery_reaches_the_sentinel(src.len(), &spec, &diagnostics)
}

/// Every span, including related ones, is a valid range of `src` that
/// starts and ends on a character boundary, as the CLI's line and column
/// code and ariadne need. A single file is source 0.
fn spans_slice_the_source(src: &str, diagnostics: &[Diagnostic]) -> Result<(), String> {
    for d in diagnostics {
        let related = d.related.iter().map(|r| (r.source, &r.span));
        // `get` also refuses a span that ends before it starts.
        let bad = |(source, span): (usize, &Span)| source != 0 || src.get(span.clone()).is_none();
        if bad((0, &d.span)) || related.clone().any(bad) {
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

/// Each import's module is the source text at its span, inside the import.
fn imports_match_the_source(src: &str, spec: &Spec) -> Result<(), String> {
    for i in &spec.imports {
        let span = &i.module.span;
        let inside = i.span.start <= span.start && span.end <= i.span.end;
        if !inside || src.get(span.clone()) != Some(i.module.text.as_str()) {
            return Err(format!("this import does not match its source: {i:?}"));
        }
    }
    Ok(())
}

/// Each of a requirement's terms is the source text at its span, its note
/// is the text at its span without the quotes, and each lies inside the
/// requirement's span.
fn requirements_match_the_source(src: &str, spec: &Spec) -> Result<(), String> {
    for r in &spec.requirements {
        let mut terms: Vec<&Text> = vec![&r.id, &r.system, &r.action];
        terms.extend(&r.features);
        terms.extend(r.states.iter().flat_map(|s| [&s.subject, &s.value]));
        terms.extend(r.trigger.iter().map(|t| match t {
            Trigger::When(event) | Trigger::If(event) => event,
        }));
        terms.extend(&r.object);
        let mut texts: Vec<(&Span, String)> =
            terms.iter().map(|t| (&t.span, t.text.clone())).collect();
        texts.extend(r.note.iter().map(|n| (&n.span, format!("\"{}\"", n.text))));
        for (span, text) in texts {
            let inside = r.span.start <= span.start && span.end <= r.span.end;
            if !inside || src.get(span.clone()) != Some(text.as_str()) {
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
    use entail_dsl::{Import, Related, Requirement, StateCondition};

    fn diagnostic(span: Span) -> Diagnostic {
        Diagnostic {
            message: "m".into(),
            label: "l".into(),
            span,
            related: vec![],
        }
    }

    /// A diagnostic at 0..1 with one related span.
    fn with_related(source: usize, span: Span) -> Diagnostic {
        let mut d = diagnostic(0..1);
        d.related.push(Related {
            source,
            span,
            label: "r".into(),
        });
        d
    }

    fn text(text: &str, span: Span) -> Text {
        Text {
            text: text.into(),
            span,
        }
    }

    /// The requirement in [`SRC`], with every kind of term.
    fn requirement() -> Requirement {
        let term = |word: &str| {
            let start = SRC.find(word).unwrap();
            text(word, start..start + word.len())
        };
        let mut note = term("\"on\"");
        note.text = "on".into();
        Requirement {
            id: term("A-1"),
            features: vec![term("F")],
            states: vec![StateCondition {
                subject: term("S"),
                value: term("X"),
            }],
            trigger: Some(Trigger::When(term("E"))),
            system: term("H"),
            action: term("log"),
            object: Some(term("R")),
            note: Some(note),
            span: 0..SRC.len(),
        }
    }

    const SRC: &str = "req A-1 { where F while S is X when E the H shall log R \"on\" }";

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
        let related = |source, span| spans_slice_the_source(src, &[with_related(source, span)]);
        assert_eq!(related(0, 3..4), Ok(()), "a related span in this file");
        assert!(related(0, 2..3).is_err(), "a related span inside `é`");
        assert!(
            related(1, 3..4).is_err(),
            "a related span in another source"
        );
    }

    /// The import `import hvac.x`, parsed at byte 0.
    fn import() -> Import {
        Import {
            module: text("hvac.x", 7..13),
            span: 0..13,
        }
    }

    #[test]
    fn imports_must_match_their_source() {
        let src = "import hvac.x";
        let matches = |i: Import| {
            let spec = Spec {
                imports: vec![import(), i],
                requirements: vec![],
            };
            imports_match_the_source(src, &spec).is_ok()
        };
        assert!(matches(import()));
        let mut i = import();
        i.module.text = "hvac.y".into();
        assert!(!matches(i), "module text");
        let mut i = import();
        i.module.span = 6..12;
        assert!(!matches(i), "module span");
        let mut i = import();
        i.span = 8..13;
        assert!(!matches(i), "module starts before the import");
        let mut i = import();
        i.span = 0..12;
        assert!(!matches(i), "module ends after the import");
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
            imports: vec![],
            requirements: vec![requirement(), r],
        };
        let matches = |r: Requirement| requirements_match_the_source(SRC, &spec(r)).is_ok();
        assert!(matches(requirement()));
        // Shifts a span one byte right, onto the next character.
        let shift = |t: &mut Text| t.span = t.span.start + 1..t.span.end + 1;
        let mut r = requirement();
        r.id.text = "A-2".into();
        assert!(!matches(r), "ID text");
        let mut r = requirement();
        shift(&mut r.system);
        assert!(!matches(r), "system span");
        let mut r = requirement();
        shift(&mut r.action);
        assert!(!matches(r), "action span");
        let mut r = requirement();
        r.object.as_mut().unwrap().text = "Q".into();
        assert!(!matches(r), "object text");
        let mut r = requirement();
        shift(&mut r.features[0]);
        assert!(!matches(r), "feature span");
        let mut r = requirement();
        r.states[0].subject.text = "T".into();
        assert!(!matches(r), "state subject text");
        let mut r = requirement();
        shift(&mut r.states[0].value);
        assert!(!matches(r), "state value span");
        for trigger in [Trigger::When(text("E", 0..1)), Trigger::If(text("E", 0..1))] {
            let mut r = requirement();
            r.trigger = Some(trigger);
            assert!(!matches(r), "trigger span");
        }
        let mut r = requirement();
        let note = r.note.as_mut().unwrap();
        note.span = note.span.start + 1..note.span.end - 1;
        assert!(!matches(r), "note span without its quotes");
        let mut r = requirement();
        r.span.start = 5;
        assert!(!matches(r), "ID starts before the requirement");
        let mut r = requirement();
        r.span.end -= 3;
        assert!(!matches(r), "note ends after the requirement");
    }

    /// A spec whose last requirement is `id` starting at `start`.
    fn ending_with(id: &str, start: usize) -> Spec {
        let mut last = requirement();
        last.id.text = id.into();
        last.span.start = start;
        Spec {
            imports: vec![],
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
                    imports: vec![],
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
        assert!(seeds >= 20, "found only {seeds} seeds in {dir}");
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
                    imports: vec![],
                    requirements: vec![],
                },
                vec![],
            )
        };
        let bad_span = |_: &str| vec![diagnostic(9..9)];
        let backwards = |_: &str| vec![diagnostic(1..1), diagnostic(0..0)];
        let wrong_import = |src: &str| {
            let mut spec = entail_dsl::parse(src).0;
            spec.imports.push(import());
            (spec, vec![])
        };
        let wrong_id = |src: &str| {
            let mut spec = entail_dsl::parse(src).0;
            spec.requirements.push(requirement());
            (spec, vec![])
        };
        let check = entail_check::check_source;
        let parse = entail_dsl::parse;
        assert!(check_file(b"ab", parse, bad_span).is_err());
        assert!(check_file(b"ab", parse, backwards).is_err());
        assert!(check_file(b"ab", wrong_import, check).is_err());
        assert!(check_file(b"ab", wrong_id, check).is_err());
        assert!(check_file(b"ab", no_spec, check).is_err());
        assert_eq!(check_file(&[0xff], no_spec, bad_span), Ok(()));
    }
}
