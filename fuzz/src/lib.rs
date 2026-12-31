//! Properties that `entail check` must keep for any one spec file.
//!
//! The `check_file` fuzz target calls [`check_file`] with the real parser.
//! The parser and checker come in as arguments so that tests can pass ones
//! that break each property: the real parser keeps them all, so a test
//! through it could never show a check failing.

use entail_dsl::{
    Article, Definition, Diagnostic, PropertyKind, Relation, Response, Span, Spec, Text, Value,
};

pub mod memory;

/// A valid requirement appended to every input. The leading newline ends a
/// trailing comment or unclosed string, so recovery must always reach it.
const SENTINEL: &str = "\nrequirement FUZZ-OK { the S shall x }";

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
    definitions_match_the_source(src, &spec)?;
    lines_match_the_source(src, &spec)?;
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

/// Each definition's names are the source text at their spans and lie
/// inside the definition's span, a property's inside the property's too,
/// and each description is the text at its span with its quotes: a
/// property's inside the property, a definition's before it. A
/// refinement's names and description are held to the same.
fn definitions_match_the_source(src: &str, spec: &Spec) -> Result<(), String> {
    for d in &spec.definitions {
        // Each name, with the spans that must hold it.
        let mut names: Vec<(&Text, Vec<&Span>)> = Vec::new();
        let mut descriptions: Vec<(&Text, &Span)> = Vec::new();
        let (span, description) = match d {
            Definition::Object(o) => {
                names.push((&o.name, vec![&o.span]));
                for p in &o.properties {
                    let within = vec![&o.span, &p.span];
                    names.push((&p.name, within.clone()));
                    let types: Vec<&Text> = match &p.kind {
                        PropertyKind::Values(values) => values.iter().collect(),
                        PropertyKind::Typed(t)
                        | PropertyKind::Component { object: t, .. }
                        | PropertyKind::List { element: t, .. } => vec![t],
                        PropertyKind::Action(argument) => argument.iter().collect(),
                        PropertyKind::Event => Vec::new(),
                    };
                    names.extend(types.into_iter().map(|t| (t, within.clone())));
                    descriptions.extend(p.description.iter().map(|t| (t, &p.span)));
                }
                (&o.span, o.description.as_ref())
            }
            Definition::Enum(e) => {
                names.push((&e.name, vec![&e.span]));
                names.extend(e.values.iter().map(|v| (v, vec![&e.span])));
                (&e.span, e.description.as_ref())
            }
            Definition::Union(u) => {
                names.push((&u.name, vec![&u.span]));
                names.extend(u.alternatives.iter().map(|a| (a, vec![&u.span])));
                (&u.span, u.description.as_ref())
            }
        };
        let bad = || Err(format!("this definition does not match its source: {d:?}"));
        for (name, within) in names {
            let inside = within
                .iter()
                .all(|s| s.start <= name.span.start && name.span.end <= s.end);
            if !inside || src.get(name.span.clone()) != Some(name.text.as_str()) {
                return bad();
            }
        }
        for (text, within) in descriptions {
            let inside = within.start <= text.span.start && text.span.end <= within.end;
            if !inside || src.get(text.span.clone()) != Some(format!("\"{}\"", text.text).as_str())
            {
                return bad();
            }
        }
        if let Some(text) = description
            && (text.span.end > span.start
                || src.get(text.span.clone()) != Some(format!("\"{}\"", text.text).as_str()))
        {
            return bad();
        }
    }
    for r in &spec.refinements {
        let bad = || Err(format!("this refinement does not match its source: {r:?}"));
        let names = [&r.enumeration, &r.value].into_iter().chain(&r.values);
        for name in names {
            let inside = r.span.start <= name.span.start && name.span.end <= r.span.end;
            if !inside || src.get(name.span.clone()) != Some(name.text.as_str()) {
                return bad();
            }
        }
        if let Some(text) = &r.description
            && (text.span.end > r.span.start
                || src.get(text.span.clone()) != Some(format!("\"{}\"", text.text).as_str()))
        {
            return bad();
        }
    }
    Ok(())
}

/// Each `subject` and `object` line's name is the source text at its span.
fn lines_match_the_source(src: &str, spec: &Spec) -> Result<(), String> {
    for name in spec.subjects.iter().chain(&spec.named) {
        if src.get(name.span.clone()) != Some(name.text.as_str()) {
            return Err(format!("this line does not match its source: {name:?}"));
        }
    }
    Ok(())
}

/// Each of a requirement's terms is the source text at its span, its note
/// is the text at its span without the quotes, and each lies inside the
/// requirement's span, except attribute values, which lie before it.
fn requirements_match_the_source(src: &str, spec: &Spec) -> Result<(), String> {
    for r in &spec.requirements {
        let mut terms: Vec<&Text> = vec![&r.id, &r.system];
        terms.extend(&r.components);
        let states = r.configured.iter().chain(&r.states);
        terms.extend(states.clone().flat_map(|s| [&s.subject, &s.value]));
        terms.extend(
            states
                .clone()
                .filter_map(|s| s.membership.as_ref().map(|m| &m.of)),
        );
        // Each reach's scope names its list, if any, and what it starts
        // from; the relation and quantifier words are checked below.
        let reaches = states.map(|s| &s.reach).chain([&r.reach]);
        let mut reached = Vec::new();
        for reach in reaches.clone() {
            if let Some(scope) = &reach.scope {
                terms.push(&scope.of);
                if let Relation::List(list) = &scope.relation {
                    terms.push(list);
                }
                reached.push((&scope.span, scope.relation.word().to_string(), true));
            }
            // `a` stands for a quantifier at its own span.
            match (&reach.quantifier, &reach.article) {
                (Some((_, span)), Some((article @ (Article::A | Article::An), at)))
                    if span == at =>
                {
                    reached.push((span, article.word().to_string(), true));
                }
                (quantifier, article) => {
                    if let Some((quantifier, span)) = quantifier {
                        reached.push((span, quantifier.word().to_string(), true));
                    }
                    if let Some((article, span)) = article {
                        reached.push((span, article.word().to_string(), true));
                    }
                }
            }
        }
        let mut words = Vec::new();
        // An article is its word, before the name it stands before.
        let mut articles = Vec::new();
        if let Some(trigger) = &r.trigger {
            let event = trigger.event();
            terms.extend(event.owner.iter().chain([&event.name]));
            terms.extend(&event.argument);
            articles.extend(event.article.as_ref().zip(event.argument.as_ref()));
            if let Some((quantifier, span)) = &event.quantifier {
                words.push((span, quantifier.word().to_string(), true));
            }
        }
        let value = match &r.response {
            Response::Action { action, object } => {
                terms.push(action);
                object.as_ref()
            }
            Response::State(value) => Some(value),
            Response::Member {
                add,
                verb,
                member,
                list,
            } => {
                terms.push(list);
                let word = if *add { "add" } else { "remove" };
                words.push((verb, word.to_string(), true));
                Some(member)
            }
        };
        terms.extend(value.map(|v| &v.name));
        // A quantifier is its keyword, before the value it counts.
        if let Some(value) = value
            && let Some((_, span)) = &value.quantifier
        {
            if span.start >= value.name.span.start {
                return Err(format!("this quantifier is not before its value: {r:?}"));
            }
            let word = value.quantifier_word().unwrap_or_default();
            words.push((span, word.to_string(), true));
        }
        // An `a` that is the quantifier is checked as one above.
        let apart =
            |v: &&Value| v.quantifier.as_ref().map(|q| &q.1) != v.article.as_ref().map(|a| &a.1);
        let value = value.filter(apart);
        articles.extend(value.and_then(|v| v.article.as_ref().zip(Some(&v.name))));
        for ((article, span), name) in articles {
            if span.start >= name.span.start {
                return Err(format!("this article is not before its name: {r:?}"));
            }
            words.push((span, article.word().to_string(), true));
        }
        let texts = terms.iter().map(|t| (&t.span, t.text.clone(), true));
        let texts = texts.chain(words).chain(reached);
        // Attribute values sit above the requirement, in quotes.
        let attributes = r.note.iter().chain(&r.description);
        let quoted = attributes.map(|a| (&a.span, format!("\"{}\"", a.text), false));
        for (span, text, within) in texts.chain(quoted) {
            let placed = if within {
                r.span.start <= span.start && span.end <= r.span.end
            } else {
                span.end <= r.span.start
            };
            if !placed || src.get(span.clone()) != Some(text.as_str()) {
                return Err(format!("this requirement does not match its source: {r:?}"));
            }
        }
    }
    Ok(())
}

/// After `src`, `src_len` bytes long, and the sentinel are parsed, the last
/// requirement is the sentinel's, starting at its `requirement`. A
/// diagnostic may start at that keyword, which a correct parser reports when `src` ends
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
    use entail_dsl::{
        EventName, Import, Quantifier, Reach, Refinement, Related, Requirement, Scope,
        StateCondition, Trigger,
    };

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
        let quoted = |word: &str| {
            let mut value = term(&format!("\"{word}\""));
            value.text = word.into();
            value
        };
        Requirement {
            invariant: false,
            id: term("A-1"),
            components: vec![term("F")],
            configured: vec![StateCondition {
                subject: term("C"),
                reach: Reach::default(),
                value: term("Y"),
                membership: None,
            }],
            states: vec![StateCondition {
                subject: term("S"),
                reach: Reach {
                    quantifier: Some((Quantifier::Each, term("each").span)),
                    article: None,
                    scope: Some(Scope {
                        relation: Relation::List(term("kids")),
                        span: term("kids").span,
                        of: term("P"),
                    }),
                },
                value: term("X"),
                membership: None,
            }],
            trigger: Some(Trigger::When(EventName {
                owner: Some(term("O")),
                name: term("E"),
                argument: None,
                article: None,
                quantifier: None,
            })),
            system: term("H"),
            reach: Reach::default(),
            negated: false,
            response: Response::Action {
                action: term("log"),
                object: Some(Value {
                    quantifier: Some((Quantifier::Some, term("some").span)),
                    article: None,
                    name: term("R"),
                }),
            },
            note: Some(quoted("on")),
            description: Some(quoted("d")),
            span: SRC.find("requirement").unwrap()..SRC.len(),
        }
    }

    const SRC: &str = "#[note = \"on\", description = \"d\"]\n\
                       requirement A-1 { where F and C is Y while each kids S of the P is X when O.E the H shall log some R }";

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
                subjects: vec![],
                named: vec![],
                definitions: vec![],
                refinements: vec![],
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

    const DEFINITIONS: &str = "#[description = \"n\"]\nobject A {\n  #[description = \"p\"]\n  \
                               s = X | Y\n  t: E\n  aa(E)\n  b()\n  on e()\n  has c?: C\n}\n\
                               #[description = \"m\"]\nenum E = V | W";

    /// A spec with `definitions` and nothing else.
    fn holding(definitions: Vec<Definition>) -> Spec {
        Spec {
            imports: vec![],
            subjects: vec![],
            named: vec![],
            definitions,
            refinements: vec![],
            requirements: vec![],
        }
    }

    #[test]
    fn refinements_must_match_their_source() {
        const SRC: &str = "#[description = \"k\"]\nenum E.V = X | Y";
        let (parsed, diagnostics) = entail_dsl::parse(SRC);
        assert_eq!(diagnostics, []);
        let matches = |src: &str, r: Refinement| {
            let mut spec = holding(vec![]);
            spec.refinements = vec![r];
            definitions_match_the_source(src, &spec).is_ok()
        };
        let refinement = || parsed.refinements[0].clone();
        assert!(matches(SRC, refinement()));
        for (from, to) in [
            ("\"k\"", "\"j\""),
            ("enum E", "enum F"),
            (".V", ".U"),
            ("X |", "Q |"),
            ("| Y", "| Q"),
        ] {
            let src = SRC.replacen(from, to, 1);
            assert!(!matches(&src, refinement()), "{to}");
        }
        // A kind outside the refinement's span.
        let mut r = refinement();
        r.span.end -= 1;
        assert!(!matches(SRC, r), "a kind after the span");
        let mut r = refinement();
        r.span.start = r.value.span.start + 1;
        assert!(!matches(SRC, r), "names before the span");
        // The description ends at or before the span's start.
        let mut r = refinement();
        r.span.start = r.description.as_ref().unwrap().span.end;
        assert!(matches(SRC, r), "a description just before");
        let mut r = refinement();
        r.span.start = r.description.as_ref().unwrap().span.start;
        assert!(!matches(SRC, r), "a description inside");
    }

    #[test]
    fn definitions_must_match_their_source() {
        let (parsed, diagnostics) = entail_dsl::parse(DEFINITIONS);
        assert_eq!(diagnostics, []);
        let definitions = || parsed.definitions.clone();
        let matches =
            |src: &str, d: Vec<Definition>| definitions_match_the_source(src, &holding(d)).is_ok();
        assert!(matches(DEFINITIONS, definitions()));
        // Each part, in a source that differs only there.
        for (from, to) in [
            ("\"n\"", "\"o\""),
            ("object A", "object Z"),
            ("\"p\"", "\"q\""),
            ("s =", "r ="),
            ("X |", "Z |"),
            ("| Y", "| Z"),
            ("t: E", "u: E"),
            (": E\n", ": F\n"),
            ("aa(E)", "g(E)"),
            ("(E)", "(F)"),
            ("on e", "on f"),
            ("c?: C", "d?: C"),
            (": C", ": D"),
            ("\"m\"", "\"k\""),
            ("enum E", "enum F"),
            ("V |", "Q |"),
            ("| W", "| Q"),
        ] {
            assert!(DEFINITIONS.contains(from), "{from}");
            let src = DEFINITIONS.replacen(from, to, 1);
            assert!(!matches(&src, definitions()), "{to}");
        }
        // A part outside the span that must hold it.
        let object = |d: &mut Vec<Definition>| match &mut d[0] {
            Definition::Object(o) => o.clone(),
            Definition::Enum(_) | Definition::Union(_) => panic!(),
        };
        let mut d = definitions();
        let mut o = object(&mut d);
        o.span.start = o.description.as_ref().unwrap().span.end - 1;
        d[0] = Definition::Object(o);
        assert!(!matches(DEFINITIONS, d), "description inside the object");
        // Ending where the object starts is still before it.
        let mut d = definitions();
        let mut o = object(&mut d);
        o.span.start = o.description.as_ref().unwrap().span.end;
        d[0] = Definition::Object(o);
        assert!(
            matches(DEFINITIONS, d),
            "description just before the object"
        );
        let mut d = definitions();
        let mut o = object(&mut d);
        o.span.end = o.properties.last().unwrap().span.end - 1;
        d[0] = Definition::Object(o);
        assert!(!matches(DEFINITIONS, d), "a property ends after the object");
        let mut d = definitions();
        let mut o = object(&mut d);
        o.span.start = o.name.span.start + 1;
        d[0] = Definition::Object(o);
        assert!(!matches(DEFINITIONS, d), "name starts before the object");
        // Properties that end with a name end there; the others start
        // with their name.
        for k in 0..6 {
            let mut d = definitions();
            let mut o = object(&mut d);
            let p = &mut o.properties[k];
            if [0, 1, 5].contains(&k) {
                p.span.end -= 1;
            } else {
                p.span.start = p.name.span.start + 1;
            }
            d[0] = Definition::Object(o);
            assert!(!matches(DEFINITIONS, d), "property {k} outside its span");
        }
        let mut d = definitions();
        let mut o = object(&mut d);
        let p = &mut o.properties[0];
        p.span.start = p.description.as_ref().unwrap().span.start + 1;
        d[0] = Definition::Object(o);
        assert!(
            !matches(DEFINITIONS, d),
            "description starts before its property"
        );
        let mut d = definitions();
        if let Definition::Enum(e) = &mut d[1] {
            e.span.end -= 1;
        }
        assert!(!matches(DEFINITIONS, d), "a value ends after the enum");
        let mut d = definitions();
        if let Definition::Enum(e) = &mut d[1] {
            e.span.start = e.description.as_ref().unwrap().span.end - 1;
        }
        assert!(!matches(DEFINITIONS, d), "description inside the enum");
    }

    #[test]
    fn subject_and_object_lines_must_match_their_source() {
        let src = "subject A\nobject B";
        let (spec, _) = entail_dsl::parse(src);
        assert_eq!(lines_match_the_source(src, &spec), Ok(()));
        for (from, to) in [("subject A", "subject Z"), ("object B", "object Z")] {
            let shifted = src.replace(from, to);
            assert!(lines_match_the_source(&shifted, &spec).is_err(), "{to}");
        }
    }

    #[test]
    fn diagnostics_must_be_in_source_order() {
        let ordered = [diagnostic(0..5), diagnostic(3..4), diagnostic(3..3)];
        assert_eq!(in_source_order(&ordered), Ok(()));
        let backwards = [diagnostic(0..1), diagnostic(5..6), diagnostic(4..9)];
        assert!(in_source_order(&backwards).is_err());
    }

    #[test]
    fn arguments_and_articles_must_match_their_source() {
        const SRC: &str = "requirement A-1 { when O.go the K the H shall go the K }";
        let (parsed, diagnostics) = entail_dsl::parse(SRC);
        assert_eq!(diagnostics, []);
        let [r] = <[_; 1]>::try_from(parsed.requirements).unwrap();
        let matches = |r: Requirement| {
            let mut spec = holding(vec![]);
            spec.requirements = vec![r];
            requirements_match_the_source(SRC, &spec).is_ok()
        };
        assert!(matches(r.clone()));
        let event = |r: &mut Requirement| match &mut r.trigger {
            Some(Trigger::When(event)) => event.clone(),
            _ => panic!(),
        };
        let mut moved = r.clone();
        let mut e = event(&mut moved);
        e.argument.as_mut().unwrap().span.start += 1;
        moved.trigger = Some(Trigger::When(e));
        assert!(!matches(moved), "argument span");
        let mut moved = r.clone();
        let mut e = event(&mut moved);
        // Both texts match the source, so only their order flags it.
        let the = e.article.clone().unwrap().1;
        e.argument = Some(text("the", the));
        moved.trigger = Some(Trigger::When(e));
        assert!(!matches(moved), "an article at its argument");
        let mut moved = r.clone();
        let Response::Action { object, .. } = &mut moved.response else {
            panic!()
        };
        let value = object.as_mut().unwrap();
        let start = value.article.as_ref().unwrap().1.start;
        value.article = Some((Article::The, start + 1..start + 4));
        assert!(!matches(moved), "article span");
        let mut moved = r;
        let Response::Action { object, .. } = &mut moved.response else {
            panic!()
        };
        let value = object.as_mut().unwrap();
        let after = value.name.span.end + 1;
        value.article = Some((Article::The, after..after + 3));
        assert!(!matches(moved), "an article after its name");

        // `a` in a state is its quantifier, at the same span, so its word
        // is `a`; an article apart from the quantifier is checked alone.
        const STATES: &str =
            "requirement A-1 { while a S is X and some T is Y when e the H shall go }";
        let (parsed, diagnostics) = entail_dsl::parse(STATES);
        assert_eq!(diagnostics, []);
        let [r] = <[_; 1]>::try_from(parsed.requirements).unwrap();
        let matches = |r: Requirement| {
            let mut spec = holding(vec![]);
            spec.requirements = vec![r];
            requirements_match_the_source(STATES, &spec).is_ok()
        };
        assert!(matches(r.clone()), "`a` as a quantifier");
        let mut apart = r;
        let a = apart.states[0].reach.article.clone();
        apart.states[1].reach.article = a;
        assert!(matches(apart), "an `a` apart from its quantifier");
    }

    #[test]
    fn requirements_must_match_their_source() {
        let spec = |r: Requirement| Spec {
            imports: vec![],
            subjects: vec![],
            named: vec![],
            definitions: vec![],
            refinements: vec![],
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
        // A scope's terms and a reach's words are checked too.
        let scope = |r: &mut Requirement| r.states[0].reach.scope.clone().unwrap();
        let mut r = requirement();
        let mut s = scope(&mut r);
        shift(&mut s.of);
        r.states[0].reach.scope = Some(s);
        assert!(!matches(r), "scope start span");
        let mut r = requirement();
        let mut s = scope(&mut r);
        s.span = s.span.start + 1..s.span.end + 1;
        r.states[0].reach.scope = Some(s);
        assert!(!matches(r), "relation span");
        let mut r = requirement();
        let span = r.states[0].reach.quantifier.clone().unwrap().1;
        r.states[0].reach.quantifier = Some((Quantifier::One, span));
        assert!(!matches(r), "reach quantifier word");
        let action = |r: &mut Requirement| match &mut r.response {
            Response::Action { action, object } => (action.clone(), object.clone()),
            Response::State(_) | Response::Member { .. } => panic!(),
        };
        let mut r = requirement();
        let (mut name, object) = action(&mut r);
        shift(&mut name);
        r.response = Response::Action {
            action: name,
            object,
        };
        assert!(!matches(r), "action span");
        let mut r = requirement();
        let (name, _) = action(&mut r);
        r.response = Response::Action {
            action: name,
            object: Some(Value {
                quantifier: None,
                article: None,
                name: text("Q", 0..1),
            }),
        };
        assert!(!matches(r), "object text");
        // A quantifier is its keyword, inside the requirement and before
        // the value it counts.
        let with = |quantifier: Option<(Quantifier, Span)>, name: &str| {
            let mut r = requirement();
            let (action, _) = action(&mut r);
            let start = SRC.find(name).unwrap();
            r.response = Response::Action {
                action,
                object: Some(Value {
                    quantifier,
                    article: None,
                    name: text(name, start..start + name.len()),
                }),
            };
            matches(r)
        };
        let some = SRC.find("some").unwrap();
        assert!(with(None, "R"), "no quantifier");
        assert!(
            !with(Some((Quantifier::Each, some..some + 4)), "R"),
            "quantifier word"
        );
        assert!(
            !with(Some((Quantifier::Some, some + 1..some + 5)), "R"),
            "quantifier span"
        );
        let at = |word: &str| SRC.find(word).unwrap()..SRC.find(word).unwrap() + word.len();
        assert!(
            !with(Some((Quantifier::Some, at("some"))), "S"),
            "a value before it"
        );
        assert!(
            !with(Some((Quantifier::Some, at("some"))), "some"),
            "a value at it"
        );
        let mut r = requirement();
        r.response = Response::State(Value {
            quantifier: None,
            article: None,
            name: text("log", 0..3),
        });
        assert!(!matches(r), "state response span");
        let mut r = requirement();
        shift(&mut r.components[0]);
        assert!(!matches(r), "component span");
        let mut r = requirement();
        shift(&mut r.configured[0].value);
        assert!(!matches(r), "where state value span");
        let mut r = requirement();
        r.states[0].subject.text = "T".into();
        assert!(!matches(r), "state subject text");
        let mut r = requirement();
        shift(&mut r.states[0].value);
        assert!(!matches(r), "state value span");
        let event = || requirement().trigger.unwrap().event().clone();
        let mut owner = event();
        owner.owner.as_mut().map(shift);
        let mut name = event();
        shift(&mut name.name);
        for event in [owner, name] {
            for trigger in [Trigger::When(event.clone()), Trigger::If(event)] {
                let mut r = requirement();
                r.trigger = Some(trigger);
                assert!(!matches(r), "trigger span");
            }
        }
        let mut r = requirement();
        let note = r.note.as_mut().unwrap();
        note.span = note.span.start + 1..note.span.end - 1;
        assert!(!matches(r), "note span without its quotes");
        let mut r = requirement();
        r.description.as_mut().unwrap().text = "e".into();
        assert!(!matches(r), "description text");
        let mut r = requirement();
        r.span.start = r.note.as_ref().unwrap().span.start;
        assert!(!matches(r), "a note inside the requirement");
        let mut r = requirement();
        r.span.start = r.id.span.start + 1;
        assert!(!matches(r), "ID starts before the requirement");
        let mut r = requirement();
        r.response = Response::State(Value {
            quantifier: None,
            article: None,
            name: text("X", SRC.find("X").unwrap()..SRC.find("X").unwrap() + 1),
        });
        assert!(matches(r), "a state response at its value");
        let mut r = requirement();
        r.span.end -= 3;
        assert!(!matches(r), "object ends after the requirement");
    }

    /// A spec whose last requirement is `id` starting at `start`.
    fn ending_with(id: &str, start: usize) -> Spec {
        let mut last = requirement();
        last.id.text = id.into();
        last.span.start = start;
        Spec {
            imports: vec![],
            subjects: vec![],
            named: vec![],
            definitions: vec![],
            refinements: vec![],
            requirements: vec![requirement(), last],
        }
    }

    #[test]
    fn recovery_must_reach_the_appended_requirement() {
        // `src` is 2 bytes, so the sentinel's `requirement` is at byte 3.
        let reached = |spec: &Spec, starts: &[usize]| {
            let diagnostics: Vec<Diagnostic> = starts.iter().map(|&s| diagnostic(s..s)).collect();
            recovery_reaches_the_sentinel(2, spec, &diagnostics).is_ok()
        };
        let ok = ending_with("FUZZ-OK", 3);
        assert!(
            reached(&ok, &[0, 3]),
            "a diagnostic at the sentinel's `requirement`"
        );
        assert!(!reached(&ok, &[4]), "a diagnostic inside the sentinel");
        assert!(!reached(&ending_with("FUZZ-OK", 2), &[]), "starts early");
        assert!(!reached(&ending_with("FUZZ-OK", 4), &[]), "starts late");
        assert!(!reached(&ending_with("A-1", 3), &[]), "another ID");
        assert!(
            !reached(
                &Spec {
                    imports: vec![],
                    subjects: vec![],
                    named: vec![],
                    definitions: vec![],
                    refinements: vec![],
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
        assert!(seeds >= 25, "found only {seeds} seeds in {dir}");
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
        for src in ["", "req", "requirement A-1 { the H \"é", "// x", SRC] {
            assert_eq!(real(src), Ok(()), "{src:?}");
        }
        let no_spec = |_: &str| {
            (
                Spec {
                    imports: vec![],
                    subjects: vec![],
                    named: vec![],
                    definitions: vec![],
                    refinements: vec![],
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
        let wrong_definition = |src: &str| {
            let mut spec = entail_dsl::parse(src).0;
            spec.definitions
                .extend(entail_dsl::parse(DEFINITIONS).0.definitions);
            (spec, vec![])
        };
        let wrong_line = |src: &str| {
            let mut spec = entail_dsl::parse(src).0;
            spec.subjects.push(text("A", 0..1));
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
        assert!(check_file(b"ab", wrong_definition, check).is_err());
        assert!(check_file(b"ab", wrong_line, check).is_err());
        assert!(check_file(b"ab", wrong_id, check).is_err());
        assert!(check_file(b"ab", no_spec, check).is_err());
        assert_eq!(check_file(&[0xff], no_spec, bad_span), Ok(()));
    }
}
