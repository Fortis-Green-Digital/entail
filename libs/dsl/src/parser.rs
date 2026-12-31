//! The chumsky parser from tokens to a [`Spec`].

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use chumsky::error::RichPattern;
use chumsky::input::{Input, ValueInput};
use chumsky::label::LabelError;
use chumsky::prelude::*;
use logos::Logos;

use crate::ast::{
    Article, Definition, Diagnostic, Enum, EventName, Import, Membership, Object, Property,
    PropertyKind, Quantifier, Reach, Refinement, Related, Relation, Requirement, Response, Scope,
    Span, Spec, StateCondition, Text, Trigger, Union, Value,
};
use crate::lexer::{Keyword, Token};

// What the parser expects at each name. A keyword found where one of these
// is expected gets its own message, because a reserved word is a likely name.
const REQUIREMENT_ID: &str = "requirement ID";
const MODULE_NAME: &str = "module name";
const OBJECT_NAME: &str = "object name";
const SUBJECT_NAME: &str = "subject name";
const EVENT_NAME: &str = "event name";
const ACTION_NAME: &str = "action name";
const ARGUMENT_NAME: &str = "argument";
const VALUE_NAME: &str = "value name";
const ENUM_NAME: &str = "enum name";
const PROPERTY_NAME: &str = "property name";
const TYPE_NAME: &str = "type name";
const ATTRIBUTE_KEY: &str = "attribute key";
/// What a name with `-` in it is reported against.
const DASHED: &str = "name without `-`";
const NAMES: [&str; 12] = [
    REQUIREMENT_ID,
    MODULE_NAME,
    OBJECT_NAME,
    SUBJECT_NAME,
    EVENT_NAME,
    ACTION_NAME,
    ARGUMENT_NAME,
    VALUE_NAME,
    ENUM_NAME,
    PROPERTY_NAME,
    TYPE_NAME,
    ATTRIBUTE_KEY,
];
/// The attribute keys a requirement or invariant takes, in the order a
/// label lists them.
const REQUIREMENT_KEYS: [&str; 2] = ["description", "note"];
/// The attribute keys a definition or property takes.
const DEFINITION_KEYS: [&str; 1] = ["description"];
/// Stands for the four clause keywords, so a broken body does not list each.
const CONDITION: &str = "a `where`, `while`, `when`, or `if` clause";
/// The label of tokens that parse only so a diagnostic can name a mistake,
/// which a label must not suggest.
const UNLISTED: &str = "unlisted";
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
    // A name with `-` is reported beside any other error at it, so it is
    // kept apart from the deduplication below.
    let (dashed, errors): (Vec<_>, Vec<_>) = errors.into_iter().partition(is_dashed);
    let mut diagnostics: Vec<Diagnostic> = errors.into_iter().map(to_diagnostic).collect();
    let mut spec = Spec {
        imports: Vec::new(),
        subjects: Vec::new(),
        named: Vec::new(),
        definitions: Vec::new(),
        refinements: Vec::new(),
        requirements: Vec::new(),
    };
    // What the first item after the imports is, even a broken one, so a
    // later import is flagged.
    let mut first_item: Option<&str> = None;
    // Attributes since the last item, which describe the next one.
    let mut pending: Vec<Attribute> = Vec::new();
    for item in items.unwrap_or_default() {
        match item {
            Item::Attribute(attribute) => {
                pending.push(attribute);
                continue;
            }
            // A broken requirement's attributes go with it, and its own
            // diagnostic is enough.
            Item::Broken(_) => pending.clear(),
            Item::Requirement(_) | Item::Definition(..) | Item::Refinement(..) => {}
            Item::Junk => misplaced(
                &mut pending,
                &mut diagnostics,
                "describes nothing",
                "add an item after it, or remove it",
            ),
            _ => misplaced(
                &mut pending,
                &mut diagnostics,
                "describes only a definition, requirement, or invariant",
                "move it above one, or remove it",
            ),
        }
        match item {
            Item::Attribute(_) | Item::Junk => {}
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
                if let Some(first) = first_item {
                    diagnostics.push(Diagnostic {
                        message: "imports must come first in a file".to_string(),
                        label: format!("move this above the first {first}"),
                        span: import.span.clone(),
                        related: Vec::new(),
                    });
                }
                spec.imports.push(import);
            }
            Item::Requirement(draft) => {
                first_item.get_or_insert(if draft.invariant {
                    "invariant"
                } else {
                    "requirement"
                });
                let attributes = core::mem::take(&mut pending);
                let [description, note] = keys(attributes, REQUIREMENT_KEYS, &mut diagnostics);
                spec.requirements
                    .extend(requirement(*draft, note, description, &mut diagnostics));
            }
            Item::Definition(mut definition, problems) => {
                first_item.get_or_insert("definition");
                diagnostics.extend(problems);
                let attributes = core::mem::take(&mut pending);
                let [description] = keys(attributes, DEFINITION_KEYS, &mut diagnostics);
                match &mut definition {
                    Definition::Object(object) => object.description = description,
                    Definition::Enum(e) => e.description = description,
                    Definition::Union(union) => union.description = description,
                }
                spec.definitions.push(definition);
            }
            Item::Refinement(mut refinement, problems) => {
                first_item.get_or_insert("definition");
                diagnostics.extend(problems);
                let attributes = core::mem::take(&mut pending);
                let [description] = keys(attributes, DEFINITION_KEYS, &mut diagnostics);
                refinement.description = description;
                spec.refinements.push(refinement);
            }
            Item::Subject(name) => {
                first_item.get_or_insert("subject");
                spec.subjects.push(name);
            }
            Item::Named(name) => {
                first_item.get_or_insert("object");
                spec.named.push(name);
            }
            Item::Broken(kind) => {
                first_item.get_or_insert(kind);
            }
        }
    }
    misplaced(
        &mut pending,
        &mut diagnostics,
        "describes nothing",
        "add an item after it, or remove it",
    );
    diagnostics.sort_by_key(|d| d.span.start);
    // Recovery can report one bad token from two parsers, such as a
    // keyword that ends a broken body and then starts no item. The sort is
    // stable, so the first, more specific diagnostic is kept.
    diagnostics.dedup_by_key(|d| d.span.start);
    // Backtracking can check one name twice.
    let mut dashed: Vec<Diagnostic> = dashed.into_iter().map(to_diagnostic).collect();
    dashed.sort_by_key(|d| d.span.start);
    dashed.dedup_by_key(|d| d.span.start);
    diagnostics.extend(dashed);
    diagnostics.sort_by_key(|d| d.span.start);
    (spec, diagnostics)
}

/// Whether `error` reports a name with `-` in it.
fn is_dashed(error: &Rich<Token>) -> bool {
    matches!(error.found(), Some(Token::Dashed(_)))
        && error
            .expected()
            .any(|pattern| *pattern == RichPattern::Label(DASHED.into()))
}

/// `#[key = "text", …]`: its keys and values, and its span.
#[derive(Clone)]
struct Attribute {
    pairs: Vec<(Text, Text)>,
    span: Span,
}

/// Reports each of `pending`, which describe no requirement, and clears
/// it: an attribute that `describes` the wrong thing, with `label`.
fn misplaced(
    pending: &mut Vec<Attribute>,
    diagnostics: &mut Vec<Diagnostic>,
    describes: &str,
    label: &str,
) {
    for attribute in pending.drain(..) {
        diagnostics.push(problem(
            attribute.span,
            format!("this attribute {describes}"),
            label.to_string(),
        ));
    }
}

/// The value of each of `known` keys in `attributes`, which describe one
/// item, reporting a key it does not take and a key set twice.
fn keys<const N: usize>(
    attributes: Vec<Attribute>,
    known: [&str; N],
    diagnostics: &mut Vec<Diagnostic>,
) -> [Option<Text>; N] {
    let mut values: [Option<(Span, Text)>; N] = [const { None }; N];
    for (key, value) in attributes.into_iter().flat_map(|a| a.pairs) {
        let Some(slot) = known.iter().position(|k| *k == key.text) else {
            let listed: Vec<String> = known.iter().map(|k| format!("`{k}`")).collect();
            diagnostics.push(problem(
                key.span,
                format!("unknown attribute key `{}`", key.text),
                format!("expected {}", listed.join(" or ")),
            ));
            continue;
        };
        if let Some((first, _)) = &values[slot] {
            diagnostics.push(Diagnostic {
                message: format!("`{}` is set twice", key.text),
                label: "remove this, or join it with the first".to_string(),
                span: key.span,
                related: Vec::from([Related {
                    source: 0,
                    span: first.clone(),
                    label: "first set here".to_string(),
                }]),
            });
            continue;
        }
        values[slot] = Some((key.span, value));
    }
    values.map(|value| value.map(|(_, text)| text))
}

/// A top-level item.
#[derive(Clone)]
enum Item {
    Import(Import),
    /// An attribute, which the item after it takes.
    Attribute(Attribute),
    /// Boxed, because a draft is much larger than an import.
    Requirement(Box<Draft>),
    /// A definition, with problems that did not stop it parsing, such as a
    /// second object for an action.
    Definition(Definition, Vec<Diagnostic>),
    /// An `enum Enum.Value = …` line, with problems found in its values.
    Refinement(Refinement, Vec<Diagnostic>),
    /// A `subject Name` line.
    Subject(Text),
    /// An `object Name` line with no block, which names an object.
    Named(Text),
    /// A requirement or definition that did not parse, named by what it
    /// is; its diagnostic is already reported.
    Broken(&'static str),
    /// Text that starts no item, skipped with its diagnostic reported.
    Junk,
}

/// A requirement as written, before [`requirement`] checks the order and
/// shape of its conditions.
#[derive(Clone)]
struct Draft {
    /// Whether it is written `invariant`.
    invariant: bool,
    id: Text,
    conditions: Vec<Condition>,
    system: Text,
    reach: Reach,
    /// The span of `not` after `shall`.
    not: Option<Span>,
    response: Response,
    /// Each timing, which entail does not check: before the conditions or
    /// among them, after the response, or after a quoted note.
    times: Vec<RawTiming>,
    /// A quoted note after the response, which belongs in an attribute.
    stray: Option<Text>,
    span: Span,
}

/// A timing as written, such as `within 1 s`: its keyword, then a
/// number and a name if any, and `and` with a second number and name.
/// entail does not check timings; it parses them only so that
/// [`untimed`] can say so at the timing and offer it as a note.
#[derive(Clone)]
struct RawTiming {
    word: Keyword,
    number: Option<Text>,
    name: Option<Text>,
    /// The second number and name of `between lo and hi`.
    upper: Option<(Text, Option<Text>)>,
    span: Span,
}

impl RawTiming {
    /// The timing as its words, one space apart, such as `within 1 s`.
    fn written(&self) -> String {
        let mut words = Vec::from([self.word.text().to_string()]);
        words.extend(self.number.iter().map(|n| n.text.clone()));
        words.extend(self.name.iter().map(|n| n.text.clone()));
        if let Some((number, name)) = &self.upper {
            words.push("and".to_string());
            words.push(number.text.clone());
            words.extend(name.iter().map(|n| n.text.clone()));
        }
        words.join(" ")
    }
}

/// One condition clause, at its keyword's span.
#[derive(Clone)]
struct Condition {
    keyword: Span,
    clause: Clause,
}

#[derive(Clone)]
enum Clause {
    /// Each optional component, each `const` state, and the problems
    /// with them.
    Where(Vec<Text>, Vec<StateCondition>, Vec<Diagnostic>),
    /// Each state, with any timing after it, and the problems with each
    /// `and Value` that shares the subject before it.
    While(Vec<(StateCondition, Option<RawTiming>)>, Vec<Diagnostic>),
    When(EventName),
    /// The event, and whether `then` follows it.
    If(EventName, bool),
}

/// A state in a `while` clause, as written.
#[derive(Clone)]
enum Stated {
    Full(Box<StateCondition>),
    /// `and Value`, or `and not? in list of Owner`, for the subject of the
    /// state before it: the value or list, and the membership.
    Shared(Text, Option<Membership>),
}

impl Clause {
    /// The clause's keyword, and its place in the order the clauses must
    /// come in. `when` and `if` share a place: a requirement has only one.
    fn keyword(&self) -> (&'static str, u8) {
        match self {
            Self::Where(..) => ("where", 0),
            Self::While(..) => ("while", 1),
            Self::When(_) => ("when", 2),
            Self::If(..) => ("if", 2),
        }
    }
}

/// Checks the order and shape of `draft`'s conditions, given the note and
/// description of its attributes. Returns the requirement, or `None` after
/// adding a diagnostic for each problem.
fn requirement(
    draft: Draft,
    note: Option<Text>,
    description: Option<Text>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<Requirement> {
    let reported = diagnostics.len();
    let item = if draft.invariant {
        "invariant"
    } else {
        "requirement"
    };
    // The note a timing's label offers to join: the attribute's, or else
    // the quoted one in the body.
    let joined = note.as_ref().or(draft.stray.as_ref());
    // What it says about timings, which does not drop it.
    let mut timings = Vec::new();
    let mut components = Vec::new();
    let mut configured = Vec::new();
    let mut states = Vec::new();
    let mut trigger = None;
    // The clause furthest along the order so far: its keyword, place, and span.
    let mut latest: Option<(&str, u8, Span)> = None;
    for Condition { keyword, clause } in draft.conditions {
        let (word, place) = clause.keyword();
        if let Some((earlier, earlier_place, earlier_span)) = latest.clone()
            && place <= earlier_place
        {
            let (message, label) = if place < earlier_place {
                (
                    "conditions go in the order `where`, `while`, then `when` or `if`".to_string(),
                    format!("move this `{word}` clause before `{earlier}`"),
                )
            } else if place == 2 {
                (
                    "a requirement takes one `when` or `if` clause".to_string(),
                    "write another requirement for this event".to_string(),
                )
            } else {
                (
                    format!("a requirement takes one `{word}` clause"),
                    format!("write `and` instead of a second `{word}`"),
                )
            };
            diagnostics.push(Diagnostic {
                message,
                label,
                span: keyword,
                related: Vec::from([Related {
                    source: 0,
                    span: earlier_span,
                    label: format!("the `{earlier}` clause"),
                }]),
            });
        } else {
            latest = Some((word, place, keyword));
        }
        // A misplaced clause still gets its own checks, so moving it does
        // not reveal new errors. Any diagnostic but a timing's drops the
        // requirement, so what it stores here does not matter then.
        match clause {
            Clause::Where(names, pins, problems) => {
                diagnostics.extend(problems);
                components = names;
                configured = pins;
            }
            Clause::While(timed, problems) => {
                diagnostics.extend(problems);
                for (state, time) in timed {
                    if let Some(time) = time {
                        let message = "entail does not check how long a state has held";
                        timings.push(untimed(&time, message, joined, item));
                    }
                    states.push(state);
                }
            }
            Clause::When(event) => trigger = Some(Trigger::When(event)),
            Clause::If(event, then) => {
                if !then {
                    diagnostics.push(Diagnostic {
                        message: "`if` needs `then` after its event".to_string(),
                        label: "add `then` after this".to_string(),
                        span: event.name.span.clone(),
                        related: Vec::new(),
                    });
                }
                trigger = Some(Trigger::If(event));
            }
        }
    }
    // `shall not add` would say nothing of a member already in the list.
    if let (Some(not), Response::Member { add, verb, .. }) = (&draft.not, &draft.response) {
        let (word, other, holds) = if *add {
            ("add", "remove", "is not")
        } else {
            ("remove", "add", "is")
        };
        diagnostics.push(Diagnostic {
            message: format!("`shall not {word}` says nothing of what the list holds after"),
            label: format!("write `shall {other}`, which says the member {holds} in it"),
            span: not.start..verb.end,
            related: Vec::new(),
        });
    }
    if let Response::State(Value {
        article: Some((Article::The, span)),
        name,
        ..
    }) = &draft.response
    {
        diagnostics.push(unarticled(span.clone(), &name.text));
    }
    // A timing is reported, but leaves the requirement to the checks after
    // parsing, so that removing it reveals nothing new.
    let broken = diagnostics.len() > reported;
    for time in &draft.times {
        let message = "entail does not check timings";
        timings.push(untimed(time, message, joined, item));
    }
    diagnostics.extend(timings);
    // A quoted note is reported too, but does not drop the requirement.
    if let Some(stray) = &draft.stray {
        let label = if note.is_some() {
            format!("add this to the `#[note]` above the {item}")
        } else {
            format!(
                "move this into `#[note = \"{}\"]` above the {item}",
                stray.text
            )
        };
        diagnostics.push(problem(
            stray.span.clone(),
            "a note goes in an attribute".to_string(),
            label,
        ));
    }
    if broken {
        return None;
    }
    Some(Requirement {
        invariant: draft.invariant,
        id: draft.id,
        components,
        configured,
        states,
        trigger,
        system: draft.system,
        reach: draft.reach,
        negated: draft.not.is_some(),
        response: draft.response,
        note,
        description,
        span: draft.span,
    })
}

/// The problem with `and value` after `before`, or `and in value of …`
/// with its `membership`, if any: a quantifier or scope reaches each
/// instance on its own, so `some Car is Idle and Busy` would not mean the
/// same car twice, as English reads it.
fn unshared(
    before: &StateCondition,
    value: &Text,
    membership: Option<&Membership>,
) -> Option<Diagnostic> {
    let subject = &before.subject.text;
    let lead = match (&before.reach.quantifier, &before.reach.scope) {
        (None, None) => return None,
        (Some(_), None) => format!(
            "{} {subject}",
            before.reach.quantifier_word().unwrap_or_default()
        ),
        (_, Some(scope)) => {
            let quantifier = before.reach.quantifier_word().unwrap_or("the");
            let relation = scope.relation.word();
            format!("{quantifier} {relation} {subject} of the {}", scope.of.text)
        }
    };
    let stated = match membership {
        None => value.text.clone(),
        Some(Membership { negated, of }) => {
            let not = if *negated { "not " } else { "" };
            format!("{not}in {} of the {}", value.text, of.text)
        }
    };
    Some(problem(
        value.span.clone(),
        format!("`and {stated}` would not mean the same `{subject}`"),
        format!("repeat the subject: `and {lead} is {stated}`"),
    ))
}

/// The problem with `the`, at `span`, before `value`: `the` marks a
/// thing, and a value is a state or a message. The check says the same
/// of an action's argument, where only the ontology tells which it is.
fn unarticled(span: Span, value: &str) -> Diagnostic {
    problem(
        span,
        format!("`{value}` is a value, which takes no `the`"),
        "remove `the`".to_string(),
    )
}

/// A diagnostic at `span` with no related labels.
fn problem(span: Span, message: String, label: String) -> Diagnostic {
    Diagnostic {
        message,
        label,
        span,
        related: Vec::new(),
    }
}

/// The diagnostic for `time`, a timing entail does not check, with
/// `message`, in a requirement whose note is `note`, if it has one. Its
/// label offers the timing as a note, which entail keeps unchecked: the
/// note it already has, or a new `#[note]` above the `item`, its keyword.
fn untimed(time: &RawTiming, message: &str, note: Option<&Text>, item: &str) -> Diagnostic {
    let written = time.written();
    let label = match note {
        Some(note) => {
            let text = &note.text;
            format!("remove this, or add it to the note: `#[note = \"{text}, {written}\"]`")
        }
        None => {
            format!("remove this, or keep it as a note above the {item}: `#[note = \"{written}\"]`")
        }
    };
    problem(time.span.clone(), message.to_string(), label)
}

fn keyword<'src>(keyword: Keyword) -> Token<'src> {
    Token::Keyword(keyword)
}

/// Tokens that start an item, where recovery stops: the item keywords and
/// the `#` of an attribute.
fn item_starts<'src>() -> [Token<'src>; 8] {
    let [a, b, c, d, e, f, g] = Keyword::ITEM_STARTS.map(Token::Keyword);
    [Token::Hash, a, b, c, d, e, f, g]
}

/// The tokens that start an item, plus `}`.
fn item_starts_or_rbrace<'src>() -> [Token<'src>; 9] {
    let [a, b, c, d, e, f, g, h] = item_starts();
    [Token::RBrace, a, b, c, d, e, f, g, h]
}

/// The keywords that start an item, plus `}`: where a broken block's
/// recovery stops, since `#` starts a property's attribute inside it.
fn keyword_starts_or_rbrace<'src>() -> [Token<'src>; 8] {
    let [a, b, c, d, e, f, g] = Keyword::ITEM_STARTS.map(Token::Keyword);
    [Token::RBrace, a, b, c, d, e, f, g]
}

/// Where a broken attribute's recovery stops: its `]`, a `}`, or an item.
fn attribute_stops<'src>() -> [Token<'src>; 10] {
    let [a, b, c, d, e, f, g, h, i] = item_starts_or_rbrace();
    [Token::RBracket, a, b, c, d, e, f, g, h, i]
}

fn spec_parser<'tok, 'src: 'tok, I>()
-> impl Parser<'tok, I, Vec<Item>, extra::Err<Rich<'tok, Token<'src>>>>
where
    I: ValueInput<'tok, Token = Token<'src>, Span = SimpleSpan>,
{
    // A requirement ID may hold `-`, as in `THERM-001`.
    let word = select! { Token::Name(word) => word, Token::Dashed(word) => word };
    let id = word.map_with(|id: &str, e| Text {
        text: id.to_string(),
        span: SimpleSpan::into_range(e.span()),
    });
    // Any other name is snake_case or camelCase. One with `-` is flagged
    // and kept, so the item's other checks still run.
    let undashed = word.validate(|word: &'src str, e, emitter| {
        if word.contains('-') {
            let found = Some(Token::Dashed(word).into());
            let expected = [RichPattern::Label(DASHED.into())];
            emitter.emit(<Rich<'tok, Token<'src>> as LabelError<
                'tok,
                I,
                RichPattern<'tok, Token<'src>>,
            >>::expected_found(expected, found, e.span()));
        }
        word
    });
    let name = undashed.map_with(|name: &str, e| Text {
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
    let note = select! { Token::Str(text) => text }.map_with(|text: &str, e| Text {
        text: text[1..text.len() - 1].to_string(),
        span: SimpleSpan::into_range(e.span()),
    });
    // The span of a keyword, for diagnostics that point at a clause.
    let at = |word| just(keyword(word)).map_with(|_, e| SimpleSpan::into_range(e.span()));

    let number = select! { Token::Number(text) => text }.map_with(|text: &str, e| Text {
        text: text.to_string(),
        span: SimpleSpan::into_range(e.span()),
    });
    // A timing, such as `within 500 ms` or `until Reset`: a timing keyword,
    // then an optional number and an optional name. entail does not check
    // timings, so `untimed` reports each one, and no list of what was
    // expected suggests one.
    let time = select! {
        Token::Keyword(
            word @ (Keyword::Within
            | Keyword::Every
            | Keyword::After
            | Keyword::Between
            | Keyword::Before
            | Keyword::For
            | Keyword::Until
            | Keyword::Immediately
            | Keyword::Eventually
            | Keyword::Always),
        ) => word
    }
    .then(number.labelled(UNLISTED).or_not())
    .then(name.labelled(UNLISTED).or_not())
    // `and` and a second duration, for `between`. It needs the number, so
    // the `and` that joins two `while` states is left alone.
    .then(
        just(keyword(Keyword::And))
            .labelled(UNLISTED)
            .ignore_then(number.labelled(UNLISTED))
            .then(name.labelled(UNLISTED).or_not())
            .or_not(),
    )
    .map_with(|(((word, number), name), upper), e| RawTiming {
        word,
        number,
        name,
        upper,
        span: SimpleSpan::into_range(e.span()),
    });

    // `each`, `some`, or `one` before a reference, with its span.
    let quantifier = select! {
        Token::Keyword(Keyword::Some) => Quantifier::Some,
        Token::Keyword(Keyword::Each) => Quantifier::Each,
        Token::Keyword(Keyword::One) => Quantifier::One,
    }
    .map_with(|quantifier, e| (quantifier, SimpleSpan::into_range(e.span())));
    // `the` before a name, with its span. It adds nothing to the name.
    let the = just(keyword(Keyword::The))
        .map_with(|_, e| (Article::The, SimpleSpan::into_range(e.span())))
        .labelled(UNLISTED);
    // `a` or `an` before a name, with its span.
    let a = select! {
        Token::Keyword(Keyword::A) => Article::A,
        Token::Keyword(Keyword::An) => Article::An,
    }
    .map_with(|article, e| (article, SimpleSpan::into_range(e.span())))
    .labelled(UNLISTED);
    // A value where only a value may stand, as in `is Idle`, with the
    // problem with `the` before it, if it has one.
    let valued = |label| {
        the.or_not()
            .then(name.labelled(label))
            .map(|(the, value): (_, Text)| {
                let problem = the.map(|(_, span)| unarticled(span, &value.text));
                (value, problem)
            })
    };
    // What may stand before a name: `the`, which reaches no further than
    // the name, a quantifier, or `a`, which reads as `read` at its span.
    // Each gives the quantifier and the article.
    let lead = |read: Quantifier| {
        choice((
            the.map(|the| (None, Some(the))),
            quantifier.labelled(UNLISTED).map(|q| (Some(q), None)),
            a.map(move |(article, span)| (Some((read, span.clone())), Some((article, span)))),
        ))
    };
    let relation = select! {
        Token::Keyword(Keyword::Child) => Relation::Child,
        Token::Keyword(Keyword::Descendant) => Relation::Descendant,
        Token::Keyword(Keyword::Parent) => Relation::Parent,
        Token::Keyword(Keyword::Ancestor) => Relation::Ancestor,
    }
    .map_with(|relation, e| (relation, SimpleSpan::into_range(e.span())))
    .labelled(UNLISTED);
    let of = just(keyword(Keyword::Of))
        .ignore_then(just(keyword(Keyword::The)).or_not())
        .ignore_then(name.labelled(OBJECT_NAME));
    // What a reference names after its lead: `Name`, or a scope such as
    // `child Name of the Owner` or `archived Name of the Owner`, which
    // names a list instead of the relation.
    // `next` is the keyword that follows the reference, which two names
    // without `of`, such as a name with a space in it, are told to expect
    // at the second name, as if the list branch were not there.
    let reached = |label, next: Keyword| {
        let second = undashed.map_with(|word: &'src str, e| {
            let span: SimpleSpan = e.span();
            (word, span)
        });
        choice((
            relation
                .then(name.labelled(label))
                .then(of)
                .map(|(((relation, span), target), of)| {
                    let scope = Scope { relation, span, of };
                    (target, Some(scope))
                }),
            name.then(second).then(of.or_not()).validate(
                move |((first, (word, at)), of), _, emitter| {
                    let Some(of) = of else {
                        let expected = [RichPattern::Token(keyword(next).into())];
                        let found = Some(Token::Name(word).into());
                        emitter.emit(<Rich<'tok, Token<'src>> as LabelError<
                            'tok,
                            I,
                            RichPattern<'tok, Token<'src>>,
                        >>::expected_found(
                            expected, found, at
                        ));
                        return (first, None);
                    };
                    let span = first.span.clone();
                    let target = Text {
                        text: word.to_string(),
                        span: at.into_range(),
                    };
                    let relation = Relation::List(first);
                    (target, Some(Scope { relation, span, of }))
                },
            ),
            name.labelled(label).map(|target| (target, None)),
        ))
    };
    // `[the] Subject is Value`, or a reach such as `some File is Dirty`,
    // with a slot for a timing such as `for d` after it, so that `untimed`
    // can report it.
    // `is in list of Owner`, or `is not in`, for a reference list.
    let membership = just(keyword(Keyword::Not))
        .labelled(UNLISTED)
        .or_not()
        .then_ignore(just(keyword(Keyword::In)))
        .then(name.labelled(PROPERTY_NAME))
        .then_ignore(just(keyword(Keyword::Of)))
        .then_ignore(just(keyword(Keyword::The)).or_not())
        .then(name.labelled(OBJECT_NAME))
        .map(|((not, list), of)| {
            let membership = Membership {
                negated: not.is_some(),
                of,
            };
            (list, Some(membership), None)
        });
    // `a Car is Idle` says at least one car is.
    let state = lead(Quantifier::Some)
        .or_not()
        .map(Option::unwrap_or_default)
        .then(reached(OBJECT_NAME, Keyword::Is))
        .then_ignore(just(keyword(Keyword::Is)))
        .then(membership.or(valued(VALUE_NAME).map(|(value, problem)| (value, None, problem))))
        .then(time.labelled(UNLISTED).or_not())
        .map(
            |((((quantifier, article), (subject, scope)), (value, membership, problem)), time)| {
                let reach = Reach {
                    quantifier,
                    scope,
                    article,
                };
                (
                    StateCondition {
                        subject,
                        reach,
                        value,
                        membership,
                    },
                    time,
                    problem,
                )
            },
        );
    let and = just(keyword(Keyword::And));
    // `and Value` after a state, for the same subject: `while the T is On
    // and Idle`, or `and not in denied of the Door`. A name followed by
    // `is` starts a state of its own.
    let shared = membership
        .or(valued(UNLISTED).map(|(value, problem)| (value, None, problem)))
        .then(time.labelled(UNLISTED).or_not())
        .map(|((value, membership, problem), time)| {
            (Stated::Shared(value, membership), time, problem)
        });
    // A comma after a clause, or before `then`, as in EARS's "When E, the S
    // shall R". It means nothing, and no label suggests it.
    let comma = just(Token::Comma).labelled(UNLISTED);
    // `event`, or `Owner.event` for another object's, then the argument
    // of an action, as in `Dispatcher.send Car` or `Dispatcher.send the
    // Car`. A response starts with `the` or a quantifier, so a name here
    // is the argument, unless `shall` follows it: then it is a response,
    // which lacks `the` when the name is bare, reported at the name.
    // `a` and a quantifier are reported after parsing, since a trigger's
    // argument is the one the action is done with. A lead and two names,
    // as in `the cars Car of …`, start a response, so its own checks
    // report what is wrong.
    let before = choice((
        the.or(a).map(|article| (None, Some(article))),
        quantifier.labelled(UNLISTED).map(|q| (Some(q), None)),
    ));
    let argument = before
        .or_not()
        .map(Option::unwrap_or_default)
        .then(name.labelled(ARGUMENT_NAME))
        .and_is(
            before
                .or_not()
                .then(name)
                .then(just(keyword(Keyword::Shall)))
                .not(),
        )
        .and_is(before.then(name).then(name).not());
    let event_name = name
        .labelled(EVENT_NAME)
        .then(
            just(Token::Dot)
                .ignore_then(name.labelled(EVENT_NAME))
                .or_not(),
        )
        .then(argument.or_not())
        .map(|((first, second), argument)| {
            let (lead, argument) = argument.unzip();
            let (quantifier, article) = lead.unwrap_or_default();
            match second {
                Some(name) => EventName {
                    owner: Some(first),
                    name,
                    argument,
                    article,
                    quantifier,
                },
                None => EventName {
                    owner: None,
                    name: first,
                    argument,
                    article,
                    quantifier,
                },
            }
        });
    // Clauses parse in any order and number, so `requirement` can say what
    // is wrong with them rather than what token was expected.
    let condition = choice((
        // An optional component, or `Object is Value` for a `const` state.
        at(Keyword::Where)
            .then(
                the.or_not()
                    .ignore_then(name.labelled(OBJECT_NAME))
                    .then(
                        just(keyword(Keyword::Is))
                            .ignore_then(valued(VALUE_NAME))
                            .or_not(),
                    )
                    .separated_by(and)
                    .at_least(1)
                    .collect::<Vec<_>>(),
            )
            .map(|(keyword, items)| {
                let mut components = Vec::new();
                let mut configured = Vec::new();
                let mut problems = Vec::new();
                for (subject, value) in items {
                    match value {
                        None => components.push(subject),
                        Some((value, problem)) => {
                            problems.extend(problem);
                            configured.push(StateCondition {
                                subject,
                                reach: Reach::default(),
                                value,
                                membership: None,
                            });
                        }
                    }
                }
                Condition {
                    keyword,
                    clause: Clause::Where(components, configured, problems),
                }
            }),
        at(Keyword::While)
            .then(state)
            .then(
                and.ignore_then(choice((
                    state.map(|(state, time, problem)| {
                        (Stated::Full(Box::new(state)), time, problem)
                    }),
                    shared,
                )))
                .repeated()
                .collect::<Vec<_>>(),
            )
            .map(|((keyword, (first, time, problem)), rest)| {
                let mut states: Vec<(StateCondition, Option<RawTiming>)> =
                    Vec::from([(first, time)]);
                let mut problems = Vec::from_iter(problem);
                for (stated, time, problem) in rest {
                    problems.extend(problem);
                    let state = match stated {
                        Stated::Full(state) => *state,
                        Stated::Shared(value, membership) => {
                            // The state before it, which the first always is.
                            let before = &states[states.len() - 1].0;
                            problems.extend(unshared(before, &value, membership.as_ref()));
                            StateCondition {
                                subject: before.subject.clone(),
                                reach: before.reach.clone(),
                                value,
                                membership,
                            }
                        }
                    };
                    states.push((state, time));
                }
                Condition {
                    keyword,
                    clause: Clause::While(states, problems),
                }
            }),
        at(Keyword::When)
            .then(event_name)
            .map(|(keyword, event)| Condition {
                keyword,
                clause: Clause::When(event),
            }),
        at(Keyword::If)
            .then(event_name)
            .then(
                comma
                    .or_not()
                    .ignore_then(just(keyword(Keyword::Then)))
                    .or_not(),
            )
            .map(|((keyword, event), then)| Condition {
                keyword,
                clause: Clause::If(event, then.is_some()),
            }),
    ))
    .labelled(CONDITION);
    // The value of `shall be`, where `a` reads as `some`: a state holds
    // one value at a time, so the two agree. `requirement` reports `the`.
    let value = |label| {
        choice((
            the.map(|the| (None, Some(the))),
            quantifier.labelled(UNLISTED).map(|q| (Some(q), None)),
            a.map(|(article, span)| {
                (
                    Some((Quantifier::Some, span.clone())),
                    Some((article, span)),
                )
            }),
        ))
        .or_not()
        .map(Option::unwrap_or_default)
        .then(name.labelled(label))
        .map(|((quantifier, article), name)| Value {
            quantifier,
            article,
            name,
        })
    };
    // What an action takes or an `add` or `remove` names: `the User`, or
    // with a quantifier; `the` may be left out, as before a state's
    // subject. The check flags `the` before a value. `a Car` is exactly
    // one, as "the Dispatcher shall send a car" reads.
    let instance = |label| {
        lead(Quantifier::One)
            .or_not()
            .map(Option::unwrap_or_default)
            .then(name.labelled(label))
            .map(|((quantifier, article), name)| Value {
                quantifier,
                article,
                name,
            })
    };
    // `the System shall not? action Value?`, or `be Value` for the
    // action, then a timing, which `untimed` reports, and a note. Labels list only the action name
    // after `shall`, the form most requirements take. `a` before the
    // system is reported after parsing, so it stands for no quantifier.
    // Its `the` is listed, so a broken body says what may start it.
    let response = choice((
        just(keyword(Keyword::The))
            .map_with(|_, e| (None, Some((Article::The, SimpleSpan::into_range(e.span()))))),
        quantifier.labelled(UNLISTED).map(|q| (Some(q), None)),
        // `a Car shall ping` makes exactly one car act; a state or
        // membership response refuses it as it refuses `one`.
        a.map(|(article, span)| (Some((Quantifier::One, span.clone())), Some((article, span)))),
    ))
    .then(reached(SUBJECT_NAME, Keyword::Shall))
    .map(|((quantifier, article), (system, scope))| {
        let reach = Reach {
            quantifier,
            scope,
            article,
        };
        (system, reach)
    })
    .then_ignore(just(keyword(Keyword::Shall)))
    .then(at(Keyword::Not).labelled(UNLISTED).or_not())
    .then(choice((
        just(keyword(Keyword::Be))
            .labelled(UNLISTED)
            .ignore_then(value(VALUE_NAME))
            .map(Response::State),
        // `add the User to allowed`, or `remove … from`.
        choice((
            at(Keyword::Add)
                .then(instance(OBJECT_NAME))
                .then_ignore(just(keyword(Keyword::To)))
                .map(|(verb, member)| (true, verb, member)),
            at(Keyword::Remove)
                .then(instance(OBJECT_NAME))
                .then_ignore(just(keyword(Keyword::From)))
                .map(|(verb, member)| (false, verb, member)),
        ))
        .labelled(UNLISTED)
        // `its allowed`: the list is always the subject's own.
        .then_ignore(just(keyword(Keyword::Its)).labelled(UNLISTED).or_not())
        .then(name.labelled(PROPERTY_NAME))
        .map(|((add, verb, member), list)| Response::Member {
            add,
            verb,
            member,
            list,
        }),
        name.labelled(ACTION_NAME)
            .then(instance(ARGUMENT_NAME).or_not())
            .map(|(action, object)| Response::Action { action, object }),
    )))
    .then(time.labelled(UNLISTED).or_not())
    .then(note.labelled(UNLISTED).or_not())
    .then(time.labelled(UNLISTED).or_not());

    let import = just(keyword(Keyword::Import))
        .ignore_then(module.labelled(MODULE_NAME))
        .map_with(|module, e| {
            Some(Item::Import(Import {
                module,
                span: SimpleSpan::into_range(e.span()),
            }))
        });

    // A timing may stray before or among the conditions too.
    let lead =
        choice((condition.map(Ok), time.labelled(UNLISTED).map(Err))).then_ignore(comma.or_not());
    let body = lead
        .repeated()
        .collect::<Vec<Result<Condition, RawTiming>>>()
        .then(response)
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

    let requirement = choice((
        just(keyword(Keyword::Requirement)).to(false),
        just(keyword(Keyword::Invariant)).to(true),
    ))
    .then(id.labelled(REQUIREMENT_ID))
    .then(body)
    .map_with(|((invariant, id), body), e| {
        let Some((lead, ((((((system, reach), not), response), time), stray), last))) = body else {
            return Some(Item::Broken(if invariant {
                "invariant"
            } else {
                "requirement"
            }));
        };
        let mut conditions = Vec::new();
        let mut times = Vec::new();
        for part in lead {
            match part {
                Ok(condition) => conditions.push(condition),
                Err(time) => times.push(time),
            }
        }
        times.extend(time.into_iter().chain(last));
        Some(Item::Requirement(Box::new(Draft {
            invariant,
            id,
            conditions,
            system,
            reach,
            not,
            response,
            times,
            stray,
            span: SimpleSpan::into_range(e.span()),
        })))
    });

    // `|` separates values; `,` parses too, so its diagnostic can say so.
    let separator = just(Token::Bar)
        .to(None)
        .or(just(Token::Comma).map_with(|_, e| Some(SimpleSpan::into_range(e.span()))))
        .labelled("`|`");
    // `A | B | …`, with a diagnostic for each `,` written instead of `|`.
    let separated = |label, message: &'static str| {
        name.labelled(label)
            .then(
                separator
                    .clone()
                    .then(name.labelled(label))
                    .repeated()
                    .collect::<Vec<_>>(),
            )
            .map(move |(first, rest)| {
                let mut values = Vec::from([first]);
                let mut problems = Vec::new();
                for (comma, value) in rest {
                    if let Some(span) = comma {
                        problems.push(problem(span, message.to_string(), "write `|`".to_string()));
                    }
                    values.push(value);
                }
                (values, problems)
            })
    };
    let values = separated(VALUE_NAME, "values are separated by `|`");
    let alternatives = separated(OBJECT_NAME, "alternatives are separated by `|`");
    let span_of = |token| just(token).map_with(|_, e| SimpleSpan::into_range(e.span()));

    // `#[key = "text", …]`.
    let pair = name
        .labelled(ATTRIBUTE_KEY)
        .then_ignore(just(Token::Equals))
        .then(note.labelled("quoted text"));
    let attribute = just(Token::Hash)
        .ignore_then(
            pair.separated_by(just(Token::Comma))
                .at_least(1)
                .collect::<Vec<_>>()
                .delimited_by(just(Token::LBracket), just(Token::RBracket)),
        )
        .map_with(|pairs, e| Attribute {
            pairs,
            span: SimpleSpan::into_range(e.span()),
        });

    // `[]` after a type, which makes the property a list.
    let list = just(Token::LBracket)
        .then(just(Token::RBracket))
        .labelled(UNLISTED)
        .or_not()
        .map(|brackets| brackets.is_some());
    // A property's name, then what follows it, which says what it is:
    // `(Enum?)` for an action, `?: Type` or `: Type` for a state group, and
    // `= A | B` for a state group with its own values.
    let shaped = choice((
        name.labelled(ENUM_NAME)
            .or_not()
            .then(extra_names(name, ENUM_NAME))
            .delimited_by(just(Token::LParen), just(Token::RParen))
            .map(|(argument, extra)| {
                let problems = extra_problem(extra, "an action takes at most one argument");
                (PropertyKind::Action(argument), problems)
            }),
        span_of(Token::Question)
            .or_not()
            .then_ignore(just(Token::Colon))
            .then(name.labelled(TYPE_NAME))
            .then(list)
            .map(|((optional, element), list)| {
                let problems = optional
                    .map(|span| {
                        problem(
                            span,
                            "only a component can be optional".to_string(),
                            "remove `?`, or write `has` for a component".to_string(),
                        )
                    })
                    .into_iter()
                    .collect();
                let kind = if list {
                    PropertyKind::List {
                        element,
                        owning: false,
                    }
                } else {
                    PropertyKind::Typed(element)
                };
                (kind, problems)
            }),
        just(Token::Equals)
            .ignore_then(values.clone())
            .map(|(values, problems)| (PropertyKind::Values(values), problems)),
    ));
    let event = just(keyword(Keyword::On))
        .ignore_then(name.labelled(PROPERTY_NAME))
        .then(
            name.labelled(UNLISTED)
                .or_not()
                .delimited_by(just(Token::LParen), just(Token::RParen)),
        )
        .map(|(name, argument)| {
            let problems = argument
                .map(|argument| {
                    problem(
                        argument.span,
                        "an event takes no argument".to_string(),
                        "remove this".to_string(),
                    )
                })
                .into_iter()
                .collect();
            (name, (PropertyKind::Event, problems))
        });
    let component = just(keyword(Keyword::Has))
        .ignore_then(name.labelled(PROPERTY_NAME))
        .then(span_of(Token::Question).or_not())
        .then_ignore(just(Token::Colon))
        .then(name.labelled(TYPE_NAME))
        .then(list)
        .map(|(((name, optional), object), list)| {
            if !list {
                let optional = optional.is_some();
                let kind = PropertyKind::Component { object, optional };
                return (name, (kind, Vec::new()));
            }
            let problems = optional
                .map(|span| {
                    problem(
                        span,
                        "a list may be empty, so it is never optional".to_string(),
                        "remove `?`".to_string(),
                    )
                })
                .into_iter()
                .collect();
            let kind = PropertyKind::List {
                element: object,
                owning: true,
            };
            (name, (kind, problems))
        });
    // `input` before a property parses only for its diagnostic, and
    // `const` marks a state group a product decides.
    let property = attribute
        .repeated()
        .collect::<Vec<_>>()
        .then(span_of(keyword(Keyword::Input)).or_not())
        .then(span_of(keyword(Keyword::Const)).or_not())
        .then(choice((
            event,
            component,
            name.labelled(PROPERTY_NAME).then(shaped),
        )))
        .map_with(
            |(((attributes, input), constant), (name, (kind, mut problems))), e| {
                let state = matches!(kind, PropertyKind::Values(_) | PropertyKind::Typed(_));
                if let Some(span) = constant.clone().filter(|_| !state) {
                    problems.push(problem(
                        span,
                        "only a state group can be `const`".to_string(),
                        "remove `const`".to_string(),
                    ));
                }
                if let Some(span) = input {
                    problems.push(problem(
                        span,
                        "entail has no input states".to_string(),
                        "remove `input`; to record a change the system does not make, add an \
                     `on` event and a requirement that sets the state when it occurs"
                            .to_string(),
                    ));
                }
                let [description] = keys(attributes, DEFINITION_KEYS, &mut problems);
                let property = Property {
                    name,
                    kind,
                    constant: constant.is_some(),
                    description,
                    span: SimpleSpan::into_range(e.span()),
                };
                (Some(property), problems)
            },
        );
    // Attributes with no property after them, at the block's end or before
    // an item keyword, are reported where they stand.
    let dangling = attribute
        .repeated()
        .at_least(1)
        .collect::<Vec<_>>()
        .then_ignore(
            one_of(keyword_starts_or_rbrace())
                .ignored()
                .or(end())
                .rewind(),
        )
        .map(|attributes| {
            let problems = attributes
                .into_iter()
                .map(|attribute| {
                    problem(
                        attribute.span,
                        "this attribute describes nothing".to_string(),
                        "add a property after it, or remove it".to_string(),
                    )
                })
                .collect();
            (None, problems)
        });
    let property = choice((property, dangling));
    // Where a broken property's recovery stops: the start of the next
    // property, which a mark or a name and the token after it shows, the
    // block's `}`, or an item keyword.
    let property_start = choice((
        one_of([
            Token::Hash,
            keyword(Keyword::On),
            keyword(Keyword::Has),
            keyword(Keyword::Input),
            keyword(Keyword::Const),
        ])
        .ignored(),
        name.then(one_of([Token::Colon, Token::Question, Token::LParen]))
            .ignored(),
        // Inside an attribute, `=` is followed by quoted text instead.
        name.then(just(Token::Equals))
            .then(select! { Token::Str(_) => () }.not())
            .ignored(),
    ))
    .rewind();
    let property = property.recover_with(via_parser(
        none_of(keyword_starts_or_rbrace())
            .then(
                none_of(keyword_starts_or_rbrace())
                    .and_is(property_start.not())
                    .repeated(),
            )
            .to((None, Vec::new())),
    ));
    // A block of properties. Properties stop at `}` or an item keyword, so
    // a block without its `}` keeps what it parsed and says so.
    let block = span_of(Token::LBrace)
        .then(
            property
                .repeated()
                .collect::<Vec<(Option<Property>, Vec<Diagnostic>)>>(),
        )
        .then(just(Token::RBrace).or_not())
        .map(|((open, mut parsed), close)| {
            if close.is_none() {
                let problems = Vec::from([problem(
                    open,
                    "this block is not closed".to_string(),
                    "add `}` after its last property".to_string(),
                )]);
                parsed.push((None, problems));
            }
            parsed
        });

    let object = just(keyword(Keyword::Object))
        .ignore_then(name.labelled(OBJECT_NAME))
        .then(block.or_not())
        .map_with(|(name, block), e| match block {
            None => Some(Item::Named(name)),
            Some(parsed) => {
                let mut properties = Vec::new();
                let mut problems = Vec::new();
                for (property, found) in parsed {
                    properties.extend(property);
                    problems.extend(found);
                }
                Some(Item::Definition(
                    Definition::Object(Object {
                        name,
                        properties,
                        description: None,
                        span: SimpleSpan::into_range(e.span()),
                    }),
                    problems,
                ))
            }
        });

    // `enum Name = …`, or `enum Name.Value = …` to refine a value.
    let enumeration = just(keyword(Keyword::Enum))
        .ignore_then(name.labelled(ENUM_NAME))
        .then(
            just(Token::Dot)
                .ignore_then(name.labelled(VALUE_NAME))
                .or_not(),
        )
        .then_ignore(just(Token::Equals))
        .then(values)
        .map_with(|((name, refined), (values, problems)), e| {
            let span = SimpleSpan::into_range(e.span());
            Some(match refined {
                None => Item::Definition(
                    Definition::Enum(Enum {
                        name,
                        values,
                        description: None,
                        span,
                    }),
                    problems,
                ),
                Some(value) => Item::Refinement(
                    Refinement {
                        enumeration: name,
                        value,
                        values,
                        description: None,
                        span,
                    },
                    problems,
                ),
            })
        });

    // `union Name = A | B`, a choice between objects.
    let union = just(keyword(Keyword::Union))
        .ignore_then(name.labelled(TYPE_NAME))
        .then_ignore(just(Token::Equals))
        .then(alternatives)
        .map_with(|(name, (alternatives, problems)), e| {
            Some(Item::Definition(
                Definition::Union(Union {
                    name,
                    alternatives,
                    description: None,
                    span: SimpleSpan::into_range(e.span()),
                }),
                problems,
            ))
        });

    let subject = just(keyword(Keyword::Subject))
        .ignore_then(name.labelled(SUBJECT_NAME))
        .map(|name| Some(Item::Subject(name)));

    // An attribute above an item. A broken one skips to its `]`, a `}`, or
    // the next item, so an unclosed `#[` cannot swallow what follows.
    let attribute = attribute
        .map(|attribute| Some(Item::Attribute(attribute)))
        .recover_with(via_parser(
            just(Token::Hash)
                .then(none_of(attribute_stops()).repeated())
                .then(just(Token::RBracket).or_not())
                .to(None),
        ));

    choice((
        import,
        attribute,
        requirement,
        object,
        enumeration,
        union,
        subject,
    ))
    // Anything else skips ahead to the next item.
    .recover_with(via_parser(
        any()
            .then(none_of(item_starts()).repeated())
            .map(|(first, ())| match first {
                Token::Keyword(Keyword::Requirement) => Some(Item::Broken("requirement")),
                Token::Keyword(Keyword::Invariant) => Some(Item::Broken("invariant")),
                Token::Keyword(Keyword::Object | Keyword::Enum | Keyword::Union) => {
                    Some(Item::Broken("definition"))
                }
                Token::Keyword(Keyword::Subject) => Some(Item::Broken("subject")),
                _ => Some(Item::Junk),
            }),
    ))
    .repeated()
    .collect::<Vec<_>>()
    .map(|items| items.into_iter().flatten().collect())
}

/// `, Name` after the one name a slot allows, such as a second argument.
/// It parses so that the item can name the mistake and still count.
fn extra_names<'tok, 'src: 'tok, I, P>(
    name: P,
    what: &'static str,
) -> impl Parser<'tok, I, Vec<Span>, extra::Err<Rich<'tok, Token<'src>>>> + Clone
where
    I: ValueInput<'tok, Token = Token<'src>, Span = SimpleSpan>,
    P: Parser<'tok, I, Text, extra::Err<Rich<'tok, Token<'src>>>> + Clone,
{
    just(Token::Comma)
        .labelled(UNLISTED)
        .then(name.labelled(what))
        .map_with(|_, e| SimpleSpan::into_range(e.span()))
        .repeated()
        .collect::<Vec<Span>>()
}

/// The diagnostic for names after the one a slot allows, given the spans of
/// each `, Name`, or nothing when there are none.
fn extra_problem(extra: Vec<Span>, message: &str) -> Vec<Diagnostic> {
    let (Some(first), Some(last)) = (extra.first(), extra.last()) else {
        return Vec::new();
    };
    Vec::from([Diagnostic {
        message: message.to_string(),
        label: "remove this".to_string(),
        span: first.start..last.end,
        related: Vec::new(),
    }])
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
    let wants = |label: &'static str| {
        error
            .expected()
            .any(|pattern| *pattern == RichPattern::Label(label.into()))
    };
    let wants_name = NAMES.into_iter().any(wants);
    let message = match error.found() {
        // The strict rule: a note qualifies an action and cannot replace it.
        Some(Token::Str(_)) if wants(ACTION_NAME) => {
            return Diagnostic {
                message: "a requirement must name its action".to_string(),
                label:
                    "expected action name; a note goes in `#[note = \"…\"]` above the requirement"
                        .to_string(),
                span,
                related: Vec::new(),
            };
        }
        Some(Token::Dashed(word)) if is_dashed(&error) => {
            let parts: Vec<&str> = word.split('-').filter(|part| !part.is_empty()).collect();
            let snake = parts.join("_");
            let mut camel = String::new();
            for (i, part) in parts.iter().enumerate() {
                let mut chars = part.chars();
                if i > 0
                    && let Some(first) = chars.next()
                {
                    camel.extend(first.to_uppercase());
                }
                camel.push_str(chars.as_str());
            }
            // `x-` has one spelling without its `-`.
            let spellings = if snake == camel {
                format!("`{snake}`")
            } else {
                format!("`{snake}` or `{camel}`")
            };
            return Diagnostic {
                message: format!("the name `{word}` contains `-`"),
                label: format!("write it without `-`, such as {spellings}"),
                span,
                related: Vec::new(),
            };
        }
        Some(token @ Token::Keyword(_)) if wants_name => {
            // The author may have used the word as a name or left a name
            // out, so the message must be true either way.
            format!("expected a name, found the reserved word {token}")
        }
        Some(token) => format!("unexpected {token}"),
        None => "unexpected end of file".to_string(),
    };
    let mut item_start = false;
    let mut expected: Vec<String> = Vec::new();
    for pattern in error.expected() {
        match pattern {
            // `none_of` in recovery adds "something else", which tells an
            // author nothing.
            RichPattern::SomethingElse => {}
            RichPattern::Label(label) if label == UNLISTED => {}
            // Every item keyword can follow an item, and listing all eight
            // would bury the rest.
            RichPattern::Token(token) if item_starts().contains(token) => item_start = true,
            // chumsky would wrap our token names in its own quotes.
            RichPattern::Token(token) => expected.push(token.to_string()),
            RichPattern::EndOfInput => expected.push("end of file".to_string()),
            other => expected.push(other.to_string()),
        }
    }
    if item_start {
        expected.push("an item keyword such as `requirement`".to_string());
    }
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

    /// Parses `src`, which must hold exactly one requirement and no errors.
    fn one(src: &str) -> Requirement {
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, [], "{src}");
        let [req] = <[_; 1]>::try_from(spec.requirements).unwrap();
        req
    }

    /// The action and object of `req`, which must respond with an action.
    fn action(req: &Requirement) -> (&Text, Option<&Text>) {
        let Response::Action { action, object } = &req.response else {
            panic!("{:?}", req.response);
        };
        (action, object.as_ref().map(|value| &value.name))
    }

    /// The text of `t`, after checking that its span holds that text.
    fn at<'a>(src: &str, t: &'a Text) -> &'a str {
        assert_eq!(&src[t.span.clone()], t.text, "{t:?}");
        &t.text
    }

    #[test]
    fn parses_a_ubiquitous_requirement() {
        let src = r#"
            // Comments are ignored.
            #[note = "every second"]
            requirement THERM-001 {
              the Thermostat shall log Reading
            }
        "#;
        let req = one(src);
        assert_eq!(at(src, &req.id), "THERM-001");
        assert_eq!(at(src, &req.system), "Thermostat");
        let (name, object) = action(&req);
        assert_eq!(at(src, name), "log");
        assert_eq!(at(src, object.unwrap()), "Reading");
        assert!(!req.negated);
        let note = req.note.unwrap();
        assert_eq!(note.text, "every second");
        assert_eq!(&src[note.span], "\"every second\"");
        assert_eq!(
            (req.components, req.states, req.trigger),
            (Vec::new(), Vec::new(), None)
        );
        assert!(src[req.span.clone()].starts_with("requirement THERM-001 {"));
        assert!(src[req.span.clone()].ends_with('}'));
    }

    #[test]
    fn the_object_and_the_note_are_optional() {
        let req = one("requirement A { the T shall shutDown }");
        let (name, object) = action(&req);
        assert_eq!(
            (name.text.as_str(), object, &req.note),
            ("shutDown", None, &None)
        );
        let src = "#[note = \"now\"] requirement A { the T shall shutDown }";
        let req = one(src);
        assert_eq!(action(&req).1, None);
        assert_eq!(req.note.unwrap().text, "now");
        assert!(!req.invariant);
    }

    #[test]
    fn parses_every_condition_in_the_canonical_order() {
        let src = "requirement A { where Display and T is EU and Remote and Door is Shut \
                   while the T is Heating and Door is Open \
                   when ReadingArrives the T shall log Reading }";
        let req = one(src);
        let components: Vec<&str> = req.components.iter().map(|f| at(src, f)).collect();
        assert_eq!(components, ["Display", "Remote"]);
        let configured: Vec<(&str, &str)> = req
            .configured
            .iter()
            .map(|s| (at(src, &s.subject), at(src, &s.value)))
            .collect();
        assert_eq!(configured, [("T", "EU"), ("Door", "Shut")]);
        let states: Vec<(&str, &str)> = req
            .states
            .iter()
            .map(|s| (at(src, &s.subject), at(src, &s.value)))
            .collect();
        assert_eq!(states, [("T", "Heating"), ("Door", "Open")]);
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!(at(src, &event.name), "ReadingArrives");

        let src = "requirement A { while Door is Open if SensorFault then the T shall shutDown }";
        let req = one(src);
        let Some(Trigger::If(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!(at(src, &event.name), "SensorFault");
        assert_eq!(req.states.len(), 1);

        // An action trigger's argument follows it bare, before the response.
        let src = "requirement A { when Dispatcher.send Car the Car shall be Busy }";
        let Some(Trigger::When(event)) = &one(src).trigger else {
            panic!("{src}");
        };
        let owner = event.owner.as_ref().map(|o| at(src, o));
        let argument = event.argument.as_ref().map(|a| at(src, a));
        assert_eq!(
            (owner, at(src, &event.name), argument),
            (Some("Dispatcher"), "send", Some("Car"))
        );
        let src = "requirement A { if refuse then each Car shall be Idle }";
        let Some(Trigger::If(event)) = &one(src).trigger else {
            panic!("{src}");
        };
        assert_eq!((event.owner.clone(), event.argument.clone()), (None, None));
    }

    /// Parses `src`, which must hold one requirement that does not parse,
    /// and returns its diagnostics.
    fn broken(src: &str) -> Vec<Diagnostic> {
        let (spec, diagnostics) = parse(src);
        assert_eq!(spec.requirements, [], "{src}");
        diagnostics
    }

    #[test]
    fn conditions_out_of_order_point_at_the_clause_they_follow() {
        for (src, at, label, after) in [
            (
                "requirement A { when E while T is H the T shall x }",
                "while",
                "move this `while` clause before `when`",
                "when",
            ),
            (
                "requirement A { while T is H where F the T shall x }",
                "where",
                "move this `where` clause before `while`",
                "while",
            ),
            (
                "requirement A { if E then where F the T shall x }",
                "where",
                "move this `where` clause before `if`",
                "if",
            ),
        ] {
            let diagnostics = broken(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            let d = &diagnostics[0];
            assert_eq!(
                d.message,
                "conditions go in the order `where`, `while`, then `when` or `if`"
            );
            assert_eq!(d.label, label);
            let [related] = d.related.as_slice() else {
                panic!("{d:?}");
            };
            assert_eq!(
                (related.source, related.span.start),
                (0, src.find(after).unwrap())
            );
            assert_eq!(related.label, format!("the `{after}` clause"));
        }
    }

    #[test]
    fn each_kind_of_condition_comes_once() {
        let src =
            "requirement A { where F where G where H while S is X while S is Y the T shall x }";
        let diagnostics = broken(src);
        let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        let repeats: Vec<usize> = src
            .match_indices("where")
            .skip(1)
            .chain(src.match_indices("while").skip(1))
            .map(|(i, _)| i)
            .collect();
        assert_eq!(starts, repeats);
        assert_eq!(
            diagnostics[0].message,
            "a requirement takes one `where` clause"
        );
        assert_eq!(
            diagnostics[0].label,
            "write `and` instead of a second `where`"
        );
        assert_eq!(
            diagnostics[2].message,
            "a requirement takes one `while` clause"
        );
        // Each repeat points back at the first clause of its kind.
        assert_eq!(
            diagnostics[1].related[0].span.start,
            src.find("where").unwrap()
        );
        assert_eq!(
            diagnostics[2].related[0].span.start,
            src.find("while").unwrap()
        );

        for (src, first, second) in [
            (
                "requirement A { when E when F the T shall x }",
                "when",
                "when",
            ),
            (
                "requirement A { when E if F then the T shall x }",
                "when",
                "if",
            ),
            (
                "requirement A { if E then when F the T shall x }",
                "if",
                "when",
            ),
        ] {
            let diagnostics = broken(src);
            let d = &diagnostics[0];
            assert_eq!(flagged(src, &diagnostics), [second], "{src}");
            assert_eq!(d.span.start, src.rfind(second).unwrap(), "{src}");
            assert_eq!(d.message, "a requirement takes one `when` or `if` clause");
            assert_eq!(d.label, "write another requirement for this event");
            assert_eq!(d.related[0].span, 16..16 + first.len(), "{src}");
        }
    }

    #[test]
    fn attributes_describe_the_requirement_after_them() {
        let src = "#[note = \"n\"]\n#[description = \"d\", ]";
        // A trailing comma is not allowed, so that one is dropped.
        let (_, diagnostics) = parse(&format!("{src}\ninvariant A {{ the T shall be On }}"));
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        let src = "#[note = \"n\"]\n#[description = \"d\"]\ninvariant A { the T shall be On }";
        let req = one(src);
        assert!(req.invariant);
        assert_eq!(req.note.as_ref().unwrap().text, "n");
        assert_eq!(&src[req.note.unwrap().span], "\"n\"");
        assert_eq!(req.description.unwrap().text, "d");
        // Attributes go with the next requirement only.
        let src = "#[note = \"n\"] requirement A { the T shall x } requirement B { the T shall y }";
        let (spec, _) = parse(src);
        let notes: Vec<bool> = spec.requirements.iter().map(|r| r.note.is_some()).collect();
        assert_eq!(notes, [true, false]);
    }

    #[test]
    fn reports_unknown_keys_keys_set_twice_and_misplaced_attributes() {
        let src = "#[descripton = \"x\", note = \"a\"]\n#[note = \"b\"]\n\
                   requirement A { the T shall x }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["descripton", "note"]);
        assert_eq!(diagnostics[0].message, "unknown attribute key `descripton`");
        assert_eq!(diagnostics[0].label, "expected `description` or `note`");
        assert_eq!(diagnostics[1].message, "`note` is set twice");
        assert_eq!(
            diagnostics[1].related[0].span.start,
            src.find("note").unwrap()
        );
        // The first value wins, and the requirement stays.
        assert_eq!(spec.requirements[0].note.as_ref().unwrap().text, "a");

        for (src, message) in [
            (
                "#[note = \"x\"]\nimport aa",
                "this attribute describes only a definition, requirement, or invariant",
            ),
            (
                "#[note = \"x\"]\nsubject A",
                "this attribute describes only a definition, requirement, or invariant",
            ),
            (
                "requirement A { the T shall x }\n#[note = \"x\"]",
                "this attribute describes nothing",
            ),
        ] {
            let (_, diagnostics) = parse(src);
            assert_eq!(flagged(src, &diagnostics), ["#[note = \"x\"]"], "{src}");
            assert_eq!(diagnostics[0].message, message, "{src}");
        }
        // A broken requirement or invariant takes its attributes with it,
        // even one whose ID is missing.
        let src = "#[note = \"x\"]\nrequirement A { oops }";
        assert_eq!(flagged(src, &parse(src).1), ["oops"]);
        let src = "#[note = \"x\"]\ninvariant\nrequirement B { the T shall not x }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["requirement"]);
        assert_eq!(spec.requirements[0].note, None);
        // Stray text after an attribute leaves it describing nothing. In a
        // body, the `#` that ends it is reported instead, at the same place.
        for (src, message) in [
            (
                "#[note = \"x\"] foo\nrequirement B { the T shall not x }",
                "this attribute describes nothing",
            ),
            (
                "requirement A { when E the T shall x #[note = \"x\"] }\n\
                 requirement B { the T shall not x }",
                "unexpected `#`",
            ),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(diagnostics[0].message, message, "{src}");
            assert_eq!(spec.requirements.last().unwrap().note, None, "{src}");
        }
    }

    #[test]
    fn a_broken_attribute_does_not_swallow_what_follows() {
        for (src, at) in [
            (
                "#[note = \"x\"\nrequirement A { the T shall x }",
                "requirement",
            ),
            (
                "#[note \"x\", note = \"y\"]\nrequirement A { the T shall x }",
                "\"x\"",
            ),
            ("#[when = \"x\"]\nrequirement A { the T shall x }", "when"),
            ("#\ninvariant A { the T shall be On }", "invariant"),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            assert_eq!(ids(&spec), ["A"], "{src}");
            assert_eq!(spec.requirements[0].note, None, "{src}");
        }
        let src = "#[when = \"x\"] requirement A { the T shall x }";
        assert_eq!(
            parse(src).1[0].message,
            "expected a name, found the reserved word `when`"
        );
    }

    #[test]
    fn a_quoted_note_in_the_body_belongs_in_an_attribute() {
        let src = "requirement A { when E the T shall log Reading \"soon\" }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["\"soon\""]);
        assert_eq!(diagnostics[0].message, "a note goes in an attribute");
        assert_eq!(
            diagnostics[0].label,
            "move this into `#[note = \"soon\"]` above the requirement"
        );
        // The requirement stays, and has no note.
        assert_eq!(spec.requirements[0].note, None);
        let src = "#[note = \"n\"] requirement A { the T shall x \"soon\" }";
        assert_eq!(
            parse(src).1[0].label,
            "add this to the `#[note]` above the requirement"
        );
        // An invariant's labels name it.
        let src = "invariant A { the T shall be On \"soon\" within 1 s }";
        let labels: Vec<String> = parse(src).1.into_iter().map(|d| d.label).collect();
        assert_eq!(
            labels,
            [
                "move this into `#[note = \"soon\"]` above the invariant",
                "remove this, or add it to the note: `#[note = \"soon, within 1 s\"]`",
            ]
        );
        let src = "invariant A { the T shall be On within 1 s }";
        assert_eq!(
            parse(src).1[0].label,
            "remove this, or keep it as a note above the invariant: `#[note = \"within 1 s\"]`"
        );
    }

    #[test]
    fn a_misplaced_clause_still_gets_its_own_checks() {
        // Moving the clause must not reveal errors it already had.
        let src = "requirement A { when E while Door is Open within 30 s the T shall x }";
        assert_eq!(flagged(src, &broken(src)), ["while", "within 30 s"]);
        let src = "requirement A { when E if F the T shall x }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["if", "F"]);
        assert_eq!(diagnostics[1].message, "`if` needs `then` after its event");
        // The misplaced clause does not become the one later clauses follow.
        let src = "requirement A { when E where F if G then the T shall x }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["where", "if"]);
        assert_eq!(diagnostics[1].related[0].span, 16..20);
    }

    #[test]
    fn if_needs_then() {
        let src = "requirement A { if SensorFault the T shall shutDown }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["SensorFault"]);
        assert_eq!(diagnostics[0].message, "`if` needs `then` after its event");
        assert_eq!(diagnostics[0].label, "add `then` after this");
    }

    #[test]
    fn a_response_may_be_a_state_and_either_may_be_negated() {
        let src = "requirement A { when E the T shall be Off }";
        let req = one(src);
        let Response::State(value) = &req.response else {
            panic!("{:?}", req.response);
        };
        assert_eq!((at(src, &value.name), req.negated), ("Off", false));
        assert_eq!(value.quantifier, None);
        let src = "invariant A { the T shall not be Open }";
        let req = one(src);
        assert!(req.negated && req.invariant);
        assert!(matches!(&req.response, Response::State(v) if v.name.text == "Open"));
        let src = "requirement A { while T is Off the T shall not heat }";
        let req = one(src);
        assert!(req.negated);
        assert_eq!(at(src, action(&req).0), "heat");
    }

    #[test]
    fn a_timing_is_an_error_that_offers_a_note() {
        let note = |text: &str| {
            format!(
                "remove this, or keep it as a note above the requirement: `#[note = \"{text}\"]`"
            )
        };
        for (src, at) in [
            (
                "requirement A { when E the T shall x between 2 s and 1 min }",
                "between 2 s and 1 min",
            ),
            (
                "requirement A { when E the T shall x between 2 s and 5 }",
                "between 2 s and 5",
            ),
            (
                "requirement A { the T shall x before Reset }",
                "before Reset",
            ),
            (
                "requirement A { when E the T shall be Off until Reset }",
                "until Reset",
            ),
            (
                "requirement A { when E the T shall x immediately }",
                "immediately",
            ),
            ("requirement A { the T shall x every }", "every"),
            (
                "requirement A { the T shall x within 1 sec }",
                "within 1 sec",
            ),
            (
                "requirement A { when E the T shall not x within 1 s }",
                "within 1 s",
            ),
            // Before the conditions, or among them.
            (
                "requirement A { within 1 s when E the T shall x }",
                "within 1 s",
            ),
            (
                "requirement A { where D always when E the T shall x }",
                "always",
            ),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            assert_eq!(
                diagnostics[0].message, "entail does not check timings",
                "{src}"
            );
            assert_eq!(diagnostics[0].label, note(at), "{src}");
            // The requirement stays, so the checks after parsing see it.
            assert_eq!(ids(&spec), ["A"], "{src}");
        }
        // With a note already, the timing joins it.
        let src =
            "#[note = \"x\"]\nrequirement A { when E the T shall log Reading within 1500 ms }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["within 1500 ms"]);
        let joined = "remove this, or add it to the note: `#[note = \"x, within 1500 ms\"]`";
        assert_eq!(diagnostics[0].label, joined);
        assert_eq!(spec.requirements[0].note.as_ref().unwrap().text, "x");
        // A quoted note in the body, before or after the timing, is
        // reported too, and the timing joins it.
        for src in [
            "requirement A { when E the T shall log Reading within 1500 ms \"x\" }",
            "requirement A { when E the T shall log Reading \"x\" within 1500 ms }",
        ] {
            let (spec, diagnostics) = parse(src);
            let timing = diagnostics
                .iter()
                .find(|d| d.message.contains("timing"))
                .unwrap();
            assert_eq!(timing.label, joined, "{src}");
            let mut found = flagged(src, &diagnostics);
            found.sort();
            assert_eq!(found, ["\"x\"", "within 1500 ms"], "{src}");
            assert_eq!(ids(&spec), ["A"], "{src}");
        }
        // After a `while` state too, with its own message.
        let src = "requirement A { while Door is Open for 30 min and Light is On the T shall x \
                   within 1 s }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["for 30 min", "within 1 s"]);
        assert_eq!(
            diagnostics[0].message,
            "entail does not check how long a state has held"
        );
        assert_eq!(diagnostics[0].label, note("for 30 min"));
        let states = &spec.requirements[0].states;
        assert_eq!((states.len(), states[1].value.text.as_str()), (2, "On"));
        // Any other problem still drops it, and is reported beside the
        // timing.
        let src = "requirement A { when E if F then the T shall x within 1 s }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["if", "within 1 s"]);
        assert_eq!(ids(&spec), Vec::<&str>::new());
    }

    #[test]
    fn no_list_of_what_comes_next_suggests_a_timing() {
        let src = "requirement A { the T shall log Reading oops }";
        assert_eq!(broken(src)[0].label, "expected `}`");
        let src = "requirement A { while D is O oops the T shall x }";
        assert_eq!(
            broken(src)[0].label,
            "expected `and` or a `where`, `while`, `when`, or `if` clause or `the`"
        );
        let src = "requirement A { the T shall x within 1 s oops }";
        assert_eq!(broken(src)[0].label, "expected `}`");
    }

    #[test]
    fn a_note_cannot_stand_in_for_the_action() {
        let src = "requirement A { the T shall \"log every reading\" }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["\"log every reading\""]);
        assert_eq!(diagnostics[0].message, "a requirement must name its action");
        assert_eq!(
            diagnostics[0].label,
            "expected action name; a note goes in `#[note = \"…\"]` above the requirement"
        );
        // A string anywhere else is only unexpected.
        let src = "requirement A { the T \"x\" }";
        assert_eq!(broken(src)[0].message, "unexpected \"x\"");
    }

    #[test]
    fn a_broken_body_names_the_clauses_once() {
        let src = "requirement A { oops }";
        let diagnostics = broken(src);
        assert_eq!(diagnostics[0].message, "unexpected `oops`");
        assert_eq!(
            diagnostics[0].label,
            "expected a `where`, `while`, `when`, or `if` clause or `the`"
        );
        let src = "requirement A { where F oops }";
        assert_eq!(
            broken(src)[0].label,
            "expected `is` or `and` or a `where`, `while`, `when`, or `if` clause or `the`"
        );
    }

    #[test]
    fn reports_a_missing_shall_and_keeps_parsing() {
        let src = r#"
            requirement A-1 { the Heater "turn on" }
            requirement A-2 { the Heater shall turnOff }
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
            requirement A-1 { the Heater shall turnOn }
            stray words here
            requirement A-2 { the Heater shall turnOff }
        "#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-1", "A-2"]);
        assert_eq!(flagged(src, &diagnostics), ["stray"]);
        assert_eq!(
            diagnostics[0].label,
            "expected an item keyword such as `requirement`"
        );
    }

    #[test]
    fn reports_an_unclosed_requirement_at_end_of_file() {
        let src = r#"requirement A-1 { the Heater shall turnOn"#;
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
        let valid =
            "requirement A-1 { the Heater shall go }\nrequirement A-2 { the Heater shall off }\n";
        for (tail, at) in [
            ("requirement A-3 { the Heater", ""),
            ("stray", "stray"),
            ("@", "@"),
            ("requirement", ""),
            ("invariant", ""),
            ("#[note", ""),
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
            requirement A-1 the Heater shall go }
            requirement A-2 the Heater shall off }
            requirement A-3 { the Heater shall ok }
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
            requirement A-1 { the Heater shall go
            requirement A-2 { the Heater shall off }
            requirement A-3 { the Heater shall x } }
            requirement A-4 { the Heater shall y }
        "#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-2", "A-3", "A-4"]);
        // The missing `}` after A-1, then A-3's extra `}`.
        assert_eq!(
            flagged(src, &diagnostics),
            ["requirement", "}"],
            "{diagnostics:?}"
        );
        assert_eq!(
            diagnostics[0].span.start,
            src.find("requirement A-2").unwrap()
        );
    }

    #[test]
    fn every_item_keyword_stops_recovery() {
        // A broken requirement must not swallow the item after it: recovery
        // stops at its keyword, which then parses.
        for item in [
            "import m",
            "object X {}",
            "object X",
            "enum E = A",
            "subject X",
        ] {
            let word = item.split(' ').next().unwrap();
            let src = format!(
                "requirement A-1 {{ the Heater shall\n{item}\nrequirement A-2 {{ the H shall y }}"
            );
            let (spec, diagnostics) = parse(&src);
            assert_eq!(ids(&spec), ["A-2"], "{word}");
            let at = src.find(&format!("\n{word}")).unwrap() + 1;
            let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
            // The body stops at the keyword, and the item parser fails on
            // the same token, but the author sees one diagnostic.
            assert_eq!(starts, [at], "{word}: {diagnostics:?}");
            assert_eq!(diagnostics[0].label, "expected action name", "{word}");
            let items = spec.imports.len() + spec.definitions.len() + spec.named.len();
            assert_eq!(items + spec.subjects.len(), 1, "{word}");
        }
    }

    #[test]
    fn stray_prose_reports_only_what_could_start_an_item() {
        // `is`, `on`, `when`, and the second `the` are keywords, but none starts
        // an item, so recovery skips them with the rest.
        let src = "the heater is on when the fan runs";
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["the"]);
        assert_eq!(
            diagnostics[0].label,
            "expected an item keyword such as `requirement`"
        );
    }

    #[test]
    fn a_dotted_name_cannot_hide_a_keyword() {
        let src = "requirement A { the H shall x }\nHeater.requirement B { the H shall y }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A", "B"]);
        assert_eq!(flagged(src, &diagnostics), ["Heater"]);
    }

    #[test]
    fn explains_an_unclosed_string() {
        let src = "requirement A-1 { the Heater shall \"turn on }\nrequirement A-2 { the Heater shall off }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-2"]);
        assert_eq!(flagged(src, &diagnostics), ["\"turn on }"]);
        assert_eq!(diagnostics[0].message, "this string is not closed");
    }

    #[test]
    fn a_name_cannot_contain_a_dash_but_an_id_can() {
        let src = "import hvac.air-con\n\
                   requirement THERM-1 { while Air-Con is Low-Power the H shall shut-down }\n\
                   requirement B { when save one archived Old-File of Drive shall backup }\n\
                   object Fan { heat_mode = Off | Eco--hot- }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["THERM-1", "B"]);
        assert_eq!(
            flagged(src, &diagnostics),
            [
                "air-con",
                "Air-Con",
                "Low-Power",
                "shut-down",
                "Old-File",
                "Eco--hot-"
            ]
        );
        assert_eq!(diagnostics[3].message, "the name `shut-down` contains `-`");
        assert_eq!(
            diagnostics[3].label,
            "write it without `-`, such as `shut_down` or `shutDown`"
        );
        assert_eq!(
            diagnostics[5].label,
            "write it without `-`, such as `Eco_hot` or `EcoHot`"
        );
        let (_, diagnostics) = parse("object x- { }");
        assert_eq!(diagnostics[0].label, "write it without `-`, such as `x`");
        // Another error at the same name still shows, before the dash's.
        let src = "requirement A { while Old Bad-Thing is X when go the T shall stop }";
        let (_, diagnostics) = parse(src);
        let shown: Vec<(&str, &str)> = diagnostics
            .iter()
            .map(|d| (&src[d.span.clone()], d.message.as_str()))
            .collect();
        assert_eq!(
            shown,
            [
                ("Bad-Thing", "unexpected `Bad-Thing`"),
                ("Bad-Thing", "the name `Bad-Thing` contains `-`"),
            ]
        );
        // Where no name goes, a dashed word is only unexpected.
        let (_, diagnostics) = parse("requirement A { the H shall x }\nstray-word");
        assert_eq!(diagnostics[0].message, "unexpected `stray-word`");
    }

    #[test]
    fn names_an_invalid_character() {
        let src = r#"requirement A-1 { the Héater shall go }"#;
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["é"]);
        assert_eq!(diagnostics[0].message, "unexpected character `é`");
        assert_eq!(diagnostics[0].label, "expected `shall`");
    }

    #[test]
    fn a_reserved_word_cannot_be_a_name() {
        // Each name in the grammar, with a keyword where it goes.
        for (src, word, label) in [
            (
                "requirement when { the T shall x }",
                "when",
                "expected requirement ID",
            ),
            (
                "requirement A { where or the T shall x }",
                "or",
                "expected object name",
            ),
            (
                "requirement A { while is is X the T shall x }",
                "is",
                "expected object name",
            ),
            (
                "requirement A { while T is or the T shall x }",
                "or",
                "expected `in` or value name",
            ),
            (
                "requirement A { when if the T shall x }",
                "if",
                "expected event name",
            ),
            (
                "requirement A { if not then the T shall x }",
                "not",
                "expected event name",
            ),
            (
                "requirement A { the when shall x }",
                "when",
                "expected subject name",
            ),
            (
                "requirement A { the T shall or }",
                "or",
                "expected action name",
            ),
            (
                "requirement A { the T shall be or }",
                "or",
                "expected value name",
            ),
            (
                "requirement A { the T shall log is }",
                "is",
                "expected argument or `}`",
            ),
            ("import of", "of", "expected module name"),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(spec.requirements, [], "{src}");
            assert_eq!(flagged(src, &diagnostics), [word], "{src}");
            let message = format!("expected a name, found the reserved word `{word}`");
            assert_eq!(diagnostics[0].message, message, "{src}");
            assert_eq!(diagnostics[0].label, label, "{src}");
        }
        // A missing name gets the same message, which stays true.
        let src = "requirement A { if then the T shall x }";
        let d = &broken(src)[0];
        assert_eq!(&src[d.span.clone()], "then");
        assert_eq!(d.message, "expected a name, found the reserved word `then`");
        assert_eq!(d.label, "expected event name");
        // A keyword where no name may go is only unexpected.
        let src = "requirement A { the T then }";
        assert_eq!(broken(src)[0].message, "unexpected `then`");
    }

    #[test]
    fn a_comment_may_end_the_file_without_a_newline() {
        let (spec, diagnostics) = parse("requirement A-1 { the Heater shall go } // done");
        assert_eq!(diagnostics, []);
        assert_eq!(ids(&spec), ["A-1"]);
    }

    #[test]
    fn parses_imports_of_plain_and_dotted_modules() {
        let src = "import devices\nimport hvac.sensors\nrequirement A-1 { the H shall go }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        assert_eq!(modules(&spec), ["devices", "hvac.sensors"]);
        assert_eq!(&src[spec.imports[1].module.span.clone()], "hvac.sensors");
        assert_eq!(&src[spec.imports[1].span.clone()], "import hvac.sensors");
        assert_eq!(ids(&spec), ["A-1"]);
    }

    #[test]
    fn an_import_after_a_requirement_is_kept_but_flagged() {
        let src = "import aa\nrequirement A-1 { the H shall go }\nimport b\nimport c";
        let (spec, diagnostics) = parse(src);
        assert_eq!(modules(&spec), ["aa", "b", "c"]);
        assert_eq!(flagged(src, &diagnostics), ["import b", "import c"]);
        assert_eq!(diagnostics[0].message, "imports must come first in a file");
        assert_eq!(
            diagnostics[0].label,
            "move this above the first requirement"
        );
    }

    #[test]
    fn an_import_needs_a_module_name() {
        let src = "import \"devices\"\nimport when\nrequirement A-1 { the H shall go }";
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
            ("requirement A { oops }\nimport b", "oops"),
            ("requirement A the H\nimport b", "the"),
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
        let src = "requirement A-1 { the H shall go }\nimport aa\nrequirement A-2 { oops }";
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["import aa", "oops"]);
    }

    /// The plan's ontology example, which uses every definition kind.
    const ONTOLOGY: &str = r#"import devices
enum Message = Reading | Error
#[description = "Wall-mounted controller"]
object Thermostat {
  health: Health
  mode = Idle | Heating
  const market = EU | US
  const tier: Tier
  #[description = "the power switch"]
  heat()
  log(Message)
  on reading()
  has display?: Display
  has panel: Panel
  has items: Item[]
  allowed: User[]
}
object Display {}
#[description = "a file or a folder"]
union Item = Folder | File
"#;

    fn names(spec: &Spec) -> Vec<(&'static str, &str)> {
        spec.definitions
            .iter()
            .map(|d| (d.kind(), d.name().text.as_str()))
            .collect()
    }

    /// Each property of `object` as its name and what it is.
    fn properties(object: &Object) -> Vec<(&str, String)> {
        object
            .properties
            .iter()
            .map(|p| {
                let kind = match &p.kind {
                    PropertyKind::Values(values) => {
                        let values: Vec<&str> = values.iter().map(|v| v.text.as_str()).collect();
                        format!("= {}", values.join(" | "))
                    }
                    PropertyKind::Typed(t) => format!(": {}", t.text),
                    PropertyKind::Component { object, optional } => {
                        format!("has{}: {}", if *optional { "?" } else { "" }, object.text)
                    }
                    PropertyKind::Action(argument) => {
                        format!("({})", argument.as_ref().map_or("", |a| a.text.as_str()))
                    }
                    PropertyKind::Event => "on".to_string(),
                    PropertyKind::List { element, owning } => {
                        format!("{}: {}[]", if *owning { "has" } else { "" }, element.text)
                    }
                };
                let kind = if p.constant {
                    format!("const {kind}")
                } else {
                    kind
                };
                (p.name.text.as_str(), kind)
            })
            .collect()
    }

    fn object(spec: &Spec, i: usize) -> &Object {
        match &spec.definitions[i] {
            Definition::Object(object) => object,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn parses_objects_and_enums() {
        let src = ONTOLOGY;
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        assert_eq!(
            names(&spec),
            [
                ("enum", "Message"),
                ("object", "Thermostat"),
                ("object", "Display"),
                ("union", "Item"),
            ]
        );
        assert_eq!(modules(&spec), ["devices"]);
        let thermostat = object(&spec, 1);
        assert_eq!(
            properties(thermostat),
            [
                ("health", ": Health".to_string()),
                ("mode", "= Idle | Heating".to_string()),
                ("market", "const = EU | US".to_string()),
                ("tier", "const : Tier".to_string()),
                ("heat", "()".to_string()),
                ("log", "(Message)".to_string()),
                ("reading", "on".to_string()),
                ("display", "has?: Display".to_string()),
                ("panel", "has: Panel".to_string()),
                ("items", "has: Item[]".to_string()),
                ("allowed", ": User[]".to_string()),
            ]
        );
        let Definition::Union(item) = &spec.definitions[3] else {
            panic!();
        };
        let alternatives: Vec<&str> = item.alternatives.iter().map(|a| a.text.as_str()).collect();
        assert_eq!(alternatives, ["Folder", "File"]);
        assert_eq!(
            item.description.as_ref().unwrap().text,
            "a file or a folder"
        );
        assert_eq!(&src[item.span.clone()], "union Item = Folder | File");
        // A list is never optional, and alternatives take `|`, as values do.
        let other = "object D {\n  has items?: F[]\n}\nunion U = A, B";
        let (parsed, found) = parse(other);
        assert_eq!(parsed.definitions.len(), 2);
        let shown: Vec<(&str, &str, &str)> = found
            .iter()
            .map(|d| (d.message.as_str(), &other[d.span.clone()], d.label.as_str()))
            .collect();
        assert_eq!(
            shown,
            [
                (
                    "a list may be empty, so it is never optional",
                    "?",
                    "remove `?`"
                ),
                ("alternatives are separated by `|`", ",", "write `|`"),
            ]
        );
        let at = |span: &Span| &src[span.clone()];
        assert_eq!(
            thermostat.description.as_ref().unwrap().text,
            "Wall-mounted controller"
        );
        assert!(at(&thermostat.span).starts_with("object Thermostat {"));
        assert!(at(&thermostat.span).ends_with('}'));
        let heat = &thermostat.properties[4];
        assert_eq!(heat.description.as_ref().unwrap().text, "the power switch");
        assert_eq!(
            at(&heat.span),
            "#[description = \"the power switch\"]\n  heat()"
        );
        assert_eq!(at(&thermostat.properties[1].span), "mode = Idle | Heating");
        let Definition::Enum(message) = &spec.definitions[0] else {
            panic!();
        };
        let values: Vec<_> = message.values.iter().map(|v| at(&v.span)).collect();
        assert_eq!(values, ["Reading", "Error"]);
        assert_eq!(at(&message.span), "enum Message = Reading | Error");
        assert_eq!(object(&spec, 2).properties, []);
    }

    #[test]
    fn a_refinement_adds_kinds_to_a_value_and_no_name() {
        let src = "enum Message = Reading | Error\n\
                   #[description = \"faults\"]\n\
                   enum Message.Error = SensorError | PowerError\n\
                   enum Message.Bad = A, B";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), [","]);
        assert_eq!(names(&spec), [("enum", "Message")]);
        let at = |t: &Text| &src[t.span.clone()];
        let shown: Vec<(&str, &str, Vec<&str>)> = spec
            .refinements
            .iter()
            .map(|r| {
                (
                    at(&r.enumeration),
                    at(&r.value),
                    r.values.iter().map(at).collect(),
                )
            })
            .collect();
        assert_eq!(
            shown,
            [
                ("Message", "Error", Vec::from(["SensorError", "PowerError"])),
                ("Message", "Bad", Vec::from(["A", "B"])),
            ]
        );
        let first = &spec.refinements[0];
        assert_eq!(first.description.as_ref().unwrap().text, "faults");
        assert_eq!(
            &src[first.span.clone()],
            "enum Message.Error = SensorError | PowerError"
        );
        // A refinement counts as a definition for a later import.
        let (_, diagnostics) = parse("enum M.E = A\nimport x");
        assert_eq!(diagnostics[0].label, "move this above the first definition");
        let (_, diagnostics) = parse("enum M. = A");
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    }

    /// A reference as written, with its reach, such as `each child Item
    /// of Folder`, and the spans of its quantifier and relation.
    fn reached(src: &str, name: &Text, reach: &Reach) -> (String, Vec<String>) {
        let mut words = Vec::new();
        let mut spans = Vec::new();
        if let Some((quantifier, span)) = &reach.quantifier {
            words.push(quantifier.word().to_string());
            spans.push(src[span.clone()].to_string());
        }
        if let Some(scope) = &reach.scope {
            words.push(scope.relation.word().to_string());
            spans.push(src[scope.span.clone()].to_string());
        }
        words.push(name.text.clone());
        if let Some(scope) = &reach.scope {
            words.push(format!("of {}", scope.of.text));
            spans.push(src[scope.of.span.clone()].to_string());
        }
        (words.join(" "), spans)
    }

    #[test]
    fn a_reference_may_reach_instances_by_quantifier_and_scope() {
        let src = "requirement A { while each ancestor Folder of the Folder is Writable \
                   when unlock the Folder shall be Writable }\n\
                   invariant B { while Folder is ReadOnly each child Item of the Folder shall be ReadOnly }\n\
                   requirement C { while some Car is Idle and the parent Folder of File is Open \
                   when save one archived File of Drive shall backup }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        let shown: Vec<Vec<(String, Vec<String>)>> = spec
            .requirements
            .iter()
            .map(|r| {
                let states = r.states.iter().map(|c| reached(src, &c.subject, &c.reach));
                states.chain([reached(src, &r.system, &r.reach)]).collect()
            })
            .collect();
        let line = |text: &str, spans: &[&str]| -> (String, Vec<String>) {
            (
                text.to_string(),
                spans.iter().map(|s| s.to_string()).collect(),
            )
        };
        assert_eq!(
            shown,
            [
                Vec::from([
                    line(
                        "each ancestor Folder of Folder",
                        &["each", "ancestor", "Folder"]
                    ),
                    line("Folder", &[]),
                ]),
                Vec::from([
                    line("Folder", &[]),
                    line("each child Item of Folder", &["each", "child", "Folder"]),
                ]),
                Vec::from([
                    line("some Car", &["some"]),
                    line("parent Folder of File", &["parent", "File"]),
                    line("one archived File of Drive", &["one", "archived", "Drive"]),
                ]),
            ]
        );
        // Two names with no `of` are a typo in one name, reported at the
        // second, as if no list could be named there. The requirement is
        // kept, read without the second name, as a timing's is.
        for (src, label) in [
            (
                "requirement A { while T Foo is X the T shall x }",
                "expected `is`",
            ),
            ("requirement A { the T Foo shall x }", "expected `shall`"),
        ] {
            let (spec, found) = parse(src);
            assert_eq!(spec.requirements[0].system.text, "T", "{src}");
            assert_eq!(flagged(src, &found), ["Foo"], "{src}");
            assert_eq!(found[0].message, "unexpected `Foo`", "{src}");
            assert_eq!(found[0].label, label, "{src}");
        }
        // A response still starts with `the` or a quantifier, and a scope
        // with `of`.
        for (src, at) in [
            ("requirement A { when e Folder shall x }", "Folder"),
            ("requirement A { when e each child Item shall x }", "shall"),
        ] {
            assert_eq!(flagged(src, &broken(src)), [at], "{src}");
        }
    }

    #[test]
    fn and_value_shares_the_subject_before_it() {
        let src = "requirement A { while the T is On and Idle and Door is Open and Shut \
                   when e the T shall x }";
        let req = one(src);
        let states: Vec<(&str, usize, &str)> = req
            .states
            .iter()
            .map(|s| (at(src, &s.subject), s.subject.span.start, at(src, &s.value)))
            .collect();
        let t = src.find("T is").unwrap();
        let door = src.find("Door").unwrap();
        assert_eq!(
            states,
            [
                ("T", t, "On"),
                ("T", t, "Idle"),
                ("Door", door, "Open"),
                ("Door", door, "Shut")
            ]
        );
        // After a membership, the value is the member's own state.
        let src = "requirement A { while the User is in allowed of the Door and Active \
                   when e the Door shall x }";
        let req = one(src);
        let shared = &req.states[1];
        assert_eq!(
            (
                at(src, &shared.subject),
                at(src, &shared.value),
                &shared.membership
            ),
            ("User", "Active", &None)
        );
        // `and not in` shares the subject of a membership too.
        let src = "requirement A { while the User is in allowed of the Door \
                   and not in denied of Site when e the Door shall x }";
        let shared = &one(src).states[1];
        assert_eq!(
            (
                at(src, &shared.subject),
                at(src, &shared.value),
                shared
                    .membership
                    .as_ref()
                    .map(|m| (m.negated, at(src, &m.of)))
            ),
            ("User", "denied", Some((true, "Site")))
        );
        // A timing after a shared value is reported as after any state.
        let src = "requirement A { while T is On and Idle for 5 s when e the T shall x }";
        let (spec, found) = parse(src);
        assert_eq!(spec.requirements[0].states.len(), 2);
        assert_eq!(flagged(src, &found), ["for 5 s"]);
        // A quantifier or a scope reaches each instance on its own, so the
        // subject must be repeated.
        for (src, message, label) in [
            (
                "requirement A { while some Car is Idle and Busy when e the T shall x }",
                "`and Busy` would not mean the same `Car`",
                "repeat the subject: `and some Car is Busy`",
            ),
            (
                "requirement A { while each child Car of the Bank is Idle and Busy \
                 when e the T shall x }",
                "`and Busy` would not mean the same `Car`",
                "repeat the subject: `and each child Car of the Bank is Busy`",
            ),
            (
                "requirement A { while the parent Car of the Car is Idle and Busy \
                 when e the T shall x }",
                "`and Busy` would not mean the same `Car`",
                "repeat the subject: `and the parent Car of the Car is Busy`",
            ),
            (
                "requirement A { while some Car is Idle and not in Busy of the Bank \
                 when e the T shall x }",
                "`and not in Busy of the Bank` would not mean the same `Car`",
                "repeat the subject: `and some Car is not in Busy of the Bank`",
            ),
        ] {
            let found = broken(src);
            assert_eq!(flagged(src, &found), ["Busy"], "{src}");
            assert_eq!(
                (found[0].message.as_str(), found[0].label.as_str()),
                (message, label)
            );
        }
    }

    #[test]
    fn the_before_a_value_says_to_remove_it() {
        // Each place only a value may stand, with the value `the` stands
        // before; the subject's own `the` is fine.
        for (src, value) in [
            (
                "requirement A { while the T is the On when e the T shall x }",
                "On",
            ),
            (
                "requirement A { while the T is On and the Idle when e the T shall x }",
                "Idle",
            ),
            (
                "requirement A { where the T is the EU when e the T shall x }",
                "EU",
            ),
            (
                "invariant A { while the T is On the T shall be the Idle }",
                "Idle",
            ),
        ] {
            let found = broken(src);
            let at = src.find(&format!("the {value}")).unwrap();
            let got: Vec<(&str, &str, usize)> = found
                .iter()
                .map(|d| (d.message.as_str(), d.label.as_str(), d.span.start))
                .collect();
            let message = format!("`{value}` is a value, which takes no `the`");
            assert_eq!(got, [(message.as_str(), "remove `the`", at)], "{src}");
        }
    }

    #[test]
    fn a_quantifier_before_a_trigger_argument_is_kept_for_the_check() {
        let src = "requirement A { when D.send some Car, the Car shall x }";
        let req = one(src);
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        let some = src.find("some").unwrap();
        assert_eq!(
            (
                event.argument.as_ref().map(|a| at(src, a)),
                event.quantifier.clone()
            ),
            (Some("Car"), Some((Quantifier::Some, some..some + 4)))
        );
        // A quantifier, then a name and `shall` or a second name, starts
        // the response instead.
        for (src, subject) in [
            ("requirement A { when e some Car shall x }", "Car"),
            (
                "requirement A { when e each cars Car of the D shall x }",
                "Car",
            ),
        ] {
            let req = one(src);
            let Some(Trigger::When(event)) = &req.trigger else {
                panic!("{:?}", req.trigger);
            };
            assert_eq!(
                (&event.argument, &event.quantifier, at(src, &req.system)),
                (&None, &None, subject),
                "{src}"
            );
            assert!(req.reach.quantifier.is_some(), "{src}");
        }
    }

    #[test]
    fn a_comma_may_follow_each_clause_and_stand_before_then() {
        let src = "requirement A { where Display, while the T is On and T is Idle, when e, \
                   the T shall x }";
        let req = one(src);
        let components: Vec<&str> = req.components.iter().map(|f| at(src, f)).collect();
        let states: Vec<&str> = req.states.iter().map(|s| at(src, &s.value)).collect();
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!(
            (
                components,
                states,
                at(src, &event.name),
                at(src, &req.system)
            ),
            (Vec::from(["Display"]), Vec::from(["On", "Idle"]), "e", "T")
        );
        for src in [
            "requirement A { if e, then the T shall x }",
            "requirement A { if e then, the T shall x }",
            "requirement A { if e, then, the T shall x }",
        ] {
            assert!(matches!(one(src).trigger, Some(Trigger::If(_))), "{src}");
        }
        // A comma does not stand in for `then`.
        let src = "requirement A { if e, the T shall x }";
        let found = broken(src);
        assert_eq!(flagged(src, &found), ["e"]);
        assert_eq!(found[0].message, "`if` needs `then` after its event");
        // A timing before a comma is reported, and keeps the requirement.
        let src = "requirement A { when e within 1 s, the T shall x }";
        let (spec, found) = parse(src);
        assert_eq!(spec.requirements.len(), 1);
        assert_eq!(flagged(src, &found), ["within 1 s"]);
        // One comma at a time, and none in place of a clause, and the
        // labels do not suggest one.
        for (src, at) in [
            ("requirement A { when e,, the T shall x }", ","),
            ("requirement A { , when e the T shall x }", ","),
            // `the T` before a comma is the trigger's argument.
            ("requirement A { when e the T, shall x }", "shall"),
        ] {
            let found = broken(src);
            assert_eq!(flagged(src, &found), [at], "{src}");
            assert!(!found[0].label.contains("`,`"), "{found:?}");
        }
    }

    #[test]
    fn a_reads_as_some_in_a_condition_and_one_in_a_response() {
        let src = "requirement A { while a Car is Idle when Bank.send a Car \
                   a Car shall send an Car }";
        let req = one(src);
        let spans: Vec<Span> = src.match_indices(" a").map(|(i, _)| i + 1..i + 2).collect();
        let reach = &req.states[0].reach;
        assert_eq!(
            (reach.quantifier.clone(), reach.article.clone()),
            (
                Some((Quantifier::Some, spans[0].clone())),
                Some((Article::A, spans[0].clone()))
            )
        );
        assert_eq!(reach.quantifier_word(), Some("a"));
        // The trigger's argument keeps `a` with no quantifier, for the
        // check to report, and the response's subject reads it as `one`.
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!(event.article, Some((Article::A, spans[1].clone())));
        assert_eq!(
            (req.reach.quantifier.clone(), req.reach.quantifier_word()),
            (Some((Quantifier::One, spans[2].clone())), Some("a"))
        );
        let Response::Action { object, .. } = &req.response else {
            panic!("{:?}", req.response);
        };
        let object = object.as_ref().unwrap();
        let an = src.find("an Car").unwrap()..src.find("an Car").unwrap() + 2;
        assert_eq!(
            (object.quantifier.clone(), object.quantifier_word()),
            (Some((Quantifier::One, an)), Some("an"))
        );
        // A state holds one value, so `shall be a` reads as `some`, and an
        // `add` member as `one`, which the check reports.
        let src = "requirement A { when e the T shall be a Faulted }";
        let Response::State(value) = &one(src).response else {
            panic!("{src}");
        };
        assert_eq!(
            value.quantifier.as_ref().map(|q| q.0),
            Some(Quantifier::Some)
        );
        let src = "requirement A { when e the Door shall add a User to allowed }";
        let Response::Member { member, .. } = &one(src).response else {
            panic!("{src}");
        };
        assert_eq!(
            member.quantifier.as_ref().map(|q| q.0),
            Some(Quantifier::One)
        );
        // `where` names an optional object, which `a` cannot.
        let src = "requirement A { where a Display the T shall x }";
        let found = broken(src);
        assert_eq!(flagged(src, &found), ["a"]);
        assert_eq!(
            found[0].message,
            "expected a name, found the reserved word `a`"
        );
    }

    #[test]
    fn the_may_stand_before_any_object() {
        let src = "requirement A { where the Display and the T is EU \
                   when Dispatcher.send the Car the T shall send the Car }";
        let req = one(src);
        let components: Vec<&str> = req.components.iter().map(|f| at(src, f)).collect();
        assert_eq!(components, ["Display"]);
        let configured: Vec<(&str, &str)> = req
            .configured
            .iter()
            .map(|s| (at(src, &s.subject), at(src, &s.value)))
            .collect();
        assert_eq!(configured, [("T", "EU")]);
        // Each `the` is kept with its span, the trigger's and the response's.
        let the = |n: usize| {
            let start = src.match_indices("the Car").nth(n).unwrap().0;
            Some((Article::The, start..start + 3))
        };
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        let argument = event.argument.as_ref().map(|a| at(src, a));
        assert_eq!((argument, event.article.clone()), (Some("Car"), the(0)));
        let Response::Action { object, .. } = &req.response else {
            panic!("{:?}", req.response);
        };
        let object = object.as_ref().unwrap();
        assert_eq!(
            (
                at(src, &object.name),
                object.article.clone(),
                &object.quantifier
            ),
            ("Car", the(1), &None)
        );
        // `the` and two names after a trigger start the response too, so a
        // list scope parses and a two-word subject asks for `shall`.
        let src = "requirement A { when e the cars Car of the D shall be X }";
        let req = one(src);
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!((&event.argument, &event.article), (&None, &None));
        let scope = req.reach.scope.as_ref().unwrap();
        assert_eq!(
            (
                at(src, &req.system),
                scope.relation.word(),
                at(src, &scope.of)
            ),
            ("Car", "cars", "D")
        );
        let src = "requirement A { when e the Big Car shall be X }";
        let found = parse(src).1;
        assert_eq!(flagged(src, &found), ["Car"]);
        assert_eq!(found[0].label, "expected `shall`");
        // `the Name shall` after a trigger starts the response, as a bare
        // name followed by `shall` does.
        let src = "requirement A { when reading the T shall not send the Car }";
        let req = one(src);
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!((&event.argument, &event.article), (&None, &None));
        assert!(req.negated);
        assert_eq!(at(src, &req.system), "T");
        let src = "requirement A { when grant the Door shall add the User to allowed }";
        let Response::Member { member, .. } = &one(src).response else {
            panic!("{src}");
        };
        let start = src.find("the User").unwrap();
        assert_eq!(member.article, Some((Article::The, start..start + 3)));
        // A state is a value, never a thing.
        let src = "requirement A { when e the T shall be the Idle }";
        assert_eq!(flagged(src, &broken(src)), ["the"]);
    }

    #[test]
    fn membership_reads_and_sets_a_reference_list() {
        let src = "invariant A { while the User is in denied of the Door and User is not in \
                   allowed of Door the Door shall remove each User from allowed }";
        let req = one(src);
        let states: Vec<(&str, &str, bool, &str)> = req
            .states
            .iter()
            .map(|c| {
                let m = c.membership.as_ref().unwrap();
                (
                    at(src, &c.subject),
                    at(src, &c.value),
                    m.negated,
                    at(src, &m.of),
                )
            })
            .collect();
        assert_eq!(
            states,
            [
                ("User", "denied", false, "Door"),
                ("User", "allowed", true, "Door")
            ]
        );
        let Response::Member {
            add,
            verb,
            member,
            list,
        } = &req.response
        else {
            panic!("{:?}", req.response);
        };
        assert_eq!(
            (
                *add,
                &src[verb.clone()],
                at(src, &member.name),
                at(src, list)
            ),
            (false, "remove", "User", "allowed")
        );
        assert_eq!(
            member.quantifier.as_ref().map(|(q, _)| *q),
            Some(Quantifier::Each)
        );
        // A `while` reads a value, so `not` must start `not in`.
        let src = "requirement A { while T is not Heating when e the T shall x }";
        let found = broken(src);
        assert_eq!(&src[found[0].span.clone()], "Heating");
        assert_eq!(found[0].label, "expected `in`", "{found:?}");
        let src = "requirement A { when grant the Door shall add the User to allowed }";
        let Response::Member { add, member, .. } = &one(src).response else {
            panic!("{src}");
        };
        assert_eq!((*add, member.quantifier.clone()), (true, None));
        // `its` may stand before the list, which is always the subject's.
        for (src, verb) in [
            (
                "requirement A { when grant the Door shall add the User to its allowed }",
                true,
            ),
            (
                "requirement A { when ban the Door shall remove the User from its allowed }",
                false,
            ),
        ] {
            let Response::Member { add, list, .. } = &one(src).response else {
                panic!("{src}");
            };
            assert_eq!((*add, at(src, list)), (verb, "allowed"));
        }
        // Anywhere else, `its` is a reserved word.
        let src = "requirement A { while the User is in its allowed of the Door \
                   when e the Door shall x }";
        let found = broken(src);
        assert_eq!(flagged(src, &found), ["its"]);
        assert_eq!(
            found[0].message,
            "expected a name, found the reserved word `its`"
        );
        // `the` may be left out, as before a state's subject.
        let src = "requirement A { when grant the Door shall remove User from allowed }";
        let Response::Member { add, member, .. } = &one(src).response else {
            panic!("{src}");
        };
        assert_eq!((*add, at(src, &member.name)), (false, "User"));
        // `shall not add` is reported, with the other verb, at `not add`.
        for (src, label) in [
            (
                "requirement A { when e the Door shall not add the User to allowed }",
                "write `shall remove`, which says the member is not in it",
            ),
            (
                "requirement A { when e the Door shall not remove the User from allowed }",
                "write `shall add`, which says the member is in it",
            ),
        ] {
            let found = broken(src);
            assert_eq!(found.len(), 1, "{found:?}");
            assert!(src[found[0].span.clone()].starts_with("not "), "{src}");
            assert_eq!(found[0].label, label);
        }
    }

    #[test]
    fn a_response_value_may_take_a_quantifier() {
        let quantified = |src: &str| {
            let req = one(src);
            let value = match &req.response {
                Response::State(value) => value,
                Response::Action { object, .. } => object.as_ref().unwrap(),
                Response::Member { member, .. } => member,
            };
            let (word, span) = value.quantifier.clone().unwrap();
            (word.word(), src[span].to_string(), value.name.text.clone())
        };
        assert_eq!(
            quantified("requirement A { when E the T shall show some Error }"),
            ("some", "some".to_string(), "Error".to_string())
        );
        assert_eq!(
            quantified("requirement A { when E the T shall show each Error }"),
            ("each", "each".to_string(), "Error".to_string())
        );
        assert_eq!(
            quantified("requirement A { when E the T shall be one Faulted }"),
            ("one", "one".to_string(), "Faulted".to_string())
        );
        // A quantifier needs a value after it.
        let (_, diagnostics) = parse("requirement A { when E the T shall show some }");
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    }

    #[test]
    fn a_spec_file_names_its_subject_and_objects() {
        let src = "import t\nsubject Display\nobject Thermostat\n\
                   requirement A { when Thermostat.reading the Display shall show Reading }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        let texts = |names: &[Text]| names.iter().map(|n| n.text.clone()).collect::<Vec<_>>();
        assert_eq!(texts(&spec.subjects), ["Display"]);
        assert_eq!(texts(&spec.named), ["Thermostat"]);
        let event = spec.requirements[0]
            .trigger
            .as_ref()
            .unwrap()
            .event()
            .clone();
        assert_eq!(&src[event.owner.unwrap().span], "Thermostat");
        assert_eq!(&src[event.name.span], "reading");
        let event = one("requirement A { when reading the D shall x }")
            .trigger
            .unwrap();
        assert_eq!(
            (
                event.event().owner.clone(),
                event.event().name.text.as_str()
            ),
            (None, "reading")
        );
    }

    #[test]
    fn flags_shape_mistakes_and_keeps_the_property() {
        for (src, at, message) in [
            (
                "object A { h?: Health }",
                "?",
                "only a component can be optional",
            ),
            (
                "object A { on tick(Reading) }",
                "Reading",
                "an event takes no argument",
            ),
            (
                "object A { log(M, N) }",
                ", N",
                "an action takes at most one argument",
            ),
            ("object A { m = X, Y }", ",", "values are separated by `|`"),
            ("enum E = X, Y", ",", "values are separated by `|`"),
            (
                "object A { input m = X | Y }",
                "input",
                "entail has no input states",
            ),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            assert_eq!(diagnostics[0].message, message, "{src}");
            assert_eq!(spec.definitions.len(), 1, "{src}");
        }
        let (_, diagnostics) = parse("object A { input m = X }");
        assert_eq!(
            diagnostics[0].label,
            "remove `input`; to record a change the system does not make, add an `on` event \
             and a requirement that sets the state when it occurs"
        );
        let (_, diagnostics) = parse("object A { #[note = \"x\"] m = X }");
        assert_eq!(diagnostics[0].label, "expected `description`");
    }

    #[test]
    fn only_a_state_group_can_be_const() {
        let src = "object T {\n  const heat()\n  const has d: D\n  const on e()\n  const m = A }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["const", "const", "const"]);
        assert!(diagnostics.iter().all(
            |d| d.message == "only a state group can be `const`" && d.label == "remove `const`"
        ));
        let constant: Vec<bool> = object(&spec, 0)
            .properties
            .iter()
            .map(|p| p.constant)
            .collect();
        assert_eq!(constant, [true, true, true, true]);
    }

    #[test]
    fn a_broken_property_costs_one_diagnostic() {
        for (src, at) in [
            ("object A { m = | X\n  n = Y\n  heat()\n}", "|"),
            ("object A { mode Idle\n  n: Health\n}", "Idle"),
            ("object A { has : B\n  on tick()\n}", ":"),
            (
                "object A { m = X 5 7\n  #[description = \"d\"] n = Y\n}",
                "5",
            ),
            ("object A { log(\n  heat()\n}", "("),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            let props = properties(object(&spec, 0));
            assert!(!props.is_empty(), "{src}");
        }
        let src = "object A { m = | X\n  n = Y\n  heat()\n}";
        let spec = parse(src).0;
        let kept: Vec<&str> = properties(object(&spec, 0))
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        assert_eq!(kept, ["n", "heat"]);
    }

    #[test]
    fn an_unclosed_block_does_not_swallow_the_next_item() {
        let unclosed = ("this block is not closed", "{");
        let dangling = ("this attribute describes nothing", "#[note = \"n\"]");
        for (src, expected) in [
            (
                "object A { m = X\nrequirement R { the A shall x }",
                alloc::vec![unclosed],
            ),
            // The block reads the attribute as one of its own, which then
            // describes nothing, so it is reported where it stands.
            (
                "object A { m = X\n#[note = \"n\"] requirement R { the A shall x }",
                alloc::vec![unclosed, dangling],
            ),
            (
                "object A { m = X\nenum E = X\nrequirement R { the A shall x }",
                alloc::vec![unclosed],
            ),
            ("object A { m = X", alloc::vec![unclosed]),
        ] {
            let (spec, diagnostics) = parse(src);
            if src.contains("requirement") {
                assert_eq!(ids(&spec), ["R"], "{src}");
            }
            let shown: Vec<(&str, &str)> = diagnostics
                .iter()
                .map(|d| (d.message.as_str(), &src[d.span.clone()]))
                .collect();
            assert_eq!(shown, expected, "{src}");
            // The object keeps the properties it parsed.
            assert_eq!(
                properties(object(&spec, 0)),
                [("m", "= X".to_string())],
                "{src}"
            );
        }
        let (_, diagnostics) = parse("object A {");
        assert_eq!(diagnostics[0].label, "add `}` after its last property");
    }

    #[test]
    fn an_attribute_with_nothing_after_it_in_a_block_is_reported_there() {
        for src in [
            "object C { has b?: B\n#[description = \"dangling\"] }",
            "object C { has b?: B\n#[description = \"dangling\"]",
        ] {
            let (spec, diagnostics) = parse(src);
            let shown: Vec<(&str, &str, &str)> = diagnostics
                .iter()
                .map(|d| (d.message.as_str(), &src[d.span.clone()], d.label.as_str()))
                .collect();
            let dangling = (
                "this attribute describes nothing",
                "#[description = \"dangling\"]",
                "add a property after it, or remove it",
            );
            assert!(shown.contains(&dangling), "{src}: {shown:?}");
            assert_eq!(object(&spec, 0).properties.len(), 1, "{src}");
        }
        // A broken attribute key is attribute content, not a property.
        let src = "object C { #[descripton \"x\", note = \"y\"] m = A }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(object(&spec, 0).properties.len(), 1);
    }

    #[test]
    fn a_broken_item_takes_its_attributes_and_counts_as_the_first_item() {
        for (src, first) in [
            ("#[description = \"d\"]\nobject ?\nimport m", "definition"),
            ("#[description = \"d\"]\nenum E ?\nimport m", "definition"),
            ("#[description = \"d\"]\nsubject ?\nimport m", "subject"),
        ] {
            let (_, diagnostics) = parse(src);
            let messages: Vec<(&str, &str)> = diagnostics
                .iter()
                .map(|d| (d.message.as_str(), d.label.as_str()))
                .collect();
            let late = (
                "imports must come first in a file",
                &*format!("move this above the first {first}"),
            );
            assert!(messages.contains(&late), "{src}: {messages:?}");
            assert!(
                !messages
                    .iter()
                    .any(|(m, _)| m.starts_with("this attribute")),
                "{src}: {messages:?}"
            );
        }
    }

    #[test]
    fn a_reserved_word_cannot_name_a_definition() {
        for (src, at, label) in [
            ("object when {}", "when", "expected object name"),
            ("enum is = A", "is", "expected enum name"),
            ("enum E = the", "the", "expected value name"),
            ("subject of", "of", "expected subject name"),
            ("object A { has to: B }", "to", "expected property name"),
        ] {
            let (_, diagnostics) = parse(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src:?}");
            let message = format!("expected a name, found the reserved word `{at}`");
            assert_eq!(diagnostics[0].message, message, "{src:?}");
            assert_eq!(diagnostics[0].label, label, "{src:?}");
        }
    }

    #[test]
    fn a_broken_definition_does_not_swallow_the_next_item() {
        let src = "enum E =\nobject X {}\nsubject\nobject Y\nrequirement A-1 { the H shall y }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(names(&spec), [("object", "X")]);
        assert_eq!(spec.named.len(), 1);
        assert_eq!(ids(&spec), ["A-1"]);
        assert_eq!(flagged(src, &diagnostics), ["object", "object"]);
    }

    #[test]
    fn an_import_after_another_item_is_flagged() {
        for (src, label) in [
            (
                "object A {}\nrequirement R { the A shall x }\nimport b",
                "move this above the first definition",
            ),
            ("subject A\nimport b", "move this above the first subject"),
            ("object A\nimport b", "move this above the first object"),
            (
                "requirement R { the A }\nobject A {}\nimport b",
                "move this above the first requirement",
            ),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(modules(&spec), ["b"], "{src:?}");
            let last = diagnostics.last().unwrap();
            assert_eq!(&src[last.span.clone()], "import b", "{src:?}");
            assert_eq!(last.label, label, "{src:?}");
        }
    }
}
