//! The chumsky parser from tokens to a [`Spec`].

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use chumsky::error::RichPattern;
use chumsky::input::{Input, ValueInput};
use chumsky::prelude::*;
use logos::Logos;

use crate::ast::{
    Action, Class, Definition, Diagnostic, Import, Related, Requirement, Response, Span, Spec,
    StateCondition, StateGroup, Term, Text, Trigger,
};
use crate::lexer::{Keyword, Token};

// What the parser expects at each name. A keyword found where one of these
// is expected gets its own message, because a reserved word is a likely name.
const REQUIREMENT_ID: &str = "requirement ID";
const MODULE_NAME: &str = "module name";
const FEATURE_NAME: &str = "feature name";
const CLASS_NAME: &str = "class name";
const STATE_NAME: &str = "state name";
const EVENT_NAME: &str = "event name";
const SYSTEM_NAME: &str = "system name";
const ACTION_NAME: &str = "action name";
const OBJECT_NAME: &str = "object name";
// Names in definitions. An action's own label differs from the one in a
// requirement, so a note there is not taken for a missing action.
const NEW_ACTION_NAME: &str = "new action name";
const SUPERCLASS_NAME: &str = "superclass name";
const OBJECT_CLASS_NAME: &str = "object class name";
const GROUP_NAME: &str = "state group name";
const OWNER_NAME: &str = "owner class name";
const VALUE_NAME: &str = "state value name";
const ATTRIBUTE_KEY: &str = "attribute key";
const NAMES: [&str; 16] = [
    REQUIREMENT_ID,
    MODULE_NAME,
    FEATURE_NAME,
    CLASS_NAME,
    STATE_NAME,
    EVENT_NAME,
    SYSTEM_NAME,
    ACTION_NAME,
    OBJECT_NAME,
    NEW_ACTION_NAME,
    SUPERCLASS_NAME,
    OBJECT_CLASS_NAME,
    GROUP_NAME,
    OWNER_NAME,
    VALUE_NAME,
    ATTRIBUTE_KEY,
];
/// The attribute keys entail knows, in the order a label lists them.
const KEYS: [&str; 2] = ["description", "note"];
/// Stands for the four clause keywords, so a broken body does not list each.
const CONDITION: &str = "a `where`, `while`, `when`, or `if` clause";
/// The label of tokens that parse only so a diagnostic can name a mistake,
/// which a label must not suggest.
const UNLISTED: &str = "unlisted";
/// The `state` after `input`, whose diagnostic says what `input` is for.
const INPUT_STATE: &str = "`state` after `input`";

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
        definitions: Vec::new(),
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
            Item::Broken("requirement" | "invariant") => pending.clear(),
            Item::Requirement(_) => {}
            Item::Junk => misplaced(
                &mut pending,
                &mut diagnostics,
                "describes nothing",
                "add a requirement or invariant after it, or remove it",
            ),
            _ => misplaced(
                &mut pending,
                &mut diagnostics,
                "describes only a requirement or invariant",
                "move it above a requirement or invariant",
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
                let [description, note] = keys(core::mem::take(&mut pending), &mut diagnostics);
                spec.requirements
                    .extend(requirement(*draft, note, description, &mut diagnostics));
            }
            Item::Definition(definition, problems) => {
                first_item.get_or_insert("definition");
                diagnostics.extend(problems);
                spec.definitions.push(definition);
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
        "add a requirement or invariant after it, or remove it",
    );
    diagnostics.sort_by_key(|d| d.span.start);
    // Recovery can report one bad token from two parsers, such as a
    // keyword that ends a broken body and then starts no item. The sort is
    // stable, so the first, more specific diagnostic is kept.
    diagnostics.dedup_by_key(|d| d.span.start);
    (spec, diagnostics)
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

/// The value of each of [`KEYS`] in `attributes`, which describe one
/// item, reporting a key entail does not know and a key set twice.
fn keys(attributes: Vec<Attribute>, diagnostics: &mut Vec<Diagnostic>) -> [Option<Text>; 2] {
    let mut values: [Option<(Span, Text)>; 2] = [None, None];
    for (key, value) in attributes.into_iter().flat_map(|a| a.pairs) {
        let Some(slot) = KEYS.iter().position(|known| *known == key.text) else {
            diagnostics.push(problem(
                key.span,
                format!("unknown attribute key `{}`", key.text),
                "expected `description` or `note`".to_string(),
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
    Where(Vec<Text>),
    /// Each state, with any timing after it.
    While(Vec<(StateCondition, Option<RawTiming>)>),
    When(Text),
    /// The event, and whether `then` follows it.
    If(Text, bool),
}

impl Clause {
    /// The clause's keyword, and its place in the order the clauses must
    /// come in. `when` and `if` share a place: a requirement has only one.
    fn keyword(&self) -> (&'static str, u8) {
        match self {
            Self::Where(_) => ("where", 0),
            Self::While(_) => ("while", 1),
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
    let mut features = Vec::new();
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
            Clause::Where(names) => features = names,
            Clause::While(timed) => {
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
                        span: event.span.clone(),
                        related: Vec::new(),
                    });
                }
                trigger = Some(Trigger::If(event));
            }
        }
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
        features,
        states,
        trigger,
        system: draft.system,
        negated: draft.not.is_some(),
        response: draft.response,
        note,
        description,
        span: draft.span,
    })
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
fn item_starts<'src>() -> [Token<'src>; 10] {
    let [a, b, c, d, e, f, g, h, i] = Keyword::ITEM_STARTS.map(Token::Keyword);
    [Token::Hash, a, b, c, d, e, f, g, h, i]
}

/// The tokens that start an item, plus `}`.
fn item_starts_or_rbrace<'src>() -> [Token<'src>; 11] {
    let [a, b, c, d, e, f, g, h, i, j] = item_starts();
    [Token::RBrace, a, b, c, d, e, f, g, h, i, j]
}

/// Where a broken attribute's recovery stops: its `]`, a `}`, or an item.
fn attribute_stops<'src>() -> [Token<'src>; 12] {
    let [a, b, c, d, e, f, g, h, i, j, k] = item_starts_or_rbrace();
    [Token::RBracket, a, b, c, d, e, f, g, h, i, j, k]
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

    // `[the] Subject is Value`, with a slot for a timing such as `for d`
    // after it, so that `untimed` can report it.
    let state = just(keyword(Keyword::The))
        .or_not()
        .ignore_then(name.labelled(CLASS_NAME))
        .then_ignore(just(keyword(Keyword::Is)))
        .then(name.labelled(STATE_NAME))
        .then(time.labelled(UNLISTED).or_not())
        .map(|((subject, value), time)| (StateCondition { subject, value }, time));
    let and = just(keyword(Keyword::And));
    // Clauses parse in any order and number, so `requirement` can say what
    // is wrong with them rather than what token was expected.
    let condition = choice((
        at(Keyword::Where)
            .then(
                name.labelled(FEATURE_NAME)
                    .separated_by(and)
                    .at_least(1)
                    .collect(),
            )
            .map(|(keyword, features)| Condition {
                keyword,
                clause: Clause::Where(features),
            }),
        at(Keyword::While)
            .then(state.separated_by(and).at_least(1).collect())
            .map(|(keyword, states)| Condition {
                keyword,
                clause: Clause::While(states),
            }),
        at(Keyword::When)
            .then(name.labelled(EVENT_NAME))
            .map(|(keyword, event)| Condition {
                keyword,
                clause: Clause::When(event),
            }),
        at(Keyword::If)
            .then(name.labelled(EVENT_NAME))
            .then(just(keyword(Keyword::Then)).or_not())
            .map(|((keyword, event), then)| Condition {
                keyword,
                clause: Clause::If(event, then.is_some()),
            }),
    ))
    .labelled(CONDITION);
    // `the System shall not? action Object?`, or `be State` for the
    // action, then a timing, which `untimed` reports, and a note. Labels list only the action name
    // after `shall`, the form most requirements take.
    let response = just(keyword(Keyword::The))
        .ignore_then(name.labelled(SYSTEM_NAME))
        .then_ignore(just(keyword(Keyword::Shall)))
        .then(at(Keyword::Not).labelled(UNLISTED).or_not())
        .then(choice((
            just(keyword(Keyword::Be))
                .labelled(UNLISTED)
                .ignore_then(name.labelled(STATE_NAME))
                .map(Response::State),
            name.labelled(ACTION_NAME)
                .then(name.labelled(OBJECT_NAME).or_not())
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
    let lead = choice((condition.map(Ok), time.labelled(UNLISTED).map(Err)));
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
    .then(name.labelled(REQUIREMENT_ID))
    .then(body)
    .map_with(|((invariant, id), body), e| {
        let Some((lead, (((((system, not), response), time), stray), last))) = body else {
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
            not,
            response,
            times,
            stray,
            span: SimpleSpan::into_range(e.span()),
        })))
    });

    // `, Name` or `: Name` after the one name a slot allows, such as a
    // second object. It parses so that the definition can name the mistake
    // and still count.
    let extra_names = |what| {
        one_of([Token::Comma, Token::Colon])
            .labelled(UNLISTED)
            .then(name.labelled(what))
            .map_with(|_, e| SimpleSpan::into_range(e.span()))
            .repeated()
            .collect::<Vec<Span>>()
    };

    let class = just(keyword(Keyword::Class))
        .ignore_then(name.labelled(CLASS_NAME))
        .then(
            just(Token::Colon)
                .ignore_then(name.labelled(SUPERCLASS_NAME))
                .then(extra_names(SUPERCLASS_NAME))
                .or_not(),
        )
        .then(note.labelled("quoted note").or_not())
        .map_with(|((name, superclass), doc), e| {
            let (superclass, extra) = superclass.unzip();
            let problems = extra_problem(
                extra.unwrap_or_default(),
                "a class has at most one superclass",
            );
            Some(Item::Definition(
                Definition::Class(Class {
                    name,
                    superclass,
                    doc,
                    span: SimpleSpan::into_range(e.span()),
                }),
                problems,
            ))
        });

    let action = just(keyword(Keyword::Action))
        .ignore_then(name.labelled(NEW_ACTION_NAME))
        .then(
            name.labelled(OBJECT_CLASS_NAME)
                .then(extra_names(OBJECT_CLASS_NAME))
                .delimited_by(just(Token::LParen), just(Token::RParen))
                .or_not(),
        )
        .map_with(|(name, object), e| {
            let (object, extra) = object.unzip();
            let problems = extra_problem(
                extra.unwrap_or_default(),
                "an action takes at most one object",
            );
            Some(Item::Definition(
                Definition::Action(Action {
                    name,
                    object,
                    span: SimpleSpan::into_range(e.span()),
                }),
                problems,
            ))
        });

    // `|` separates values; `,` parses too, so its diagnostic can say so.
    let separator = just(Token::Bar)
        .to(None)
        .or(just(Token::Comma).map_with(|_, e| Some(SimpleSpan::into_range(e.span()))))
        .labelled("`|`");
    // After `input`, `state` is labelled apart from the item keywords, so
    // the diagnostic names it rather than "an item keyword". entail has no
    // input states, so `input state` parses only for its diagnostic.
    let input = at(Keyword::Input)
        .then_ignore(just(keyword(Keyword::State)).labelled(INPUT_STATE))
        .map(Some);
    let state_group = input
        .or(just(keyword(Keyword::State)).to(None))
        .then(name.labelled(GROUP_NAME))
        .then_ignore(just(keyword(Keyword::Of)))
        .then(name.labelled(OWNER_NAME))
        .then_ignore(just(Token::Equals))
        .then(name.labelled(VALUE_NAME))
        .then(
            separator
                .then(name.labelled(VALUE_NAME))
                .repeated()
                .collect::<Vec<_>>(),
        )
        .map_with(|((((input, name), owner), first), rest), e| {
            let mut values = Vec::from([first]);
            let mut problems = Vec::new();
            if let Some(span) = input {
                problems.push(problem(
                    span,
                    "entail has no input states".to_string(),
                    "remove `input`; to record a change the system does not make, \
                     add an event and a requirement that sets the state when it occurs"
                        .to_string(),
                ));
            }
            for (comma, value) in rest {
                if let Some(span) = comma {
                    problems.push(Diagnostic {
                        message: "state values are separated by `|`".to_string(),
                        label: "write `|`".to_string(),
                        span,
                        related: Vec::new(),
                    });
                }
                values.push(value);
            }
            Some(Item::Definition(
                Definition::State(StateGroup {
                    name,
                    owner,
                    values,
                    span: SimpleSpan::into_range(e.span()),
                }),
                problems,
            ))
        });

    let term = |word, what, wrap: fn(Term) -> Definition| {
        just(keyword(word))
            .ignore_then(name.labelled(what))
            .map_with(move |name, e| {
                let span = SimpleSpan::into_range(e.span());
                Some(Item::Definition(wrap(Term { name, span }), Vec::new()))
            })
    };
    let event = term(Keyword::Event, EVENT_NAME, Definition::Event);
    let feature = term(Keyword::Feature, FEATURE_NAME, Definition::Feature);

    // `#[key = "text", …]`. A broken one skips to its `]`, a `}`, or the
    // next item, so an unclosed `#[` cannot swallow what follows.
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
        .map_with(|pairs, e| {
            Some(Item::Attribute(Attribute {
                pairs,
                span: SimpleSpan::into_range(e.span()),
            }))
        })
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
        class,
        action,
        state_group,
        event,
        feature,
    ))
    // Anything else skips ahead to the next item.
    .recover_with(via_parser(
        any()
            .then(none_of(item_starts()).repeated())
            .map(|(first, ())| match first {
                Token::Keyword(Keyword::Requirement) => Some(Item::Broken("requirement")),
                Token::Keyword(Keyword::Invariant) => Some(Item::Broken("invariant")),
                Token::Keyword(
                    Keyword::Class
                    | Keyword::Action
                    | Keyword::State
                    | Keyword::Event
                    | Keyword::Feature
                    | Keyword::Input,
                ) => Some(Item::Broken("definition")),
                _ => Some(Item::Junk),
            }),
    ))
    .repeated()
    .collect::<Vec<_>>()
    .map(|items| items.into_iter().flatten().collect())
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
    if wants(INPUT_STATE) {
        return Diagnostic {
            message: "`input` marks only a state group".to_string(),
            label: "remove `input`".to_string(),
            span,
            related: Vec::new(),
        };
    }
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
        (action, object.as_ref())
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
            (req.features, req.states, req.trigger),
            (Vec::new(), Vec::new(), None)
        );
        assert!(src[req.span.clone()].starts_with("requirement THERM-001 {"));
        assert!(src[req.span.clone()].ends_with('}'));
    }

    #[test]
    fn the_object_and_the_note_are_optional() {
        let req = one("requirement A { the T shall shut-down }");
        let (name, object) = action(&req);
        assert_eq!(
            (name.text.as_str(), object, &req.note),
            ("shut-down", None, &None)
        );
        let src = "#[note = \"now\"] requirement A { the T shall shut-down }";
        let req = one(src);
        assert_eq!(action(&req).1, None);
        assert_eq!(req.note.unwrap().text, "now");
        assert!(!req.invariant);
    }

    #[test]
    fn parses_every_condition_in_the_canonical_order() {
        let src = "requirement A { where Display and Remote \
                   while the T is Heating and Door is Open \
                   when ReadingArrives the T shall log Reading }";
        let req = one(src);
        let features: Vec<&str> = req.features.iter().map(|f| at(src, f)).collect();
        assert_eq!(features, ["Display", "Remote"]);
        let states: Vec<(&str, &str)> = req
            .states
            .iter()
            .map(|s| (at(src, &s.subject), at(src, &s.value)))
            .collect();
        assert_eq!(states, [("T", "Heating"), ("Door", "Open")]);
        let Some(Trigger::When(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!(at(src, event), "ReadingArrives");

        let src = "requirement A { while Door is Open if SensorFault then the T shall shut-down }";
        let req = one(src);
        let Some(Trigger::If(event)) = &req.trigger else {
            panic!("{:?}", req.trigger);
        };
        assert_eq!(at(src, event), "SensorFault");
        assert_eq!(req.states.len(), 1);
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
                "#[note = \"x\"]\nimport a",
                "this attribute describes only a requirement or invariant",
            ),
            (
                "#[note = \"x\"]\nclass A",
                "this attribute describes only a requirement or invariant",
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
        let src = "requirement A { if SensorFault the T shall shut-down }";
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
        assert_eq!((at(src, value), req.negated), ("Off", false));
        let src = "invariant A { the T shall not be Open }";
        let req = one(src);
        assert!(req.negated && req.invariant);
        assert!(matches!(&req.response, Response::State(v) if v.text == "Open"));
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
            "expected `and` or a `where`, `while`, `when`, or `if` clause or `the`"
        );
    }

    #[test]
    fn reports_a_missing_shall_and_keeps_parsing() {
        let src = r#"
            requirement A-1 { the Heater "turn on" }
            requirement A-2 { the Heater shall turn-off }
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
            requirement A-1 { the Heater shall turn-on }
            stray words here
            requirement A-2 { the Heater shall turn-off }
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
        let src = r#"requirement A-1 { the Heater shall turn-on"#;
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
            "class X",
            "action x",
            "state S of X = A",
            "event X",
            "feature X",
            "input state S of X = A",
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
            assert_eq!(spec.imports.len() + spec.definitions.len(), 1, "{word}");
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
                "expected feature name",
            ),
            (
                "requirement A { while is is X the T shall x }",
                "is",
                "expected `the` or class name",
            ),
            (
                "requirement A { while T is not the T shall x }",
                "not",
                "expected state name",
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
                "expected system name",
            ),
            (
                "requirement A { the T shall or }",
                "or",
                "expected action name",
            ),
            (
                "requirement A { the T shall be or }",
                "or",
                "expected state name",
            ),
            (
                "requirement A { the T shall log the }",
                "the",
                "expected object name or `}`",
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
        let src = "import a\nrequirement A-1 { the H shall go }\nimport b\nimport c";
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
        let src = "requirement A-1 { the H shall go }\nimport a\nrequirement A-2 { oops }";
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["import a", "oops"]);
    }

    /// The plan's ontology example, which uses every definition kind.
    const ONTOLOGY: &str = r#"import devices
class Thermostat : Device "Wall-mounted controller"
class Reading
state Mode of Thermostat = Idle | Heating
state Power of Thermostat = On | Off
event ReadingArrives
feature Display
action log(Reading)
action shut-down
requirement T-1 { the Thermostat shall log Reading }
"#;

    fn names(spec: &Spec) -> Vec<(&'static str, &str)> {
        spec.definitions
            .iter()
            .map(|d| (d.kind(), d.name().text.as_str()))
            .collect()
    }

    #[test]
    fn parses_every_definition_kind() {
        let src = ONTOLOGY;
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        assert_eq!(
            names(&spec),
            [
                ("class", "Thermostat"),
                ("class", "Reading"),
                ("state group", "Mode"),
                ("state group", "Power"),
                ("event", "ReadingArrives"),
                ("feature", "Display"),
                ("action", "log"),
                ("action", "shut-down"),
            ]
        );
        assert_eq!(modules(&spec), ["devices"]);
        assert_eq!(ids(&spec), ["T-1"]);
        let at = |span: &Span| &src[span.clone()];
        let Definition::Class(thermostat) = &spec.definitions[0] else {
            panic!("{:?}", spec.definitions[0]);
        };
        assert_eq!(at(&thermostat.name.span), "Thermostat");
        let superclass = thermostat.superclass.as_ref().unwrap();
        assert_eq!(
            (superclass.text.as_str(), at(&superclass.span)),
            ("Device", "Device")
        );
        let doc = thermostat.doc.as_ref().unwrap();
        assert_eq!(doc.text, "Wall-mounted controller");
        assert_eq!(at(&doc.span), "\"Wall-mounted controller\"");
        assert_eq!(
            at(&thermostat.span),
            "class Thermostat : Device \"Wall-mounted controller\""
        );
        let Definition::Class(reading) = &spec.definitions[1] else {
            panic!("{:?}", spec.definitions[1]);
        };
        assert_eq!((&reading.superclass, &reading.doc), (&None, &None));
        assert_eq!(at(&reading.span), "class Reading");
        let Definition::State(mode) = &spec.definitions[2] else {
            panic!("{:?}", spec.definitions[2]);
        };
        assert_eq!(
            (mode.owner.text.as_str(), at(&mode.owner.span)),
            ("Thermostat", "Thermostat")
        );
        let values: Vec<_> = mode
            .values
            .iter()
            .map(|v| (v.text.as_str(), at(&v.span)))
            .collect();
        assert_eq!(values, [("Idle", "Idle"), ("Heating", "Heating")]);
        assert_eq!(at(&mode.span), "state Mode of Thermostat = Idle | Heating");
        let Definition::Event(event) = &spec.definitions[4] else {
            panic!("{:?}", spec.definitions[4]);
        };
        assert_eq!(at(&event.span), "event ReadingArrives");
        assert_eq!(at(&event.name.span), "ReadingArrives");
        let Definition::Feature(feature) = &spec.definitions[5] else {
            panic!("{:?}", spec.definitions[5]);
        };
        assert_eq!(at(&feature.span), "feature Display");
        let Definition::Action(log) = &spec.definitions[6] else {
            panic!("{:?}", spec.definitions[6]);
        };
        let object = log.object.as_ref().unwrap();
        assert_eq!(
            (object.text.as_str(), at(&object.span)),
            ("Reading", "Reading")
        );
        assert_eq!(at(&log.span), "action log(Reading)");
        let Definition::Action(shut_down) = &spec.definitions[7] else {
            panic!("{:?}", spec.definitions[7]);
        };
        assert_eq!(
            (at(&shut_down.span), &shut_down.object),
            ("action shut-down", &None)
        );
    }

    #[test]
    fn a_class_has_at_most_one_superclass_and_an_action_one_object() {
        // The definition is kept with its first name, so later checks
        // still see it.
        let class = "a class has at most one superclass";
        let action = "an action takes at most one object";
        for (src, kept, extra, message) in [
            ("class A : B, C : D", "B", ", C : D", class),
            ("class A : B: C \"n\"", "B", ": C", class),
            ("action log(A, B)", "A", ", B", action),
        ] {
            let (spec, diagnostics) = parse(src);
            let [definition] = spec.definitions.as_slice() else {
                panic!("{src:?}: {:?}", spec.definitions);
            };
            let first = match definition {
                Definition::Class(class) => class.superclass.as_ref(),
                Definition::Action(action) => action.object.as_ref(),
                other => panic!("{other:?}"),
            };
            assert_eq!(first.map(|t| t.text.as_str()), Some(kept), "{src:?}");
            assert_eq!(flagged(src, &diagnostics), [extra], "{src:?}");
            assert_eq!(diagnostics[0].message, message, "{src:?}");
            assert_eq!(diagnostics[0].label, "remove this", "{src:?}");
        }
    }

    #[test]
    fn state_values_separated_by_commas_are_kept_and_flagged() {
        let src = "state M of T = A, B | C, D";
        let (spec, diagnostics) = parse(src);
        let Some(Definition::State(group)) = spec.definitions.first() else {
            panic!("{:?}", spec.definitions);
        };
        let values: Vec<_> = group.values.iter().map(|v| v.text.as_str()).collect();
        assert_eq!(values, ["A", "B", "C", "D"]);
        assert_eq!(flagged(src, &diagnostics), [",", ","]);
        let commas: Vec<usize> = src.match_indices(',').map(|(i, _)| i).collect();
        let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        assert_eq!(starts, commas);
        assert_eq!(diagnostics[0].message, "state values are separated by `|`");
        assert_eq!(diagnostics[0].label, "write `|`");
    }

    #[test]
    fn an_input_state_is_an_error_that_keeps_its_group() {
        let src = "state M of T = A\ninput state H of T = Ok | Bad\nstate N of T = B";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["input"]);
        assert_eq!(diagnostics[0].message, "entail has no input states");
        assert_eq!(
            diagnostics[0].label,
            "remove `input`; to record a change the system does not make, add an event and a \
             requirement that sets the state when it occurs"
        );
        let groups: Vec<_> = spec
            .definitions
            .iter()
            .map(|d| match d {
                Definition::State(g) => (g.name.text.as_str(), &src[g.span.clone()]),
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(
            groups,
            [
                ("M", "state M of T = A"),
                ("H", "input state H of T = Ok | Bad"),
                ("N", "state N of T = B"),
            ]
        );
        // `input` marks only a state group. Recovery skips only the
        // `input`, so the event after it is still defined.
        // The `input` before a state group gets its own error.
        let src = "input event E\nevent F\ninput\nstate S of T = A";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["event", "input"]);
        assert_eq!(diagnostics[0].message, "`input` marks only a state group");
        assert_eq!(diagnostics[0].label, "remove `input`");
        // At the end of the file too.
        let (_, diagnostics) = parse("event F\ninput");
        assert_eq!(diagnostics[0].message, "`input` marks only a state group");
        assert_eq!(
            names(&spec),
            [("event", "E"), ("event", "F"), ("state group", "S")]
        );
    }

    #[test]
    fn a_reserved_word_cannot_name_a_definition() {
        for (src, at, label) in [
            ("event when", "when", "expected event name"),
            ("feature is", "is", "expected feature name"),
            ("state M of the = A", "the", "expected owner class name"),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(spec.definitions, [], "{src:?}");
            assert_eq!(flagged(src, &diagnostics), [at], "{src:?}");
            let message = format!("expected a name, found the reserved word `{at}`");
            assert_eq!(diagnostics[0].message, message, "{src:?}");
            assert_eq!(diagnostics[0].label, label, "{src:?}");
        }
    }

    #[test]
    fn a_broken_optional_part_keeps_the_definition_before_it() {
        // The name defines the term even when what follows it is wrong.
        for (src, at, label) in [
            ("class A : of", "of", "expected superclass name"),
            ("action A(for)", "for", "expected object class name"),
            ("action A(", "", "expected object class name"),
            (
                "state A of T = V | then",
                "then",
                "expected state value name",
            ),
        ] {
            let (spec, diagnostics) = parse(src);
            assert_eq!(spec.definitions.len(), 1, "{src:?}");
            assert_eq!(spec.definitions[0].name().text, "A", "{src:?}");
            assert_eq!(flagged(src, &diagnostics), [at], "{src:?}");
            assert_eq!(diagnostics[0].label, label, "{src:?}");
        }
    }

    #[test]
    fn an_item_keyword_after_a_definition_keyword_means_a_missing_name() {
        // The author left out the name, so the next item still parses.
        let src = "event\nclass X";
        let (spec, diagnostics) = parse(src);
        assert_eq!(names(&spec), [("class", "X")]);
        assert_eq!(flagged(src, &diagnostics), ["class"]);
        assert_eq!(
            diagnostics[0].message,
            "expected a name, found the reserved word `class`"
        );
        assert_eq!(diagnostics[0].label, "expected event name");
    }

    #[test]
    fn labels_list_what_could_come_next_without_every_item_keyword() {
        let item = "an item keyword such as `requirement`";
        for (src, at, label) in [
            (
                "class A B",
                "B",
                format!("expected `:` or quoted note or {item}"),
            ),
            (
                "class A : B X",
                "X",
                format!("expected quoted note or {item}"),
            ),
            ("state M of T = A B", "B", format!("expected `|` or {item}")),
            ("action log(A B)", "B", "expected `)`".to_string()),
            ("state M T = A", "T", "expected `of`".to_string()),
            ("state M of T A", "A", "expected `=`".to_string()),
            (
                "action log()",
                ")",
                "expected object class name".to_string(),
            ),
        ] {
            let (_, diagnostics) = parse(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src:?}");
            assert_eq!(
                diagnostics[0].message,
                format!("unexpected `{at}`"),
                "{src:?}"
            );
            assert_eq!(diagnostics[0].label, label, "{src:?}");
        }
    }

    #[test]
    fn a_broken_definition_does_not_swallow_the_next_item() {
        let src = "state M of T =\nclass X\naction a(\nevent E\nrequirement A-1 { the H shall y }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(
            names(&spec),
            [("class", "X"), ("action", "a"), ("event", "E")]
        );
        assert_eq!(ids(&spec), ["A-1"]);
        assert_eq!(flagged(src, &diagnostics), ["class", "event"]);
    }

    #[test]
    fn an_import_after_a_definition_is_flagged() {
        for (src, label) in [
            (
                "class A\nrequirement R { the A shall x }\nimport b",
                "move this above the first definition",
            ),
            (
                "event when\nimport b",
                "move this above the first definition",
            ),
            (
                "requirement R { the A }\nclass A\nimport b",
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
