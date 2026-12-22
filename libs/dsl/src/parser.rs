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
    Action, Class, Definition, Diagnostic, Duration, Import, Related, Requirement, Response, Span,
    Spec, StateCondition, StateGroup, Term, Text, Timing, TimingKind, Trigger,
};
use crate::lexer::{Keyword, Token};
use crate::time::{self, UNITS};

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
const NAMES: [&str; 15] = [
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
];
/// Stands for the four clause keywords, so a broken body does not list each.
const CONDITION: &str = "a `where`, `while`, `when`, or `if` clause";
/// What may follow a response, such as `within 1 s`.
const TIMING: &str = "timing";
/// The number after a timing keyword, such as the `1` in `within 1 s`.
const DURATION: &str = "duration";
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
                first_item.get_or_insert("requirement");
                spec.requirements
                    .extend(requirement(*draft, &mut diagnostics));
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
    /// Boxed, because a draft is much larger than an import.
    Requirement(Box<Draft>),
    /// A definition, with problems that did not stop it parsing, such as a
    /// second object for an action.
    Definition(Definition, Vec<Diagnostic>),
    /// A requirement or definition that did not parse, named by what it
    /// is; its diagnostic is already reported.
    Broken(&'static str),
}

/// A requirement as written, before [`requirement`] checks the order and
/// shape of its conditions.
#[derive(Clone)]
struct Draft {
    id: Text,
    conditions: Vec<Condition>,
    system: Text,
    /// The span of `not` after `shall`.
    not: Option<Span>,
    response: Response,
    /// The timing before the note.
    time: Option<RawTiming>,
    note: Option<Text>,
    span: Span,
}

/// A timing as written: its keyword, then a number and a name if any,
/// and `and` with a second number and name, before [`timing`] checks
/// which of them the keyword takes.
#[derive(Clone)]
struct RawTiming {
    word: Keyword,
    number: Option<Text>,
    name: Option<Text>,
    /// The second duration of `between lo and hi`, from its number to the
    /// end of the timing.
    upper: Option<(Text, Option<Text>, Span)>,
    span: Span,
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
    /// Each state, with the timing after it.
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

/// Checks the order and shape of `draft`'s conditions. Returns the
/// requirement, or `None` after adding a diagnostic for each problem.
fn requirement(draft: Draft, diagnostics: &mut Vec<Diagnostic>) -> Option<Requirement> {
    let reported = diagnostics.len();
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
        // not reveal new errors. Any diagnostic drops the requirement, so
        // what it stores here does not matter then.
        match clause {
            Clause::Where(names) => features = names,
            Clause::While(timed) => {
                for (mut state, time) in timed {
                    if let Some(time) = time {
                        state.held = held(time, diagnostics);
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
    let timing = draft.time.and_then(|time| timing(time, diagnostics));
    if let Some(timing) = &timing {
        fits(timing, draft.not.as_ref(), &draft.response, diagnostics);
    }
    if diagnostics.len() > reported {
        return None;
    }
    Some(Requirement {
        id: draft.id,
        features,
        states,
        trigger,
        system: draft.system,
        negated: draft.not.is_some(),
        response: draft.response,
        timing,
        note: draft.note,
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

/// The duration a `while` state has held for, from `time`, which may only
/// be `for` and a duration.
fn held(time: RawTiming, diagnostics: &mut Vec<Diagnostic>) -> Option<Duration> {
    if time.word != Keyword::For {
        diagnostics.push(problem(
            time.span,
            "a state condition takes only `for` and a duration".to_string(),
            "write `for` and a duration, such as `for 30 s`".to_string(),
        ));
        return None;
    }
    if let Some((_, _, span)) = &time.upper {
        diagnostics.push(problem(
            span.clone(),
            "`for` takes one duration".to_string(),
            "remove this".to_string(),
        ));
        return None;
    }
    length(&time, diagnostics)
}

/// Checks that `time` has what its keyword takes, and nothing else.
fn timing(time: RawTiming, diagnostics: &mut Vec<Diagnostic>) -> Option<Timing> {
    if time.word == Keyword::Between {
        let kind = window(&time, diagnostics)?;
        return Some(Timing {
            kind,
            span: time.span,
        });
    }
    if let Some((_, _, span)) = &time.upper {
        let word = time.word.text();
        let (message, label) = match time.word {
            Keyword::Within | Keyword::After | Keyword::For | Keyword::Every => (
                format!("`{word}` takes one duration"),
                "remove this, or write `between` and two durations",
            ),
            Keyword::Before | Keyword::Until => (
                format!("`{word}` takes an event, not a duration"),
                "remove this",
            ),
            _ => (
                format!("`{word}` takes no duration or event"),
                "remove this",
            ),
        };
        diagnostics.push(problem(span.clone(), message, label.to_string()));
        return None;
    }
    let kind = match time.word {
        Keyword::Within => TimingKind::Within(length(&time, diagnostics)?),
        Keyword::After => TimingKind::After(length(&time, diagnostics)?),
        Keyword::For => TimingKind::For(length(&time, diagnostics)?),
        Keyword::Every => TimingKind::Every(length(&time, diagnostics)?),
        Keyword::Before => TimingKind::Before(event(&time, diagnostics)?),
        Keyword::Until => TimingKind::Until(event(&time, diagnostics)?),
        Keyword::Immediately => bare(&time, TimingKind::Immediately, diagnostics)?,
        Keyword::Eventually => bare(&time, TimingKind::Eventually, diagnostics)?,
        // The parser takes no other keyword here.
        _ => bare(&time, TimingKind::Always, diagnostics)?,
    };
    Some(Timing {
        kind,
        span: time.span,
    })
}

/// The duration after `time`'s keyword.
fn length(time: &RawTiming, diagnostics: &mut Vec<Diagnostic>) -> Option<Duration> {
    let word = time.word.text();
    let Some(number) = &time.number else {
        let example = if time.word == Keyword::Between {
            "between 2 s and 5 s"
        } else {
            &format!("{word} 1 s")
        };
        diagnostics.push(problem(
            time.span.clone(),
            format!("`{word}` needs a duration, such as `{example}`"),
            format!("write a whole number and then {UNITS}"),
        ));
        return None;
    };
    let Some(unit) = &time.name else {
        diagnostics.push(problem(
            number.span.clone(),
            format!("`{word}` needs a unit after its number"),
            format!("add {UNITS}"),
        ));
        return None;
    };
    let span = number.span.start..unit.span.end;
    match time::nanos(&number.text, &unit.text) {
        Ok(nanos) => Some(Duration { nanos, span }),
        Err(found) => {
            let at = if found == time::Problem::Unit {
                unit.span.clone()
            } else {
                span
            };
            let (message, label) = found.describe(&unit.text);
            diagnostics.push(problem(at, message, label));
            None
        }
    }
}

/// The two durations of `between lo and hi`, if the window opens no later
/// than it closes.
fn window(time: &RawTiming, diagnostics: &mut Vec<Diagnostic>) -> Option<TimingKind> {
    let lo = length(time, diagnostics);
    let Some((number, name, span)) = time.upper.clone() else {
        diagnostics.push(problem(
            time.span.clone(),
            "`between` needs two durations, such as `between 2 s and 5 s`".to_string(),
            "add `and` and the second duration".to_string(),
        ));
        return None;
    };
    let upper = RawTiming {
        word: Keyword::Between,
        number: Some(number),
        name,
        upper: None,
        span,
    };
    let (lo, hi) = (lo?, length(&upper, diagnostics)?);
    if lo.nanos > hi.nanos {
        diagnostics.push(problem(
            lo.span.start..hi.span.end,
            "this window closes before it opens".to_string(),
            "make the first duration no longer than the second".to_string(),
        ));
        return None;
    }
    Some(TimingKind::Between(lo, hi))
}

/// The event after `time`'s keyword.
fn event(time: &RawTiming, diagnostics: &mut Vec<Diagnostic>) -> Option<Text> {
    let word = time.word.text();
    match (&time.number, &time.name) {
        (None, Some(event)) => Some(event.clone()),
        (Some(_), _) => {
            diagnostics.push(problem(
                time.span.clone(),
                format!("`{word}` takes an event, not a duration"),
                format!("write an event, such as `{word} Reset`"),
            ));
            None
        }
        (None, None) => {
            diagnostics.push(problem(
                time.span.clone(),
                format!("`{word}` needs an event"),
                "add the event after it".to_string(),
            ));
            None
        }
    }
}

/// `kind`, if nothing follows `time`'s keyword.
fn bare(
    time: &RawTiming,
    kind: TimingKind,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<TimingKind> {
    let extra = time.number.as_ref().or(time.name.as_ref());
    let Some(extra) = extra else {
        return Some(kind);
    };
    diagnostics.push(problem(
        extra.span.start..time.span.end,
        format!("`{}` takes no duration or event", time.word.text()),
        "remove this".to_string(),
    ));
    None
}

/// Flags `timing` if it does not fit the response: `shall not` already
/// says when, an action happens at a moment, and a state holds.
fn fits(
    timing: &Timing,
    not: Option<&Span>,
    response: &Response,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let span = timing.span.clone();
    if let Some(not) = not {
        diagnostics.push(Diagnostic {
            message: "`shall not` already says when: never".to_string(),
            label: "remove this timing".to_string(),
            span,
            related: Vec::from([Related {
                source: 0,
                span: not.clone(),
                label: "never happens".to_string(),
            }]),
        });
        return;
    }
    let state_only = match timing.kind {
        TimingKind::Always => Some("always"),
        TimingKind::For(_) => Some("for"),
        TimingKind::Until(_) => Some("until"),
        _ => None,
    };
    match response {
        Response::Action { .. } => {
            if let Some(word) = state_only {
                diagnostics.push(problem(
                    span,
                    format!("an action happens at a moment, so `{word}` does not fit it"),
                    "use `within`, `after`, `between`, `before`, `every`, `immediately`, \
                     or `eventually`, or `shall be` a state"
                        .to_string(),
                ));
            }
        }
        Response::State(_) => {
            if let TimingKind::Every(_) = timing.kind {
                diagnostics.push(problem(
                    span,
                    "a state holds rather than repeats, so `every` does not fit it".to_string(),
                    "use `always`, `for`, or `until`".to_string(),
                ));
            }
        }
    }
}

fn keyword<'src>(keyword: Keyword) -> Token<'src> {
    Token::Keyword(keyword)
}

/// Tokens that start an item, where recovery stops.
fn item_starts<'src>() -> [Token<'src>; 8] {
    Keyword::ITEM_STARTS.map(Token::Keyword)
}

/// The tokens that start an item, plus `}`.
fn item_starts_or_rbrace<'src>() -> [Token<'src>; 9] {
    let [a, b, c, d, e, f, g, h] = item_starts();
    [Token::RBrace, a, b, c, d, e, f, g, h]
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
    // then an optional number and an optional name. `timing` checks which
    // of them the keyword takes, so a mistake gets a message about the
    // keyword rather than a list of tokens.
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
    .then(number.labelled(DURATION).or_not())
    .then(name.labelled(UNLISTED).or_not())
    // `and` and a second duration, for `between`. It needs the number, so
    // the `and` that joins two `while` states is left alone.
    .then(
        just(keyword(Keyword::And))
            .labelled(UNLISTED)
            .ignore_then(number.labelled(DURATION))
            .then(name.labelled(UNLISTED).or_not())
            .map_with(|(number, name), e| {
                let span = number.span.start..SimpleSpan::into_range(e.span()).end;
                (number, name, span)
            })
            .or_not(),
    )
    .map_with(|(((word, number), name), upper), e| RawTiming {
        word,
        number,
        name,
        upper,
        span: SimpleSpan::into_range(e.span()),
    });

    // `[the] Subject is Value`, with a slot for `for d` after it. No list
    // of what was expected suggests it, because it rarely belongs.
    let state = just(keyword(Keyword::The))
        .or_not()
        .ignore_then(name.labelled(CLASS_NAME))
        .then_ignore(just(keyword(Keyword::Is)))
        .then(name.labelled(STATE_NAME))
        .then(time.labelled(UNLISTED).or_not())
        .map(|((subject, value), time)| {
            let held = None;
            (
                StateCondition {
                    subject,
                    value,
                    held,
                },
                time,
            )
        });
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
    // action, then a timing and a note. Labels list only the action name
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
        .then(time.labelled(TIMING).or_not())
        .then(note.labelled("quoted note").or_not());

    let import = just(keyword(Keyword::Import))
        .ignore_then(module.labelled(MODULE_NAME))
        .map_with(|module, e| {
            Some(Item::Import(Import {
                module,
                span: SimpleSpan::into_range(e.span()),
            }))
        });

    let body = condition
        .repeated()
        .collect::<Vec<_>>()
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

    let requirement = just(keyword(Keyword::Req))
        .ignore_then(name.labelled(REQUIREMENT_ID))
        .then(body)
        .map_with(|(id, body), e| {
            let Some((conditions, ((((system, not), response), time), note))) = body else {
                return Some(Item::Broken("requirement"));
            };
            Some(Item::Requirement(Box::new(Draft {
                id,
                conditions,
                system,
                not,
                response,
                time,
                note,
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
    // the diagnostic names it rather than "an item keyword".
    let input = just(keyword(Keyword::Input))
        .ignore_then(just(keyword(Keyword::State)).labelled(INPUT_STATE))
        .to(true);
    let state_group = input
        .or(just(keyword(Keyword::State)).to(false))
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
                    input,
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

    choice((
        import,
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
                Token::Keyword(Keyword::Req) => Some(Item::Broken("requirement")),
                Token::Keyword(
                    Keyword::Class
                    | Keyword::Action
                    | Keyword::State
                    | Keyword::Event
                    | Keyword::Feature
                    | Keyword::Input,
                ) => Some(Item::Broken("definition")),
                _ => None,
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
            label: "write `input state`, or remove `input`".to_string(),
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
                label: "expected action name; a quoted note may follow it".to_string(),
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
        expected.push("an item keyword such as `req`".to_string());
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
            req THERM-001 {
              the Thermostat shall log Reading "every second"
            }
        "#;
        let req = one(src);
        assert_eq!(at(src, &req.id), "THERM-001");
        assert_eq!(at(src, &req.system), "Thermostat");
        let (name, object) = action(&req);
        assert_eq!(at(src, name), "log");
        assert_eq!(at(src, object.unwrap()), "Reading");
        assert_eq!((req.negated, &req.timing), (false, &None));
        let note = req.note.unwrap();
        assert_eq!(note.text, "every second");
        assert_eq!(&src[note.span], "\"every second\"");
        assert_eq!(
            (req.features, req.states, req.trigger),
            (Vec::new(), Vec::new(), None)
        );
        assert!(src[req.span.clone()].starts_with("req THERM-001 {"));
        assert!(src[req.span.clone()].ends_with('}'));
    }

    #[test]
    fn the_object_and_the_note_are_optional() {
        let req = one("req A { the T shall shut-down }");
        let (name, object) = action(&req);
        assert_eq!(
            (name.text.as_str(), object, &req.note),
            ("shut-down", None, &None)
        );
        let src = "req A { the T shall shut-down \"now\" }";
        let req = one(src);
        assert_eq!(action(&req).1, None);
        assert_eq!(req.note.unwrap().text, "now");
    }

    #[test]
    fn parses_every_condition_in_the_canonical_order() {
        let src = "req A { where Display and Remote \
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

        let src = "req A { while Door is Open if SensorFault then the T shall shut-down }";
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
                "req A { when E while T is H the T shall x }",
                "while",
                "move this `while` clause before `when`",
                "when",
            ),
            (
                "req A { while T is H where F the T shall x }",
                "where",
                "move this `where` clause before `while`",
                "while",
            ),
            (
                "req A { if E then where F the T shall x }",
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
        let src = "req A { where F where G where H while S is X while S is Y the T shall x }";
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
            ("req A { when E when F the T shall x }", "when", "when"),
            ("req A { when E if F then the T shall x }", "when", "if"),
            ("req A { if E then when F the T shall x }", "if", "when"),
        ] {
            let diagnostics = broken(src);
            let d = &diagnostics[0];
            assert_eq!(flagged(src, &diagnostics), [second], "{src}");
            assert_eq!(d.span.start, src.rfind(second).unwrap(), "{src}");
            assert_eq!(d.message, "a requirement takes one `when` or `if` clause");
            assert_eq!(d.label, "write another requirement for this event");
            assert_eq!(d.related[0].span, 8..8 + first.len(), "{src}");
        }
    }

    #[test]
    fn a_misplaced_clause_still_gets_its_own_checks() {
        // Moving the clause must not reveal errors it already had.
        let src = "req A { when E while Door is Open within 30 s the T shall x }";
        assert_eq!(flagged(src, &broken(src)), ["while", "within 30 s"]);
        let src = "req A { when E if F the T shall x }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["if", "F"]);
        assert_eq!(diagnostics[1].message, "`if` needs `then` after its event");
        // The misplaced clause does not become the one later clauses follow.
        let src = "req A { when E where F if G then the T shall x }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["where", "if"]);
        assert_eq!(diagnostics[1].related[0].span, 8..12);
    }

    #[test]
    fn if_needs_then() {
        let src = "req A { if SensorFault the T shall shut-down }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["SensorFault"]);
        assert_eq!(diagnostics[0].message, "`if` needs `then` after its event");
        assert_eq!(diagnostics[0].label, "add `then` after this");
    }

    /// The timing of `src`'s one requirement, with the text at its span.
    fn timed(src: &str) -> (TimingKind, &str) {
        let timing = one(src).timing.unwrap();
        (timing.kind, &src[timing.span])
    }

    /// A duration of `nanos` at the first `text` in `src`.
    fn lasting(src: &str, text: &str, nanos: u64) -> Duration {
        let start = src.find(text).unwrap();
        Duration {
            nanos,
            span: start..start + text.len(),
        }
    }

    #[test]
    fn parses_each_timing_after_the_response() {
        let src = "req A { when E the T shall log Reading within 1500 ms \"x\" }";
        let within = TimingKind::Within(lasting(src, "1500 ms", 1_500_000_000));
        assert_eq!(timed(src), (within, "within 1500 ms"));
        let src = "req A { the T shall shut-down after 2 min }";
        let after = TimingKind::After(lasting(src, "2 min", 120_000_000_000));
        assert_eq!(timed(src), (after, "after 2 min"));
        let src = "req A { when E the T shall shut-down between 2 s and 1 min \"x\" }";
        let window = TimingKind::Between(
            lasting(src, "2 s", 2_000_000_000),
            lasting(src, "1 min", 60_000_000_000),
        );
        assert_eq!(timed(src), (window, "between 2 s and 1 min"));
        let src = "req A { when E the T shall be On between 1 s and 1000 ms }";
        assert!(matches!(timed(src).0, TimingKind::Between(..)));
        let src = "req A { the T shall log Reading every 10 ms }";
        let every = TimingKind::Every(lasting(src, "10 ms", 10_000_000));
        assert_eq!(timed(src), (every, "every 10 ms"));
        let src = "req A { when E the T shall be Off for 1 h }";
        let held = TimingKind::For(lasting(src, "1 h", 3_600_000_000_000));
        assert_eq!(timed(src), (held, "for 1 h"));
        for (src, word) in [
            ("req A { the T shall shut-down before Reset }", "before"),
            ("req A { when E the T shall be Off until Reset }", "until"),
        ] {
            let start = src.find("Reset").unwrap();
            let reset = Text {
                text: "Reset".into(),
                span: start..start + 5,
            };
            let kind = match word {
                "before" => TimingKind::Before(reset),
                _ => TimingKind::Until(reset),
            };
            assert_eq!(timed(src), (kind, &*format!("{word} Reset")), "{src}");
        }
        for (src, kind, word) in [
            (
                "req A { when E the T shall x immediately }",
                TimingKind::Immediately,
                "immediately",
            ),
            (
                "req A { when E the T shall x eventually }",
                TimingKind::Eventually,
                "eventually",
            ),
            (
                "req A { the T shall be On always }",
                TimingKind::Always,
                "always",
            ),
        ] {
            assert_eq!(timed(src), (kind, word), "{src}");
        }
    }

    #[test]
    fn a_response_may_be_a_state_and_either_may_be_negated() {
        let src = "req A { when E the T shall be Off }";
        let req = one(src);
        let Response::State(value) = &req.response else {
            panic!("{:?}", req.response);
        };
        assert_eq!((at(src, value), req.negated), ("Off", false));
        let src = "req A { the T shall not be Open \"ever\" }";
        let req = one(src);
        assert!(req.negated);
        assert!(matches!(&req.response, Response::State(v) if v.text == "Open"));
        let src = "req A { while T is Off the T shall not heat }";
        let req = one(src);
        assert!(req.negated);
        assert_eq!(at(src, action(&req).0), "heat");
    }

    #[test]
    fn a_while_state_may_say_how_long_it_has_held() {
        let src =
            "req A { while Door is Open for 30 min and Light is On the T shall x within 1 s }";
        let req = one(src);
        let held: Vec<_> = req.states.iter().map(|s| s.held.clone()).collect();
        assert_eq!(
            held,
            [Some(lasting(src, "30 min", 1_800_000_000_000)), None]
        );
    }

    #[test]
    fn a_timing_takes_what_its_keyword_needs_and_nothing_else() {
        let units = "`ms`, `s`, `min`, or `h`";
        for (src, at, message, label) in [
            (
                "req A { the T shall x within Reset }",
                "within Reset",
                "`within` needs a duration, such as `within 1 s`",
                format!("write a whole number and then {units}"),
            ),
            (
                "req A { the T shall x every }",
                "every",
                "`every` needs a duration, such as `every 1 s`",
                format!("write a whole number and then {units}"),
            ),
            (
                "req A { the T shall x after 30 \"y\" }",
                "30",
                "`after` needs a unit after its number",
                format!("add {units}"),
            ),
            (
                "req A { the T shall x within 1 sec }",
                "sec",
                "`sec` is not a unit of time",
                format!("expected {units}"),
            ),
            (
                "req A { the T shall x within 0 s }",
                "0 s",
                "a duration must be longer than zero",
                "write a length above zero".to_string(),
            ),
            (
                "req A { the T shall x within 1.5 s }",
                "1.5 s",
                "a duration is a whole number",
                "use a smaller unit, such as `500 ms` for half a second".to_string(),
            ),
            (
                "req A { the T shall x before 3 s }",
                "before 3 s",
                "`before` takes an event, not a duration",
                "write an event, such as `before Reset`".to_string(),
            ),
            (
                "req A { the T shall be On until 3 }",
                "until 3",
                "`until` takes an event, not a duration",
                "write an event, such as `until Reset`".to_string(),
            ),
            (
                "req A { the T shall x before }",
                "before",
                "`before` needs an event",
                "add the event after it".to_string(),
            ),
            (
                "req A { the T shall log immediately Reading }",
                "Reading",
                "`immediately` takes no duration or event",
                "remove this".to_string(),
            ),
            (
                "req A { the T shall x eventually 5 s }",
                "5 s",
                "`eventually` takes no duration or event",
                "remove this".to_string(),
            ),
            (
                "req A { the T shall be On always E }",
                "E",
                "`always` takes no duration or event",
                "remove this".to_string(),
            ),
            (
                "req A { when E the T shall x between 2 s }",
                "between 2 s",
                "`between` needs two durations, such as `between 2 s and 5 s`",
                "add `and` and the second duration".to_string(),
            ),
            (
                "req A { when E the T shall x between 2 s and 5 }",
                "5",
                "`between` needs a unit after its number",
                format!("add {units}"),
            ),
            (
                "req A { when E the T shall x between 1 min and 5 s }",
                "1 min and 5 s",
                "this window closes before it opens",
                "make the first duration no longer than the second".to_string(),
            ),
            (
                "req A { when E the T shall x within 2 s and 5 s }",
                "5 s",
                "`within` takes one duration",
                "remove this, or write `between` and two durations".to_string(),
            ),
            (
                "req A { when E the T shall x immediately and 2 s }",
                "2 s",
                "`immediately` takes no duration or event",
                "remove this".to_string(),
            ),
            (
                "req A { when E the T shall x before R and 2 s }",
                "2 s",
                "`before` takes an event, not a duration",
                "remove this".to_string(),
            ),
            (
                "req A { when E the T shall x between and 5 s }",
                "between and 5 s",
                "`between` needs a duration, such as `between 2 s and 5 s`",
                format!("write a whole number and then {units}"),
            ),
            (
                "req A { while T is On for 2 s and 5 s the T shall be Off }",
                "5 s",
                "`for` takes one duration",
                "remove this".to_string(),
            ),
        ] {
            let diagnostics = broken(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            assert_eq!(diagnostics[0].message, message, "{src}");
            assert_eq!(diagnostics[0].label, label, "{src}");
        }
    }

    #[test]
    fn a_timing_must_fit_its_response() {
        let moment = "use `within`, `after`, `between`, `before`, `every`, `immediately`, \
                      or `eventually`, or `shall be` a state";
        for (src, at, message, label) in [
            (
                "req A { when E the T shall log Reading always }",
                "always",
                "an action happens at a moment, so `always` does not fit it",
                moment,
            ),
            (
                "req A { when E the T shall x for 2 s }",
                "for 2 s",
                "an action happens at a moment, so `for` does not fit it",
                moment,
            ),
            (
                "req A { when E the T shall x until F }",
                "until F",
                "an action happens at a moment, so `until` does not fit it",
                moment,
            ),
            (
                "req A { the T shall be On every 1 s }",
                "every 1 s",
                "a state holds rather than repeats, so `every` does not fit it",
                "use `always`, `for`, or `until`",
            ),
            (
                "req A { when E the T shall not x within 1 s }",
                "within 1 s",
                "`shall not` already says when: never",
                "remove this timing",
            ),
            (
                "req A { the T shall not be On always }",
                "always",
                "`shall not` already says when: never",
                "remove this timing",
            ),
        ] {
            let diagnostics = broken(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            assert_eq!(diagnostics[0].message, message, "{src}");
            assert_eq!(diagnostics[0].label, label, "{src}");
        }
        let src = "req A { the T shall not x within 1 s }";
        let related = &broken(src)[0].related;
        assert_eq!(related[0].span.start, src.find("not").unwrap());
        assert_eq!(related[0].label, "never happens");
        // Every other pairing fits.
        for timing in [
            "within 1 s",
            "after 1 s",
            "before E",
            "immediately",
            "eventually",
        ] {
            for response in ["x", "be On"] {
                one(&format!("req A {{ the T shall {response} {timing} }}"));
            }
        }
        for timing in ["for 1 s", "until E", "always"] {
            one(&format!("req A {{ the T shall be On {timing} }}"));
        }
        one("req A { the T shall x every 1 s }");
    }

    #[test]
    fn a_while_state_takes_only_for_and_a_duration() {
        for (src, at) in [
            (
                "req A { while D is O within 1 s the T shall x }",
                "within 1 s",
            ),
            ("req A { while D is O until E the T shall x }", "until E"),
            (
                "req A { while D is O always and D is P the T shall x }",
                "always",
            ),
        ] {
            let diagnostics = broken(src);
            assert_eq!(flagged(src, &diagnostics), [at], "{src}");
            let d = &diagnostics[0];
            assert_eq!(
                d.message,
                "a state condition takes only `for` and a duration"
            );
            assert_eq!(d.label, "write `for` and a duration, such as `for 30 s`");
        }
        let src = "req A { while D is O for 0 ms the T shall x }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["0 ms"]);
        assert_eq!(
            diagnostics[0].message,
            "a duration must be longer than zero"
        );
    }

    #[test]
    fn what_follows_a_timing_is_reported_where_it_is() {
        // A timing is something to suggest after a response, but not after
        // a state, where only `for` belongs.
        let src = "req A { the T shall log Reading oops }";
        assert_eq!(
            broken(src)[0].label,
            "expected timing or quoted note or `}`"
        );
        let src = "req A { while D is O oops the T shall x }";
        assert_eq!(
            broken(src)[0].label,
            "expected `and` or a `where`, `while`, `when`, or `if` clause or `the`"
        );
        let src = "req A { the T shall x within 1 s oops }";
        assert_eq!(broken(src)[0].label, "expected quoted note or `}`");
        // A window missing its second duration asks for one.
        let src = "req A { when E the T shall x between 2 s and }";
        let d = &broken(src)[0];
        assert_eq!(
            (&src[d.span.clone()], d.label.as_str()),
            ("}", "expected duration")
        );
        // A malformed number after a timing keyword asks for a duration.
        for (src, at) in [
            ("req A { the T shall x within -1 s }", "-"),
            ("req A { the T shall x within .5 s }", "."),
        ] {
            let d = &broken(src)[0];
            assert_eq!(&src[d.span.clone()], at, "{src}");
            assert_eq!(d.label, "expected duration or quoted note or `}`", "{src}");
        }
        let src = "req A { while D is O for -3 s the T shall x }";
        assert!(
            broken(src)[0]
                .label
                .starts_with("expected duration or `and`")
        );
        for (src, at) in [
            ("req A { the T shall log within 1 s Reading }", "Reading"),
            ("req A { the T shall x within 1 s % }", "%"),
            ("req A { the T shall x within 1 s -2 }", "-"),
            ("req A { the T shall x within 1 s \"y }", "\"y }"),
            ("req A { the T shall x within 1 s { }", "{"),
            ("req A { the T shall x within 1 s 2 s }", "2"),
        ] {
            assert_eq!(flagged(src, &broken(src)), [at], "{src}");
        }
    }

    #[test]
    fn a_note_cannot_stand_in_for_the_action() {
        let src = "req A { the T shall \"log every reading\" }";
        let diagnostics = broken(src);
        assert_eq!(flagged(src, &diagnostics), ["\"log every reading\""]);
        assert_eq!(diagnostics[0].message, "a requirement must name its action");
        assert_eq!(
            diagnostics[0].label,
            "expected action name; a quoted note may follow it"
        );
        // A string anywhere else is only unexpected.
        let src = "req A { the T \"x\" }";
        assert_eq!(broken(src)[0].message, "unexpected \"x\"");
    }

    #[test]
    fn a_broken_body_names_the_clauses_once() {
        let src = "req A { oops }";
        let diagnostics = broken(src);
        assert_eq!(diagnostics[0].message, "unexpected `oops`");
        assert_eq!(
            diagnostics[0].label,
            "expected a `where`, `while`, `when`, or `if` clause or `the`"
        );
        let src = "req A { where F oops }";
        assert_eq!(
            broken(src)[0].label,
            "expected `and` or a `where`, `while`, `when`, or `if` clause or `the`"
        );
    }

    #[test]
    fn reports_a_missing_shall_and_keeps_parsing() {
        let src = r#"
            req A-1 { the Heater "turn on" }
            req A-2 { the Heater shall turn-off }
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
            req A-1 { the Heater shall turn-on }
            stray words here
            req A-2 { the Heater shall turn-off }
        "#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-1", "A-2"]);
        assert_eq!(flagged(src, &diagnostics), ["stray"]);
        assert_eq!(
            diagnostics[0].label,
            "expected an item keyword such as `req`"
        );
    }

    #[test]
    fn reports_an_unclosed_requirement_at_end_of_file() {
        let src = r#"req A-1 { the Heater shall turn-on"#;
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
        let valid = "req A-1 { the Heater shall on }\nreq A-2 { the Heater shall off }\n";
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
            req A-1 the Heater shall on }
            req A-2 the Heater shall off }
            req A-3 { the Heater shall ok }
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
            req A-1 { the Heater shall on
            req A-2 { the Heater shall off }
            req A-3 { the Heater shall x } }
            req A-4 { the Heater shall y }
        "#;
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-2", "A-3", "A-4"]);
        // The missing `}` after A-1, then A-3's extra `}`.
        assert_eq!(flagged(src, &diagnostics), ["req", "}"], "{diagnostics:?}");
        assert_eq!(diagnostics[0].span.start, src.find("req A-2").unwrap());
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
            let src = format!("req A-1 {{ the Heater shall\n{item}\nreq A-2 {{ the H shall y }}");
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
        // `is`, `when`, and the second `the` are keywords, but none starts
        // an item, so recovery skips them with the rest.
        let src = "the heater is on when the fan runs";
        let (_, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["the"]);
        assert_eq!(
            diagnostics[0].label,
            "expected an item keyword such as `req`"
        );
    }

    #[test]
    fn a_dotted_name_cannot_hide_a_keyword() {
        let src = "req A { the H shall x }\nHeater.req B { the H shall y }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A", "B"]);
        assert_eq!(flagged(src, &diagnostics), ["Heater"]);
    }

    #[test]
    fn explains_an_unclosed_string() {
        let src = "req A-1 { the Heater shall \"turn on }\nreq A-2 { the Heater shall off }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(ids(&spec), ["A-2"]);
        assert_eq!(flagged(src, &diagnostics), ["\"turn on }"]);
        assert_eq!(diagnostics[0].message, "this string is not closed");
    }

    #[test]
    fn names_an_invalid_character() {
        let src = r#"req A-1 { the Héater shall on }"#;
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
                "req when { the T shall x }",
                "when",
                "expected requirement ID",
            ),
            (
                "req A { where or the T shall x }",
                "or",
                "expected feature name",
            ),
            (
                "req A { while is is X the T shall x }",
                "is",
                "expected `the` or class name",
            ),
            (
                "req A { while T is not the T shall x }",
                "not",
                "expected state name",
            ),
            (
                "req A { when if the T shall x }",
                "if",
                "expected event name",
            ),
            (
                "req A { if not then the T shall x }",
                "not",
                "expected event name",
            ),
            ("req A { the when shall x }", "when", "expected system name"),
            ("req A { the T shall or }", "or", "expected action name"),
            ("req A { the T shall be or }", "or", "expected state name"),
            (
                "req A { the T shall log the }",
                "the",
                "expected object name or timing or quoted note or `}`",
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
        let src = "req A { if then the T shall x }";
        let d = &broken(src)[0];
        assert_eq!(&src[d.span.clone()], "then");
        assert_eq!(d.message, "expected a name, found the reserved word `then`");
        assert_eq!(d.label, "expected event name");
        // A keyword where no name may go is only unexpected.
        let src = "req A { the T then }";
        assert_eq!(broken(src)[0].message, "unexpected `then`");
    }

    #[test]
    fn a_comment_may_end_the_file_without_a_newline() {
        let (spec, diagnostics) = parse("req A-1 { the Heater shall on } // done");
        assert_eq!(diagnostics, []);
        assert_eq!(ids(&spec), ["A-1"]);
    }

    #[test]
    fn parses_imports_of_plain_and_dotted_modules() {
        let src = "import devices\nimport hvac.sensors\nreq A-1 { the H shall on }";
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        assert_eq!(modules(&spec), ["devices", "hvac.sensors"]);
        assert_eq!(&src[spec.imports[1].module.span.clone()], "hvac.sensors");
        assert_eq!(&src[spec.imports[1].span.clone()], "import hvac.sensors");
        assert_eq!(ids(&spec), ["A-1"]);
    }

    #[test]
    fn an_import_after_a_requirement_is_kept_but_flagged() {
        let src = "import a\nreq A-1 { the H shall on }\nimport b\nimport c";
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
        let src = "import \"devices\"\nimport when\nreq A-1 { the H shall on }";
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
        let src = "req A-1 { the H shall on }\nimport a\nreq A-2 { oops }";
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
req T-1 { the Thermostat shall log Reading }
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
    fn input_marks_a_group_the_environment_sets() {
        let src = "state M of T = A\ninput state H of T = Ok | Bad\nstate N of T = B";
        let (spec, diagnostics) = parse(src);
        assert_eq!(diagnostics, []);
        let groups: Vec<_> = spec
            .definitions
            .iter()
            .map(|d| match d {
                Definition::State(g) => (g.name.text.as_str(), g.input, &src[g.span.clone()]),
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(
            groups,
            [
                ("M", false, "state M of T = A"),
                ("H", true, "input state H of T = Ok | Bad"),
                ("N", false, "state N of T = B"),
            ]
        );
        // `input` marks only a state group. Recovery skips only the
        // `input`, so the event after it is still defined.
        let src = "input event E\nevent F\ninput\nstate S of T = A";
        let (spec, diagnostics) = parse(src);
        assert_eq!(flagged(src, &diagnostics), ["event"]);
        assert_eq!(diagnostics[0].message, "`input` marks only a state group");
        assert_eq!(
            diagnostics[0].label,
            "write `input state`, or remove `input`"
        );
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
        let item = "an item keyword such as `req`";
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
        let src = "state M of T =\nclass X\naction a(\nevent E\nreq A-1 { the H shall y }";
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
                "class A\nreq R { the A shall x }\nimport b",
                "move this above the first definition",
            ),
            (
                "event when\nimport b",
                "move this above the first definition",
            ),
            (
                "req R { the A }\nclass A\nimport b",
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
