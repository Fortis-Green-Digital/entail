//! Which ways a state group can change in a step that meets every
//! requirement, as the solver finds them.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::eval::{Trace, Verdict, evaluate, instance, moved};
use crate::formal::{Fact, Formal, POST, PRE, events};
use crate::groups::Group;
use crate::slots::Slots;
use crate::smt::Encoding;
use crate::solve::{Answer, Solver};

/// Whether a step can take a state group from one value to another.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Move {
    /// In this step every requirement holds, the state keeps its frame,
    /// the event is the one asked for, and some subject of the group
    /// moves as asked.
    Possible { trace: Trace },
    /// The solver found no such step.
    Impossible,
    /// The solver could not decide.
    Unknown,
    /// The solver's model is not such a step, as [`evaluate`] and
    /// [`moved`] judge it, so the solver, its adapter, or the encoding has
    /// a bug.
    Mismatch { trace: Trace },
}

/// Asks `solver` whether some step from a state that meets the
/// invariants, started by `event` or, with `None`, by no event, can take
/// some subject of `groups[group]` from `from` in the pre-state to `to` in
/// the post-state, where every one of `formals` holds and keeps its
/// frame, in a product with `components` whose kinds' instances sit in
/// `slots`. Every state that meets the invariants counts as reachable, as
/// `conflict` has it, so a possible move is one some run can make.
///
/// With `from` equal to `to` and no event it asks whether some state that
/// meets the invariants holds the value: a step with no event meets every
/// requirement but an invariant by doing nothing. It checks any step it
/// gets with [`evaluate`] and [`moved`].
#[expect(clippy::too_many_arguments, reason = "one query's whole setting")]
pub fn can_move<S: Solver>(
    formals: &[Formal],
    groups: &[Group],
    group: usize,
    (from, to): (&str, &str),
    event: Option<&str>,
    components: &BTreeSet<String>,
    slots: &Slots,
    solver: &mut S,
) -> Result<Move, S::Error> {
    let mut known = events(formals);
    if let Some(event) = event.filter(|e| !known.iter().any(|k| k == e)) {
        known.push(String::from(event));
    }
    let mut encoding = Encoding::step(slots);
    encoding.fix_components(components);
    let mut asserts = Vec::from([
        encoding.moves(&groups[group], from, to),
        encoding.exclusive(groups),
        encoding.tree(&known),
        encoding.frame(formals, groups),
    ]);
    for other in &known {
        let fired = encoding.event(other);
        let fired = if event == Some(other.as_str()) {
            fired
        } else {
            encoding.not(fired)
        };
        asserts.push(fired);
    }
    asserts.extend(formals.iter().map(|f| encoding.holds(f)));
    let script = encoding.smt_lib(&asserts);
    let values = match solver.check(&script, &encoding.constants())? {
        Answer::Sat(values) => values,
        Answer::Unsat => return Ok(Move::Impossible),
        Answer::Unknown => return Ok(Move::Unknown),
    };
    let mut trace = encoding.trace(&values);
    trace.components = components.clone();
    let held = formals
        .iter()
        .all(|f| evaluate(f, groups, &trace) == Verdict::Holds);
    let kept = moved(formals, groups, &trace).is_none();
    let shown = shows(&trace, &groups[group], (from, to), event);
    Ok(if held && kept && shown {
        Move::Possible { trace }
    } else {
        Move::Mismatch { trace }
    })
}

/// Whether `trace` is started by `event` alone, or by none, and some
/// present subject of `group` goes from `from` to `to` in it.
fn shows(trace: &Trace, group: &Group, (from, to): (&str, &str), event: Option<&str>) -> bool {
    let subjects: Vec<String> = match trace.slots.get(&group.subject) {
        Some(slots) => (0..slots.len())
            .filter(|&i| slots[i].is_some())
            .map(|i| instance(&group.subject, i))
            .collect(),
        None => Vec::from([group.subject.clone()]),
    };
    let state = |subject: &String, value: &str| Fact::State {
        subject: subject.clone(),
        value: String::from(value),
    };
    let goes = subjects.iter().any(|s| {
        trace.ticks[PRE].contains(&state(s, from)) && trace.ticks[POST].contains(&state(s, to))
    });
    let fired: Vec<&str> = trace.ticks[POST]
        .iter()
        .filter_map(|fact| match fact {
            Fact::Event(e) => Some(e.as_str()),
            _ => None,
        })
        .collect();
    goes && fired == Vec::from_iter(event)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Trigger;
    use crate::slots::Slots;
    use crate::smt::tests::{event, groups, judged, pool, state, universe};
    use crate::solve::tests::{Brute, Fixed, Named};
    use alloc::string::ToString;
    use entail_dsl::Quantifier;

    /// Whether, by the evaluator alone, some step of `universe` with no
    /// component meets every one of `formals`, keeps their frame, starts
    /// with `event` alone, and takes `T` from `from` to `to`.
    fn can(formals: &[Formal], (from, to): (&str, &str), event: Option<&str>) -> bool {
        let groups = groups();
        let fired: BTreeSet<Fact> = event
            .map(|e| Fact::Event(e.to_string()))
            .into_iter()
            .collect();
        universe().iter().any(|trace| {
            let events: BTreeSet<Fact> = trace.ticks[POST]
                .iter()
                .filter(|f| matches!(f, Fact::Event(_)))
                .cloned()
                .collect();
            trace.components.is_empty()
                && judged(&groups, trace)
                && events == fired
                && trace.ticks[PRE].contains(&state(from))
                && trace.ticks[POST].contains(&state(to))
                && formals
                    .iter()
                    .all(|f| evaluate(f, &groups, trace) == Verdict::Holds)
                && moved(formals, &groups, trace).is_none()
        })
    }

    #[test]
    fn finds_a_move_exactly_when_one_exists() {
        let pool = pool();
        let groups = groups();
        let none = BTreeSet::new();
        let (mut possible, mut impossible) = (0, 0);
        for (i, a) in pool.iter().enumerate().step_by(13) {
            for b in pool[i..].iter().step_by(17) {
                let formals = [a.clone(), b.clone()];
                for (g, pair) in [
                    (0, ("On", "Off")),
                    (0, ("Off", "Off")),
                    (1, ("Cold", "Hot")),
                ] {
                    for event in [None, Some("E"), Some("F")] {
                        let mut brute = Brute {
                            downward: i % 2 == 0,
                        };
                        let found = can_move(
                            &formals,
                            &groups,
                            g,
                            pair,
                            event,
                            &none,
                            &Slots::default(),
                            &mut brute,
                        )
                        .unwrap();
                        let expected = can(&formals, pair, event);
                        match found {
                            Move::Possible { .. } => {
                                assert!(expected, "{formals:?} {pair:?} {event:?}");
                                possible += 1;
                            }
                            Move::Impossible => {
                                assert!(!expected, "{formals:?} {pair:?} {event:?}");
                                impossible += 1;
                            }
                            other => panic!("{other:?}"),
                        }
                    }
                }
            }
        }
        // Enough of both answers that each was tested.
        assert!(possible > 20 && impossible > 20, "{possible} {impossible}");
    }

    #[test]
    fn an_event_no_requirement_names_starts_the_step_alone() {
        let groups = groups();
        let none = BTreeSet::new();
        let on_e = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: Some(Trigger::Event("E".to_string())),
            negated: false,
            response: Vec::from([state("On")]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let formals = [on_e];
        let mut brute = Brute { downward: true };
        // `G` triggers nothing, so it leaves `T` where it is.
        let pair = ("Off", "On");
        let ask = |event, brute: &mut Brute| {
            let slots = Slots::default();
            can_move(&formals, &groups, 0, pair, event, &none, &slots, brute).unwrap()
        };
        assert_eq!(ask(Some("G"), &mut brute), Move::Impossible);
        let Move::Possible { trace } = ask(Some("E"), &mut brute) else {
            panic!()
        };
        assert_eq!(
            trace.ticks[POST]
                .iter()
                .filter(|f| **f == event("E"))
                .count(),
            1
        );
        assert!(!trace.ticks[POST].contains(&event("F")));
    }

    #[test]
    fn passes_on_what_the_solver_cannot_do_and_flags_a_wrong_model() {
        let groups = groups();
        let none = BTreeSet::new();
        let slots = Slots::default();
        let off = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: Some(Trigger::Event("E".to_string())),
            negated: false,
            response: Vec::from([state("Off")]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let formals = [off];
        let ask = |answer: Result<Answer, &'static str>| {
            let pair = ("On", "Off");
            can_move(
                &formals,
                &groups,
                0,
                pair,
                Some("E"),
                &none,
                &slots,
                &mut Fixed(answer),
            )
        };
        assert_eq!(ask(Ok(Answer::Unknown)), Ok(Move::Unknown));
        assert_eq!(ask(Ok(Answer::Unsat)), Ok(Move::Impossible));
        assert_eq!(ask(Err("no z3")), Err("no z3"));
        // Models every requirement accepts, but that start elsewhere, or
        // that another event than the one asked for starts.
        let stays = &["|E@1|", "|T=Off@0|", "|T=Off@1|", "|T=Hot@0|", "|T=Hot@1|"];
        let found = can_move(
            &formals,
            &groups,
            0,
            ("On", "Off"),
            Some("E"),
            &none,
            &slots,
            &mut Named(stays),
        );
        assert!(matches!(found, Ok(Move::Mismatch { .. })), "{found:?}");
        let other = &["|E@1|", "|T=On@0|", "|T=Off@1|", "|T=Hot@0|", "|T=Hot@1|"];
        let found = can_move(
            &formals,
            &groups,
            0,
            ("On", "Off"),
            Some("G"),
            &none,
            &slots,
            &mut Named(other),
        );
        assert!(matches!(found, Ok(Move::Mismatch { .. })), "{found:?}");
        let right: &'static [&'static str] =
            &["|E@1|", "|T=On@0|", "|T=Off@1|", "|T=Hot@0|", "|T=Hot@1|"];
        // A model with another event, with none, that does not move, that
        // moves the wrong way, or that breaks one value per group.
        for named in [
            &["|F@1|", "|T=On@0|", "|T=Off@1|", "|T=Hot@0|", "|T=Hot@1|"][..],
            &["|T=On@0|", "|T=Off@1|", "|T=Hot@0|", "|T=Hot@1|"],
            &["|E@1|", "|T=On@0|", "|T=On@1|", "|T=Hot@0|", "|T=Hot@1|"],
            &["|E@1|", "|T=Off@0|", "|T=On@1|", "|T=Hot@0|", "|T=Hot@1|"],
            &["|E@1|", "|T=On@0|", "|T=Off@1|", "|T=Hot@0|"],
        ] {
            let found = can_move(
                &formals,
                &groups,
                0,
                ("On", "Off"),
                Some("E"),
                &none,
                &slots,
                &mut Named(named),
            );
            assert!(
                matches!(found, Ok(Move::Mismatch { .. })),
                "{named:?} {found:?}"
            );
        }
        let found = can_move(
            &formals,
            &groups,
            0,
            ("On", "Off"),
            Some("E"),
            &none,
            &slots,
            &mut Named(right),
        );
        assert!(matches!(found, Ok(Move::Possible { .. })), "{found:?}");
    }
}
