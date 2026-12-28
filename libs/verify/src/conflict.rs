//! Conflicts: steps the system cannot answer, and invariants no state can
//! meet.
//!
//! Every requirement reads one step, so a spec can be met in runs of any
//! length exactly when some state meets every invariant, which
//! [`contradiction`] asks, and every step from such a state can be
//! answered, which [`conflict`] asks once per event. A step from a state
//! that meets the invariants is answered when some post-state and actions
//! meet every requirement, keep one value of each group, and keep the
//! value of each group no requirement that applies sets. That post-state
//! meets the invariants too, so by induction a system that answers every
//! step meets the spec forever. Any state that meets the invariants can
//! start a run, so every conflict reported is real: no system can avoid
//! it.
//!
//! [`conflict`] asks one query for each event: whether some pre-state that
//! meets the invariants leaves every behaviour of the system breaking some
//! requirement. The system's facts are bound by `forall`, so the solver
//! decides the whole question, and a plain query pinned to the pre-state
//! it names confirms that no behaviour answers it. Shrinking pins the same
//! step and drops one requirement at a time, so each of its queries has
//! no `forall`.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::eval::{Trace, Verdict, evaluate, holds_before, mixed, moved};
use crate::formal::{Fact, Formal, POST, PRE, events};
use crate::groups::Group;
use crate::smt::{Bound, Encoding, Pin, Side, Term};
use crate::solve::{Answer, Solver};

/// What a conflict check of one event found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Conflict {
    /// Every pre-state that meets the invariants leaves the system a way
    /// to answer the event. This rests on the solver's word alone.
    None,
    /// In `witness`, a pre-state that meets the invariants and the event,
    /// no behaviour meets the requirements at `requirements`, their
    /// indices in the order given. Leaving out any one of them would let
    /// the system answer that step, except those at `undecided`, a subset
    /// of `requirements` whose check could not decide. `framed` lists the
    /// indices of the groups that keeping their value, because no
    /// requirement that applies sets them, makes the step unanswerable:
    /// freed, the system could answer. That no behaviour exists rests on
    /// the solver's word; `witness` is checked to keep one value of each
    /// group, meet the invariants, and hold only the event.
    Found {
        requirements: Vec<usize>,
        undecided: Vec<usize>,
        framed: Vec<usize>,
        witness: Trace,
    },
    /// The solver could not decide.
    Unknown,
    /// The solver's models disagree: a pre-state it says defeats every
    /// behaviour, which [`evaluate`] shows breaks an invariant, a group,
    /// or the event, or which a behaviour it then finds answers, so the
    /// solver, its adapter, or the encoding has a bug.
    Mismatch { trace: Trace },
}

/// Checks whether some pre-state that meets the invariants of `formals`
/// leaves the system no answer to `event`, in a product with `components`,
/// in which each of `groups` holds exactly one value at each tick. On a
/// conflict it drops each requirement in turn, keeping it only if the
/// system could then answer the same step, or if that check cannot
/// decide, when it is reported as undecided. The frame always comes from
/// every one of `formals`, since it is the spec's, not one requirement's.
pub fn conflict<S: Solver>(
    formals: &[Formal],
    groups: &[Group],
    components: &BTreeSet<String>,
    event: &str,
    solver: &mut S,
) -> Result<Conflict, S::Error> {
    let check = Check {
        formals,
        groups,
        components,
    };
    let mut env = Encoding::step();
    env.fix_components(components);
    let mut asserts = Vec::from([env.exclusive_at(groups, PRE)]);
    asserts.extend(formals.iter().map(|f| env.holds_before(f)));
    // The step's one event is `event`.
    asserts.push(env.event(event));
    for other in events(formals).iter().filter(|e| *e != event) {
        let fired = env.event(other);
        asserts.push(env.not(fired));
    }
    // For every behaviour, some requirement breaks.
    let met = check.met(&mut env, formals, groups);
    asserts.push(env.not(met));
    env.bind(Some(Bound { side: Side::System }));
    let script = env.smt_lib(&asserts);
    let mut witness = match solver.check(&script, &env.constants())? {
        Answer::Sat(values) => env.trace(&values),
        Answer::Unsat => return Ok(Conflict::None),
        Answer::Unknown => return Ok(Conflict::Unknown),
    };
    witness.components = components.clone();
    let events: Vec<&Fact> = witness.ticks[POST].iter().collect();
    let valid = mixed(groups, &witness, PRE).is_none()
        && formals.iter().all(|f| holds_before(f, &witness))
        && events == [&Fact::Event(String::from(event))];
    if !valid {
        return Ok(Conflict::Mismatch { trace: witness });
    }
    let everyone: Vec<usize> = (0..formals.len()).collect();
    match check.respond(&everyone, &witness, None, solver)? {
        Reply::None => {}
        Reply::Unknown => return Ok(Conflict::Unknown),
        // A behaviour that answers the step the first query said none
        // could.
        Reply::Behaviour(run) => return Ok(Conflict::Mismatch { trace: run }),
    }
    // A requirement that holds in every behaviour from the witness, such
    // as one another event triggers, never takes part, and a group whose
    // frame holds in every one, because a requirement that applies sets
    // it, never blocks the step; neither needs a query.
    let mut sys = check.pinned(&witness);
    let mut kept = everyone;
    let mut undecided = Vec::new();
    for (dropped, formal) in formals.iter().enumerate() {
        let rest: Vec<usize> = kept.iter().copied().filter(|&i| i != dropped).collect();
        if sys.holds(formal).is_true() {
            kept = rest;
            continue;
        }
        match check.respond(&rest, &witness, None, solver)? {
            Reply::None => kept = rest,
            Reply::Unknown => undecided.push(dropped),
            Reply::Behaviour(_) => {}
        }
    }
    let mut framed = Vec::new();
    for (g, group) in groups.iter().enumerate() {
        if sys.frame(formals, core::slice::from_ref(group)).is_true() {
            continue;
        }
        if let Reply::Behaviour(_) = check.respond(&kept, &witness, Some(g), solver)? {
            framed.push(g);
        }
    }
    Ok(Conflict::Found {
        requirements: kept,
        undecided,
        framed,
        witness,
    })
}

/// What the system can do in one step.
#[derive(Debug, PartialEq, Eq)]
enum Reply {
    /// No behaviour meets every requirement.
    None,
    /// The solver could not decide.
    Unknown,
    /// This step, the environment's facts with a behaviour's, meets them.
    Behaviour(Trace),
}

/// What every query of one conflict check shares.
struct Check<'a> {
    formals: &'a [Formal],
    groups: &'a [Group],
    components: &'a BTreeSet<String>,
}

impl Check<'_> {
    /// That the step meets every one of `chosen`, keeps one value of each
    /// group in the post-state, and keeps the frame of `framed`, from
    /// every requirement of the check.
    fn met(&self, encoding: &mut Encoding, chosen: &[Formal], framed: &[Group]) -> Term {
        let mut met: Vec<Term> = chosen.iter().map(|f| encoding.holds(f)).collect();
        met.push(encoding.exclusive_at(self.groups, POST));
        met.push(encoding.frame(self.formals, framed));
        encoding.all(&met)
    }

    /// An encoding of the product with the environment's facts, the
    /// pre-state and the event, pinned to `witness`'s.
    fn pinned(&self, witness: &Trace) -> Encoding {
        let mut sys = Encoding::step();
        sys.fix_components(self.components);
        let ticks = witness.ticks.iter().enumerate();
        let truths = ticks
            .flat_map(|(t, facts)| facts.iter().map(move |fact| (fact.clone(), t)))
            .collect();
        sys.pin(Some(Pin {
            side: Side::Environment,
            truths,
        }));
        sys
    }

    /// Whether some behaviour meets every requirement at `chosen` in
    /// `witness`, a pre-state and an event, with every group's frame but
    /// that of the group at `free`, if any.
    fn respond<S: Solver>(
        &self,
        chosen: &[usize],
        witness: &Trace,
        free: Option<usize>,
        solver: &mut S,
    ) -> Result<Reply, S::Error> {
        let mut sys = self.pinned(witness);
        let chosen: Vec<Formal> = chosen.iter().map(|&i| self.formals[i].clone()).collect();
        let framed: Vec<Group> = self
            .groups
            .iter()
            .enumerate()
            .filter(|&(g, _)| Some(g) != free)
            .map(|(_, group)| group.clone())
            .collect();
        let met = self.met(&mut sys, &chosen, &framed);
        let script = sys.smt_lib(&[met]);
        Ok(match solver.check(&script, &sys.constants())? {
            Answer::Unsat => Reply::None,
            Answer::Unknown => Reply::Unknown,
            Answer::Sat(values) => {
                let mut run = sys.trace(&values);
                run.components = self.components.clone();
                for (facts, environment) in run.ticks.iter_mut().zip(&witness.ticks) {
                    facts.extend(environment.iter().cloned());
                }
                Reply::Behaviour(run)
            }
        })
    }
}

/// What a check that the invariants can hold found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Contradiction {
    /// This step, with no event, meets every requirement: its state meets
    /// every invariant.
    None { trace: Trace },
    /// No state meets the requirements at `requirements`, their indices in
    /// the order given, so no run can start. Leaving out any one of them
    /// would let one, except those at `undecided`, whose check could not
    /// decide. This rests on the solver's word alone.
    Found {
        requirements: Vec<usize>,
        undecided: Vec<usize>,
    },
    /// The solver could not decide.
    Unknown,
    /// The solver's model is a step that [`evaluate`] or [`moved`] rejects,
    /// so the solver, its adapter, or the encoding has a bug.
    Mismatch { trace: Trace },
}

/// Checks whether some state meets every invariant of `formals` in a
/// product with `components`, in which each of `groups` holds exactly one
/// value. It asks for a step that no event starts, which leaves every
/// state as it was, so only the invariants constrain it. With none, it
/// drops each requirement in turn as [`conflict`] does.
pub fn contradiction<S: Solver>(
    formals: &[Formal],
    groups: &[Group],
    components: &BTreeSet<String>,
    solver: &mut S,
) -> Result<Contradiction, S::Error> {
    let everyone: Vec<usize> = (0..formals.len()).collect();
    match still(formals, &everyone, groups, components, solver)? {
        Still::Unknown => return Ok(Contradiction::Unknown),
        Still::Step(trace) => {
            let held = formals
                .iter()
                .all(|f| evaluate(f, groups, &trace) == Verdict::Holds);
            let kept = moved(formals, groups, &trace).is_none();
            return Ok(if held && kept {
                Contradiction::None { trace }
            } else {
                Contradiction::Mismatch { trace }
            });
        }
        Still::None => {}
    }
    // A step with no event meets every requirement but an invariant
    // whatever its state, by doing nothing, so only invariants need a
    // query.
    let mut kept = everyone;
    let mut undecided = Vec::new();
    for dropped in 0..formals.len() {
        let rest: Vec<usize> = kept.iter().copied().filter(|&i| i != dropped).collect();
        if !formals[dropped].invariant() {
            kept = rest;
            continue;
        }
        match still(formals, &rest, groups, components, solver)? {
            Still::None => kept = rest,
            Still::Unknown => undecided.push(dropped),
            Still::Step(_) => {}
        }
    }
    Ok(Contradiction::Found {
        requirements: kept,
        undecided,
    })
}

/// Whether a step with no event can meet requirements.
enum Still {
    None,
    Unknown,
    Step(Trace),
}

/// Whether a step that none of the events of `formals` starts can meet
/// every requirement at `chosen`, with one value of each of `groups` and
/// the frame of every one of `formals`.
fn still<S: Solver>(
    formals: &[Formal],
    chosen: &[usize],
    groups: &[Group],
    components: &BTreeSet<String>,
    solver: &mut S,
) -> Result<Still, S::Error> {
    let mut encoding = Encoding::step();
    encoding.fix_components(components);
    let mut asserts = Vec::from([encoding.exclusive(groups), encoding.frame(formals, groups)]);
    for event in events(formals) {
        let fired = encoding.event(&event);
        asserts.push(encoding.not(fired));
    }
    asserts.extend(chosen.iter().map(|&i| encoding.holds(&formals[i])));
    let script = encoding.smt_lib(&asserts);
    Ok(match solver.check(&script, &encoding.constants())? {
        Answer::Sat(values) => {
            let mut trace = encoding.trace(&values);
            trace.components = components.clone();
            Still::Step(trace)
        }
        Answer::Unsat => Still::None,
        Answer::Unknown => Still::Unknown,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::smt::tests::{
        event, groups, judged, kind_groups, kind_pool, kind_universe, pool, state, universe, x,
    };
    use crate::solve::tests::{Brute, Fixed, Named};
    use alloc::string::ToString;
    use alloc::vec;
    use entail_dsl::Quantifier;

    /// Whether, by the evaluator alone, some step of `universe` that
    /// shares `witness`'s pre-state and event meets every one of `chosen`,
    /// keeps one value of each of `groups`, and keeps the frame of
    /// `formals` on every group but `free`.
    fn answered(
        groups: &[Group],
        steps: &[Trace],
        formals: &[Formal],
        chosen: &[&Formal],
        witness: &Trace,
        free: Option<usize>,
    ) -> bool {
        let framed: Vec<Group> = groups
            .iter()
            .enumerate()
            .filter(|&(g, _)| Some(g) != free)
            .map(|(_, group)| group.clone())
            .collect();
        let event = |trace: &Trace| -> BTreeSet<Fact> {
            let events = trace.ticks[POST]
                .iter()
                .filter(|f| matches!(f, Fact::Event(_)));
            events.cloned().collect()
        };
        steps.iter().any(|trace| {
            trace.components == witness.components
                && trace.ticks[PRE] == witness.ticks[PRE]
                && event(trace) == event(witness)
                && chosen
                    .iter()
                    .all(|f| evaluate(f, groups, trace) == Verdict::Holds)
                && moved(formals, &framed, trace).is_none()
        })
    }

    /// Each pre-state and event of `universe`, with no post-state, that
    /// meets the invariants of `formals` and that no behaviour in `steps`
    /// answers, by the evaluator alone.
    fn defeats(
        groups: &[Group],
        universe: &[Trace],
        steps: &[Trace],
        formals: &[Formal],
        event_name: &str,
        components: &BTreeSet<String>,
    ) -> Vec<Trace> {
        let all: Vec<&Formal> = formals.iter().collect();
        let fact = event(event_name);
        universe
            .iter()
            .filter(|trace| {
                trace.components == *components
                    && trace.ticks[POST] == BTreeSet::from([fact.clone()])
                    && mixed(groups, trace, PRE).is_none()
                    && formals.iter().all(|f| holds_before(f, trace))
                    && !answered(groups, steps, formals, &all, trace, None)
            })
            .cloned()
            .collect()
    }

    #[test]
    fn finds_a_conflict_exactly_when_one_exists_and_shrinks_it() {
        let products = [BTreeSet::new(), BTreeSet::from(["D".to_string()])];
        let found = conflicts_agree(&groups(), &universe(), &pool(), &products, (3, 7));
        assert!(found > 20, "{found}");
    }

    #[test]
    fn finds_a_conflict_over_values_with_kinds_exactly_when_one_exists() {
        let products = [BTreeSet::new()];
        let found = conflicts_agree(
            &kind_groups(),
            &kind_universe(),
            &kind_pool(),
            &products,
            (7, 13),
        );
        assert!(found > 10, "{found}");
    }

    /// That `conflict` on `E`, for pairs of `pool` taken `strides` apart
    /// in each of `products`, finds a conflict exactly when a brute-force
    /// search of `universe` with the evaluator does, and that it shrinks
    /// it to a smallest set and the groups whose frame blocks it. Returns
    /// how many it found.
    fn conflicts_agree(
        groups: &[Group],
        universe: &[Trace],
        pool: &[Formal],
        products: &[BTreeSet<String>],
        strides: (usize, usize),
    ) -> usize {
        // Built once, with the steps the evaluator judges.
        let steps: Vec<Trace> = universe
            .iter()
            .filter(|t| judged(groups, t))
            .cloned()
            .collect();
        let mut found = 0;
        for (i, a) in pool.iter().enumerate().step_by(strides.0) {
            for b in pool[i..].iter().step_by(strides.1) {
                let formals = [a.clone(), b.clone()];
                for components in products {
                    let mut brute = Brute {
                        downward: found % 2 == 0,
                    };
                    let result = conflict(&formals, groups, components, "E", &mut brute).unwrap();
                    let defeated = defeats(groups, universe, &steps, &formals, "E", components);
                    let Conflict::Found {
                        requirements,
                        undecided,
                        framed,
                        witness,
                    } = result
                    else {
                        assert_eq!(result, Conflict::None, "{formals:?}");
                        assert!(defeated.is_empty(), "{formals:?} {defeated:?}");
                        continue;
                    };
                    found += 1;
                    assert!(defeated.contains(&witness), "{formals:?} {witness:?}");
                    assert!(undecided.is_empty());
                    // The set alone cannot be answered, and without any
                    // one of it, it can.
                    let chosen: Vec<&Formal> = requirements.iter().map(|&i| &formals[i]).collect();
                    assert!(!answered(groups, &steps, &formals, &chosen, &witness, None));
                    for k in 0..chosen.len() {
                        let mut rest = chosen.clone();
                        rest.remove(k);
                        assert!(
                            answered(groups, &steps, &formals, &rest, &witness, None),
                            "{formals:?}"
                        );
                    }
                    // Each group named as framed answers the step once freed.
                    for g in 0..groups.len() {
                        let freed = answered(groups, &steps, &formals, &chosen, &witness, Some(g));
                        assert_eq!(framed.contains(&g), freed, "{formals:?}");
                    }
                }
            }
        }
        found
    }

    fn s(text: &str) -> String {
        text.to_string()
    }

    fn formal(trigger: Option<&str>, scope: &[Fact], negated: bool, response: Fact) -> Formal {
        Formal {
            components: Vec::new(),
            scope: scope.iter().map(|fact| Vec::from([fact.clone()])).collect(),
            trigger: trigger.map(s),
            negated,
            response: Vec::from([response]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        }
    }

    #[test]
    fn a_change_nobody_wrote_down_is_named() {
        // While Off, on E, be Hot; an invariant: while Hot, be On. Mode
        // keeps Off, because no requirement on E sets it.
        let groups = groups();
        let heat = formal(Some("E"), &[state("Off")], false, state("Hot"));
        let rule = formal(None, &[state("Hot")], false, state("On"));
        let formals = [heat.clone(), rule.clone()];
        let found = conflict(
            &formals,
            &groups,
            &BTreeSet::new(),
            "E",
            &mut Brute { downward: false },
        );
        let Ok(Conflict::Found {
            requirements,
            framed,
            witness,
            ..
        }) = found
        else {
            panic!("{found:?}");
        };
        assert_eq!((requirements, framed), (vec![0, 1], vec![0]));
        // One that does not apply on `E` is dropped, wherever it is.
        let other = formal(Some("F"), &[], false, x());
        let three = [other, heat.clone(), rule.clone()];
        let found = conflict(
            &three,
            &groups,
            &BTreeSet::new(),
            "E",
            &mut Brute { downward: true },
        );
        let Ok(Conflict::Found { requirements, .. }) = found else {
            panic!("{found:?}");
        };
        assert_eq!(requirements, [1, 2]);
        assert_eq!(
            witness.ticks,
            [
                BTreeSet::from([state("Off"), state("Cold")]),
                BTreeSet::from([event("E")])
            ]
        );
        // Setting Mode on E too answers it.
        let on = formal(Some("E"), &[state("Off")], false, state("On"));
        let fixed = [heat, rule, on];
        let found = conflict(
            &fixed,
            &groups,
            &BTreeSet::new(),
            "E",
            &mut Brute { downward: true },
        );
        assert_eq!(found, Ok(Conflict::None));
        // So does an event no requirement here reacts to: nothing changes.
        let found = conflict(
            &formals,
            &groups,
            &BTreeSet::new(),
            "F",
            &mut Brute { downward: true },
        );
        assert_eq!(found, Ok(Conflict::None));
    }

    #[test]
    fn passes_on_what_the_solver_cannot_do_and_flags_a_wrong_model() {
        let groups = groups();
        let none = BTreeSet::new();
        let formals = [formal(Some("E"), &[], false, x())];
        let unknown = conflict(
            &formals,
            &groups,
            &none,
            "E",
            &mut Fixed(Ok(Answer::Unknown)),
        );
        assert_eq!(unknown, Ok(Conflict::Unknown));
        let failed = conflict(&formals, &groups, &none, "E", &mut Fixed(Err("no z3")));
        assert_eq!(failed, Err("no z3"));
        // A witness with no states, two events, a broken invariant, or a
        // step the solver then answers.
        let invariant = formal(None, &[], true, state("Off"));
        let both = [formals[0].clone(), invariant];
        let two = [formals[0].clone(), formal(Some("F"), &[], false, x())];
        // Each but the last is wrong in one way only, and the solver then
        // finds no behaviour, so only the check of the witness flags it.
        for (formals, named) in [
            (
                &formals[..],
                &["|E@1|", "|T=On@0|", "|T=Off@0|", "|T=Hot@0|"][..],
            ),
            (&formals[..], &["|E@1|", "|T=On@0|"]),
            (&two[..], &["|E@1|", "|F@1|", "|T=On@0|", "|T=Hot@0|"]),
            (&formals[..], &["|T=On@0|", "|T=Hot@0|"]),
            (&both[..], &["|E@1|", "|T=Off@0|", "|T=Hot@0|"]),
        ] {
            let mut first = First(Some(Named(named)));
            let found = conflict(formals, &groups, &none, "E", &mut first).unwrap();
            assert!(matches!(found, Conflict::Mismatch { .. }), "{named:?}");
        }
        // The same witness, valid, which the solver then answers.
        let named = &["|E@1|", "|T=On@0|", "|T=Hot@0|"];
        let found = conflict(&formals, &groups, &none, "E", &mut Named(named)).unwrap();
        assert!(matches!(found, Conflict::Mismatch { .. }), "{found:?}");
        let mut first = First(Some(Named(named)));
        let found = conflict(&formals, &groups, &none, "E", &mut first).unwrap();
        assert!(matches!(found, Conflict::Found { .. }), "{found:?}");
        // One that defeats every behaviour, then an undecided check.
        let defeated = Answers(vec![
            Answer::Sat(vec![true, false, true, false, true]),
            Answer::Unsat,
            Answer::Unknown,
        ]);
        let mut answers = defeated;
        let found = conflict(&formals, &groups, &none, "E", &mut answers).unwrap();
        let Conflict::Found { undecided, .. } = found else {
            panic!("{found:?}");
        };
        assert_eq!(undecided, [0]);
        // Or an undecided confirmation.
        let mut answers = Answers(vec![
            Answer::Sat(vec![true, false, true, false, true]),
            Answer::Unknown,
        ]);
        let found = conflict(&formals, &groups, &none, "E", &mut answers);
        assert_eq!(found, Ok(Conflict::Unknown));
    }

    /// A solver that counts the scripts it passes to the one it wraps.
    struct Counting<S>(S, usize);

    impl<S: Solver> Solver for Counting<S> {
        type Error = S::Error;

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, S::Error> {
            self.1 += 1;
            self.0.check(script, constants)
        }
    }

    #[test]
    fn asks_only_what_could_change_the_answer() {
        // `heat` and `rule` conflict on `E` from Off and Cold. The two on
        // `F` hold whatever the system does on `E`, and `heat` sets Heat,
        // so only Mode's frame is asked about: the conflict query, its
        // confirmation, one query for each of `heat` and `rule`, and one
        // for Mode.
        let groups = groups();
        let heat = formal(Some("E"), &[state("Off")], false, state("Hot"));
        let rule = formal(None, &[state("Hot")], false, state("On"));
        let on_f = formal(Some("F"), &[], false, x());
        let off_f = formal(Some("F"), &[], false, state("Off"));
        let formals = [on_f, heat, off_f, rule];
        let mut counting = Counting(Brute { downward: true }, 0);
        let found = conflict(&formals, &groups, &BTreeSet::new(), "E", &mut counting);
        let Ok(Conflict::Found {
            requirements,
            framed,
            ..
        }) = found
        else {
            panic!("{found:?}");
        };
        assert_eq!((requirements, framed, counting.1), (vec![1, 3], vec![0], 5));
        // No state meets `on` and `off` together; the two that are not
        // invariants need no query to drop.
        let on = formal(None, &[], false, state("On"));
        let off = formal(None, &[], false, state("Off"));
        let act = formal(Some("E"), &[], false, x());
        let hot = formal(Some("E"), &[], false, state("Hot"));
        let mut counting = Counting(Brute { downward: true }, 0);
        let found = contradiction(
            &[act, on, hot, off],
            &groups,
            &BTreeSet::new(),
            &mut counting,
        );
        assert_eq!(
            (found, counting.1),
            (
                Ok(Contradiction::Found {
                    requirements: vec![1, 3],
                    undecided: Vec::new(),
                }),
                3
            )
        );
    }

    /// A solver that answers its first query as `Named` does, then `Unsat`.
    struct First(Option<Named>);

    impl Solver for First {
        type Error = ();

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, ()> {
            match self.0.take() {
                Some(mut named) => named.check(script, constants),
                None => Ok(Answer::Unsat),
            }
        }
    }

    /// A solver that gives its answers in turn, then `Unsat`.
    struct Answers(Vec<Answer>);

    impl Solver for Answers {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            Ok(if self.0.is_empty() {
                Answer::Unsat
            } else {
                self.0.remove(0)
            })
        }
    }

    #[test]
    fn finds_invariants_no_state_meets_and_shrinks_them() {
        let groups = groups();
        let none = BTreeSet::new();
        let on = formal(None, &[], false, state("On"));
        let off = formal(None, &[], false, state("Off"));
        let hot = formal(None, &[state("On")], false, state("Hot"));
        let act = formal(Some("E"), &[], false, x());
        let met = contradiction(
            &[on.clone(), hot.clone(), act.clone()],
            &groups,
            &none,
            &mut Brute { downward: true },
        );
        let Ok(Contradiction::None { trace }) = met else {
            panic!("{met:?}");
        };
        assert_eq!(
            trace.ticks[PRE],
            BTreeSet::from([state("On"), state("Hot")])
        );
        // No event starts it, so the states stay.
        let states: BTreeSet<Fact> = trace.ticks[POST]
            .iter()
            .filter(|f| matches!(f, Fact::State { .. }))
            .cloned()
            .collect();
        assert_eq!(trace.ticks[PRE], states);
        assert!(!trace.ticks[POST].contains(&event("E")));
        let found = contradiction(
            &[act, on, hot, off],
            &groups,
            &none,
            &mut Brute { downward: false },
        );
        assert_eq!(
            found,
            Ok(Contradiction::Found {
                requirements: vec![1, 3],
                undecided: Vec::new(),
            })
        );
        // Only in a product with the component.
        let mut present = formal(None, &[], false, state("Off"));
        present.components = vec![s("D")];
        let pair = [formal(None, &[], false, state("On")), present];
        let met = contradiction(&pair, &groups, &none, &mut Brute { downward: false });
        assert!(matches!(met, Ok(Contradiction::None { .. })), "{met:?}");
        let with = BTreeSet::from([s("D")]);
        let found = contradiction(&pair, &groups, &with, &mut Brute { downward: false });
        assert!(
            matches!(found, Ok(Contradiction::Found { .. })),
            "{found:?}"
        );
        // What the solver cannot do, and a model that breaks one.
        let found = contradiction(&pair, &groups, &none, &mut Fixed(Ok(Answer::Unknown)));
        assert_eq!(found, Ok(Contradiction::Unknown));
        let found = contradiction(&pair, &groups, &none, &mut Fixed(Err("no z3")));
        assert_eq!(found, Err("no z3"));
        let wrong = contradiction(
            &pair,
            &groups,
            &none,
            &mut Named(&["|T=Off@0|", "|T=Off@1|", "|T=Hot@0|", "|T=Hot@1|"]),
        );
        assert!(
            matches!(wrong, Ok(Contradiction::Mismatch { .. })),
            "{wrong:?}"
        );
        let moving = contradiction(
            &pair,
            &groups,
            &none,
            &mut Named(&["|T=On@0|", "|T=On@1|", "|T=Hot@0|", "|T=Cold@1|"]),
        );
        assert!(
            matches!(moving, Ok(Contradiction::Mismatch { .. })),
            "{moving:?}"
        );
        // Dropping the first cannot be decided, so it stays; dropping the
        // second leaves no state either, so it goes.
        let mut answers = Answers(vec![Answer::Unsat, Answer::Unknown]);
        let found = contradiction(&pair, &groups, &none, &mut answers);
        assert_eq!(
            found,
            Ok(Contradiction::Found {
                requirements: vec![0],
                undecided: vec![0],
            })
        );
    }
}
