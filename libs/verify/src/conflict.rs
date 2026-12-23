//! Conflicts: environments in which the system cannot meet every
//! requirement at once.
//!
//! Asking whether one run meets every requirement misses nearly every
//! conflict, because the solver can simply leave out the events a
//! requirement reacts to. The question is instead whether some
//! environment, the events and input states, leaves the system no way to
//! meet them all. [`conflict`] asks it in one query: whether there is an
//! environment such that, for every system behaviour, its actions and
//! other states, some requirement breaks. The system's facts are bound by
//! `forall`, so the solver decides the whole question, and a second, plain
//! query under the environment it names confirms that no behaviour
//! answers it. The system sees the whole environment in advance, which is
//! weaker than FRET's realizability check, so a conflict reported here is
//! one no system could avoid, while some conflicts a reactive system would
//! meet go unreported.
//!
//! Finding a conflict takes one environment, and solvers find one fast.
//! Proving there is none means a behaviour for every environment, and
//! where the system must react to each event, as `log Reading within 1 s`
//! after every reading, the solver often cannot, and answers unknown.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::eval::{Trace, Verdict, evaluate};
use crate::formal::{Fact, Formal};
use crate::groups::Group;
use crate::smt::{Bound, Encoding, Pin, Side, Term};
use crate::solve::{Answer, Solver};

/// What a conflict check found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Conflict {
    /// Within the bound, every environment that keeps the quiet-tick
    /// assumption and one value of each input group leaves the system a
    /// way to meet every requirement. A longer trace might not, and this
    /// rests on the solver's word alone.
    None,
    /// Under `witness`, the environment's events and input states, no
    /// system behaviour meets the requirements at `requirements`, their
    /// indices in the order given. Leaving out any one of them would let
    /// the system meet the rest under every environment, except those at
    /// `undecided`, a subset of `requirements` whose check could not
    /// decide. That no behaviour exists rests on the solver's word;
    /// `witness` is checked to keep the quiet-tick assumption and the
    /// input groups, and holds only the events the conflict needs: without
    /// any one of them, a behaviour answers it, or the solver could not
    /// say.
    Found {
        requirements: Vec<usize>,
        undecided: Vec<usize>,
        witness: Trace,
    },
    /// The solver could not decide.
    Unknown,
    /// The solver's models disagree: an environment it says defeats every
    /// behaviour, which [`evaluate`] shows breaks the quiet-tick
    /// assumption or an input group, or which a behaviour it then finds
    /// answers, so the solver, its adapter, or the encoding has a bug.
    Mismatch { trace: Trace },
}

/// Checks `formals` for a conflict in a product with `features`, over
/// runs `ticks` ticks long, in which each of `groups` holds exactly one
/// value at every tick. Events and the states of input groups are the
/// environment's; actions and every other state are the system's. On a
/// conflict it drops each requirement in turn, keeping it only if the
/// conflict goes away without it, or if that check cannot decide, when it
/// is reported as undecided. It then drops each event of the witness in
/// turn while no behaviour answers what is left.
pub fn conflict<S: Solver>(
    formals: &[Formal],
    groups: &[Group],
    features: &BTreeSet<String>,
    ticks: usize,
    solver: &mut S,
) -> Result<Conflict, S::Error> {
    let inputs: Vec<Group> = groups.iter().filter(|g| g.input).cloned().collect();
    let check = Check {
        groups,
        values: inputs
            .iter()
            .flat_map(|g| g.values.iter().map(|v| (g.subject.clone(), v.clone())))
            .collect(),
        inputs,
        features,
        ticks,
    };
    let mut kept: Vec<usize> = (0..formals.len()).collect();
    let mut witness = match check.defeat(formals, &kept, solver)? {
        Conflict::Found { witness, .. } => witness,
        other => return Ok(other),
    };
    let mut undecided = Vec::new();
    for dropped in 0..formals.len() {
        let rest: Vec<usize> = kept.iter().copied().filter(|&i| i != dropped).collect();
        match check.defeat(formals, &rest, solver)? {
            Conflict::Found {
                witness: smaller, ..
            } => {
                kept = rest;
                witness = smaller;
            }
            Conflict::Mismatch { trace } => return Ok(Conflict::Mismatch { trace }),
            Conflict::Unknown => undecided.push(dropped),
            Conflict::None => {}
        }
    }
    let chosen: Vec<&Formal> = kept.iter().map(|&i| &formals[i]).collect();
    let events: Vec<(Fact, usize)> = facts(&witness)
        .into_iter()
        .filter(|(fact, _)| matches!(fact, Fact::Event(_)))
        .collect();
    for (event, t) in events {
        let mut fewer = witness.clone();
        fewer.ticks[t].remove(&event);
        if check.respond(&chosen, &fewer, solver)? == Reply::None {
            witness = fewer;
        }
    }
    Ok(Conflict::Found {
        requirements: kept,
        undecided,
        witness,
    })
}

/// What the system can do under one environment.
#[derive(Debug, PartialEq, Eq)]
enum Reply {
    /// No behaviour meets every requirement.
    None,
    /// The solver could not decide.
    Unknown,
    /// This run, the environment's facts with a behaviour's, meets them.
    Behaviour(Trace),
}

/// What every query of one conflict check shares.
struct Check<'a> {
    groups: &'a [Group],
    /// The input groups, which the environment sets.
    inputs: Vec<Group>,
    /// Their values, as `(subject, value)`.
    values: BTreeSet<(String, String)>,
    features: &'a BTreeSet<String>,
    ticks: usize,
}

impl Check<'_> {
    /// Looks for an environment that defeats every system behaviour under
    /// the requirements at `chosen`. A conflict comes back with `chosen` as
    /// its requirements.
    fn defeat<S: Solver>(
        &self,
        formals: &[Formal],
        chosen: &[usize],
        solver: &mut S,
    ) -> Result<Conflict, S::Error> {
        let requirements = chosen.to_vec();
        let chosen: Vec<&Formal> = chosen.iter().map(|&i| &formals[i]).collect();
        let mut env = Encoding::over(self.ticks);
        env.fix_features(self.features);
        let mut asserts: Vec<Term> = chosen.iter().map(|f| env.quiet(f)).collect();
        asserts.push(env.exclusive(&self.inputs));
        // For every behaviour that keeps one value of each group, some
        // requirement breaks.
        let mut met: Vec<Term> = chosen.iter().map(|f| env.holds(f)).collect();
        met.push(env.exclusive(self.groups));
        let met = env.all(&met);
        asserts.push(env.not(met));
        env.bind(Some(Bound {
            side: Side::System,
            inputs: self.values.clone(),
        }));
        let script = env.smt_lib(&asserts);
        let mut witness = match solver.check(&script, &env.constants())? {
            Answer::Sat(values) => env.trace(&values),
            Answer::Unsat => return Ok(Conflict::None),
            Answer::Unknown => return Ok(Conflict::Unknown),
        };
        witness.features = self.features.clone();
        // The evaluator checks the environment's own assumptions before it
        // judges anything else.
        let broken = chosen.iter().any(|f| {
            let verdict = evaluate(f, &self.inputs, &witness);
            matches!(verdict, Verdict::Burst { .. } | Verdict::NotOneValue { .. })
        });
        if broken {
            return Ok(Conflict::Mismatch { trace: witness });
        }
        match self.respond(&chosen, &witness, solver)? {
            Reply::None => Ok(Conflict::Found {
                requirements,
                undecided: Vec::new(),
                witness,
            }),
            Reply::Unknown => Ok(Conflict::Unknown),
            // A behaviour that answers the environment the first query
            // said none could.
            Reply::Behaviour(run) => Ok(Conflict::Mismatch { trace: run }),
        }
    }

    /// Whether some behaviour meets every one of `chosen` under `witness`,
    /// an environment that keeps the quiet-tick assumption.
    fn respond<S: Solver>(
        &self,
        chosen: &[&Formal],
        witness: &Trace,
        solver: &mut S,
    ) -> Result<Reply, S::Error> {
        let mut sys = Encoding::over(self.ticks);
        sys.fix_features(self.features);
        sys.pin(Some(Pin {
            side: Side::Environment,
            inputs: self.values.clone(),
            truths: facts(witness),
        }));
        // The events are pinned to the witness, which keeps the quiet-tick
        // assumption, so `quiet` would add nothing here.
        let mut asserts: Vec<Term> = chosen.iter().map(|f| sys.holds(f)).collect();
        asserts.push(sys.exclusive(self.groups));
        let script = sys.smt_lib(&asserts);
        Ok(match solver.check(&script, &sys.constants())? {
            Answer::Unsat => Reply::None,
            Answer::Unknown => Reply::Unknown,
            Answer::Sat(values) => {
                let mut run = sys.trace(&values);
                run.features = self.features.clone();
                for (facts, environment) in run.ticks.iter_mut().zip(&witness.ticks) {
                    facts.extend(environment.iter().cloned());
                }
                Reply::Behaviour(run)
            }
        })
    }
}

/// Each fact of `trace` with a tick it is true at.
fn facts(trace: &Trace) -> BTreeSet<(Fact, usize)> {
    let ticks = trace.ticks.iter().enumerate();
    ticks
        .flat_map(|(t, facts)| facts.iter().map(move |fact| (fact.clone(), t)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::{Mode, Timing};
    use crate::solve::tests::{Brute, Fixed, Named};
    use alloc::string::ToString;

    fn action(name: &str) -> Fact {
        Fact::Action {
            system: "T".to_string(),
            action: name.to_string(),
            object: None,
        }
    }

    fn on() -> Fact {
        Fact::State {
            subject: "T".to_string(),
            value: "On".to_string(),
        }
    }

    fn formal(trigger: Option<&str>, timing: Timing, response: Fact) -> Formal {
        Formal {
            features: Vec::new(),
            scope: Vec::new(),
            trigger: trigger.map(str::to_string),
            timing,
            response,
        }
    }

    fn mode(input: bool) -> Group {
        Group {
            subject: "T".to_string(),
            name: "Mode".to_string(),
            values: Vec::from(["On".to_string(), "Off".to_string()]),
            input,
        }
    }

    /// A solver that answers each script in turn from `answers`: the
    /// names a model makes true, or `None` for no model, then no model.
    struct Scripted(Vec<Option<&'static [&'static str]>>);

    impl Solver for Scripted {
        type Error = ();

        fn check(&mut self, _: &str, constants: &[String]) -> Result<Answer, ()> {
            if self.0.is_empty() {
                return Ok(Answer::Unsat);
            }
            Ok(match self.0.remove(0) {
                Some(named) => {
                    let values = constants.iter().map(|c| named.contains(&c.as_str()));
                    Answer::Sat(values.collect())
                }
                None => Answer::Unsat,
            })
        }
    }

    /// Brute force, except that it cannot decide the first `unknowns`
    /// scripts that name `E` but not `F`: the check without requirement 1
    /// of `independent`.
    struct Flaky {
        unknowns: usize,
        brute: Brute,
    }

    impl Solver for Flaky {
        type Error = ();

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, ()> {
            let without_f = script.contains("|E@") && !script.contains("|F@");
            if without_f && self.unknowns > 0 {
                self.unknowns -= 1;
                return Ok(Answer::Unknown);
            }
            self.brute.check(script, constants)
        }
    }

    /// Three requirements of which the first and last conflict.
    fn independent() -> [Formal; 3] {
        [
            formal(Some("E"), Timing::Immediately, action("x")),
            formal(Some("F"), Timing::Immediately, action("y")),
            formal(None, Timing::Never, action("x")),
        ]
    }

    /// The check with no features, over 2 ticks.
    fn check<S: Solver>(formals: &[Formal], groups: &[Group], solver: &mut S) -> Conflict {
        let found = conflict(formals, groups, &BTreeSet::new(), 2, solver);
        found.ok().unwrap()
    }

    fn requirements(found: &Conflict) -> &[usize] {
        let Conflict::Found { requirements, .. } = found else {
            panic!("{found:?}");
        };
        requirements
    }

    #[test]
    fn finds_an_event_the_system_cannot_answer_and_the_requirements_it_needs() {
        // Any run without `E` meets all three, so asking for one run
        // would find none; the environment raises `E` instead.
        let formals = independent();
        for downward in [false, true] {
            let found = check(&formals, &[], &mut Brute { downward });
            assert_eq!(requirements(&found), [0, 2], "{downward}");
            let Conflict::Found { witness, .. } = found else {
                unreachable!()
            };
            let e = Fact::Event("E".to_string());
            assert!(witness.ticks.iter().any(|t| t.contains(&e)), "{witness:?}");
            assert!(
                witness
                    .ticks
                    .iter()
                    .flatten()
                    .all(|f| matches!(f, Fact::Event(_)))
            );
            // Without the ban, the system answers every `E`, which takes a
            // behaviour that depends on the events.
            let found = check(&formals[..2], &[], &mut Brute { downward });
            assert_eq!(found, Conflict::None);
        }
    }

    #[test]
    fn keeps_only_the_events_a_conflict_needs() {
        // From all true down, the first environment that keeps the
        // quiet-tick assumption raises `E` at ticks 0 and 2, and one `E`
        // is enough for `E`'s duty to meet `never x`.
        let formals = [
            formal(Some("E"), Timing::Immediately, action("x")),
            formal(None, Timing::Never, action("x")),
        ];
        let mut brute = Brute { downward: true };
        let found = conflict(&formals, &[], &BTreeSet::new(), 3, &mut brute);
        let Ok(Conflict::Found { witness, .. }) = found else {
            panic!("{found:?}");
        };
        let e = Fact::Event("E".to_string());
        let at: Vec<usize> = (0..3).filter(|&t| witness.ticks[t].contains(&e)).collect();
        assert_eq!(at, [2]);
    }

    #[test]
    fn a_state_conflicts_only_when_the_environment_sets_it() {
        // `while T is On the T shall x immediately` beside `the T shall not
        // x`: the system keeps T Off, unless T's mode is an input.
        let mut on_x = formal(None, Timing::Immediately, action("x"));
        on_x.scope.push(Mode {
            fact: on(),
            held: 0,
        });
        let formals = [on_x, formal(None, Timing::Never, action("x"))];
        for downward in [false, true] {
            let found = check(&formals, &[mode(false)], &mut Brute { downward });
            assert_eq!(found, Conflict::None);
            let found = check(&formals, &[mode(true)], &mut Brute { downward });
            assert_eq!(requirements(&found), [0, 1]);
            let Conflict::Found { witness, .. } = found else {
                unreachable!()
            };
            assert!(
                witness.ticks.iter().any(|t| t.contains(&on())),
                "{witness:?}"
            );
        }
    }

    #[test]
    fn checks_one_product_and_its_features() {
        let mut featured = formal(Some("E"), Timing::Immediately, action("x"));
        featured.features.push("D".to_string());
        let formals = [featured, formal(None, Timing::Never, action("x"))];
        let mut brute = Brute { downward: false };
        let run = |features: &[&str], brute: &mut Brute| {
            let features = features.iter().map(|f| f.to_string()).collect();
            conflict(&formals, &[], &features, 2, brute).ok().unwrap()
        };
        assert_eq!(run(&[], &mut brute), Conflict::None);
        assert_eq!(run(&["Other"], &mut brute), Conflict::None);
        let found = run(&["D"], &mut brute);
        assert_eq!(requirements(&found), [0, 1]);
        let Conflict::Found { witness, .. } = found else {
            unreachable!()
        };
        assert!(witness.features.contains("D"));
    }

    #[test]
    fn keeps_one_conflicting_set_when_there_are_two() {
        let formals = [
            formal(Some("E"), Timing::Immediately, action("x")),
            formal(None, Timing::Always, on()),
            formal(None, Timing::Never, action("x")),
            formal(None, Timing::Never, on()),
        ];
        let found = check(&formals, &[mode(false)], &mut Brute { downward: false });
        // `E` with `never x` conflict, and so do `always On` with `never
        // On`. Each is dropped while the rest still conflict, and without
        // `always On` the system stays Off, so that pair is the one left.
        assert_eq!(requirements(&found), [1, 3]);
    }

    #[test]
    fn keeps_a_requirement_whose_check_could_not_decide() {
        let formals = independent();
        let mut flaky = Flaky {
            unknowns: usize::MAX,
            brute: Brute { downward: false },
        };
        let found = check(&formals, &[], &mut flaky);
        let Conflict::Found {
            requirements,
            undecided,
            ..
        } = found
        else {
            panic!("{found:?}");
        };
        assert_eq!(
            (requirements, undecided),
            (Vec::from([0, 1, 2]), Vec::from([1]))
        );
        // Asked once, and never again.
        assert_eq!(usize::MAX - flaky.unknowns, 1);
    }

    #[test]
    fn an_environment_that_breaks_its_own_assumptions_is_no_witness() {
        // The query offers a burst of `E`, or `T` both On and Off with
        // `Mode` an input; the behaviour query then has no model, which
        // without the check would report a conflict.
        let triggered = [formal(Some("E"), Timing::Immediately, action("x"))];
        let found = check(
            &triggered,
            &[],
            &mut Scripted(Vec::from([Some(&["|E@0|", "|E@1|"][..]), None])),
        );
        assert!(matches!(found, Conflict::Mismatch { .. }), "{found:?}");
        let held = [formal(None, Timing::Always, on())];
        let both: &[&str] = &["|T=On@0|", "|T=Off@0|", "|T=On@1|"];
        let found = check(
            &held,
            &[mode(true)],
            &mut Scripted(Vec::from([Some(both), None])),
        );
        assert!(matches!(found, Conflict::Mismatch { .. }), "{found:?}");
        // A sound environment with no answer is a conflict.
        let found = check(
            &triggered,
            &[],
            &mut Scripted(Vec::from([Some(&["|E@0|"][..]), None])),
        );
        assert_eq!(requirements(&found), [0]);
    }

    #[test]
    fn flags_an_environment_a_behaviour_answers() {
        // Every script has a model with exactly the facts named: first an
        // environment with `E`, then a behaviour that answers it with `x`.
        let triggered = [formal(Some("E"), Timing::Immediately, action("x"))];
        let found = check(&triggered, &[], &mut Named(&["|E@0|", "|T.x@0|"]));
        let Conflict::Mismatch { trace } = found else {
            panic!("{found:?}");
        };
        assert!(trace.ticks[0].contains(&Fact::Event("E".to_string())));
        assert!(trace.ticks[0].contains(&action("x")));
        // A burst of `E` breaks the environment's own assumption.
        let found = check(&triggered, &[], &mut Named(&["|E@0|", "|E@1|"]));
        let Conflict::Mismatch { trace } = found else {
            panic!("{found:?}");
        };
        assert!(trace.ticks[1].contains(&Fact::Event("E".to_string())));
        let held = [formal(None, Timing::Always, on())];
        assert_eq!(
            check(&held, &[], &mut Fixed(Ok(Answer::Unsat))),
            Conflict::None
        );
        assert_eq!(
            check(&held, &[], &mut Fixed(Ok(Answer::Unknown))),
            Conflict::Unknown
        );
        // An environment the behaviour query cannot decide.
        let found = check(
            &triggered,
            &[],
            &mut Scripted2(Vec::from([Answer::Sat(Vec::new()), Answer::Unknown])),
        );
        assert_eq!(found, Conflict::Unknown);
        let failed = conflict(&held, &[], &BTreeSet::new(), 2, &mut Fixed(Err("no z3")));
        assert_eq!(failed, Err("no z3"));
    }

    /// A solver that gives each answer in turn, then no model.
    struct Scripted2(Vec<Answer>);

    impl Solver for Scripted2 {
        type Error = ();

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, ()> {
            if self.0.is_empty() {
                return Ok(Answer::Unsat);
            }
            Ok(self.0.remove(0))
        }
    }
}
