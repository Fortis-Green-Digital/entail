//! Conflicts: environments in which the system cannot meet every
//! requirement at once.
//!
//! Asking whether one run meets every requirement misses nearly every
//! conflict, because the solver can simply leave out the events a
//! requirement reacts to. The question is instead whether some
//! environment, the events and input states, leaves the system no way to
//! meet them all. [`conflict`] asks it with two plain queries in turn:
//!
//! 1. Find an environment that defeats every system behaviour found so
//!    far: under it, each of them breaks some requirement.
//! 2. Find a system behaviour, its actions and other states, that meets
//!    every requirement under that environment. If there is none, the
//!    environment witnesses a conflict; if there is one, it joins the
//!    behaviours step 1 must defeat.
//!
//! Each behaviour found differs from every earlier one, since the
//! environment defeats those, so the loop ends; `rounds` caps it all the
//! same. The system sees the whole environment in advance, which is
//! weaker than FRET's realizability check, so a conflict reported here is
//! one no system could avoid, while some conflicts a reactive system would
//! meet go unreported.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::eval::{Trace, Verdict, evaluate};
use crate::formal::{Fact, Formal};
use crate::groups::Group;
use crate::smt::{Encoding, Pin, Side, Term, side};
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
    /// decide even when retried against the smaller set. That no behaviour
    /// exists rests on the solver's word; `witness` is checked to keep the
    /// quiet-tick assumption and the input groups, and to defeat every
    /// behaviour found.
    Found {
        requirements: Vec<usize>,
        undecided: Vec<usize>,
        witness: Trace,
    },
    /// The solver could not decide, or the loop ran out of rounds.
    Unknown,
    /// The solver's model is a behaviour that breaks a requirement, or an
    /// environment that breaks the quiet-tick assumption or an input
    /// group, as [`evaluate`] shows, so the solver, its adapter, or the
    /// encoding has a bug.
    Mismatch { trace: Trace },
}

/// Checks `formals` for a conflict in a product with `features`, over
/// runs `ticks` ticks long, in which each of `groups` holds exactly one
/// value at every tick. Events and the states of input groups are the
/// environment's; actions and every other state are the system's. It
/// runs at most `rounds` rounds of the loop the module describes per
/// check, and on a conflict drops each requirement in turn, keeping it
/// only if the conflict goes away without it. A requirement whose check
/// runs out of rounds or cannot be decided is tried again once the others
/// are dropped, since the behaviours found by then make a check of a
/// smaller set quicker, and is reported as undecided if it still cannot
/// be.
pub fn conflict<S: Solver>(
    formals: &[Formal],
    groups: &[Group],
    features: &BTreeSet<String>,
    ticks: usize,
    rounds: usize,
    solver: &mut S,
) -> Result<Conflict, S::Error> {
    let check = Check {
        groups,
        inputs: groups.iter().filter(|g| g.input).cloned().collect(),
        features,
        ticks,
        rounds,
    };
    let mut kept: Vec<usize> = (0..formals.len()).collect();
    // Every system behaviour is one the environment must defeat, whatever
    // the requirements, so those found for one set still count for the
    // next.
    let mut behaviours = Vec::new();
    let mut witness = match check.defeat(formals, &kept, &mut behaviours, solver)? {
        Conflict::Found { witness, .. } => witness,
        other => return Ok(other),
    };
    let mut tried: Vec<usize> = (0..formals.len()).collect();
    let mut undecided = Vec::new();
    // Each pass after the first retries only what the one before could
    // not decide, since the behaviours found since may decide it, and the
    // passes stop once one decides nothing new. The set tried shrinks with
    // each pass that goes on, so there are at most as many as requirements.
    for _ in 0..formals.len() {
        undecided.clear();
        for &dropped in &tried {
            let rest: Vec<usize> = kept.iter().copied().filter(|&i| i != dropped).collect();
            match check.defeat(formals, &rest, &mut behaviours, solver)? {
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
        if undecided == tried {
            break;
        }
        tried = undecided.clone();
    }
    Ok(Conflict::Found {
        requirements: kept,
        undecided,
        witness,
    })
}

/// What every round of one conflict check shares.
struct Check<'a> {
    groups: &'a [Group],
    /// The input groups, which the environment sets.
    inputs: Vec<Group>,
    features: &'a BTreeSet<String>,
    ticks: usize,
    rounds: usize,
}

impl Check<'_> {
    /// Runs the loop on the requirements at `chosen`, starting from
    /// `behaviours`, the system side of each behaviour found so far as the
    /// facts true at each tick, and adding those it finds. A conflict comes
    /// back with `chosen` as its requirements.
    fn defeat<S: Solver>(
        &self,
        formals: &[Formal],
        chosen: &[usize],
        behaviours: &mut Vec<BTreeSet<(Fact, usize)>>,
        solver: &mut S,
    ) -> Result<Conflict, S::Error> {
        let chosen_formals: Vec<&Formal> = chosen.iter().map(|&i| &formals[i]).collect();
        let inputs: BTreeSet<(String, String)> = self
            .inputs
            .iter()
            .flat_map(|g| g.values.iter().map(|v| (g.subject.clone(), v.clone())))
            .collect();
        for _ in 0..self.rounds {
            let mut env = Encoding::over(self.ticks);
            env.fix_features(self.features);
            let mut asserts: Vec<Term> = chosen_formals.iter().map(|f| env.quiet(f)).collect();
            asserts.push(env.exclusive(&self.inputs));
            for behaviour in behaviours.iter() {
                env.pin(Some(Pin {
                    side: Side::System,
                    inputs: inputs.clone(),
                    truths: behaviour.clone(),
                }));
                let each: Vec<Term> = chosen_formals.iter().map(|f| env.holds(f)).collect();
                let all = env.all(&each);
                asserts.push(env.not(all));
            }
            env.pin(None);
            let script = env.smt_lib(&asserts);
            let mut witness = match solver.check(&script, &env.constants())? {
                Answer::Sat(values) => env.trace(&values),
                Answer::Unsat => return Ok(Conflict::None),
                Answer::Unknown => return Ok(Conflict::Unknown),
            };
            witness.features = self.features.clone();
            // The evaluator checks the environment's own assumptions
            // before it judges anything else.
            let broken = chosen_formals.iter().any(|f| {
                let verdict = evaluate(f, &self.inputs, &witness);
                matches!(verdict, Verdict::Burst { .. } | Verdict::NotOneValue { .. })
            });
            // And it must defeat every behaviour found, as the script asks.
            let unbeaten = behaviours.iter().any(|behaviour| {
                let mut run = witness.clone();
                for (fact, t) in behaviour {
                    run.ticks[*t].insert(fact.clone());
                }
                let met = |f: &&Formal| evaluate(f, self.groups, &run) == Verdict::Holds;
                chosen_formals.iter().all(met)
            });
            if broken || unbeaten {
                return Ok(Conflict::Mismatch { trace: witness });
            }
            let mut sys = Encoding::over(self.ticks);
            sys.fix_features(self.features);
            sys.pin(Some(Pin {
                side: Side::Environment,
                inputs: inputs.clone(),
                truths: facts(&witness),
            }));
            // The events are pinned to the witness, which keeps the
            // quiet-tick assumption, so `quiet` would add nothing here.
            let mut asserts: Vec<Term> = chosen_formals.iter().map(|f| sys.holds(f)).collect();
            asserts.push(sys.exclusive(self.groups));
            let script = sys.smt_lib(&asserts);
            let mut run = match solver.check(&script, &sys.constants())? {
                Answer::Sat(values) => sys.trace(&values),
                Answer::Unsat => {
                    let requirements = chosen.to_vec();
                    return Ok(Conflict::Found {
                        requirements,
                        undecided: Vec::new(),
                        witness,
                    });
                }
                Answer::Unknown => return Ok(Conflict::Unknown),
            };
            run.features = self.features.clone();
            for (facts, environment) in run.ticks.iter_mut().zip(&witness.ticks) {
                facts.extend(environment.iter().cloned());
            }
            let met = chosen_formals
                .iter()
                .all(|f| evaluate(f, self.groups, &run) == Verdict::Holds);
            if !met {
                return Ok(Conflict::Mismatch { trace: run });
            }
            let system = facts(&run)
                .into_iter()
                .filter(|(fact, _)| side(fact, &inputs) == Side::System);
            behaviours.push(system.collect());
        }
        Ok(Conflict::Unknown)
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

    /// The check with no features, over 2 ticks, and enough rounds.
    fn check<S: Solver>(formals: &[Formal], groups: &[Group], solver: &mut S) -> Conflict {
        let found = conflict(formals, groups, &BTreeSet::new(), 2, 50, solver);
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
        let formals = [
            formal(Some("E"), Timing::Immediately, action("x")),
            formal(Some("F"), Timing::Immediately, action("y")),
            formal(None, Timing::Never, action("x")),
        ];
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
            // Without the ban, the system answers every `E`.
            let found = check(&formals[..2], &[], &mut Brute { downward });
            assert_eq!(found, Conflict::None);
        }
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
            conflict(&formals, &[], &features, 2, 50, brute)
                .ok()
                .unwrap()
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
    fn needs_rounds_to_rule_out_every_environment() {
        let formals = [formal(Some("E"), Timing::Immediately, action("x"))];
        let mut brute = Brute { downward: false };
        let mut run = |rounds| conflict(&formals, &[], &BTreeSet::new(), 2, rounds, &mut brute);
        assert_eq!(run(0), Ok(Conflict::Unknown));
        assert_eq!(run(1), Ok(Conflict::Unknown));
        assert_eq!(run(50), Ok(Conflict::None));
    }

    #[test]
    fn retries_a_requirement_whose_check_could_not_decide() {
        let formals = independent();
        let brute = || Brute { downward: false };
        // Undecided at first, then decided against the smaller set.
        let mut flaky = Flaky {
            unknowns: 1,
            brute: brute(),
        };
        let found = conflict(&formals, &[], &BTreeSet::new(), 2, 50, &mut flaky);
        let Ok(Conflict::Found {
            requirements,
            undecided,
            ..
        }) = found
        else {
            panic!("{found:?}");
        };
        assert_eq!((requirements, undecided), (Vec::from([0, 2]), Vec::new()));
        // Never decided, so kept and reported.
        let mut flaky = Flaky {
            unknowns: usize::MAX,
            brute: brute(),
        };
        let found = conflict(&formals, &[], &BTreeSet::new(), 2, 50, &mut flaky);
        let Ok(Conflict::Found {
            requirements,
            undecided,
            ..
        }) = found
        else {
            panic!("{found:?}");
        };
        assert_eq!(
            (requirements, undecided),
            (Vec::from([0, 1, 2]), Vec::from([1]))
        );
        // Tried once, retried once, then given up on.
        assert_eq!(usize::MAX - flaky.unknowns, 2);
    }

    #[test]
    fn an_environment_that_breaks_its_own_assumptions_is_no_witness() {
        // The environment query offers a burst of `E`, or `T` both On and
        // Off with `Mode` an input; the behaviour query then has no model,
        // which without the check would report a conflict.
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
    fn judges_a_behaviour_in_the_product_it_runs_in() {
        // Under `E`, a behaviour with no `x` breaks the requirement in a
        // product with D; judged without D, it would seem to meet it.
        let mut featured = formal(Some("E"), Timing::Immediately, action("x"));
        featured.features.push("D".to_string());
        let product = BTreeSet::from(["D".to_string()]);
        let found = conflict(&[featured], &[], &product, 2, 1, &mut Named(&["|E@0|"]));
        let Ok(Conflict::Mismatch { trace }) = found else {
            panic!("{found:?}");
        };
        assert!(trace.features.contains("D"));
    }

    #[test]
    fn flags_a_model_the_evaluator_rejects() {
        let held = [formal(None, Timing::Always, on())];
        // Every constant false: no `On`, so the behaviour breaks `held`.
        let found = check(&held, &[], &mut Named(&[]));
        let Conflict::Mismatch { trace } = found else {
            panic!("{found:?}");
        };
        assert!(trace.ticks.iter().all(|t| !t.contains(&on())));
        // An environment with a burst of `E`.
        let triggered = [formal(Some("E"), Timing::Immediately, action("x"))];
        let found = check(&triggered, &[], &mut Named(&["|E@0|", "|E@1|"]));
        assert!(matches!(found, Conflict::Mismatch { .. }), "{found:?}");
        // A behaviour with no `x` after `E` breaks the requirement.
        let found = check(&triggered, &[], &mut Named(&["|E@0|"]));
        assert!(matches!(found, Conflict::Mismatch { .. }), "{found:?}");
        // A solver that offers again an environment a behaviour already
        // answers.
        let found = check(&triggered, &[], &mut Named(&["|E@0|", "|T.x@0|"]));
        let Conflict::Mismatch { trace } = found else {
            panic!("{found:?}");
        };
        assert!(trace.ticks[0].contains(&Fact::Event("E".to_string())));
        assert_eq!(
            check(&held, &[], &mut Fixed(Ok(Answer::Unsat))),
            Conflict::None
        );
        assert_eq!(
            check(&held, &[], &mut Fixed(Ok(Answer::Unknown))),
            Conflict::Unknown
        );
        let failed = conflict(&held, &[], &BTreeSet::new(), 2, 5, &mut Fixed(Err("no z3")));
        assert_eq!(failed, Err("no z3"));
    }
}
