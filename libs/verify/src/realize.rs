//! Realizability: whether a system that sees only the past and the current
//! tick can meet every requirement of a product, for runs of any length.
//!
//! [`conflict`](crate::conflict) lets the system see the whole environment
//! in advance, so it misses conflicts where meeting one requirement now
//! needs to know what the environment does next. [`realizable`] asks a
//! [`Realizer`], such as Kind 2, about the product's
//! [contract](crate::contract) instead. A realizer that finds none answers
//! with a deadlock: a run that meets every requirement up to a tick at
//! which the environment leaves the system no reply. The run before that
//! tick is checked with [`evaluate`], as solver models are, and the set of
//! requirements is shrunk as [`conflict`](crate::conflict) shrinks it.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::eval::{Trace, Verdict, evaluate};
use crate::formal::Formal;
use crate::groups::Group;
use crate::lustre::{Contract, NODE, contract};

/// What a realizer found for a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Realization {
    /// Some system keeps every guarantee for as long as the assumptions
    /// hold.
    Realizable,
    /// None does. `deadlock` gives each input and output stream its value
    /// at each tick of a run that keeps the assumptions and guarantees at
    /// every tick but the last, at which no output keeps them. Only the
    /// inputs at the last tick count. A stream left out is false.
    Unrealizable { deadlock: Vec<(String, Vec<bool>)> },
    /// The realizer could not decide, such as when it ran out of time.
    Unknown,
}

/// A realizability checker for Lustre contracts, which an adapter
/// implements with I/O.
pub trait Realizer {
    /// Why it gave no answer, such as a missing binary.
    type Error;

    /// Checks whether the contract of node `node` in `lustre`, a program
    /// from [`contract`], is realizable.
    fn realize(&mut self, lustre: &str, node: &str) -> Result<Realization, Self::Error>;
}

/// What a realizability check found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Realizability {
    /// Some system that sees only the past and the current tick meets every
    /// requirement in every run that keeps the quiet-tick assumption and
    /// one value of each input group, as the realizer says.
    Realizable,
    /// No such system meets the requirements at `requirements`, their
    /// indices in the order given. Leaving out any one of them makes the
    /// rest realizable, except those at `undecided`, whose check could not
    /// decide. `deadlock` meets them at every tick but the last, as
    /// [`evaluate`] confirms, and has only the environment's facts there:
    /// the events and input states at which the realizer found no reply.
    /// It shows where one system gets stuck, not a play the environment
    /// can force on every system.
    Unrealizable {
        requirements: Vec<usize>,
        undecided: Vec<usize>,
        deadlock: Trace,
    },
    /// The realizer could not decide.
    Unknown,
    /// The realizer's deadlock is a run that [`evaluate`] rejects: one that
    /// breaks a requirement or an assumption before its last tick, so the
    /// realizer, its adapter, or the contract has a bug.
    Mismatch { trace: Trace },
}

/// Checks whether `formals` are realizable in a product with `features`,
/// in which each of `groups` holds exactly one value at every tick. Only
/// requirements whose features the product has are asked about, though the
/// indices returned refer to `formals`. On a deadlock it drops each
/// requirement in turn, keeping it only if the rest are realizable without
/// it, or if that check cannot decide, when it is reported as undecided.
pub fn realizable<R: Realizer>(
    formals: &[Formal],
    groups: &[Group],
    features: &BTreeSet<String>,
    realizer: &mut R,
) -> Result<Realizability, R::Error> {
    let check = Check { groups, features };
    let (mut kept, mut deadlock) = match confirm(formals, groups, features, realizer)? {
        Realizability::Unrealizable {
            requirements,
            deadlock,
            ..
        } => (requirements, deadlock),
        other => return Ok(other),
    };
    let mut undecided = Vec::new();
    for dropped in kept.clone() {
        let rest: Vec<usize> = kept.iter().copied().filter(|&i| i != dropped).collect();
        match check.ask(formals, &rest, realizer)? {
            Realizability::Unrealizable {
                deadlock: smaller, ..
            } => {
                kept = rest;
                deadlock = smaller;
            }
            Realizability::Mismatch { trace } => return Ok(Realizability::Mismatch { trace }),
            Realizability::Unknown => undecided.push(dropped),
            Realizability::Realizable => {}
        }
    }
    Ok(Realizability::Unrealizable {
        requirements: kept,
        undecided,
        deadlock,
    })
}

/// Asks once whether `formals` are realizable in a product with
/// `features`, as [`realizable`] does, and confirms any deadlock, but does
/// not shrink the set: a deadlock comes back with every one of `formals`
/// whose features the product has. For a set already known to conflict,
/// where only the realizer's agreement is in question.
pub fn confirm<R: Realizer>(
    formals: &[Formal],
    groups: &[Group],
    features: &BTreeSet<String>,
    realizer: &mut R,
) -> Result<Realizability, R::Error> {
    let check = Check { groups, features };
    let kept: Vec<usize> = (0..formals.len())
        .filter(|&i| formals[i].features.iter().all(|f| features.contains(f)))
        .collect();
    check.ask(formals, &kept, realizer)
}

/// What every query of one realizability check shares.
struct Check<'a> {
    groups: &'a [Group],
    features: &'a BTreeSet<String>,
}

impl Check<'_> {
    /// Asks whether the requirements at `chosen` are realizable, and
    /// confirms any deadlock. One comes back with `chosen` as its
    /// requirements.
    fn ask<R: Realizer>(
        &self,
        formals: &[Formal],
        chosen: &[usize],
        realizer: &mut R,
    ) -> Result<Realizability, R::Error> {
        // With nothing to meet, the system need only hold one value of each
        // group, and a node with no streams is no Lustre.
        if chosen.is_empty() {
            return Ok(Realizability::Realizable);
        }
        let picked: Vec<&Formal> = chosen.iter().map(|&i| &formals[i]).collect();
        let contract = contract(&picked, self.groups);
        let deadlock = match realizer.realize(&contract.lustre, NODE)? {
            Realization::Realizable => return Ok(Realizability::Realizable),
            Realization::Unknown => return Ok(Realizability::Unknown),
            Realization::Unrealizable { deadlock } => self.trace(&contract, &deadlock),
        };
        let Some((last, before)) = deadlock.ticks.split_last() else {
            return Ok(Realizability::Mismatch { trace: deadlock });
        };
        let run = Trace {
            features: deadlock.features.clone(),
            ticks: before.to_vec(),
        };
        let inputs: Vec<Group> = self.groups.iter().filter(|g| g.input).cloned().collect();
        let mut stuck = run.clone();
        stuck.ticks.push(last.clone());
        let confirmed = picked.iter().all(|f| {
            // The run meets every requirement up to the last tick, and the
            // environment keeps its own assumptions at it.
            let met = evaluate(f, self.groups, &run) == Verdict::Holds;
            let kept = !matches!(
                evaluate(f, &inputs, &stuck),
                Verdict::Burst { .. } | Verdict::NotOneValue { .. }
            );
            met && kept
        });
        if !confirmed {
            return Ok(Realizability::Mismatch { trace: deadlock });
        }
        Ok(Realizability::Unrealizable {
            requirements: chosen.to_vec(),
            undecided: Vec::new(),
            deadlock,
        })
    }

    /// The realizer's `deadlock` as a trace of `contract`'s facts, with
    /// only the environment's at the last tick.
    fn trace(&self, contract: &Contract, deadlock: &[(String, Vec<bool>)]) -> Trace {
        let length = deadlock.iter().map(|(_, values)| values.len()).max();
        let length = length.unwrap_or(0);
        let mut ticks = vec![BTreeSet::new(); length];
        let last = ticks.len().saturating_sub(1);
        let streams = contract.inputs.iter().map(|s| (s, true));
        let streams = streams.chain(contract.outputs.iter().map(|s| (s, false)));
        for ((name, fact), input) in streams {
            let values = deadlock.iter().find(|(n, _)| n == name).map(|(_, v)| v);
            for (t, &value) in values.into_iter().flatten().enumerate() {
                if value && (input || t < last) {
                    ticks[t].insert(fact.clone());
                }
            }
        }
        Trace {
            features: self.features.clone(),
            ticks,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::{Fact, Timing};
    use alloc::string::ToString;

    fn state(value: &str) -> Fact {
        Fact::State {
            subject: "T".to_string(),
            value: value.to_string(),
        }
    }

    /// `when E the T shall <response> immediately`, in products with
    /// `features`.
    fn on_e(response: Fact, features: &[&str]) -> Formal {
        Formal {
            features: features.iter().map(|f| f.to_string()).collect(),
            scope: Vec::new(),
            trigger: Some("E".to_string()),
            timing: Timing::Immediately,
            response,
        }
    }

    fn mode() -> Vec<Group> {
        Vec::from([Group {
            subject: "T".to_string(),
            name: "Mode".to_string(),
            values: Vec::from(["On".to_string(), "Off".to_string()]),
            input: false,
        }])
    }

    /// Requirements 0 and 1 conflict: `On` and `Off` at the same `E`.
    /// Requirement 2 asks for `x`, and 3 for `On` in a product with `Z`.
    fn formals() -> Vec<Formal> {
        let x = Fact::Action {
            system: "T".to_string(),
            action: "x".to_string(),
            object: None,
        };
        Vec::from([
            on_e(state("On"), &[]),
            on_e(state("Off"), &[]),
            on_e(x, &[]),
            on_e(state("On"), &["Z"]),
        ])
    }

    /// A realizer that finds the contract unrealizable, with `deadlock`,
    /// exactly when its guarantees read both `s_T_On` and `s_T_Off`, and
    /// cannot decide when they do but not `a_T_x` and `unsure` is set. It
    /// records each contract's guarantee calls.
    struct Scripted {
        deadlock: Vec<(String, Vec<bool>)>,
        unsure: bool,
        asked: Vec<Vec<String>>,
    }

    impl Realizer for Scripted {
        type Error = ();

        fn realize(&mut self, lustre: &str, node: &str) -> Result<Realization, ()> {
            assert_eq!(node, "System");
            let calls: Vec<String> = lustre
                .lines()
                .filter(|l| l.starts_with("  guarantee \"r"))
                .map(|l| l.split_once("\" ").map_or("", |(_, call)| call).to_string())
                .collect();
            let reads = |name: &str| calls.iter().any(|c| c.contains(name));
            let (on, off, x) = (reads("s_T_On"), reads("s_T_Off"), reads("a_T_x"));
            self.asked.push(calls);
            Ok(match (on && off, x) {
                (true, false) if self.unsure => Realization::Unknown,
                (true, _) => Realization::Unrealizable {
                    deadlock: self.deadlock.clone(),
                },
                (false, _) => Realization::Realizable,
            })
        }
    }

    fn scripted(deadlock: &[(&str, &[bool])], unsure: bool) -> Scripted {
        Scripted {
            deadlock: deadlock
                .iter()
                .map(|(name, values)| (name.to_string(), values.to_vec()))
                .collect(),
            unsure,
            asked: Vec::new(),
        }
    }

    /// Facts from `(fact, ticks)` rows, as a trace in the product with no
    /// features.
    fn trace(rows: &[&[Fact]]) -> Trace {
        Trace {
            features: BTreeSet::new(),
            ticks: rows
                .iter()
                .map(|facts| facts.iter().cloned().collect())
                .collect(),
        }
    }

    #[test]
    fn shrinks_to_the_requirements_that_conflict() {
        // `E` at tick 1 leaves no reply; the system's facts there are
        // dropped, and those before it kept.
        let deadlock: &[(&str, &[bool])] = &[
            ("e_E", &[false, true]),
            ("s_T_On", &[true, true]),
            ("s_T_Off", &[false, false]),
            ("a_T_x", &[true, true]),
        ];
        let mut realizer = scripted(deadlock, false);
        let found = realizable(&formals(), &mode(), &BTreeSet::new(), &mut realizer);
        // The deadlock is the last one found, for requirements 0 and 1,
        // whose contract has no stream for `x`.
        let expected = trace(&[&[state("On")], &[Fact::Event("E".to_string())]]);
        assert_eq!(
            found,
            Ok(Realizability::Unrealizable {
                requirements: Vec::from([0, 1]),
                undecided: Vec::new(),
                deadlock: expected,
            })
        );
        // The product without `Z` never asks about requirement 3, and each
        // of the others is dropped once, from 0, 1, and 2.
        let asked: Vec<usize> = realizer.asked.iter().map(Vec::len).collect();
        assert_eq!(asked, [3, 2, 2, 2]);
        assert!(realizer.asked[1][0].starts_with("r0(e_E, s_T_Off)"));
    }

    #[test]
    fn keeps_what_it_cannot_decide_and_passes_other_answers_on() {
        let deadlock: &[(&str, &[bool])] = &[("e_E", &[true])];
        let mut realizer = scripted(deadlock, true);
        let features = BTreeSet::from(["Z".to_string()]);
        let found = realizable(&formals(), &mode(), &features, &mut realizer);
        // With `Z`, requirement 3 asks for `On` too, so 0 is not needed;
        // without 2 the check cannot decide.
        let Ok(Realizability::Unrealizable {
            requirements,
            undecided,
            ..
        }) = found
        else {
            panic!("{found:?}")
        };
        assert_eq!(
            (requirements, undecided),
            (Vec::from([1, 2, 3]), Vec::from([2]))
        );
        let none: &[(&str, &[bool])] = &[];
        let mut realizer = scripted(none, false);
        let found = realizable(&formals()[2..3], &mode(), &BTreeSet::new(), &mut realizer);
        assert_eq!(found, Ok(Realizability::Realizable));
        let found = realizable(&formals()[..2], &mode(), &BTreeSet::new(), &mut realizer);
        // An empty deadlock has no tick to be stuck at.
        assert!(
            matches!(found, Ok(Realizability::Mismatch { .. })),
            "{found:?}"
        );
        struct Undecided;
        impl Realizer for Undecided {
            type Error = ();
            fn realize(&mut self, _: &str, _: &str) -> Result<Realization, ()> {
                Ok(Realization::Unknown)
            }
        }
        let found = realizable(&formals(), &mode(), &BTreeSet::new(), &mut Undecided);
        assert_eq!(found, Ok(Realizability::Unknown));
        // Nothing to meet is realizable without asking, so one requirement
        // that conflicts alone is kept after one question.
        struct Stuck(usize);
        impl Realizer for Stuck {
            type Error = ();
            fn realize(&mut self, _: &str, _: &str) -> Result<Realization, ()> {
                self.0 += 1;
                let deadlock = Vec::from([("e_E".to_string(), Vec::from([true]))]);
                Ok(Realization::Unrealizable { deadlock })
            }
        }
        let mut stuck = Stuck(0);
        let found = realizable(&formals()[..1], &mode(), &BTreeSet::new(), &mut stuck);
        let Ok(Realizability::Unrealizable { requirements, .. }) = found else {
            panic!("{found:?}")
        };
        assert_eq!((requirements, stuck.0), (Vec::from([0]), 1));
        let found = realizable(&[], &mode(), &BTreeSet::new(), &mut stuck);
        assert_eq!((found, stuck.0), (Ok(Realizability::Realizable), 1));
    }

    #[test]
    fn confirms_with_one_question_and_no_shrinking() {
        let rows: &[(&str, &[bool])] = &[("e_E", &[false, true]), ("s_T_On", &[true, true])];
        let mut realizer = scripted(rows, false);
        let features = BTreeSet::from(["Z".to_string()]);
        let found = confirm(&formals(), &mode(), &features, &mut realizer);
        let Ok(Realizability::Unrealizable {
            requirements,
            undecided,
            deadlock,
        }) = found
        else {
            panic!("{found:?}")
        };
        // Every requirement of the product, after one question, with the
        // system's facts dropped at the stuck tick.
        assert_eq!(
            (requirements, undecided),
            (Vec::from([0, 1, 2, 3]), Vec::new())
        );
        assert_eq!(realizer.asked.len(), 1);
        let expected = trace(&[&[state("On")], &[Fact::Event("E".to_string())]]);
        assert_eq!(deadlock.ticks, expected.ticks);
        assert_eq!(deadlock.features, features);
        // Without `Z`, requirement 3 is left out.
        let mut realizer = scripted(rows, false);
        let found = confirm(&formals(), &mode(), &BTreeSet::new(), &mut realizer);
        assert!(
            matches!(&found, Ok(Realizability::Unrealizable { requirements, .. }) if requirements == &[0, 1, 2]),
            "{found:?}"
        );
        // A deadlock the evaluator rejects is a mismatch here too.
        let broken: &[(&str, &[bool])] = &[("e_E", &[true, false]), ("s_T_Off", &[true, false])];
        let mut realizer = scripted(broken, false);
        let found = confirm(&formals(), &mode(), &BTreeSet::new(), &mut realizer);
        assert!(
            matches!(found, Ok(Realizability::Mismatch { .. })),
            "{found:?}"
        );
    }

    #[test]
    fn rejects_a_deadlock_the_evaluator_does_not_confirm() {
        // `On` was owed at tick 0, before the stuck tick.
        let broken: &[(&str, &[bool])] = &[("e_E", &[true, false]), ("s_T_Off", &[true, false])];
        // `E` at two ticks in a row, the last of them the stuck one.
        let burst: &[(&str, &[bool])] = &[("e_E", &[true, true]), ("s_T_On", &[true, false])];
        // Two values of `Mode` at once before the stuck tick.
        let both: &[(&str, &[bool])] = &[("s_T_On", &[true, false]), ("s_T_Off", &[true, false])];
        for deadlock in [broken, burst, both] {
            let mut realizer = scripted(deadlock, false);
            let found = realizable(&formals(), &mode(), &BTreeSet::new(), &mut realizer);
            assert!(
                matches!(found, Ok(Realizability::Mismatch { .. })),
                "{deadlock:?}: {found:?}"
            );
        }
        // Without the system's facts at the stuck tick, two values there
        // are no mismatch, and nor is a burst that ends before it.
        let stuck: &[(&str, &[bool])] = &[
            ("e_E", &[false, true]),
            ("s_T_On", &[true, true]),
            ("s_T_Off", &[false, true]),
        ];
        let mut realizer = scripted(stuck, false);
        let found = realizable(&formals(), &mode(), &BTreeSet::new(), &mut realizer);
        assert!(
            matches!(found, Ok(Realizability::Unrealizable { .. })),
            "{found:?}"
        );
    }
}
