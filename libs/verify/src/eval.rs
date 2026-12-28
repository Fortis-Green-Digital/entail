//! Evaluates a [`Formal`] requirement on one step, the reference that the
//! SMT encoding is tested against. It favours plain code that reads like
//! the rules over speed.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::Quantifier;

use crate::formal::{Fact, Formal, POST, PRE};
use crate::groups::Group;

/// One step of a product: the facts true at its pre-state, tick 0, and at
/// tick 1, its event, actions, and post-state. Facts at any other tick
/// are ignored, and a tick it lacks has no facts.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Trace {
    /// The product's components.
    pub components: BTreeSet<String>,
    /// The facts true at each tick, from tick 0.
    pub ticks: Vec<BTreeSet<Fact>>,
}

/// Whether a step satisfies a requirement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Holds,
    Fails,
    /// Two events start the step. A step has at most one, so this does
    /// not judge it.
    TwoEvents {
        first: String,
        second: String,
    },
    /// At tick `tick`, `subject` is in no value of its group `group`, or
    /// in more than one. No step is, so this does not judge it.
    NotOneValue {
        subject: String,
        group: String,
        tick: usize,
    },
}

/// Whether `fact` is true at tick `t` of `trace`.
fn at(trace: &Trace, fact: &Fact, t: usize) -> bool {
    trace.ticks.get(t).is_some_and(|facts| facts.contains(fact))
}

/// Whether `trace`'s product has every component `formal` needs.
fn present(formal: &Formal, trace: &Trace) -> bool {
    formal
        .components
        .iter()
        .all(|f| trace.components.contains(f))
}

/// Whether every state of `formal`'s `while` clause holds at tick `t`:
/// for each, one of its leaves.
fn scoped(formal: &Formal, trace: &Trace, t: usize) -> bool {
    formal
        .scope
        .iter()
        .all(|leaves| leaves.iter().any(|fact| at(trace, fact, t)))
}

/// Whether `formal`'s trigger starts the step while its `while` states
/// hold in the pre-state. False for one with no trigger.
fn triggered(formal: &Formal, trace: &Trace) -> bool {
    formal.trigger.as_ref().is_some_and(|event| {
        let event = Fact::Event(event.clone());
        at(trace, &event, POST) && scoped(formal, trace, PRE)
    })
}

/// Whether `formal`'s response is as it demands at tick `t`: as many of
/// its leaves true as its quantifier needs, or for a `shall not`, none.
fn met(formal: &Formal, trace: &Trace, t: usize) -> bool {
    let leaves = &formal.response;
    let true_now = leaves.iter().filter(|fact| at(trace, fact, t)).count();
    if formal.negated {
        return true_now == 0;
    }
    match formal.quantifier {
        Quantifier::Some => true_now > 0,
        Quantifier::Each => true_now == leaves.len(),
        Quantifier::One => true_now == 1,
    }
}

/// Whether `trace` satisfies `formal`, given the state `groups` that hold
/// exactly one value at each tick of a step.
pub fn evaluate(formal: &Formal, groups: &[Group], trace: &Trace) -> Verdict {
    let events: Vec<&String> = trace.ticks.get(POST).map_or(Vec::new(), |facts| {
        let events = facts.iter().filter_map(|fact| match fact {
            Fact::Event(name) => Some(name),
            _ => None,
        });
        events.collect()
    });
    if let [first, second, ..] = events[..] {
        return Verdict::TwoEvents {
            first: first.clone(),
            second: second.clone(),
        };
    }
    for t in [PRE, POST] {
        if let Some(group) = mixed(groups, trace, t) {
            return Verdict::NotOneValue {
                subject: group.subject.clone(),
                group: group.name.clone(),
                tick: t,
            };
        }
    }
    if holds(formal, trace) {
        Verdict::Holds
    } else {
        Verdict::Fails
    }
}

/// The first of `groups` whose subject has no value or more than one at
/// tick `t` of `trace`.
pub(crate) fn mixed<'a>(groups: &'a [Group], trace: &Trace, t: usize) -> Option<&'a Group> {
    groups.iter().find(|group| {
        let values = group.values.iter().filter(|value| {
            let fact = Fact::State {
                subject: group.subject.clone(),
                value: (*value).clone(),
            };
            at(trace, &fact, t)
        });
        values.count() != 1
    })
}

/// Whether `trace` satisfies `formal`, read as [`evaluate`] reads it.
fn holds(formal: &Formal, trace: &Trace) -> bool {
    if !present(formal, trace) {
        return true;
    }
    if formal.trigger.is_some() {
        !triggered(formal, trace) || met(formal, trace, POST)
    } else if formal.invariant() {
        [PRE, POST]
            .into_iter()
            .all(|t| !scoped(formal, trace, t) || met(formal, trace, t))
    } else {
        !scoped(formal, trace, PRE) || met(formal, trace, POST)
    }
}

/// Whether the pre-state of `trace` meets `formal` if it is an invariant;
/// true for any other requirement.
pub(crate) fn holds_before(formal: &Formal, trace: &Trace) -> bool {
    !formal.invariant()
        || !present(formal, trace)
        || !scoped(formal, trace, PRE)
        || met(formal, trace, PRE)
}

/// Whether `formal` applies on `trace`: its product has its components, and
/// its trigger starts the step in scope; with no trigger, an invariant's
/// `while` states hold in the pre-state or the post-state, and a `shall
/// not` action's in the pre-state. The step then tests it rather than
/// meeting it vacuously. It reads a step as [`evaluate`] does, so it means
/// what it says only on a step that `evaluate` judges.
pub fn applies(formal: &Formal, trace: &Trace) -> bool {
    if !present(formal, trace) {
        return false;
    }
    if formal.trigger.is_some() {
        triggered(formal, trace)
    } else if formal.invariant() {
        scoped(formal, trace, PRE) || scoped(formal, trace, POST)
    } else {
        scoped(formal, trace, PRE)
    }
}

/// Whether `formal` sets `group`: it has a trigger, and its response is a
/// state, `shall be` or `shall not be`, of the group's subject and one of
/// its values, so any of them.
pub(crate) fn sets(formal: &Formal, group: &Group) -> bool {
    formal.trigger.is_some()
        && formal.response.iter().any(|fact| match fact {
            Fact::State { subject, value } => {
                *subject == group.subject && group.values.contains(value)
            }
            _ => false,
        })
}

/// Whether some requirement of `formals` that applies on `trace` sets
/// `group`, which frees it to change in the step.
pub(crate) fn released(formals: &[Formal], group: &Group, trace: &Trace) -> bool {
    formals
        .iter()
        .any(|f| sets(f, group) && present(f, trace) && triggered(f, trace))
}

/// The first of `groups` whose value changes in `trace` although no
/// requirement of `formals` that applies sets it. A state keeps its value
/// unless a triggered requirement that applies names its group, so no
/// step does this.
pub fn moved<'a>(formals: &[Formal], groups: &'a [Group], trace: &Trace) -> Option<&'a Group> {
    groups.iter().find(|group| {
        let changed = group.values.iter().any(|value| {
            let fact = Fact::State {
                subject: group.subject.clone(),
                value: value.clone(),
            };
            at(trace, &fact, PRE) != at(trace, &fact, POST)
        });
        changed && !released(formals, group, trace)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;
    use alloc::vec;
    use entail_dsl::Quantifier;

    fn s(text: &str) -> String {
        text.to_string()
    }

    pub(crate) fn state(subject: &str, value: &str) -> Fact {
        Fact::State {
            subject: s(subject),
            value: s(value),
        }
    }

    fn event(name: &str) -> Fact {
        Fact::Event(s(name))
    }

    fn x() -> Fact {
        Fact::Action {
            system: s("T"),
            action: s("x"),
            object: None,
        }
    }

    fn mode() -> Group {
        Group {
            subject: s("T"),
            name: s("Mode"),
            values: vec![s("On"), s("Off")],
            constant: false,
        }
    }

    /// A step with `pre` before and `post` after, in a product with `D`.
    fn step(pre: &[Fact], post: &[Fact]) -> Trace {
        Trace {
            components: BTreeSet::from([s("D")]),
            ticks: vec![
                pre.iter().cloned().collect(),
                post.iter().cloned().collect(),
            ],
        }
    }

    fn formal(trigger: Option<&str>, scope: &[Fact], negated: bool, response: Fact) -> Formal {
        Formal {
            components: Vec::new(),
            scope: scope.iter().map(|fact| Vec::from([fact.clone()])).collect(),
            trigger: trigger.map(s),
            negated,
            response: Vec::from([response]),
            quantifier: Quantifier::Some,
        }
    }

    #[test]
    fn a_trigger_reads_the_pre_state_and_its_response_the_post_state() {
        // While Off, on E, be On.
        let f = formal(Some("E"), &[state("T", "Off")], false, state("T", "On"));
        let judge = |pre: &str, events: &[&str], post: &str| {
            let mut after: Vec<Fact> = events.iter().map(|e| event(e)).collect();
            after.push(state("T", post));
            evaluate(&f, &[mode()], &step(&[state("T", pre)], &after))
        };
        assert_eq!(judge("Off", &["E"], "On"), Verdict::Holds);
        assert_eq!(judge("Off", &["E"], "Off"), Verdict::Fails);
        // Out of scope, or with no `E`, it says nothing.
        assert_eq!(judge("On", &["E"], "Off"), Verdict::Holds);
        assert_eq!(judge("Off", &["F"], "Off"), Verdict::Holds);
        assert_eq!(judge("Off", &[], "Off"), Verdict::Holds);
        // An `E` in the pre-state is not the step's event.
        let early = step(&[state("T", "Off"), event("E")], &[state("T", "Off")]);
        assert_eq!(evaluate(&f, &[mode()], &early), Verdict::Holds);
        // `shall not be` forbids the value after the event.
        let not = formal(Some("E"), &[], true, state("T", "On"));
        let after = |value| step(&[state("T", "Off")], &[event("E"), state("T", value)]);
        assert_eq!(evaluate(&not, &[mode()], &after("On")), Verdict::Fails);
        assert_eq!(evaluate(&not, &[mode()], &after("Off")), Verdict::Holds);
        // A triggered action happens during the step.
        let act = formal(Some("E"), &[], false, x());
        let with = step(&[state("T", "On")], &[event("E"), x(), state("T", "On")]);
        let without = step(&[state("T", "On")], &[event("E"), state("T", "On")]);
        assert_eq!(evaluate(&act, &[mode()], &with), Verdict::Holds);
        assert_eq!(evaluate(&act, &[mode()], &without), Verdict::Fails);
        let early = step(&[state("T", "On"), x()], &[event("E"), state("T", "On")]);
        assert_eq!(evaluate(&act, &[mode()], &early), Verdict::Fails);
    }

    #[test]
    fn an_invariant_holds_in_both_states() {
        // While On, be Hot; a second group so both ticks can differ.
        let heat = Group {
            subject: s("T"),
            name: s("Heat"),
            values: vec![s("Hot"), s("Cold")],
            constant: false,
        };
        let groups = [mode(), heat];
        let f = formal(None, &[state("T", "On")], false, state("T", "Hot"));
        let judge = |pre: [&str; 2], post: [&str; 2]| {
            let pre = [state("T", pre[0]), state("T", pre[1])];
            let post = [state("T", post[0]), state("T", post[1])];
            evaluate(&f, &groups, &step(&pre, &post))
        };
        assert_eq!(judge(["On", "Hot"], ["On", "Hot"]), Verdict::Holds);
        assert_eq!(judge(["Off", "Cold"], ["Off", "Cold"]), Verdict::Holds);
        assert_eq!(judge(["On", "Cold"], ["Off", "Cold"]), Verdict::Fails);
        assert_eq!(judge(["Off", "Cold"], ["On", "Cold"]), Verdict::Fails);
        // Only an invariant reads the pre-state's response.
        let pre = [state("T", "On"), state("T", "Cold")];
        let post = [state("T", "Off"), state("T", "Cold")];
        assert!(!holds_before(&f, &step(&pre, &post)));
        assert!(holds_before(&f, &step(&post, &pre)));
        let triggered = formal(Some("E"), &[], false, state("T", "Hot"));
        assert!(holds_before(&triggered, &step(&pre, &post)));
        // An untriggered `shall not` action reads its scope before.
        let never = formal(None, &[state("T", "On")], true, x());
        let on = state("T", "On");
        let off = state("T", "Off");
        let judge = |pre: &Fact, post: &[Fact]| {
            evaluate(&never, &[mode()], &step(core::slice::from_ref(pre), post))
        };
        assert_eq!(judge(&on, &[x(), off.clone()]), Verdict::Fails);
        assert_eq!(judge(&off, &[x(), on.clone()]), Verdict::Holds);
        assert_eq!(judge(&on, &[state("T", "Off")]), Verdict::Holds);
    }

    #[test]
    fn needs_its_components_and_judges_only_steps() {
        let mut f = formal(Some("E"), &[], false, x());
        f.components = vec![s("D"), s("R")];
        let missed = step(&[state("T", "On")], &[event("E"), state("T", "On")]);
        assert_eq!(evaluate(&f, &[mode()], &missed), Verdict::Holds);
        assert!(!applies(&f, &missed));
        f.components.pop();
        assert_eq!(evaluate(&f, &[mode()], &missed), Verdict::Fails);
        assert!(applies(&f, &missed));
        // Two events, then one value per group, are checked first.
        let two = step(
            &[state("T", "On")],
            &[event("E"), event("F"), state("T", "On")],
        );
        assert_eq!(
            evaluate(&f, &[mode()], &two),
            Verdict::TwoEvents {
                first: s("E"),
                second: s("F")
            }
        );
        let none = step(&[], &[event("E"), state("T", "On")]);
        let both = step(
            &[state("T", "On")],
            &[event("E"), state("T", "On"), state("T", "Off")],
        );
        let value = |tick| Verdict::NotOneValue {
            subject: s("T"),
            group: s("Mode"),
            tick,
        };
        assert_eq!(evaluate(&f, &[mode()], &none), value(0));
        assert_eq!(evaluate(&f, &[mode()], &both), value(1));
        // A missing tick has no facts.
        let short = Trace {
            components: BTreeSet::new(),
            ticks: vec![BTreeSet::from([state("T", "On")])],
        };
        assert_eq!(evaluate(&f, &[mode()], &short), value(1));
    }

    #[test]
    fn applies_where_its_conditions_hold() {
        let on = state("T", "On");
        let off = state("T", "Off");
        let triggered = formal(Some("E"), &[state("T", "On")], false, x());
        assert!(applies(
            &triggered,
            &step(&[state("T", "On")], &[event("E"), off.clone()])
        ));
        assert!(!applies(
            &triggered,
            &step(&[state("T", "Off")], &[event("E"), on.clone()])
        ));
        assert!(!applies(
            &triggered,
            &step(&[state("T", "On")], &[state("T", "Off")])
        ));
        let invariant = formal(None, &[state("T", "On")], false, state("T", "Hot"));
        assert!(applies(
            &invariant,
            &step(&[state("T", "On")], &[state("T", "Off")])
        ));
        assert!(applies(
            &invariant,
            &step(&[state("T", "Off")], &[state("T", "On")])
        ));
        assert!(!applies(
            &invariant,
            &step(&[state("T", "Off")], &[state("T", "Off")])
        ));
        let never = formal(None, &[state("T", "On")], true, x());
        assert!(applies(
            &never,
            &step(&[state("T", "On")], &[state("T", "Off")])
        ));
        assert!(!applies(
            &never,
            &step(&[state("T", "Off")], &[state("T", "On")])
        ));
    }

    #[test]
    fn a_value_with_kinds_reads_as_its_leaves() {
        // `Mode` is `On`, with kinds `Low` and `High`, or `Off`.
        let groups = [Group {
            subject: s("T"),
            name: s("Mode"),
            values: vec![s("Low"), s("High"), s("Off")],
            constant: false,
        }];
        let on = || vec![state("T", "Low"), state("T", "High")];
        let log = |value: &str| Fact::Action {
            system: s("T"),
            action: s("log"),
            object: Some(s(value)),
        };
        let with = |scope: Vec<Vec<Fact>>, response: Vec<Fact>, quantifier| Formal {
            components: Vec::new(),
            scope,
            trigger: Some(s("E")),
            negated: false,
            response,
            quantifier,
        };
        let judge = |f: &Formal, pre: &str, post: &[Fact]| {
            let mut after = vec![event("E")];
            after.extend_from_slice(post);
            evaluate(f, &groups, &step(&[state("T", pre)], &after))
        };
        // `while T is On` holds in either kind.
        let scoped = with(vec![on()], vec![x()], Quantifier::Some);
        let off = [state("T", "Off")];
        assert_eq!(judge(&scoped, "Low", &off), Verdict::Fails);
        assert_eq!(judge(&scoped, "High", &off), Verdict::Fails);
        assert_eq!(judge(&scoped, "Off", &off), Verdict::Holds);
        // `shall be some On` takes either kind, and frees the group.
        let some = with(Vec::new(), on(), Quantifier::Some);
        for post in ["Low", "High"] {
            let after = [state("T", post)];
            assert_eq!(judge(&some, "Off", &after), Verdict::Holds);
            let flip = step(&off, &[event("E"), state("T", post)]);
            assert_eq!(moved(core::slice::from_ref(&some), &groups, &flip), None);
        }
        assert_eq!(judge(&some, "Off", &off), Verdict::Fails);
        // Over actions with three kinds, `some` needs one, `each` all, `one`
        // exactly one, and `shall not` none. Two of three is neither all
        // nor one.
        let mode = state("T", "Off");
        let msg = || vec![log("A"), log("B"), log("C")];
        let cases = [
            (Quantifier::Some, [false, true, true, true]),
            (Quantifier::Each, [false, false, false, true]),
            (Quantifier::One, [false, true, false, false]),
        ];
        let done = [vec![], vec![log("B")], vec![log("A"), log("C")], msg()];
        for (quantifier, expected) in cases {
            let f = with(Vec::new(), msg(), quantifier);
            for (logged, holds) in done.iter().zip(expected) {
                let mut post = logged.clone();
                post.push(mode.clone());
                let verdict = if holds {
                    Verdict::Holds
                } else {
                    Verdict::Fails
                };
                assert_eq!(
                    judge(&f, "Off", &post),
                    verdict,
                    "{quantifier:?} {logged:?}"
                );
            }
        }
        let mut never = with(Vec::new(), msg(), Quantifier::Some);
        never.negated = true;
        for (logged, holds) in done.iter().zip([true, false, false, false]) {
            let mut post = logged.clone();
            post.push(mode.clone());
            let verdict = if holds {
                Verdict::Holds
            } else {
                Verdict::Fails
            };
            assert_eq!(judge(&never, "Off", &post), verdict, "{logged:?}");
        }
    }

    #[test]
    fn a_state_moves_only_when_a_requirement_that_applies_sets_it() {
        let on = state("T", "On");
        let off = state("T", "Off");
        let groups = [mode()];
        let flip = step(&[state("T", "Off")], &[event("E"), on.clone()]);
        let stay = step(&[state("T", "Off")], &[event("E"), off.clone()]);
        assert_eq!(moved(&[], &groups, &stay), None);
        assert_eq!(moved(&[], &groups, &flip), Some(&groups[0]));
        // A triggered requirement that names the group frees it, `shall
        // not be` too, but only when it applies.
        let set = formal(Some("E"), &[], false, on.clone());
        assert_eq!(moved(core::slice::from_ref(&set), &groups, &flip), None);
        let not = formal(Some("E"), &[], true, off.clone());
        assert_eq!(moved(&[not], &groups, &flip), None);
        let other = formal(Some("F"), &[], false, on.clone());
        assert_eq!(moved(&[other], &groups, &flip), Some(&groups[0]));
        let scoped = formal(Some("E"), &[state("T", "On")], false, on.clone());
        assert_eq!(moved(&[scoped], &groups, &flip), Some(&groups[0]));
        let mut present = set.clone();
        present.components = vec![s("R")];
        assert_eq!(moved(&[present], &groups, &flip), Some(&groups[0]));
        // An invariant, an action, or another subject's state frees nothing.
        let invariant = formal(None, &[], false, on.clone());
        assert_eq!(moved(&[invariant], &groups, &flip), Some(&groups[0]));
        let act = formal(Some("E"), &[], false, x());
        assert_eq!(moved(&[act], &groups, &flip), Some(&groups[0]));
        let elsewhere = formal(Some("E"), &[], false, state("U", "On"));
        assert_eq!(moved(&[elsewhere], &groups, &flip), Some(&groups[0]));
        let foreign = formal(Some("E"), &[], false, state("T", "Hot"));
        assert_eq!(moved(&[foreign], &groups, &flip), Some(&groups[0]));
    }
}
