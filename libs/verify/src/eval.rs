//! Evaluates a [`Formal`] requirement on one step, the reference that the
//! SMT encoding is tested against. It favours plain code that reads like
//! the rules over speed.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::Quantifier;

use crate::formal::{Fact, Formal, Of, POST, PRE, Reach, Relation, Trigger};
use crate::groups::Group;

/// One step of a product: the facts true at its pre-state, tick 0, and at
/// tick 1, its event, actions, and post-state. Facts at any other tick
/// are ignored, and a tick it lacks has no facts.
///
/// A kind's instances sit in slots, `"{kind} {n}"` from 1, which are fixed
/// for the step: each is absent, or present in a list of its parent. Facts
/// name an instance by its slot, and those of an absent one are never read.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Trace {
    /// The product's components.
    pub components: BTreeSet<String>,
    /// Each kind's slots, in order, by the kind's name: `None` for an
    /// absent one. Every kind is a key, even one with no slots, because a
    /// name that is not one is read as a single object.
    pub slots: BTreeMap<String, Vec<Option<Parent>>>,
    /// The facts true at each tick, from tick 0.
    pub ticks: Vec<BTreeSet<Fact>>,
}

/// Where a present instance sits: in `list` of `owner`, an instance or a
/// single object.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Parent {
    pub owner: String,
    pub list: String,
}

/// The instance in slot `index`, from 0, of `kind`.
pub fn instance(kind: &str, index: usize) -> String {
    let n = index + 1;
    format!("{kind} {n}")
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
    /// `instance` is present, but an owner above it is an absent slot, or
    /// it sits below itself. Every present instance hangs from a single
    /// object through present ones, so this does not judge it.
    NotATree {
        instance: String,
    },
    /// The step's event is a kind's, and no present instance of it, or
    /// more than one, receives it; or an instance receives no kind's
    /// event. An event's receiver is one present instance, so this does
    /// not judge it.
    NoReceiver,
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

/// Each present instance of `trace`, with its kind and where it sits.
fn placed(trace: &Trace) -> BTreeMap<String, (&str, &Parent)> {
    let mut found = BTreeMap::new();
    for (kind, slots) in &trace.slots {
        for (i, slot) in slots.iter().enumerate() {
            if let Some(parent) = slot {
                found.insert(instance(kind, i), (kind.as_str(), parent));
            }
        }
    }
    found
}

/// The instance a requirement binds, with its kind, or none.
type Binding = Option<(String, String)>;

/// The subject a fact is about: a state's object or an action's actor.
fn subject(fact: &Fact) -> Option<&String> {
    match fact {
        Fact::State { subject, .. } => Some(subject),
        Fact::Action { system, .. } => Some(system),
        Fact::Event(_) | Fact::Receives(_) => None,
    }
}

/// `fact` about `instance` instead of its kind.
fn about(fact: &Fact, instance: &str) -> Fact {
    let mut fact = fact.clone();
    match &mut fact {
        Fact::State { subject, .. } => *subject = String::from(instance),
        Fact::Action { system, .. } => *system = String::from(instance),
        Fact::Event(_) | Fact::Receives(_) => {}
    }
    fact
}

/// `facts` as they read for `instance` of `kind`: those about the kind,
/// about the instance; those about a single object, as they are; and
/// those about another kind, dropped. With no instance, only the single
/// objects' facts.
fn read(facts: &[Fact], trace: &Trace, on: Option<(&str, &str)>) -> Vec<Fact> {
    let mut found = Vec::new();
    for fact in facts {
        let Some(name) = subject(fact) else {
            continue;
        };
        if !trace.slots.contains_key(name) {
            found.push(fact.clone());
        } else if let Some((kind, instance)) = on
            && name == kind
        {
            found.push(about(fact, instance));
        }
    }
    found
}

/// `facts` with each action's object read for `binding`: an instance of a
/// kind `argument` reaches, once for each such instance; the bound
/// instance, for its kind; and a single object or a value as it is. An
/// action with an object of another kind is dropped.
fn argued(
    facts: Vec<Fact>,
    argument: Option<&Reach>,
    binding: &Binding,
    trace: &Trace,
) -> Vec<Fact> {
    let reached = argument.map_or(Vec::new(), |reach| reached(reach, binding, trace, PRE));
    let mut found = Vec::new();
    for fact in facts {
        let Fact::Action {
            system,
            action,
            object: Some(object),
        } = &fact
        else {
            found.push(fact);
            continue;
        };
        let with = |instance: &String| Fact::Action {
            system: system.clone(),
            action: action.clone(),
            object: Some(instance.clone()),
        };
        if !trace.slots.contains_key(object) {
            found.push(fact);
        } else if argument.is_some_and(|reach| reach.kinds.contains(object)) {
            let instances = reached.iter().filter(|(kind, _)| kind == object);
            found.extend(instances.map(|(_, instance)| with(instance)));
        } else if let Some((kind, instance)) = binding
            && kind == object
        {
            found.push(with(instance));
        }
    }
    found
}

/// The parent of `instance`, or none for a single object.
fn parent<'a>(placed: &'a BTreeMap<String, (&str, &Parent)>, instance: &str) -> Option<&'a Parent> {
    placed.get(instance).map(|&(_, parent)| parent)
}

/// The owners above `instance`, nearest first, up to a single object. A
/// chain has at most as many links as there are instances.
fn ancestors(placed: &BTreeMap<String, (&str, &Parent)>, instance: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut at = String::from(instance);
    for _ in 0..=placed.len() {
        let Some(parent) = parent(placed, &at) else {
            break;
        };
        found.push(parent.owner.clone());
        at = parent.owner.clone();
    }
    found
}

/// The present instances `reach` names from `binding`, with their kinds,
/// reading who is in a reference list at tick `t`.
fn reached(reach: &Reach, binding: &Binding, trace: &Trace, t: usize) -> Vec<(String, String)> {
    let placed = placed(trace);
    let start = reach.scope.as_ref().map(|scope| match &scope.of {
        Of::Bound => binding.as_ref().map(|(_, instance)| instance.clone()),
        Of::Object(name) => Some(name.clone()),
    });
    let mut found = Vec::new();
    for (instance, &(kind, at)) in &placed {
        if !reach.kinds.iter().any(|k| k == kind) {
            continue;
        }
        let within = match (&reach.scope, &start) {
            (None, _) => true,
            (Some(_), Some(None)) | (Some(_), None) => false,
            (Some(scope), Some(Some(from))) => match &scope.relation {
                Relation::Child(list) => {
                    at.owner == *from && list.as_ref().is_none_or(|l| *l == at.list)
                }
                Relation::Descendant => ancestors(&placed, instance).contains(from),
                Relation::Parent => parent(&placed, from).is_some_and(|p| p.owner == *instance),
                Relation::Ancestor => ancestors(&placed, from).contains(instance),
                Relation::Member(value) => {
                    let fact = Fact::State {
                        subject: instance.clone(),
                        value: value.clone(),
                    };
                    self::at(trace, &fact, t)
                }
            },
        };
        if within {
            found.push((String::from(kind), instance.clone()));
        }
    }
    found
}

/// Whether `count` of `total` instances meet what `quantifier` needs:
/// all, for none, as for `the parent`.
fn enough(quantifier: Option<Quantifier>, count: usize, total: usize) -> bool {
    match quantifier {
        Some(Quantifier::Some) => count > 0,
        Some(Quantifier::One) => count == 1,
        Some(Quantifier::Each) | None => count == total,
    }
}

/// Whether the `i`th state of `formal`'s scope holds at tick `t` from
/// `binding`: one of its leaves, for as many of the instances it reaches
/// as its quantifier needs. `the parent` of an instance with none never
/// holds.
fn clause(formal: &Formal, i: usize, binding: &Binding, trace: &Trace, t: usize) -> bool {
    let leaves = &formal.scope[i];
    let true_of = |facts: Vec<Fact>| facts.iter().any(|fact| at(trace, fact, t));
    let on = binding.as_ref().map(|(k, x)| (k.as_str(), x.as_str()));
    let Some(Some(reach)) = formal.reach.scope.get(i) else {
        return true_of(read(leaves, trace, on));
    };
    let instances = reached(reach, binding, trace, t);
    let count = instances
        .iter()
        .filter(|(kind, instance)| true_of(read(leaves, trace, Some((kind, instance)))))
        .count();
    (reach.quantifier.is_some() || !instances.is_empty())
        && enough(reach.quantifier, count, instances.len())
}

/// Whether every state of `formal`'s `while` clause holds at tick `t`
/// from `binding`.
fn scoped(formal: &Formal, binding: &Binding, trace: &Trace, t: usize) -> bool {
    (0..formal.scope.len()).all(|i| clause(formal, i, binding, trace, t))
}

/// Whether `formal`'s trigger starts the step while its `while` states
/// hold in the pre-state, from `binding`. False for one with no trigger.
fn triggered(formal: &Formal, binding: &Binding, trace: &Trace) -> bool {
    let fired = match &formal.trigger {
        None => false,
        Some(Trigger::Event(event)) => at(trace, &Fact::Event(event.clone()), POST),
        Some(Trigger::Action(facts)) => {
            let on = binding.as_ref().map(|(k, x)| (k.as_str(), x.as_str()));
            let facts = argued(read(facts, trace, on), None, binding, trace);
            facts.iter().any(|fact| at(trace, fact, POST))
        }
    };
    fired && scoped(formal, binding, trace, PRE)
}

/// The instances `formal`'s response is about from `binding`, each with
/// its response's leaves about it: one entry for the bound instance or a
/// single object. The response is checked at tick `t`.
fn targets(formal: &Formal, binding: &Binding, trace: &Trace, t: usize) -> Vec<Vec<Fact>> {
    let leaves = &formal.response;
    let argument = formal.reach.argument.as_ref();
    match &formal.reach.response {
        None => {
            let on = binding.as_ref().map(|(k, x)| (k.as_str(), x.as_str()));
            Vec::from([argued(read(leaves, trace, on), argument, binding, trace)])
        }
        Some(reach) => reached(reach, binding, trace, formal.listed_at(t))
            .iter()
            .map(|(kind, instance)| {
                let facts = read(leaves, trace, Some((kind, instance)));
                argued(facts, argument, binding, trace)
            })
            .collect(),
    }
}

/// Whether `leaves` are as `formal` demands at tick `t`: as many of them
/// true as its quantifier needs, or for a `shall not`, none.
fn met_by(formal: &Formal, leaves: &[Fact], trace: &Trace, t: usize) -> bool {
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

/// Whether `formal`'s response is as it demands at tick `t` from
/// `binding`, for as many of the instances it is about as the response's
/// quantifier needs.
fn met(formal: &Formal, binding: &Binding, trace: &Trace, t: usize) -> bool {
    let targets = targets(formal, binding, trace, t);
    let count = targets
        .iter()
        .filter(|leaves| met_by(formal, leaves, trace, t))
        .count();
    let quantifier = formal.reach.response.as_ref().and_then(|r| r.quantifier);
    enough(quantifier, count, targets.len())
}

/// The instances `formal` binds in `trace`: when its trigger is a bound
/// kind's event, the step's receiver of that kind, if any; or else each
/// present instance of the bound kinds; or none, once, when it binds no
/// kind.
fn bindings(formal: &Formal, trace: &Trace) -> Vec<Binding> {
    let bound = &formal.reach.bound;
    if bound.is_empty() {
        return Vec::from([None]);
    }
    let placed = placed(trace);
    let event = formal.trigger.as_ref().and_then(Trigger::event);
    let owner = event.and_then(|t| t.split_once('.'));
    if let Some((owner, _)) = owner.filter(|(owner, _)| bound.iter().any(|b| b == owner)) {
        let facts = trace.ticks.get(POST).into_iter().flatten();
        let receivers = facts.filter_map(|fact| match fact {
            Fact::Receives(instance) => placed
                .get(instance)
                .filter(|(kind, _)| *kind == owner)
                .map(|(kind, _)| Some((String::from(*kind), instance.clone()))),
            _ => None,
        });
        return receivers.collect();
    }
    let instances = placed
        .iter()
        .filter(|(_, (kind, _))| bound.iter().any(|b| b == kind));
    instances
        .map(|(instance, (kind, _))| Some((String::from(*kind), instance.clone())))
        .collect()
}

/// Whether `trace` satisfies `formal`, given the state `groups` that hold
/// exactly one value at each tick of a step, each for every present
/// instance when its subject is a kind.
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
    if let Some(instance) = untied(trace) {
        return Verdict::NotATree { instance };
    }
    if !received(trace, events.first().copied()) {
        return Verdict::NoReceiver;
    }
    for t in [PRE, POST] {
        if let Some((subject, group)) = mixed(groups, trace, t) {
            return Verdict::NotOneValue {
                subject,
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

/// The first present instance of `trace` with an absent slot above it, or
/// that sits below itself. A kind's name, alone or with a space and
/// more, is never a single object, since an object's name has no space.
fn untied(trace: &Trace) -> Option<String> {
    let placed = placed(trace);
    let slot = |name: &str| {
        let kind = name.rsplit_once(' ').map_or(name, |(kind, _)| kind);
        trace.slots.contains_key(kind)
    };
    for name in placed.keys() {
        let chain = ancestors(&placed, name);
        let top = chain.last().unwrap_or(name);
        let absent = slot(top) && !placed.contains_key(top);
        if absent || chain.len() > placed.len() {
            return Some(name.clone());
        }
    }
    None
}

/// Whether the step's receiver fits `event`: one present instance when
/// the event is a kind's, and none otherwise.
fn received(trace: &Trace, event: Option<&String>) -> bool {
    let placed = placed(trace);
    let receivers: Vec<&String> = trace.ticks.get(POST).map_or(Vec::new(), |facts| {
        let receivers = facts.iter().filter_map(|fact| match fact {
            Fact::Receives(instance) => Some(instance),
            _ => None,
        });
        receivers.collect()
    });
    let owner = event
        .and_then(|e| e.split_once('.'))
        .map(|(owner, _)| owner);
    match owner.filter(|owner| trace.slots.contains_key(*owner)) {
        None => receivers.is_empty(),
        Some(owner) => match receivers[..] {
            [one] => placed.get(one).is_some_and(|(kind, _)| *kind == owner),
            _ => false,
        },
    }
}

/// Whether every present instance of `trace` hangs from a single object
/// through present ones, and the step's event has the receiver it needs:
/// the steps [`evaluate`] judges rather than calling
/// [`Verdict::NotATree`] or [`Verdict::NoReceiver`].
pub(crate) fn rooted(trace: &Trace) -> bool {
    let post = trace.ticks.get(POST).into_iter().flatten();
    let event = post.filter_map(|fact| match fact {
        Fact::Event(name) => Some(name),
        _ => None,
    });
    untied(trace).is_none() && received(trace, event.clone().next())
}

/// Each subject a group of `group` is about in `trace`: every present
/// instance when its subject is a kind, or else the subject itself.
pub(crate) fn holders(group: &Group, trace: &Trace) -> Vec<String> {
    match trace.slots.get(&group.subject) {
        None => Vec::from([group.subject.clone()]),
        Some(slots) => (0..slots.len())
            .filter(|&i| slots[i].is_some())
            .map(|i| instance(&group.subject, i))
            .collect(),
    }
}

/// The first subject of one of `groups`, with the group, that has no
/// value or more than one at tick `t` of `trace`.
pub(crate) fn mixed<'a>(
    groups: &'a [Group],
    trace: &Trace,
    t: usize,
) -> Option<(String, &'a Group)> {
    for group in groups {
        for holder in holders(group, trace) {
            let values = group.values.iter().filter(|value| {
                let fact = Fact::State {
                    subject: holder.clone(),
                    value: (*value).clone(),
                };
                at(trace, &fact, t)
            });
            if values.count() != 1 {
                return Some((holder, group));
            }
        }
    }
    None
}

/// Whether `trace` satisfies `formal`, read as [`evaluate`] reads it: from
/// every instance it binds.
fn holds(formal: &Formal, trace: &Trace) -> bool {
    if !present(formal, trace) {
        return true;
    }
    bindings(formal, trace).iter().all(|b| {
        if formal.trigger.is_some() {
            !triggered(formal, b, trace) || met(formal, b, trace, POST)
        } else if formal.invariant() {
            [PRE, POST]
                .into_iter()
                .all(|t| !scoped(formal, b, trace, t) || met(formal, b, trace, t))
        } else {
            !scoped(formal, b, trace, PRE) || met(formal, b, trace, POST)
        }
    })
}

/// Whether the pre-state of `trace` meets `formal` if it is an invariant;
/// true for any other requirement.
pub(crate) fn holds_before(formal: &Formal, trace: &Trace) -> bool {
    !formal.invariant()
        || !present(formal, trace)
        || bindings(formal, trace)
            .iter()
            .all(|b| !scoped(formal, b, trace, PRE) || met(formal, b, trace, PRE))
}

/// Whether `formal` applies on `trace`, from some instance it binds: its
/// product has its components, and its trigger starts the step in scope;
/// with no trigger, an invariant's `while` states hold in the pre-state or
/// the post-state, and a `shall not` action's in the pre-state. The step
/// then tests it rather than meeting it vacuously. It reads a step as
/// [`evaluate`] does, so it means what it says only on a step that
/// `evaluate` judges.
pub fn applies(formal: &Formal, trace: &Trace) -> bool {
    if !present(formal, trace) {
        return false;
    }
    bindings(formal, trace).iter().any(|b| {
        if formal.trigger.is_some() {
            triggered(formal, b, trace)
        } else if formal.invariant() {
            scoped(formal, b, trace, PRE) || scoped(formal, b, trace, POST)
        } else {
            scoped(formal, b, trace, PRE)
        }
    })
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
/// `group` for `holder`, which frees it to change in the step: a
/// triggered one whose response, from an instance it binds, is about
/// `holder` and names a value of the group.
pub(crate) fn released(formals: &[Formal], group: &Group, holder: &str, trace: &Trace) -> bool {
    let names = |fact: &Fact| match fact {
        Fact::State { subject, value } => *subject == holder && group.values.contains(value),
        _ => false,
    };
    formals.iter().any(|f| {
        f.trigger.is_some()
            && present(f, trace)
            && bindings(f, trace).iter().any(|b| {
                let targets = targets(f, b, trace, POST);
                triggered(f, b, trace) && targets.iter().flatten().any(names)
            })
    })
}

/// The first of `groups` whose value changes in `trace`, for some subject
/// it is about, although no requirement of `formals` that applies sets it
/// there. A state keeps its value unless a triggered requirement that
/// applies names its group for that subject, so no step does this.
pub fn moved<'a>(formals: &[Formal], groups: &'a [Group], trace: &Trace) -> Option<&'a Group> {
    groups.iter().find(|group| {
        holders(group, trace).iter().any(|holder| {
            let changed = group.values.iter().any(|value| {
                let fact = Fact::State {
                    subject: holder.clone(),
                    value: value.clone(),
                };
                at(trace, &fact, PRE) != at(trace, &fact, POST)
            });
            changed && !released(formals, group, holder, trace)
        })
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
            slots: Default::default(),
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
            trigger: trigger.map(|t| Trigger::Event(s(t))),
            negated,
            response: Vec::from([response]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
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
            slots: Default::default(),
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
            trigger: Some(Trigger::Event(s("E"))),
            negated: false,
            response,
            quantifier,
            reach: Default::default(),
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

    /// A drive's tree: `Folder 1` in the drive, `Folder 2` in `Folder 1`,
    /// `File 1` in `Folder 2`, and `File 3` in the drive; `Folder 3` and
    /// `File 2` are absent.
    fn tree() -> BTreeMap<String, Vec<Option<Parent>>> {
        let at = |owner: &str| {
            Some(Parent {
                owner: s(owner),
                list: s("items"),
            })
        };
        BTreeMap::from([
            (s("Folder"), vec![at("Drive"), at("Folder 1"), None]),
            (s("File"), vec![at("Folder 2"), None, at("Drive")]),
        ])
    }

    /// The access group of `kind`, which is `Folder` or `File`.
    fn access(kind: &str) -> Group {
        Group {
            subject: s(kind),
            name: s("access"),
            values: vec![s("W"), s("R")],
            constant: false,
        }
    }

    /// Each present instance's access before and after, `W` or `R`, by
    /// `[Folder 1, Folder 2, File 1, File 3]`, with `post` added after.
    fn slotted(pre: [&str; 4], after: [&str; 4], post: &[Fact]) -> Trace {
        let names = ["Folder 1", "Folder 2", "File 1", "File 3"];
        let tick = |values: [&str; 4]| -> BTreeSet<Fact> {
            names.iter().zip(values).map(|(n, v)| state(n, v)).collect()
        };
        let mut after = tick(after);
        after.extend(post.iter().cloned());
        Trace {
            components: BTreeSet::new(),
            slots: tree(),
            ticks: vec![tick(pre), after],
        }
    }

    fn receives(name: &str) -> Fact {
        Fact::Receives(s(name))
    }

    /// `kind`s reached by `quantifier` and `scope`.
    fn reach(kind: &str, quantifier: Option<Quantifier>, scope: Option<(Relation, Of)>) -> Reach {
        Reach {
            kinds: vec![s(kind)],
            quantifier,
            scope: scope.map(|(relation, of)| crate::formal::Scope { relation, of }),
        }
    }

    const W4: [&str; 4] = ["W"; 4];

    #[test]
    fn absent_slots_are_never_read_and_present_ones_hang_from_an_object() {
        // Every file is writable, an invariant that binds each file.
        let mut f = formal(None, &[], false, state("File", "W"));
        f.reach.bound = vec![s("File")];
        let groups = [access("Folder"), access("File")];
        assert_eq!(evaluate(&f, &groups, &slotted(W4, W4, &[])), Verdict::Holds);
        // An absent file's facts are never read, by the check of one value
        // per group or by the requirement.
        let stray = [state("File 2", "R"), state("File 2", "W")];
        assert_eq!(
            evaluate(&f, &groups, &slotted(W4, W4, &stray)),
            Verdict::Holds
        );
        let read_only = slotted(W4, ["W", "W", "W", "R"], &[]);
        assert_eq!(evaluate(&f, &groups, &read_only), Verdict::Fails);
        assert_eq!(
            evaluate(&f, &groups, &slotted(W4, W4, &[state("File 1", "R")])),
            Verdict::NotOneValue {
                subject: s("File 1"),
                group: s("access"),
                tick: 1,
            }
        );
        // A present instance's parent is present, and nothing sits below
        // itself.
        let mut orphan = slotted(W4, W4, &[]);
        orphan.slots.get_mut("File").unwrap()[2] = Some(Parent {
            owner: s("Folder 3"),
            list: s("items"),
        });
        let verdict = evaluate(&f, &groups, &orphan);
        assert_eq!(
            verdict,
            Verdict::NotATree {
                instance: s("File 3")
            }
        );
        let mut cycle = slotted(W4, W4, &[]);
        cycle.slots.get_mut("Folder").unwrap()[0] = Some(Parent {
            owner: s("Folder 2"),
            list: s("items"),
        });
        let verdict = evaluate(&f, &groups, &cycle);
        assert_eq!(
            verdict,
            Verdict::NotATree {
                instance: s("File 1")
            }
        );
        // A parent past the last slot, or the kind itself, is no single
        // object.
        for owner in ["Folder 9", "Folder"] {
            let mut stray = slotted(W4, W4, &[]);
            stray.slots.get_mut("File").unwrap()[2] = Some(Parent {
                owner: s(owner),
                list: s("items"),
            });
            let verdict = evaluate(&f, &groups, &stray);
            let file_3 = Verdict::NotATree {
                instance: s("File 3"),
            };
            assert_eq!(verdict, file_3, "{owner}");
        }
        // One chain through every present instance is a tree.
        let mut chain = slotted(W4, W4, &[]);
        chain.slots.get_mut("File").unwrap()[2] = None;
        chain.ticks[PRE].remove(&state("File 3", "W"));
        chain.ticks[POST].remove(&state("File 3", "W"));
        assert_eq!(evaluate(&f, &groups, &chain), Verdict::Holds);
        // A kind's event has one present receiver of that kind, and no
        // other event has one.
        let lock = event("Folder.lock");
        for post in [
            vec![lock.clone()],
            vec![lock.clone(), receives("Folder 3")],
            vec![lock.clone(), receives("File 1")],
            vec![lock.clone(), receives("Folder 1"), receives("Folder 2")],
            vec![event("Drive.sync"), receives("Folder 1")],
            vec![receives("Folder 1")],
        ] {
            let trace = slotted(W4, W4, &post);
            assert_eq!(
                evaluate(&f, &groups, &trace),
                Verdict::NoReceiver,
                "{post:?}"
            );
        }
        for post in [vec![lock, receives("Folder 2")], vec![event("Drive.sync")]] {
            let trace = slotted(W4, W4, &post);
            assert_eq!(evaluate(&f, &groups, &trace), Verdict::Holds, "{post:?}");
        }
    }

    #[test]
    fn a_kinds_event_binds_its_receiver_and_nothing_else_does() {
        // While writable, on lock, the folder is read-only.
        let mut lock = formal(
            Some("Folder.lock"),
            &[state("Folder", "W")],
            false,
            state("Folder", "R"),
        );
        lock.reach.bound = vec![s("Folder")];
        let groups = [access("Folder"), access("File")];
        let at_2 = [event("Folder.lock"), receives("Folder 2")];
        let judge = |f: &Formal, pre, after| evaluate(f, &groups, &slotted(pre, after, &at_2));
        assert_eq!(judge(&lock, W4, ["W", "R", "W", "W"]), Verdict::Holds);
        assert_eq!(judge(&lock, W4, ["R", "W", "W", "W"]), Verdict::Fails);
        // Its `while` state is the receiver's.
        let read_only = ["W", "R", "W", "W"];
        assert_eq!(judge(&lock, read_only, read_only), Verdict::Holds);
        assert!(!applies(&lock, &slotted(read_only, read_only, &at_2)));
        assert!(applies(&lock, &slotted(["R", "W", "W", "W"], W4, &at_2)));
        // Another kind's event binds no folder.
        let edit = [event("File.edit"), receives("File 1")];
        assert!(!applies(&lock, &slotted(W4, W4, &edit)));
        // An invariant binds every folder, whichever receives the event.
        let mut writable = formal(None, &[], false, state("Folder", "W"));
        writable.reach.bound = vec![s("Folder")];
        assert_eq!(judge(&writable, W4, ["R", "W", "W", "W"]), Verdict::Fails);
        assert!(applies(&writable, &slotted(W4, W4, &at_2)));
    }

    #[test]
    fn a_scope_reaches_present_instances_from_the_bound_one() {
        let groups = [access("Folder"), access("File")];
        let lock_at = |folder: &str, after: [&str; 4]| {
            slotted(W4, after, &[event("Folder.lock"), receives(folder)])
        };
        let read_only = |relation: Relation, quantifier| {
            let mut f = formal(Some("Folder.lock"), &[], false, state("File", "R"));
            f.reach.bound = vec![s("Folder")];
            f.reach.response = Some(reach("File", quantifier, Some((relation, Of::Bound))));
            f
        };
        let each = Some(Quantifier::Each);
        // `File 1` is a child of `Folder 2` and a descendant of `Folder 1`.
        let child = read_only(Relation::Child(None), each);
        let descendant = read_only(Relation::Descendant, each);
        let file_1 = ["W", "W", "R", "W"];
        assert_eq!(
            evaluate(&child, &groups, &lock_at("Folder 2", file_1)),
            Verdict::Holds
        );
        assert_eq!(
            evaluate(&child, &groups, &lock_at("Folder 2", W4)),
            Verdict::Fails
        );
        assert_eq!(
            evaluate(&child, &groups, &lock_at("Folder 1", W4)),
            Verdict::Holds
        );
        assert_eq!(
            evaluate(&descendant, &groups, &lock_at("Folder 1", W4)),
            Verdict::Fails
        );
        let verdict = evaluate(&descendant, &groups, &lock_at("Folder 1", file_1));
        assert_eq!(verdict, Verdict::Holds);
        // A named list reaches only its own children.
        let items = read_only(Relation::Child(Some(s("items"))), each);
        let archive = read_only(Relation::Child(Some(s("archive"))), each);
        assert_eq!(
            evaluate(&items, &groups, &lock_at("Folder 2", W4)),
            Verdict::Fails
        );
        assert_eq!(
            evaluate(&archive, &groups, &lock_at("Folder 2", W4)),
            Verdict::Holds
        );
        // `some` and `one` count present instances, from a single object
        // too, and an absent one never counts.
        let sync = |after: [&str; 4], stray: &[Fact]| {
            let mut post = vec![event("Drive.sync")];
            post.extend_from_slice(stray);
            slotted(W4, after, &post)
        };
        let any = |quantifier, scope| {
            let mut f = formal(Some("Drive.sync"), &[], false, state("File", "R"));
            f.reach.response = Some(reach("File", Some(quantifier), scope));
            f
        };
        let (some, one) = (any(Quantifier::Some, None), any(Quantifier::One, None));
        let every = any(Quantifier::Each, None);
        let both = ["W", "W", "R", "R"];
        let judge = |f: &Formal, trace: &Trace| evaluate(f, &groups, trace);
        assert_eq!(judge(&some, &sync(file_1, &[])), Verdict::Holds);
        assert_eq!(judge(&some, &sync(W4, &[])), Verdict::Fails);
        assert_eq!(
            judge(&one, &sync(file_1, &[state("File 2", "R")])),
            Verdict::Holds
        );
        assert_eq!(judge(&one, &sync(both, &[])), Verdict::Fails);
        assert_eq!(judge(&every, &sync(file_1, &[])), Verdict::Fails);
        assert_eq!(judge(&every, &sync(both, &[])), Verdict::Holds);
        let drive = Some((Relation::Child(None), Of::Object(s("Drive"))));
        let in_drive = any(Quantifier::Each, drive);
        assert_eq!(
            judge(&in_drive, &sync(["W", "W", "W", "R"], &[])),
            Verdict::Holds
        );
        assert_eq!(judge(&in_drive, &sync(file_1, &[])), Verdict::Fails);
    }

    #[test]
    fn a_while_state_reads_the_instances_its_scope_reaches() {
        // While the folders above it are read-only, on edit, the file is.
        let guarded = |quantifier, relation| {
            let mut f = formal(
                Some("File.edit"),
                &[state("Folder", "R")],
                false,
                state("File", "R"),
            );
            f.reach.bound = vec![s("File")];
            f.reach.scope = vec![Some(reach(
                "Folder",
                quantifier,
                Some((relation, Of::Bound)),
            ))];
            f
        };
        let edit =
            |file: &str, pre: [&str; 4]| slotted(pre, pre, &[event("File.edit"), receives(file)]);
        let parent = guarded(None, Relation::Parent);
        assert!(applies(&parent, &edit("File 1", ["W", "R", "W", "W"])));
        assert!(!applies(&parent, &edit("File 1", ["R", "W", "W", "W"])));
        // `File 3` sits in the drive, so it has no parent folder.
        assert!(!applies(&parent, &edit("File 3", ["R", "R", "W", "W"])));
        let groups = [access("Folder"), access("File")];
        let verdict = evaluate(&parent, &groups, &edit("File 1", ["W", "R", "W", "W"]));
        assert_eq!(verdict, Verdict::Fails);
        let each = guarded(Some(Quantifier::Each), Relation::Ancestor);
        let some = guarded(Some(Quantifier::Some), Relation::Ancestor);
        assert!(applies(&each, &edit("File 1", ["R", "R", "W", "W"])));
        assert!(!applies(&each, &edit("File 1", ["W", "R", "W", "W"])));
        assert!(applies(&some, &edit("File 1", ["R", "W", "W", "W"])));
        assert!(!applies(&some, &edit("File 1", W4)));
        // Over no instances, `each` holds and `some` does not.
        assert!(applies(&each, &edit("File 3", W4)));
        assert!(!applies(&some, &edit("File 3", ["R", "R", "W", "W"])));
        // A `while` state about the bound kind reads the receiver.
        let mut own = formal(Some("File.edit"), &[state("File", "W")], false, x());
        own.reach.bound = vec![s("File")];
        assert!(applies(&own, &edit("File 3", ["W", "W", "R", "W"])));
        assert!(!applies(&own, &edit("File 1", ["W", "W", "R", "W"])));
    }

    #[test]
    fn each_instance_keeps_its_state_unless_a_requirement_sets_it() {
        let folders = [access("Folder")];
        let mut lock = formal(Some("Folder.lock"), &[], false, state("Folder", "R"));
        lock.reach.bound = vec![s("Folder")];
        let at_2 = [event("Folder.lock"), receives("Folder 2")];
        let locked = slotted(W4, ["W", "R", "W", "W"], &at_2);
        let formals = core::slice::from_ref(&lock);
        assert_eq!(moved(formals, &folders, &locked), None);
        assert_eq!(moved(&[], &folders, &locked), Some(&folders[0]));
        let both = slotted(W4, ["R", "R", "W", "W"], &at_2);
        assert_eq!(moved(formals, &folders, &both), Some(&folders[0]));
        // An absent folder is never read.
        let mut stray = locked.clone();
        stray.ticks[PRE].insert(state("Folder 3", "W"));
        stray.ticks[POST].insert(state("Folder 3", "R"));
        assert_eq!(moved(formals, &folders, &stray), None);
        // A response over a scope frees each instance it reaches.
        let files = [access("File")];
        let mut cascade = formal(Some("Folder.lock"), &[], false, state("File", "R"));
        cascade.reach.bound = vec![s("Folder")];
        let children = Some((Relation::Child(None), Of::Bound));
        cascade.reach.response = Some(reach("File", Some(Quantifier::Each), children));
        let formals = core::slice::from_ref(&cascade);
        let file_1 = slotted(W4, ["W", "W", "R", "W"], &at_2);
        let file_3 = slotted(W4, ["W", "W", "W", "R"], &at_2);
        assert_eq!(moved(formals, &files, &file_1), None);
        assert_eq!(moved(formals, &files, &file_3), Some(&files[0]));
    }

    #[test]
    fn a_requirement_frees_only_the_memberships_it_names() {
        let member = |user: &str, value: &str| state(user, value);
        let groups = Vec::from(["allowed", "denied"].map(|list| Group {
            subject: s("User"),
            name: format!("{list} of Door"),
            values: Vec::from([
                format!("in {list} of Door"),
                format!("not in {list} of Door"),
            ]),
            constant: false,
        }));
        // On `User.ban`, the user that receives it is added to `denied`.
        let ban = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: Some(Trigger::Event(s("User.ban"))),
            negated: false,
            response: Vec::from([member("User", "in denied of Door")]),
            quantifier: Quantifier::Some,
            reach: crate::formal::Reaches {
                bound: Vec::from([s("User")]),
                ..Default::default()
            },
        };
        let users = Some(Parent {
            owner: s("Site"),
            list: s("users"),
        });
        let step = |pre: [&str; 4], post: [&str; 4]| Trace {
            components: BTreeSet::new(),
            slots: BTreeMap::from([(s("User"), vec![users.clone(), users.clone()])]),
            ticks: Vec::from([
                pre.iter()
                    .zip(["User 1", "User 1", "User 2", "User 2"])
                    .map(|(v, u)| member(u, v))
                    .collect(),
                post.iter()
                    .zip(["User 1", "User 1", "User 2", "User 2"])
                    .map(|(v, u)| member(u, v))
                    .chain([event("User.ban"), receives("User 1")])
                    .collect(),
            ]),
        };
        let (allowed, out_allowed) = ("in allowed of Door", "not in allowed of Door");
        let (denied, out_denied) = ("in denied of Door", "not in denied of Door");
        // User 1 joins `denied`, which the requirement names for them.
        let joined = step(
            [allowed, out_denied, out_allowed, out_denied],
            [allowed, denied, out_allowed, out_denied],
        );
        assert_eq!(evaluate(&ban, &groups, &joined), Verdict::Holds);
        assert_eq!(moved(core::slice::from_ref(&ban), &groups, &joined), None);
        // Leaving `allowed`, or User 2 joining `denied`, is not named.
        let left = step(
            [allowed, out_denied, out_allowed, out_denied],
            [out_allowed, denied, out_allowed, out_denied],
        );
        assert_eq!(
            moved(core::slice::from_ref(&ban), &groups, &left),
            Some(&groups[0])
        );
        let other = step(
            [allowed, out_denied, out_allowed, out_denied],
            [allowed, denied, out_allowed, denied],
        );
        assert_eq!(
            moved(core::slice::from_ref(&ban), &groups, &other),
            Some(&groups[1])
        );
    }

    #[test]
    fn a_scope_over_a_list_reads_membership_when_its_requirement_does() {
        let member = |user: &str, value: &str| state(user, value);
        let groups = Vec::from(["allowed", "denied"].map(|list| Group {
            subject: s("User"),
            name: format!("{list} of Door"),
            values: Vec::from([
                format!("in {list} of Door"),
                format!("not in {list} of Door"),
            ]),
            constant: false,
        }));
        // Each allowed user is not denied: as an invariant, and on `reset`.
        let allowed = Reach {
            kinds: Vec::from([s("User")]),
            quantifier: Some(Quantifier::Each),
            scope: Some(crate::formal::Scope {
                relation: Relation::Member(s("in allowed of Door")),
                of: Of::Object(s("Door")),
            }),
        };
        let rule = |trigger: Option<&str>| Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: trigger.map(|t| Trigger::Event(s(t))),
            negated: false,
            response: Vec::from([member("User", "not in denied of Door")]),
            quantifier: Quantifier::Some,
            reach: crate::formal::Reaches {
                response: Some(allowed.clone()),
                ..Default::default()
            },
        };
        let users = Some(Parent {
            owner: s("Site"),
            list: s("users"),
        });
        let step = |pre: [&str; 2], post: [&str; 2], event: &[Fact]| Trace {
            components: BTreeSet::new(),
            slots: BTreeMap::from([(s("User"), vec![users.clone()])]),
            ticks: Vec::from([
                pre.iter().map(|v| member("User 1", v)).collect(),
                post.iter()
                    .map(|v| member("User 1", v))
                    .chain(event.iter().cloned())
                    .collect(),
            ]),
        };
        // An invariant reads the list at each tick: allowed only after the
        // step, and denied throughout, User 1 breaks it there.
        let joined = step(
            ["not in allowed of Door", "in denied of Door"],
            ["in allowed of Door", "in denied of Door"],
            &[],
        );
        assert_eq!(evaluate(&rule(None), &groups, &joined), Verdict::Fails);
        // A triggered response reads it before the step, as its `while`
        // does: allowed only before, and denied after, User 1 breaks it.
        let reset = [event("Door.reset")];
        let left = step(
            ["in allowed of Door", "not in denied of Door"],
            ["not in allowed of Door", "in denied of Door"],
            &reset,
        );
        assert_eq!(
            evaluate(&rule(Some("Door.reset")), &groups, &left),
            Verdict::Fails
        );
        let joined = step(
            ["not in allowed of Door", "not in denied of Door"],
            ["in allowed of Door", "in denied of Door"],
            &reset,
        );
        assert_eq!(
            evaluate(&rule(Some("Door.reset")), &groups, &joined),
            Verdict::Holds
        );
    }

    #[test]
    fn names_an_instance_by_its_slot() {
        assert_eq!(instance("Folder", 0), "Folder 1");
        assert_eq!(instance("File", 2), "File 3");
    }
}
