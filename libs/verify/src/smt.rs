//! An SMT-LIB encoding of [`Formal`] requirements over one step.
//!
//! An [`Encoding`] covers one step: each state a requirement names becomes
//! one Boolean constant at its pre-state, tick 0, and one at its
//! post-state, tick 1; each event and action one constant at tick 1; and
//! each component one constant. [`Encoding::holds`] builds the formula that
//! the step satisfies a requirement, as [`evaluate`] judges it.
//! [`Encoding::exclusive`] is the formula that each state group holds
//! exactly one value at each tick, [`Encoding::single_event`] that at most
//! one event starts the step, and [`Encoding::frame`] that a state keeps
//! its value unless a requirement that applies sets it. Asserted together,
//! they make a solver search only the steps [`evaluate`] judges and
//! [`moved`] accepts. [`Encoding::smt_lib`] prints formulas for a solver,
//! and [`Encoding::value`] computes one on a step, which is how the tests
//! compare the encoding with [`evaluate`].
//!
//! Formulas live in one arena of nodes, each referring only to nodes
//! before it, so they share subformulas and are evaluated and printed by
//! one loop each, with no recursion. Equal nodes are built once, and a
//! constant folds away as formulas are built: a fact fixed true or false
//! drops out of an `and` or `or`, or decides it, so pinning one side of a
//! step leaves only the formula over the other side. [`Encoding::smt_lib`]
//! prints only what its assertions reach.
//!
//! [`evaluate`]: crate::evaluate
//! [`moved`]: crate::moved

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write;

use entail_dsl::Quantifier;

use crate::eval::{Parent, Trace, instance};
use crate::formal::{Fact, Formal, Of, POST, PRE, Reach, Relation, Trigger, events};
use crate::groups::Group;
use crate::slots::Slots;

/// A formula in an [`Encoding`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Term(usize);

impl Term {
    /// Whether it folded to true as it was built, so that it holds
    /// whatever the solver chooses.
    pub(crate) fn is_true(self) -> bool {
        self.0 == TRUE
    }
}

/// A Boolean constant of the encoding.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    /// The fact is true at the tick, [`PRE`] or [`POST`].
    At(Fact, usize),
    /// The product has the component.
    Component(String),
    /// Slot `index` of `kind` sits in `parent`, for the whole run.
    Slot {
        kind: String,
        index: usize,
        parent: Parent,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Atom(Atom),
    Not(usize),
    /// True when it has no parts.
    And(Vec<usize>),
    /// False when it has no parts.
    Or(Vec<usize>),
}

/// The node every encoding starts with, which is always true.
const TRUE: usize = 0;
/// The node after it, which is always false.
const FALSE: usize = 1;

/// Formulas about one step.
#[derive(Debug, Clone)]
pub struct Encoding {
    nodes: Vec<Node>,
    /// Where each node is, so that an equal one is never built twice.
    shared: BTreeMap<Node, usize>,
    /// The components of the one product the step is of, if fixed: each
    /// component is then a constant rather than the solver's choice.
    product: Option<BTreeSet<String>>,
    /// One side's facts, fixed to known values for the formulas built
    /// while it is set.
    pin: Option<Pin>,
    /// The side whose facts [`Encoding::smt_lib`] binds by `forall`
    /// rather than declares, if any.
    bound: Option<Bound>,
    /// Where each kind's instances may sit.
    slots: Slots,
    /// For each owner, by name, the formula that each slot sits below it,
    /// by the slot's kind and index, built once while the pin stays.
    below: BTreeMap<String, BTreeMap<(String, usize), usize>>,
}

/// The instance a formula is about, by kind and slot, or none.
type Binding = Option<(String, usize)>;

/// Who decides a fact: the environment chooses the pre-state and the
/// event, and the system its actions and the post-state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Side {
    Environment,
    System,
}

/// The side of `fact` at tick `t`. The environment also chooses which
/// instance receives the event, and where each instance sits.
pub(crate) fn side(fact: &Fact, t: usize) -> Side {
    match fact {
        Fact::Event(_) | Fact::Receives(_) => Side::Environment,
        Fact::State { .. } if t == PRE => Side::Environment,
        _ => Side::System,
    }
}

/// One side of a step bound by `forall`: a script then says that values
/// of the other side's facts exist such that each assertion holds for
/// every value of this side's.
#[derive(Debug, Clone)]
pub(crate) struct Bound {
    pub side: Side,
}

/// One side of a step fixed to known values: each of its facts is true at
/// the ticks `truths` lists and false at every other. For the
/// environment, each slot also sits where `slots` has it.
#[derive(Debug, Clone)]
pub(crate) struct Pin {
    pub side: Side,
    pub truths: BTreeSet<(Fact, usize)>,
    pub slots: BTreeMap<String, Vec<Option<Parent>>>,
}

impl Encoding {
    /// An encoding of one step whose kinds' instances sit in `slots`.
    pub fn step(slots: &Slots) -> Self {
        Encoding {
            nodes: Vec::from([Node::And(Vec::new()), Node::Or(Vec::new())]),
            shared: BTreeMap::new(),
            product: None,
            pin: None,
            bound: None,
            slots: slots.clone(),
            below: BTreeMap::new(),
        }
    }

    /// Makes every component, in formulas built from now on, true exactly
    /// when `components` has it.
    pub(crate) fn fix_components(&mut self, components: &BTreeSet<String>) {
        self.product = Some(components.clone());
    }

    /// Fixes one side's facts, in formulas built from now on, or with
    /// `None` makes them the solver's choice again.
    pub(crate) fn pin(&mut self, pin: Option<Pin>) {
        self.pin = pin;
        self.below.clear();
    }

    /// Binds one side's facts by `forall` in the scripts printed from now
    /// on, or with `None` declares every fact again.
    pub(crate) fn bind(&mut self, bound: Option<Bound>) {
        self.bound = bound;
    }

    /// Whether `atom` is a fact of the bound side.
    fn is_bound(&self, atom: &Atom) -> bool {
        match (&self.bound, atom) {
            (Some(bound), Atom::At(fact, t)) => side(fact, *t) == bound.side,
            (Some(bound), Atom::Slot { .. }) => bound.side == Side::Environment,
            _ => false,
        }
    }

    /// The encoding's free constants, in order: every atom not bound.
    fn free(&self) -> impl Iterator<Item = &Atom> {
        let atoms = self.nodes.iter().filter_map(|node| match node {
            Node::Atom(atom) => Some(atom),
            _ => None,
        });
        atoms.filter(|atom| !self.is_bound(atom))
    }

    /// The conjunction of `terms`.
    pub(crate) fn all(&mut self, terms: &[Term]) -> Term {
        Term(self.and(terms.iter().map(|term| term.0).collect()))
    }

    /// The value `atom` is fixed to, if it is.
    fn fixed(&self, atom: &Atom) -> Option<bool> {
        match atom {
            Atom::Component(name) => self.product.as_ref().map(|p| p.contains(name)),
            Atom::At(fact, t) => {
                let pin = self.pin.as_ref()?;
                let fixed = side(fact, *t) == pin.side;
                fixed.then(|| pin.truths.contains(&(fact.clone(), *t)))
            }
            Atom::Slot {
                kind,
                index,
                parent,
            } => {
                let pin = self.pin.as_ref().filter(|p| p.side == Side::Environment)?;
                let slot = pin.slots.get(kind).and_then(|slots| slots.get(*index));
                Some(slot.is_some_and(|at| at.as_ref() == Some(parent)))
            }
        }
    }

    /// The node equal to `node`, built if there is none yet.
    fn share(&mut self, node: Node) -> usize {
        if let Some(&id) = self.shared.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.shared.insert(node, id);
        id
    }

    fn atom(&mut self, atom: Atom) -> usize {
        // A fixed fact is a constant, never a declared one, so the solver
        // cannot choose it.
        match self.fixed(&atom) {
            Some(true) => TRUE,
            Some(false) => FALSE,
            None => self.share(Node::Atom(atom)),
        }
    }

    fn at(&mut self, fact: &Fact, t: usize) -> usize {
        self.atom(Atom::At(fact.clone(), t))
    }

    /// The conjunction of `parts`: false if one is, and otherwise of the
    /// others than true, each once, or the one part left itself.
    fn and(&mut self, parts: Vec<usize>) -> usize {
        let mut parts: Vec<usize> = parts.into_iter().filter(|&p| p != TRUE).collect();
        parts.sort_unstable();
        parts.dedup();
        // Sorted, so `FALSE` comes first if it is there at all.
        if parts.first() == Some(&FALSE) {
            return FALSE;
        }
        match parts[..] {
            [] => TRUE,
            [part] => part,
            _ => self.share(Node::And(parts)),
        }
    }

    /// The disjunction of `parts`: true if one is, and otherwise of the
    /// others than false, each once, or the one part left itself.
    fn or(&mut self, parts: Vec<usize>) -> usize {
        let mut parts: Vec<usize> = parts.into_iter().filter(|&p| p != FALSE).collect();
        parts.sort_unstable();
        parts.dedup();
        if parts.first() == Some(&TRUE) {
            return TRUE;
        }
        match parts[..] {
            [] => FALSE,
            [part] => part,
            _ => self.share(Node::Or(parts)),
        }
    }

    /// The negation of `part`, with a constant or a negation undone.
    fn negate(&mut self, part: usize) -> usize {
        match (part, &self.nodes[part]) {
            (TRUE, _) => FALSE,
            (FALSE, _) => TRUE,
            (_, &Node::Not(inner)) => inner,
            _ => self.share(Node::Not(part)),
        }
    }

    /// `if → then`.
    fn implies(&mut self, condition: usize, then: usize) -> usize {
        let not = self.negate(condition);
        self.or(Vec::from([not, then]))
    }

    /// The negation of `term`.
    pub fn not(&mut self, term: Term) -> Term {
        Term(self.negate(term.0))
    }

    /// The conjunction of the components `formal` needs.
    fn present(&mut self, formal: &Formal) -> usize {
        let components = formal
            .components
            .iter()
            .map(|f| self.atom(Atom::Component(f.clone())))
            .collect();
        self.and(components)
    }

    /// That slot `index` of `kind` sits in `parent`.
    fn sits(&mut self, kind: &str, index: usize, parent: &Parent) -> usize {
        self.atom(Atom::Slot {
            kind: String::from(kind),
            index,
            parent: parent.clone(),
        })
    }

    /// That slot `index` of `kind` is present: it sits somewhere.
    fn placed(&mut self, kind: &str, index: usize) -> usize {
        let parents = self.slots.parents(kind, index).to_vec();
        let parts = parents.iter().map(|p| self.sits(kind, index, p)).collect();
        self.or(parts)
    }

    /// Every slot, by kind and index.
    fn every_slot(&self) -> Vec<(String, usize)> {
        let kinds = self.slots.kinds();
        kinds
            .flat_map(|(kind, n)| (0..n).map(move |i| (kind.clone(), i)))
            .collect()
    }

    /// For each slot, that it sits below `owner`, an instance or a single
    /// object, at any depth.
    fn below(&mut self, owner: &str) -> BTreeMap<(String, usize), usize> {
        if let Some(found) = self.below.get(owner) {
            return found.clone();
        }
        let every = self.every_slot();
        let mut found: BTreeMap<(String, usize), usize> =
            every.iter().map(|slot| (slot.clone(), FALSE)).collect();
        // A chain has at most as many links as there are slots, so as many
        // rounds, each one link deeper, reach every depth.
        for _ in 0..every.len() {
            let mut deeper = BTreeMap::new();
            for (kind, i) in &every {
                let parents = self.slots.parents(kind, *i).to_vec();
                let mut parts = Vec::new();
                for parent in &parents {
                    let sits = self.sits(kind, *i, parent);
                    if parent.owner == owner {
                        parts.push(sits);
                    } else if let Some((k, j)) = self.slots.slot(&parent.owner) {
                        let up = found[&(String::from(k), j)];
                        parts.push(self.and(Vec::from([sits, up])));
                    }
                }
                deeper.insert((kind.clone(), *i), self.or(parts));
            }
            found = deeper;
        }
        self.below.insert(String::from(owner), found.clone());
        found
    }

    /// `facts` as they read for `binding`: those about its kind, about its
    /// instance; those about a single object, as they are; and those about
    /// another kind, dropped. With no binding, only the single objects'.
    fn read(&self, facts: &[Fact], binding: &Binding) -> Vec<Fact> {
        let mut found = Vec::new();
        for fact in facts {
            let mut fact = fact.clone();
            let name = match &mut fact {
                Fact::State { subject, .. } => subject,
                Fact::Action { system, .. } => system,
                Fact::Event(_) | Fact::Receives(_) => continue,
            };
            if !self.slots.is_kind(name) {
                found.push(fact);
            } else if let Some((kind, i)) = binding
                && name == kind
            {
                *name = instance(kind, *i);
                found.push(fact);
            }
        }
        found
    }

    /// `facts`, each with when it counts, with each action's object read
    /// for `binding`: an instance of a kind `argument` reaches, once for
    /// each slot, when it is reached; the bound instance, for its kind;
    /// and a single object or a value as it is, always. An action with an
    /// object of another kind is dropped.
    fn argued(
        &mut self,
        facts: Vec<Fact>,
        argument: Option<&Reach>,
        binding: &Binding,
    ) -> Vec<(usize, Fact)> {
        let reached = argument.map_or(Vec::new(), |reach| self.reached(reach, binding, PRE));
        let mut found = Vec::new();
        for fact in facts {
            let Fact::Action {
                system,
                action,
                object: Some(object),
            } = &fact
            else {
                found.push((TRUE, fact));
                continue;
            };
            let with = |kind: &str, i: usize| Fact::Action {
                system: system.clone(),
                action: action.clone(),
                object: Some(instance(kind, i)),
            };
            if !self.slots.is_kind(object) {
                found.push((TRUE, fact));
            } else if argument.is_some_and(|reach| reach.kinds.contains(object)) {
                for (when, slot) in &reached {
                    if let Some((kind, i)) = slot
                        && kind == object
                    {
                        found.push((*when, with(kind, *i)));
                    }
                }
            } else if let Some((kind, i)) = binding
                && kind == object
            {
                found.push((TRUE, with(kind, *i)));
            }
        }
        found
    }

    /// The instances `formal` binds, each with when it does: the receiver
    /// of its trigger when that is a bound kind's event, or else each
    /// present instance of the bound kinds; or none, always, when it binds
    /// no kind.
    fn bindings(&mut self, formal: &Formal) -> Vec<(usize, Binding)> {
        let bound = &formal.reach.bound;
        if bound.is_empty() {
            return Vec::from([(TRUE, None)]);
        }
        let event = formal.trigger.as_ref().and_then(Trigger::event);
        let owner = event.and_then(|t| t.split_once('.'));
        let owner = owner
            .map(|(owner, _)| owner)
            .filter(|o| bound.iter().any(|b| b == o));
        let mut found = Vec::new();
        for kind in bound.iter().filter(|kind| owner.is_none_or(|o| o == *kind)) {
            for i in 0..self.slots.count(kind) {
                let mut when = Vec::from([self.placed(kind, i)]);
                if owner.is_some() {
                    when.push(self.at(&Fact::Receives(instance(kind, i)), POST));
                }
                found.push((self.and(when), Some((kind.clone(), i))));
            }
        }
        found
    }

    /// The instances `reach` names from `binding`, each with when it does,
    /// reading who is in a reference list at tick `t`.
    fn reached(&mut self, reach: &Reach, binding: &Binding, t: usize) -> Vec<(usize, Binding)> {
        let start = reach.scope.as_ref().map(|scope| match &scope.of {
            Of::Bound => binding.as_ref().map(|(kind, i)| instance(kind, *i)),
            Of::Object(name) => Some(name.clone()),
        });
        let mut found = Vec::new();
        for kind in &reach.kinds {
            for i in 0..self.slots.count(kind) {
                let placed = self.placed(kind, i);
                let within = match (&reach.scope, &start) {
                    (None, _) => TRUE,
                    (Some(scope), Some(Some(from))) => {
                        self.within(&scope.relation, kind, i, from, t)
                    }
                    (Some(_), _) => FALSE,
                };
                let when = self.and(Vec::from([placed, within]));
                found.push((when, Some((kind.clone(), i))));
            }
        }
        found
    }

    /// That slot `index` of `kind` sits as `relation` says from `from`, an
    /// instance or a single object, reading who is in a reference list at
    /// tick `t`.
    fn within(
        &mut self,
        relation: &Relation,
        kind: &str,
        index: usize,
        from: &str,
        t: usize,
    ) -> usize {
        let name = instance(kind, index);
        let from_slot = self.slots.slot(from).map(|(k, j)| (String::from(k), j));
        match relation {
            Relation::Child(list) => {
                let parents = self.slots.parents(kind, index).to_vec();
                let fits =
                    |p: &&Parent| p.owner == from && list.as_ref().is_none_or(|l| *l == p.list);
                let parts = parents
                    .iter()
                    .filter(fits)
                    .map(|p| self.sits(kind, index, p));
                let parts = parts.collect();
                self.or(parts)
            }
            Relation::Descendant => {
                let below = self.below(from);
                below
                    .get(&(String::from(kind), index))
                    .copied()
                    .unwrap_or(FALSE)
            }
            Relation::Parent => {
                let Some((k, j)) = from_slot else {
                    return FALSE;
                };
                let parents = self.slots.parents(&k, j).to_vec();
                let parts = parents.iter().filter(|p| p.owner == name);
                let parts = parts.map(|p| self.sits(&k, j, p)).collect();
                self.or(parts)
            }
            Relation::Ancestor => {
                let Some(slot) = from_slot else {
                    return FALSE;
                };
                self.below(&name).get(&slot).copied().unwrap_or(FALSE)
            }
            Relation::Member(value) => {
                let fact = Fact::State {
                    subject: name,
                    value: value.clone(),
                };
                self.at(&fact, t)
            }
        }
    }

    /// That `quantifier` holds of `parts`, each when an instance counts
    /// and what must hold of it: for `some`, of at least one that counts;
    /// for `one`, of exactly one; and for `each`, or none as for `the
    /// parent`, of every one.
    fn enough(&mut self, quantifier: Option<Quantifier>, parts: &[(usize, usize)]) -> usize {
        match quantifier {
            Some(Quantifier::Some) | Some(Quantifier::One) => {
                let both: Vec<usize> = parts
                    .iter()
                    .map(|&(when, then)| self.and(Vec::from([when, then])))
                    .collect();
                let mut all = Vec::from([self.or(both.clone())]);
                if quantifier == Some(Quantifier::One) {
                    all.extend(self.at_most_one(&both));
                }
                self.and(all)
            }
            Some(Quantifier::Each) | None => {
                let each = parts.iter().map(|&(when, then)| self.implies(when, then));
                let each = each.collect();
                self.and(each)
            }
        }
    }

    /// That one of `leaves` is true at tick `t`.
    fn any(&mut self, leaves: &[Fact], t: usize) -> usize {
        let any = leaves.iter().map(|fact| self.at(fact, t)).collect();
        self.or(any)
    }

    /// That the `index`th state of `formal`'s scope holds at tick `t` from
    /// `binding`: one of its leaves, for as many of the instances it
    /// reaches as its quantifier needs. `the parent` of an instance with
    /// none never holds.
    fn clause(&mut self, formal: &Formal, index: usize, binding: &Binding, t: usize) -> usize {
        let leaves = &formal.scope[index];
        let Some(Some(reach)) = formal.reach.scope.get(index) else {
            let read = self.read(leaves, binding);
            return self.any(&read, t);
        };
        let mut parts = Vec::new();
        for (when, instance) in self.reached(reach, binding, t) {
            let read = self.read(leaves, &instance);
            parts.push((when, self.any(&read, t)));
        }
        let enough = self.enough(reach.quantifier, &parts);
        if reach.quantifier.is_some() {
            return enough;
        }
        let whens = parts.iter().map(|&(when, _)| when).collect();
        let some = self.or(whens);
        self.and(Vec::from([some, enough]))
    }

    /// That every state of `formal`'s `while` clause holds at tick `t`
    /// from `binding`.
    fn scoped(&mut self, formal: &Formal, binding: &Binding, t: usize) -> usize {
        let parts = (0..formal.scope.len())
            .map(|i| self.clause(formal, i, binding, t))
            .collect();
        self.and(parts)
    }

    /// That `formal`'s trigger starts the step while its `while` states
    /// hold in the pre-state from `binding`; false with no trigger.
    fn triggered(&mut self, formal: &Formal, binding: &Binding) -> usize {
        let fired = match &formal.trigger {
            None => return FALSE,
            Some(Trigger::Event(event)) => self.at(&Fact::Event(event.clone()), POST),
            Some(Trigger::Action(facts)) => {
                let read = self.read(facts, binding);
                let parts = self.argued(read, None, binding);
                let parts = parts.iter().map(|(when, fact)| {
                    let done = self.at(fact, POST);
                    self.and(Vec::from([*when, done]))
                });
                let parts = parts.collect();
                self.or(parts)
            }
        };
        let scope = self.scoped(formal, binding, PRE);
        self.and(Vec::from([fired, scope]))
    }

    /// The instances `formal`'s response is about from `binding`, each
    /// with when it is and its response's leaves about it: one, always,
    /// for the bound instance or a single object, when the response is
    /// checked at tick `t`. Each leaf comes with when it counts.
    fn targets(
        &mut self,
        formal: &Formal,
        binding: &Binding,
        t: usize,
    ) -> Vec<(usize, Vec<(usize, Fact)>)> {
        let leaves = &formal.response;
        let argument = formal.reach.argument.as_ref();
        match &formal.reach.response {
            None => {
                let read = self.read(leaves, binding);
                Vec::from([(TRUE, self.argued(read, argument, binding))])
            }
            Some(reach) => {
                let reached = self.reached(reach, binding, formal.listed_at(t));
                let targets = reached.into_iter();
                targets
                    .map(|(when, x)| {
                        let read = self.read(leaves, &x);
                        (when, self.argued(read, argument, binding))
                    })
                    .collect()
            }
        }
    }

    /// That `leaves` are as `formal` demands at tick `t`: as many of them
    /// true as its quantifier needs, or for a `shall not`, none.
    /// Only the leaves that count, at the first of each pair, are read.
    fn met_by(&mut self, formal: &Formal, leaves: &[(usize, Fact)], t: usize) -> usize {
        let pairs: Vec<(usize, usize)> = leaves.iter().map(|(w, f)| (*w, self.at(f, t))).collect();
        let leaves: Vec<usize> = pairs
            .iter()
            .map(|&(when, at)| self.and(Vec::from([when, at])))
            .collect();
        let some = self.or(leaves.clone());
        if formal.negated {
            return self.negate(some);
        }
        match formal.quantifier {
            Quantifier::Some => some,
            Quantifier::Each => {
                let each = pairs.iter().map(|&(when, at)| self.implies(when, at));
                let each = each.collect();
                self.and(each)
            }
            Quantifier::One => {
                let mut parts = Vec::from([some]);
                parts.extend(self.at_most_one(&leaves));
                self.and(parts)
            }
        }
    }

    /// That `formal`'s response is as it demands at tick `t` from
    /// `binding`, for as many of the instances it is about as the
    /// response's quantifier needs.
    fn met(&mut self, formal: &Formal, binding: &Binding, t: usize) -> usize {
        let mut parts = Vec::new();
        for (when, leaves) in self.targets(formal, binding, t) {
            parts.push((when, self.met_by(formal, &leaves, t)));
        }
        let quantifier = formal.reach.response.as_ref().and_then(|r| r.quantifier);
        self.enough(quantifier, &parts)
    }

    /// For each two of `terms`, that not both hold.
    fn at_most_one(&mut self, terms: &[usize]) -> Vec<usize> {
        let mut parts = Vec::new();
        for (i, &a) in terms.iter().enumerate() {
            for &b in &terms[i + 1..] {
                let both = self.and(Vec::from([a, b]));
                parts.push(self.negate(both));
            }
        }
        parts
    }

    /// That the step satisfies `formal`, as [`crate::evaluate`] judges a
    /// step it judges: from every instance it binds.
    pub fn holds(&mut self, formal: &Formal) -> Term {
        let mut each = Vec::new();
        for (when, b) in self.bindings(formal) {
            let body = if formal.trigger.is_some() {
                let triggered = self.triggered(formal, &b);
                let then = self.met(formal, &b, POST);
                self.implies(triggered, then)
            } else if formal.invariant() {
                let mut parts = Vec::new();
                for t in [PRE, POST] {
                    let scoped = self.scoped(formal, &b, t);
                    let then = self.met(formal, &b, t);
                    parts.push(self.implies(scoped, then));
                }
                self.and(parts)
            } else {
                let scoped = self.scoped(formal, &b, PRE);
                let then = self.met(formal, &b, POST);
                self.implies(scoped, then)
            };
            each.push(self.implies(when, body));
        }
        let body = self.and(each);
        let components = self.present(formal);
        Term(self.implies(components, body))
    }

    /// That the pre-state meets `formal` if it is an invariant, from every
    /// instance it binds; true for any other requirement.
    pub fn holds_before(&mut self, formal: &Formal) -> Term {
        if !formal.invariant() {
            return Term(TRUE);
        }
        let mut each = Vec::new();
        for (when, b) in self.bindings(formal) {
            let scoped = self.scoped(formal, &b, PRE);
            let then = self.met(formal, &b, PRE);
            let body = self.implies(scoped, then);
            each.push(self.implies(when, body));
        }
        let body = self.and(each);
        let components = self.present(formal);
        Term(self.implies(components, body))
    }

    /// That `formal` applies on the step, from some instance it binds, as
    /// [`crate::applies`] judges it.
    pub fn applies(&mut self, formal: &Formal) -> Term {
        let mut some = Vec::new();
        for (when, b) in self.bindings(formal) {
            let body = if formal.trigger.is_some() {
                self.triggered(formal, &b)
            } else if formal.invariant() {
                let parts =
                    Vec::from([self.scoped(formal, &b, PRE), self.scoped(formal, &b, POST)]);
                self.or(parts)
            } else {
                self.scoped(formal, &b, PRE)
            };
            some.push(self.and(Vec::from([when, body])));
        }
        let body = self.or(some);
        let components = self.present(formal);
        Term(self.and(Vec::from([components, body])))
    }

    /// That `event` starts the step.
    pub(crate) fn event(&mut self, event: &str) -> Term {
        Term(self.at(&Fact::Event(String::from(event)), POST))
    }

    /// That no two of the events that trigger `formals` start the step:
    /// the steps [`crate::evaluate`] judges rather than calling
    /// [`crate::Verdict::TwoEvents`].
    pub fn single_event(&mut self, formals: &[Formal]) -> Term {
        let events: Vec<usize> = events(formals)
            .into_iter()
            .map(|event| self.at(&Fact::Event(event), POST))
            .collect();
        let parts = self.at_most_one(&events);
        Term(self.and(parts))
    }

    /// That every present slot sits in one place, below a present parent,
    /// and that the step's event, when it is a kind's, has one present
    /// receiver of that kind, and otherwise none: the steps
    /// [`crate::evaluate`] judges rather than calling
    /// [`crate::Verdict::NotATree`] or [`crate::Verdict::NoReceiver`],
    /// where every event is one of `events`. The numbering of slots rules
    /// out cycles.
    pub fn tree(&mut self, events: &[String]) -> Term {
        let owner = |event: &str| event.split_once('.').map(|(owner, _)| String::from(owner));
        let mut parts = Vec::new();
        let mut receivers = Vec::new();
        for (kind, i) in self.every_slot() {
            let parents = self.slots.parents(&kind, i).to_vec();
            let sits: Vec<usize> = parents.iter().map(|p| self.sits(&kind, i, p)).collect();
            parts.extend(self.at_most_one(&sits));
            for (parent, &sits) in parents.iter().zip(&sits) {
                if let Some((k, j)) = self.slots.slot(&parent.owner) {
                    let k = String::from(k);
                    let up = self.placed(&k, j);
                    parts.push(self.implies(sits, up));
                }
            }
            let receives = self.at(&Fact::Receives(instance(&kind, i)), POST);
            let own = events.iter().filter(|e| owner(e).as_ref() == Some(&kind));
            let own: Vec<usize> = own
                .map(|e| self.at(&Fact::Event(e.clone()), POST))
                .collect();
            let fired = self.or(own);
            let placed = self.placed(&kind, i);
            let fits = self.and(Vec::from([placed, fired]));
            parts.push(self.implies(receives, fits));
            receivers.push(receives);
        }
        parts.extend(self.at_most_one(&receivers));
        for event in events {
            let Some(kind) = owner(event).filter(|o| self.slots.is_kind(o)) else {
                continue;
            };
            let fired = self.at(&Fact::Event(event.clone()), POST);
            let n = self.slots.count(&kind);
            let one = (0..n)
                .map(|i| self.at(&Fact::Receives(instance(&kind, i)), POST))
                .collect();
            let received = self.or(one);
            parts.push(self.implies(fired, received));
        }
        Term(self.and(parts))
    }

    /// That some slot of `kind` is present.
    pub(crate) fn inhabited(&mut self, kind: &str) -> Term {
        let n = self.slots.count(kind);
        let some = (0..n).map(|i| self.placed(kind, i)).collect();
        Term(self.or(some))
    }

    /// Each subject `group` is about, with when it is: each slot of its
    /// kind while present, or its single object always.
    fn holders(&mut self, group: &Group) -> Vec<(usize, String)> {
        let n = self.slots.count(&group.subject);
        if !self.slots.is_kind(&group.subject) {
            return Vec::from([(TRUE, group.subject.clone())]);
        }
        (0..n)
            .map(|i| (self.placed(&group.subject, i), instance(&group.subject, i)))
            .collect()
    }

    /// That some present subject `group` is about holds `from` in the
    /// pre-state and `to` in the post-state.
    pub(crate) fn moves(&mut self, group: &Group, from: &str, to: &str) -> Term {
        let mut some = Vec::new();
        for (when, holder) in self.holders(group) {
            let fact = |value: &str| Fact::State {
                subject: holder.clone(),
                value: String::from(value),
            };
            let before = self.at(&fact(from), PRE);
            let after = self.at(&fact(to), POST);
            some.push(self.and(Vec::from([when, before, after])));
        }
        Term(self.or(some))
    }

    /// That each of `groups` keeps its value through the step, for each
    /// subject it is about, unless one of `formals` that applies sets it
    /// there: the steps [`crate::moved`] accepts.
    pub fn frame(&mut self, formals: &[Formal], groups: &[Group]) -> Term {
        self.frame_but(formals, groups, None)
    }

    /// [`Encoding::frame`], but with no frame for `free`, if given: the
    /// index of a group in `groups` and the subject it is about.
    pub(crate) fn frame_but(
        &mut self,
        formals: &[Formal],
        groups: &[Group],
        free: Option<(usize, &str)>,
    ) -> Term {
        let mut parts = Vec::new();
        for (g, group) in groups.iter().enumerate() {
            for (when, holder) in self.holders(group) {
                if free == Some((g, holder.as_str())) {
                    continue;
                }
                let names = |fact: &Fact| match fact {
                    Fact::State { subject, value } => {
                        *subject == holder && group.values.contains(value)
                    }
                    _ => false,
                };
                let mut released = Vec::new();
                // An item with no trigger is never triggered, so
                // `triggered` folds its release to false.
                for formal in formals {
                    let present = self.present(formal);
                    for (bound, b) in self.bindings(formal) {
                        let triggered = self.triggered(formal, &b);
                        for (target, facts) in self.targets(formal, &b, POST) {
                            if facts.iter().any(|(_, fact)| names(fact)) {
                                let all = Vec::from([present, bound, triggered, target]);
                                released.push(self.and(all));
                            }
                        }
                    }
                }
                let mut keeps = Vec::from([self.or(released)]);
                let mut kept = Vec::new();
                for value in &group.values {
                    let fact = Fact::State {
                        subject: holder.clone(),
                        value: value.clone(),
                    };
                    let (before, after) = (self.at(&fact, PRE), self.at(&fact, POST));
                    kept.push(self.implies(before, after));
                    kept.push(self.implies(after, before));
                }
                keeps.push(self.and(kept));
                let keeps = self.or(keeps);
                parts.push(self.implies(when, keeps));
            }
        }
        Term(self.and(parts))
    }

    /// That at tick `t` each of `groups` holds exactly one of its values
    /// for each subject it is about. A value listed twice in one group
    /// makes this false on every step, so pass groups from
    /// [`crate::groups`], which lists each value once.
    pub(crate) fn exclusive_at(&mut self, groups: &[Group], t: usize) -> Term {
        let mut parts = Vec::new();
        for group in groups {
            for (when, holder) in self.holders(group) {
                let values: Vec<usize> = group
                    .values
                    .iter()
                    .map(|value| {
                        let fact = Fact::State {
                            subject: holder.clone(),
                            value: value.clone(),
                        };
                        self.at(&fact, t)
                    })
                    .collect();
                let mut one = Vec::from([self.or(values.clone())]);
                one.extend(self.at_most_one(&values));
                let one = self.and(one);
                parts.push(self.implies(when, one));
            }
        }
        Term(self.and(parts))
    }

    /// That at both ticks each of `groups` holds exactly one of its values
    /// for each subject it is about: the steps [`crate::evaluate`] judges
    /// rather than calling [`crate::Verdict::NotOneValue`].
    pub fn exclusive(&mut self, groups: &[Group]) -> Term {
        let both = Vec::from([
            self.exclusive_at(groups, PRE).0,
            self.exclusive_at(groups, POST).0,
        ]);
        Term(self.and(both))
    }

    /// The names of the encoding's free constants, as
    /// [`Encoding::smt_lib`] declares them, bars included.
    pub(crate) fn constants(&self) -> Vec<String> {
        self.free().map(symbol).collect()
    }

    /// The step that gives each of [`Encoding::constants`], in order, its
    /// value in `values`. A constant without a value is false.
    pub(crate) fn trace(&self, values: &[bool]) -> Trace {
        let slots = self.slots.kinds();
        let mut trace = Trace {
            components: BTreeSet::new(),
            slots: slots
                .map(|(kind, n)| (kind.clone(), vec![None; n]))
                .collect(),
            ticks: vec![BTreeSet::new(); 2],
        };
        for (atom, _) in self.free().zip(values).filter(|&(_, &value)| value) {
            match atom {
                Atom::At(fact, t) => {
                    trace.ticks[*t].insert(fact.clone());
                }
                Atom::Component(name) => {
                    trace.components.insert(name.clone());
                }
                Atom::Slot {
                    kind,
                    index,
                    parent,
                } => {
                    let slot = trace.slots.get_mut(kind).and_then(|s| s.get_mut(*index));
                    if let Some(slot) = slot {
                        *slot = Some(parent.clone());
                    }
                }
            }
        }
        trace
    }

    /// `term`'s value on `trace`, whose ticks after the post-state are
    /// ignored; a fact is false at a tick the trace lacks.
    pub fn value(&self, term: Term, trace: &Trace) -> bool {
        let mut values: Vec<bool> = Vec::with_capacity(term.0 + 1);
        for node in &self.nodes[..=term.0] {
            let value = match node {
                Node::Atom(Atom::At(fact, t)) => trace
                    .ticks
                    .get(*t)
                    .is_some_and(|facts| facts.contains(fact)),
                Node::Atom(Atom::Component(name)) => trace.components.contains(name),
                Node::Atom(Atom::Slot {
                    kind,
                    index,
                    parent,
                }) => {
                    let slot = trace.slots.get(kind).and_then(|s| s.get(*index));
                    slot.is_some_and(|at| at.as_ref() == Some(parent))
                }
                Node::Not(part) => !values[*part],
                Node::And(parts) => parts.iter().all(|&p| values[p]),
                Node::Or(parts) => parts.iter().any(|&p| values[p]),
            };
            values.push(value);
        }
        values[term.0]
    }

    /// The encoding as an SMT-LIB script that asserts each of `asserts`
    /// and checks whether they can all hold. Facts are named for what they
    /// say, as `|E@1|` for event `E` at tick 1, `|T.x(Reading)@1|` for an
    /// action, `|T=On@0|` for a state, and `|component Display|`; formulas
    /// are named `|#n|`. The lexer keeps `@`, `=`, `.`, `(`, `)`, `#`,
    /// `|`, and spaces out of entail names, so the names cannot clash.
    /// Nothing checks a [`Formal`] built by hand, and a name with one of
    /// those characters can print a clashing or invalid script.
    ///
    /// With a side bound, as [`Encoding::bind`] sets, its facts are not
    /// declared: each assertion that reaches one holds for every value of
    /// the bound facts it reaches, inside a `forall` whose body binds the
    /// formulas over them with `let`, one depth at a time. Such a script
    /// asks z3 to run `qe-light` first, which removes the bound facts the
    /// formulas fix or leave free; without it, z3 often cannot prove that
    /// no free values exist, even when one behaviour answers every one.
    pub fn smt_lib(&self, asserts: &[Term]) -> String {
        let n = self.nodes.len();
        let logic = if self.bound.is_some() { "UF" } else { "QF_UF" };
        let mut out = format!("(set-logic {logic})\n");
        // What the assertions reach, found from the last node back, since
        // each refers only to nodes before it.
        let mut live = vec![false; n];
        for term in asserts {
            live[term.0] = true;
        }
        for id in (0..n).rev() {
            if live[id] {
                for &part in self.parts(id) {
                    live[part] = true;
                }
            }
        }
        // For each node over a bound fact, how deep it is above the bound
        // facts, which are 0; `None` for every other node.
        let mut depth: Vec<Option<usize>> = Vec::with_capacity(n);
        for (id, node) in self.nodes.iter().enumerate() {
            let below = self.parts(id).iter().filter_map(|&p| depth[p]).max();
            depth.push(match node {
                Node::Atom(atom) if self.is_bound(atom) => Some(0),
                _ => below.map(|d| d + 1),
            });
        }
        let names: Vec<String> = (0..n)
            .map(|id| match &self.nodes[id] {
                Node::Atom(atom) => symbol(atom),
                _ if id == TRUE => String::from("true"),
                _ if id == FALSE => String::from("false"),
                _ => format!("|#{id}|"),
            })
            .collect();
        for (id, node) in self.nodes.iter().enumerate() {
            // Every free constant is declared, reached or not, because
            // [`Encoding::constants`] lists them all.
            match node {
                Node::Atom(atom) if !self.is_bound(atom) => {
                    let name = &names[id];
                    let _ = writeln!(out, "(declare-const {name} Bool)");
                }
                // `true`, `false`, and formulas over bound facts are not
                // defined at the top.
                _ if id <= FALSE || !live[id] || depth[id].is_some() => {}
                _ => {
                    let name = &names[id];
                    let body = self.body(id, &names);
                    let _ = writeln!(out, "(define-fun {name} () Bool {body})");
                }
            }
        }
        for term in asserts {
            let name = &names[term.0];
            let assertion = match depth[term.0] {
                None => name.clone(),
                Some(_) => self.forall(term.0, &depth, &names),
            };
            let _ = writeln!(out, "(assert {assertion})");
        }
        out.push_str(match self.bound {
            Some(_) => "(check-sat-using (then qe-light smt))\n",
            None => "(check-sat)\n",
        });
        out
    }

    /// The parts node `id` refers to.
    fn parts(&self, id: usize) -> &[usize] {
        match &self.nodes[id] {
            Node::Not(part) => core::slice::from_ref(part),
            Node::And(parts) | Node::Or(parts) => parts,
            Node::Atom(_) => &[],
        }
    }

    /// Node `id`'s formula over the `names` of its parts. Folding leaves
    /// each `and` and `or` at least two parts, which SMT-LIB needs.
    fn body(&self, id: usize, names: &[String]) -> String {
        let join = |op: &str, parts: &[usize]| {
            let args: Vec<&str> = parts.iter().map(|&p| names[p].as_str()).collect();
            let args = args.join(" ");
            format!("({op} {args})")
        };
        match &self.nodes[id] {
            Node::Not(part) => {
                let part = &names[*part];
                format!("(not {part})")
            }
            Node::And(parts) => join("and", parts),
            Node::Or(parts) => join("or", parts),
            Node::Atom(_) => names[id].clone(),
        }
    }

    /// Node `root`, which is over bound facts, as a `forall` over the
    /// bound facts it reaches, binding the formulas between with `let`.
    fn forall(&self, root: usize, depth: &[Option<usize>], names: &[String]) -> String {
        // What `root` reaches through formulas over bound facts.
        let mut reach = vec![false; self.nodes.len()];
        reach[root] = true;
        for id in (0..=root).rev() {
            if reach[id] {
                for &part in self.parts(id) {
                    reach[part] = depth[part].is_some();
                }
            }
        }
        let mut levels: Vec<Vec<usize>> = vec![Vec::new(); depth[root].unwrap_or(0) + 1];
        for id in (0..=root).filter(|&id| reach[id]) {
            if let Some(d) = depth[id] {
                levels[d].push(id);
            }
        }
        let vars: Vec<String> = levels[0]
            .iter()
            .map(|&id| {
                let name = &names[id];
                format!("({name} Bool)")
            })
            .collect();
        let vars = vars.join(" ");
        let mut text = format!("(forall ({vars}) ");
        for level in &levels[1..] {
            let binds: Vec<String> = level
                .iter()
                .map(|&id| {
                    let (name, body) = (&names[id], self.body(id, names));
                    format!("({name} {body})")
                })
                .collect();
            let binds = binds.join(" ");
            let _ = write!(text, "(let ({binds}) ");
        }
        text.push_str(&names[root]);
        for _ in 0..levels.len() {
            text.push(')');
        }
        text
    }
}

/// The SMT-LIB symbol for `atom`.
fn symbol(atom: &Atom) -> String {
    match atom {
        Atom::Component(name) => format!("|component {name}|"),
        Atom::Slot {
            kind,
            index,
            parent,
        } => {
            let Parent { owner, list } = parent;
            let slot = instance(kind, *index);
            format!("|{slot} in {owner}.{list}|")
        }
        Atom::At(fact, t) => match fact {
            Fact::Event(name) => format!("|{name}@{t}|"),
            Fact::Action {
                system,
                action,
                object: Some(object),
            } => format!("|{system}.{action}({object})@{t}|"),
            Fact::Action {
                system,
                action,
                object: None,
            } => format!("|{system}.{action}@{t}|"),
            Fact::State { subject, value } => format!("|{subject}={value}@{t}|"),
            Fact::Receives(instance) => format!("|receives {instance}@{t}|"),
        },
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::eval::{Parent, Verdict, applies, evaluate, holds_before, mixed, moved};
    use crate::formal::{Of, Reach, Relation};
    use alloc::string::ToString;
    use entail_dsl::Quantifier;

    fn s(text: &str) -> String {
        text.to_string()
    }

    pub(crate) fn state(value: &str) -> Fact {
        Fact::State {
            subject: s("T"),
            value: s(value),
        }
    }

    pub(crate) fn event(name: &str) -> Fact {
        Fact::Event(s(name))
    }

    pub(crate) fn x() -> Fact {
        Fact::Action {
            system: s("T"),
            action: s("x"),
            object: None,
        }
    }

    /// `T`'s two groups: `Mode`, On or Off, and `Heat`, Hot or Cold.
    pub(crate) fn groups() -> Vec<Group> {
        let group = |name: &str, values: [&str; 2]| Group {
            subject: s("T"),
            name: s(name),
            values: values.map(s).into(),
            constant: false,
        };
        Vec::from([group("Mode", ["On", "Off"]), group("Heat", ["Hot", "Cold"])])
    }

    /// Every step over `T`'s four states at each tick, events `E` and `F`,
    /// action `x`, and component `D`, judged or not.
    pub(crate) fn universe() -> Vec<Trace> {
        let states = ["On", "Off", "Hot", "Cold"].map(state);
        steps(&states, &[event("E"), event("F"), x()], true)
    }

    /// Every step over `states` at each tick and the facts `after` at the
    /// post-state, and with `component`, whether the product has `D`.
    fn steps(states: &[Fact], after: &[Fact], component: bool) -> Vec<Trace> {
        let bits = 2 * states.len() + after.len() + usize::from(component);
        (0u32..1 << bits)
            .map(|mask| {
                let bit = |i: usize| mask >> i & 1 == 1;
                let mut trace = Trace {
                    components: BTreeSet::new(),
                    slots: Default::default(),
                    ticks: vec![BTreeSet::new(); 2],
                };
                for (i, fact) in states.iter().enumerate() {
                    if bit(i) {
                        trace.ticks[PRE].insert(fact.clone());
                    }
                    if bit(states.len() + i) {
                        trace.ticks[POST].insert(fact.clone());
                    }
                }
                for (i, fact) in after.iter().enumerate() {
                    if bit(2 * states.len() + i) {
                        trace.ticks[POST].insert(fact.clone());
                    }
                }
                if component && bit(bits - 1) {
                    trace.components.insert(s("D"));
                }
                trace
            })
            .collect()
    }

    /// Every requirement over the universe that `formalize` could give:
    /// each trigger, scope, `not`, response, and `where` clause.
    pub(crate) fn pool() -> Vec<Formal> {
        let mut pool = Vec::new();
        for trigger in [None, Some("E"), Some("F")] {
            for scope in [
                Vec::new(),
                Vec::from([Vec::from([state("On")])]),
                Vec::from([Vec::from([state("On")]), Vec::from([state("Hot")])]),
            ] {
                for negated in [false, true] {
                    for response in [state("On"), state("Off"), state("Hot"), x()] {
                        if trigger.is_none() && !negated && response == x() {
                            continue;
                        }
                        for components in [Vec::new(), Vec::from([s("D")])] {
                            pool.push(Formal {
                                components,
                                scope: scope.clone(),
                                trigger: trigger.map(|t| Trigger::Event(s(t))),
                                negated,
                                response: Vec::from([response.clone()]),
                                quantifier: Quantifier::Some,
                                reach: Default::default(),
                            });
                        }
                    }
                }
            }
        }
        pool
    }

    /// Whether `evaluate` judges `trace` for `groups` rather than
    /// rejecting it.
    pub(crate) fn judged(groups: &[Group], trace: &Trace) -> bool {
        let any = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: None,
            negated: true,
            response: Vec::from([x()]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        !matches!(
            evaluate(&any, groups, trace),
            Verdict::TwoEvents { .. }
                | Verdict::NotOneValue { .. }
                | Verdict::NotATree { .. }
                | Verdict::NoReceiver
        )
    }
    /// Two folder slots of a drive: `Folder 1` may sit in the `Drive`,
    /// and `Folder 2` in the `Drive` or in either list of `Folder 1`,
    /// `items` or `archived`.
    pub(crate) fn tree_slots() -> Slots {
        let src = "object Drive { has items: Folder[] }\n\
                   object Folder { has items: Folder[]\n has archived: Folder[] }";
        let (spec, _) = entail_dsl::parse(src);
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        let optional = crate::optional(&spec.definitions);
        crate::slots(&kinds, &optional, &BTreeSet::new(), 2).unwrap()
    }

    /// The folders' one group, `access`: `W` or `R`.
    pub(crate) fn tree_groups() -> Vec<Group> {
        Vec::from([Group {
            subject: s("Folder"),
            name: s("access"),
            values: Vec::from([s("W"), s("R")]),
            constant: false,
        }])
    }

    /// `subject`, a folder slot or the kind, is in `value`.
    pub(crate) fn of(subject: &str, value: &str) -> Fact {
        Fact::State {
            subject: s(subject),
            value: s(value),
        }
    }

    /// `system`, a folder slot or the kind, does `x`.
    pub(crate) fn x_of(system: &str) -> Fact {
        Fact::Action {
            system: s(system),
            action: s("x"),
            object: None,
        }
    }

    /// Every step over [`tree_slots`]: each slot absent or where it may
    /// sit, or `Folder 2` in an absent `Folder 1`; each slot's access, `W`
    /// or `R`, at each tick; the event `Folder.lock`, `Drive.sync`, or
    /// none; which slots receive it; and which do `x`. That is 7 trees and
    /// 8 bits, 1,792 steps for each of three events, judged or not.
    pub(crate) fn tree_universe() -> Vec<Trace> {
        let at = |owner: &str| {
            Some(Parent {
                owner: s(owner),
                list: s("items"),
            })
        };
        let archived = Some(Parent {
            owner: s("Folder 1"),
            list: s("archived"),
        });
        let trees = [
            [None, None],
            [at("Drive"), None],
            [None, at("Drive")],
            [at("Drive"), at("Drive")],
            [at("Drive"), at("Folder 1")],
            [at("Drive"), archived],
            [None, at("Folder 1")],
        ];
        let names = ["Folder 1", "Folder 2"];
        let mut universe = Vec::new();
        for tree in &trees {
            for event in [None, Some("Folder.lock"), Some("Drive.sync")] {
                for mask in 0u32..1 << 8 {
                    let bit = |i: usize| mask >> i & 1 == 1;
                    let value = |i: usize| if bit(i) { "R" } else { "W" };
                    let mut trace = Trace {
                        components: BTreeSet::new(),
                        slots: BTreeMap::from([(s("Folder"), tree.to_vec())]),
                        ticks: vec![BTreeSet::new(); 2],
                    };
                    for (i, name) in names.iter().enumerate() {
                        trace.ticks[PRE].insert(of(name, value(i)));
                        trace.ticks[POST].insert(of(name, value(2 + i)));
                        if bit(4 + i) {
                            trace.ticks[POST].insert(Fact::Receives(s(name)));
                        }
                        if bit(6 + i) {
                            trace.ticks[POST].insert(x_of(name));
                        }
                    }
                    if let Some(event) = event {
                        trace.ticks[POST].insert(Fact::Event(s(event)));
                    }
                    universe.push(trace);
                }
            }
        }
        universe
    }

    /// Every requirement over [`tree_universe`] that `formalize` could
    /// give, near enough: each trigger, a `while` state of the bound
    /// folder or of folders a quantifier and scope reach, `not`, and a
    /// response of the bound folder or of folders a quantifier and scope
    /// reach, from it or from the `Drive`.
    pub(crate) fn tree_pool() -> Vec<Formal> {
        let reach = |quantifier, scope: Option<(Relation, Of)>| {
            Some(Reach {
                kinds: Vec::from([s("Folder")]),
                quantifier,
                scope: scope.map(|(relation, of)| crate::formal::Scope { relation, of }),
            })
        };
        let (each, some, one) = (
            Some(Quantifier::Each),
            Some(Quantifier::Some),
            Some(Quantifier::One),
        );
        let w = || Vec::from([of("Folder", "W")]);
        let r = || Vec::from([of("Folder", "R")]);
        let scopes = [
            (Vec::new(), Vec::new()),
            (Vec::from([w()]), Vec::from([None])),
            (
                Vec::from([w()]),
                Vec::from([reach(some, Some((Relation::Child(None), Of::Bound)))]),
            ),
            (
                Vec::from([r()]),
                Vec::from([reach(each, Some((Relation::Ancestor, Of::Bound)))]),
            ),
            (
                Vec::from([w()]),
                Vec::from([reach(None, Some((Relation::Parent, Of::Bound)))]),
            ),
            (Vec::from([r()]), Vec::from([reach(one, None)])),
        ];
        let drive = (Relation::Child(Some(s("items"))), Of::Object(s("Drive")));
        let responses = [
            (of("Folder", "R"), None),
            (of("Folder", "W"), None),
            (x_of("Folder"), None),
            (
                of("Folder", "R"),
                reach(each, Some((Relation::Descendant, Of::Bound))),
            ),
            (of("Folder", "W"), reach(each, Some(drive))),
            // Two links down from the Drive, and one list of two.
            (
                of("Folder", "R"),
                reach(each, Some((Relation::Descendant, Of::Object(s("Drive"))))),
            ),
            (
                of("Folder", "R"),
                reach(
                    each,
                    Some((Relation::Child(Some(s("archived"))), Of::Bound)),
                ),
            ),
            (x_of("Folder"), reach(one, None)),
            (
                x_of("Folder"),
                reach(some, Some((Relation::Child(None), Of::Bound))),
            ),
        ];
        let mut pool = Vec::new();
        for trigger in [None, Some("Folder.lock"), Some("Drive.sync")] {
            for (scope, scope_reach) in &scopes {
                for (response, response_reach) in &responses {
                    for negated in [false, true] {
                        let action = matches!(response, Fact::Action { .. });
                        if trigger.is_none() && action && !negated {
                            continue;
                        }
                        // It binds a folder when it names one bare or a
                        // scope starts from the bound one.
                        let reaches = scope_reach.iter().chain([response_reach]);
                        let binds = reaches.clone().any(|r| {
                            r.as_ref()
                                .is_none_or(|r| r.scope.as_ref().is_some_and(|s| s.of == Of::Bound))
                        });
                        pool.push(Formal {
                            components: Vec::new(),
                            scope: scope.clone(),
                            trigger: trigger.map(|t| Trigger::Event(s(t))),
                            negated,
                            response: Vec::from([response.clone()]),
                            quantifier: Quantifier::Some,
                            reach: crate::formal::Reaches {
                                bound: if binds {
                                    Vec::from([s("Folder")])
                                } else {
                                    Vec::new()
                                },
                                scope: scope_reach.clone(),
                                response: response_reach.clone(),
                                argument: None,
                            },
                        });
                    }
                }
            }
        }
        pool
    }

    #[test]
    fn the_encoding_agrees_with_the_evaluator_on_trees() {
        let pool = tree_pool();
        assert!(pool.iter().any(|f| f.reach.bound.is_empty()));
        assert!(pool.len() > 200, "{}", pool.len());
        agrees(&tree_groups(), &tree_universe(), &pool, &tree_slots());
    }

    #[test]
    fn the_tree_assumptions_agree_with_the_evaluator() {
        let slots = tree_slots();
        let groups = tree_groups();
        let mut encoding = Encoding::step(&slots);
        let triggers: Vec<Formal> = tree_pool()
            .into_iter()
            .filter(|f| f.trigger.is_some())
            .collect();
        let tree = encoding.tree(&events(&triggers));
        let single = encoding.single_event(&triggers);
        let pre = encoding.exclusive_at(&groups, PRE);
        let mut rooted_some = false;
        for trace in tree_universe() {
            let rooted = crate::eval::rooted(&trace);
            rooted_some |= rooted;
            assert_eq!(encoding.value(tree, &trace), rooted, "{trace:?}");
            assert!(encoding.value(single, &trace));
            // Each present folder holds one value, whichever value an
            // absent one holds; here every slot holds one.
            assert!(encoding.value(pre, &trace));
            for drop in ["W", "R"] {
                for name in ["Folder 1", "Folder 2"] {
                    let mut gap = trace.clone();
                    gap.ticks[PRE].remove(&of(name, drop));
                    gap.ticks[PRE].remove(&of(name, if drop == "W" { "R" } else { "W" }));
                    let one = mixed(&groups, &gap, PRE).is_none();
                    assert_eq!(encoding.value(pre, &gap), one, "{gap:?}");
                    let mut both = trace.clone();
                    both.ticks[PRE].insert(of(name, drop));
                    both.ticks[PRE].insert(of(name, if drop == "W" { "R" } else { "W" }));
                    let one = mixed(&groups, &both, PRE).is_none();
                    assert_eq!(encoding.value(pre, &both), one, "{both:?}");
                }
            }
        }
        assert!(rooted_some);
    }

    #[test]
    fn the_frame_agrees_with_the_evaluator_on_trees() {
        frames_agree(&tree_groups(), tree_universe(), tree_pool(), &tree_slots());
    }

    /// Two car slots of a bank, each absent or in its `cars`.
    pub(crate) fn car_slots() -> Slots {
        let src = "object Bank { has cars: Car[]\n send(Car)\n refuse()\n on call() }\n\
                   object Car { status = I | B\n on arrive() }";
        let (spec, _) = entail_dsl::parse(src);
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        let optional = crate::optional(&spec.definitions);
        crate::slots(&kinds, &optional, &BTreeSet::new(), 2).unwrap()
    }

    /// The cars' one group, `status`: `I` or `B`.
    pub(crate) fn car_groups() -> Vec<Group> {
        Vec::from([Group {
            subject: s("Car"),
            name: s("status"),
            values: Vec::from([s("I"), s("B")]),
            constant: false,
        }])
    }

    /// The bank sends `car`, an instance or the kind.
    pub(crate) fn send(car: &str) -> Fact {
        Fact::Action {
            system: s("Bank"),
            action: s("send"),
            object: Some(s(car)),
        }
    }

    /// The bank refuses.
    pub(crate) fn refuse() -> Fact {
        Fact::Action {
            system: s("Bank"),
            action: s("refuse"),
            object: None,
        }
    }

    /// Every step of a bank with up to two cars: where each sits, each
    /// one's status at both ticks, whether the bank sends each and
    /// refuses, and the event, `Bank.call` or `Car.arrive` with the car
    /// that receives it. 13 bits, judged or not.
    pub(crate) fn car_universe() -> Vec<Trace> {
        let cars = || {
            Some(Parent {
                owner: s("Bank"),
                list: s("cars"),
            })
        };
        let names = ["Car 1", "Car 2"];
        let mut universe = Vec::new();
        for tree in [
            [None, None],
            [cars(), None],
            [None, cars()],
            [cars(), cars()],
        ] {
            for mask in 0u32..1 << 11 {
                let bit = |i: usize| mask >> i & 1 == 1;
                let value = |i: usize| if bit(i) { "B" } else { "I" };
                let mut trace = Trace {
                    components: BTreeSet::new(),
                    slots: BTreeMap::from([(s("Car"), tree.to_vec())]),
                    ticks: vec![BTreeSet::new(); 2],
                };
                for (i, name) in names.iter().enumerate() {
                    trace.ticks[PRE].insert(of(name, value(i)));
                    trace.ticks[POST].insert(of(name, value(2 + i)));
                    if bit(4 + i) {
                        trace.ticks[POST].insert(send(name));
                    }
                    if bit(6 + i) {
                        trace.ticks[POST].insert(Fact::Receives(s(name)));
                    }
                }
                let facts = [refuse(), event("Bank.call"), event("Car.arrive")];
                for (i, fact) in facts.into_iter().enumerate() {
                    if bit(8 + i) {
                        trace.ticks[POST].insert(fact);
                    }
                }
                universe.push(trace);
            }
        }
        universe
    }

    /// Every requirement over [`car_universe`] that `formalize` could
    /// give: triggered by an event, by sending a car, which it binds, or by
    /// refusing; with a `while` state of the bound car or over cars; and a
    /// state of the bound car or each car, or the bank's action, with the
    /// bound car or one, some, or each car as its argument.
    pub(crate) fn car_pool() -> Vec<Formal> {
        let cars = |quantifier| {
            Some(Reach {
                kinds: Vec::from([s("Car")]),
                quantifier: Some(quantifier),
                scope: None,
            })
        };
        let triggers = [
            (None, false),
            (Some(Trigger::Event(s("Bank.call"))), false),
            (Some(Trigger::Event(s("Car.arrive"))), true),
            (Some(Trigger::Action(Vec::from([send("Car")]))), true),
            (Some(Trigger::Action(Vec::from([refuse()]))), false),
        ];
        // Each scope, whether it names the bound car, and its reach.
        let scopes = [
            (Vec::new(), false, Vec::new()),
            (
                Vec::from([Vec::from([of("Car", "I")])]),
                true,
                Vec::from([None]),
            ),
            (
                Vec::from([Vec::from([of("Car", "I")])]),
                false,
                Vec::from([cars(Quantifier::Some)]),
            ),
            (
                Vec::from([Vec::from([of("Car", "B")])]),
                false,
                Vec::from([cars(Quantifier::Each)]),
            ),
        ];
        // Each response, whether it names the bound car, its reach, and
        // its argument's reach and quantifier.
        let some = Quantifier::Some;
        let responses = [
            (of("Car", "B"), true, None, None, some),
            (of("Car", "I"), false, cars(Quantifier::Each), None, some),
            (send("Car"), true, None, None, some),
            (refuse(), false, None, None, some),
            (
                send("Car"),
                false,
                None,
                cars(Quantifier::One),
                Quantifier::One,
            ),
            (send("Car"), false, None, cars(Quantifier::Some), some),
            (
                send("Car"),
                false,
                None,
                cars(Quantifier::Each),
                Quantifier::Each,
            ),
        ];
        let mut pool = Vec::new();
        for (trigger, by_trigger) in &triggers {
            for (scope, scope_binds, scope_reach) in &scopes {
                for (response, response_binds, response_reach, argument, quantifier) in &responses {
                    for negated in [false, true] {
                        let action = matches!(response, Fact::Action { .. });
                        if (trigger.is_none() && action && !negated)
                            || (negated && argument.is_some())
                        {
                            continue;
                        }
                        let binds = *by_trigger || *scope_binds || *response_binds;
                        pool.push(Formal {
                            components: Vec::new(),
                            scope: scope.clone(),
                            trigger: trigger.clone(),
                            negated,
                            response: Vec::from([response.clone()]),
                            quantifier: *quantifier,
                            reach: crate::formal::Reaches {
                                bound: if binds {
                                    Vec::from([s("Car")])
                                } else {
                                    Vec::new()
                                },
                                scope: scope_reach.clone(),
                                response: response_reach.clone(),
                                argument: argument.clone(),
                            },
                        });
                    }
                }
            }
        }
        pool
    }

    #[test]
    fn the_encoding_agrees_with_the_evaluator_on_action_triggers() {
        let pool = car_pool();
        assert!(pool.len() > 150, "{}", pool.len());
        let universe = car_universe();
        agrees(&car_groups(), &universe, &pool, &car_slots());
        // Each requirement with an action trigger or a quantified argument
        // applies on some steps, and for most, some of those meet it and
        // some break it, so the comparison is not trivial.
        let groups = car_groups();
        let judged: Vec<&Trace> = universe.iter().filter(|t| judged(&groups, t)).collect();
        let new: Vec<&Formal> = pool
            .iter()
            .filter(|f| matches!(f.trigger, Some(Trigger::Action(_))) || f.reach.argument.is_some())
            .collect();
        let mut both = 0;
        for &formal in &new {
            let verdicts: BTreeSet<bool> = judged
                .iter()
                .filter(|t| applies(formal, t))
                .map(|t| evaluate(formal, &groups, t) == Verdict::Holds)
                .collect();
            assert!(!verdicts.is_empty(), "{formal:?}");
            both += usize::from(verdicts.len() == 2);
        }
        assert!(both * 4 > new.len() * 3, "{both} of {}", new.len());
        frames_agree(&car_groups(), universe, pool, &car_slots());
    }

    /// Two user slots of a site, each absent or in its `users`.
    pub(crate) fn member_slots() -> Slots {
        let src = "object Site { has users: User[]\n has door: Door }\n\
                   object Door { allowed: User[]\n denied: User[]\n open()\n on reset() }\n\
                   object User { on grant() }";
        let (spec, _) = entail_dsl::parse(src);
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        let optional = crate::optional(&spec.definitions);
        crate::slots(&kinds, &optional, &BTreeSet::new(), 2).unwrap()
    }

    /// The users' memberships of `lists`, reference lists of the door.
    pub(crate) fn member_groups(lists: &[&str]) -> Vec<Group> {
        let group = |list: &&str| Group {
            subject: s("User"),
            name: alloc::format!("{list} of Door"),
            values: Vec::from([in_list(list, true), in_list(list, false)]),
            constant: false,
        };
        lists.iter().map(group).collect()
    }

    /// The membership value of `list` of the door, in it or not.
    fn in_list(list: &str, held: bool) -> String {
        crate::formal::membership(list, "Door", held)
    }

    /// `user`, an instance or the kind, is in `list` of the door or not.
    pub(crate) fn member(user: &str, list: &str, held: bool) -> Fact {
        Fact::State {
            subject: s(user),
            value: in_list(list, held),
        }
    }

    /// The door opens.
    pub(crate) fn open() -> Fact {
        Fact::Action {
            system: s("Door"),
            action: s("open"),
            object: None,
        }
    }

    /// Every step of a site with up to two users: where each sits, whether
    /// each is in each of `lists` of the door at both ticks, whether the
    /// door opens, and the event, `User.grant` with the user that receives
    /// it or `Door.reset`: 13 bits with `allowed` and `denied`, judged or
    /// not. Each membership holds one of its values, so steps the
    /// evaluator does not judge come from events and receivers.
    pub(crate) fn member_universe(lists: &[&str]) -> Vec<Trace> {
        let users = || {
            Some(Parent {
                owner: s("Site"),
                list: s("users"),
            })
        };
        let names = ["User 1", "User 2"];
        let mut universe = Vec::new();
        for tree in [
            [None, None],
            [users(), None],
            [None, users()],
            [users(), users()],
        ] {
            let held = 4 * lists.len();
            for mask in 0u32..1 << (held + 5) {
                let bit = |i: usize| mask >> i & 1 == 1;
                let mut trace = Trace {
                    components: BTreeSet::new(),
                    slots: BTreeMap::from([(s("User"), tree.to_vec())]),
                    ticks: vec![BTreeSet::new(); 2],
                };
                for (i, name) in names.iter().enumerate() {
                    for (l, list) in lists.iter().enumerate() {
                        for t in [PRE, POST] {
                            let held = bit(2 * (lists.len() * i + l) + t);
                            trace.ticks[t].insert(member(name, list, held));
                        }
                    }
                    if bit(held + i) {
                        trace.ticks[POST].insert(Fact::Receives(s(name)));
                    }
                }
                let facts = [open(), event("User.grant"), event("Door.reset")];
                for (i, fact) in facts.into_iter().enumerate() {
                    if bit(held + 2 + i) {
                        trace.ticks[POST].insert(fact);
                    }
                }
                universe.push(trace);
            }
        }
        universe
    }

    /// Requirements over [`member_universe`]: each that `formalize` could
    /// give, triggered by an event the bound user receives or by the
    /// door's, or an invariant; with a `while` membership of the bound
    /// user or a scope over `allowed`; and adding or removing the bound
    /// user or each user, or opening. One more response is over each
    /// allowed user, as a response about users reads it, so the pool
    /// reads a list's scope in a response too.
    pub(crate) fn member_pool() -> Vec<Formal> {
        let users = |quantifier, listed: bool| {
            Some(Reach {
                kinds: Vec::from([s("User")]),
                quantifier: Some(quantifier),
                scope: listed.then(|| crate::formal::Scope {
                    relation: Relation::Member(in_list("allowed", true)),
                    of: Of::Object(s("Door")),
                }),
            })
        };
        let triggers = [
            (None, false),
            (Some(Trigger::Event(s("User.grant"))), true),
            (Some(Trigger::Event(s("Door.reset"))), false),
        ];
        // Each scope, whether it names the bound user, and its reach.
        let scopes = [
            (Vec::new(), false, Vec::new()),
            (
                Vec::from([Vec::from([member("User", "allowed", true)])]),
                true,
                Vec::from([None]),
            ),
            (
                Vec::from([Vec::from([member("User", "denied", false)])]),
                true,
                Vec::from([None]),
            ),
            (
                Vec::from([Vec::from([member("User", "denied", true)])]),
                false,
                Vec::from([users(Quantifier::Some, true)]),
            ),
            (
                Vec::from([Vec::from([member("User", "denied", false)])]),
                false,
                Vec::from([users(Quantifier::Each, true)]),
            ),
        ];
        // Each response, whether it names the bound user, and its reach.
        let responses = [
            (member("User", "allowed", true), true, None),
            (member("User", "allowed", false), true, None),
            (
                member("User", "allowed", false),
                false,
                users(Quantifier::Each, false),
            ),
            (
                member("User", "denied", false),
                false,
                users(Quantifier::Each, true),
            ),
            (open(), false, None),
        ];
        let mut pool = Vec::new();
        for (trigger, by_trigger) in &triggers {
            for (scope, scope_binds, scope_reach) in &scopes {
                for (response, response_binds, response_reach) in &responses {
                    for negated in [false, true] {
                        let action = matches!(response, Fact::Action { .. });
                        // Only an action takes `shall not`, and needs it
                        // with no trigger.
                        if negated != action && (trigger.is_none() || negated) {
                            continue;
                        }
                        let binds = *by_trigger || *scope_binds || *response_binds;
                        pool.push(Formal {
                            components: Vec::new(),
                            scope: scope.clone(),
                            trigger: trigger.clone(),
                            negated,
                            response: Vec::from([response.clone()]),
                            quantifier: Quantifier::Some,
                            reach: crate::formal::Reaches {
                                bound: if binds {
                                    Vec::from([s("User")])
                                } else {
                                    Vec::new()
                                },
                                scope: scope_reach.clone(),
                                response: response_reach.clone(),
                                argument: None,
                            },
                        });
                    }
                }
            }
        }
        pool
    }

    #[test]
    fn the_encoding_agrees_with_the_evaluator_on_memberships() {
        let pool = member_pool();
        assert!(pool.len() > 60, "{}", pool.len());
        let universe = member_universe(&["allowed", "denied"]);
        let groups = member_groups(&["allowed", "denied"]);
        agrees(&groups, &universe, &pool, &member_slots());
        // Each requirement applies on some steps, and for most, some of
        // those meet it and some break it, so the comparison is not trivial.
        let judged: Vec<&Trace> = universe.iter().filter(|t| judged(&groups, t)).collect();
        let mut both = 0;
        for formal in &pool {
            let verdicts: BTreeSet<bool> = judged
                .iter()
                .filter(|t| applies(formal, t))
                .map(|t| evaluate(formal, &groups, t) == Verdict::Holds)
                .collect();
            assert!(!verdicts.is_empty(), "{formal:?}");
            both += usize::from(verdicts.len() == 2);
        }
        assert!(both * 4 > pool.len() * 3, "{both} of {}", pool.len());
        frames_agree(&groups, universe, pool, &member_slots());
    }

    /// `T`'s groups where a value has kinds: `Mode`, whose value `On` has
    /// the kinds `Low` and `High`, or `Off`; and `Heat`, `Hot` or `Cold`.
    pub(crate) fn kind_groups() -> Vec<Group> {
        let group = |name: &str, values: &[&str]| Group {
            subject: s("T"),
            name: s(name),
            values: values.iter().map(|v| s(v)).collect(),
            constant: false,
        };
        Vec::from([
            group("Mode", &["Low", "High", "Off"]),
            group("Heat", &["Hot", "Cold"]),
        ])
    }

    /// `T` logs `value`.
    pub(crate) fn log(value: &str) -> Fact {
        Fact::Action {
            system: s("T"),
            action: s("log"),
            object: Some(s(value)),
        }
    }

    /// Every step over `T`'s five leaves at each tick, events `E` and `F`,
    /// and `log` done with `A`, `B`, or `C`, the kinds of a value `Msg`:
    /// 15 bits, judged or not. Three kinds tell `one` from "some but not
    /// each".
    pub(crate) fn kind_universe() -> Vec<Trace> {
        let states = ["Low", "High", "Off", "Hot", "Cold"].map(state);
        let after = [event("E"), event("F"), log("A"), log("B"), log("C")];
        steps(&states, &after, false)
    }

    /// Every requirement over [`kind_universe`] that `formalize` could
    /// give, with `On` read as its leaves `Low` and `High`, and `Msg` as
    /// `A`, `B`, and `C`: each trigger, scope, `not`, and response, a leaf or a
    /// value with kinds under each quantifier.
    pub(crate) fn kind_pool() -> Vec<Formal> {
        let on = || Vec::from([state("Low"), state("High")]);
        let mut responses = Vec::new();
        for leaf in [state("Low"), state("Off"), state("Hot"), log("A")] {
            responses.push((Vec::from([leaf]), Quantifier::Some));
        }
        for leaves in [on(), Vec::from([log("A"), log("B"), log("C")])] {
            for quantifier in [Quantifier::Some, Quantifier::Each, Quantifier::One] {
                responses.push((leaves.clone(), quantifier));
            }
        }
        let mut pool = Vec::new();
        for trigger in [None, Some("E"), Some("F")] {
            for scope in [
                Vec::new(),
                Vec::from([Vec::from([state("Low")])]),
                Vec::from([on()]),
                Vec::from([on(), Vec::from([state("Hot")])]),
            ] {
                for negated in [false, true] {
                    for (response, quantifier) in &responses {
                        let action = matches!(response[0], Fact::Action { .. });
                        if (trigger.is_none() && !negated && action)
                            || (negated && *quantifier != Quantifier::Some)
                        {
                            continue;
                        }
                        pool.push(Formal {
                            components: Vec::new(),
                            scope: scope.clone(),
                            trigger: trigger.map(|t| Trigger::Event(s(t))),
                            negated,
                            response: response.clone(),
                            quantifier: *quantifier,
                            reach: Default::default(),
                        });
                    }
                }
            }
        }
        pool
    }

    #[test]
    fn the_encoding_agrees_with_the_evaluator() {
        agrees(&groups(), &universe(), &pool(), &Slots::default());
    }

    #[test]
    fn the_encoding_agrees_with_the_evaluator_on_values_with_kinds() {
        agrees(
            &kind_groups(),
            &kind_universe(),
            &kind_pool(),
            &Slots::default(),
        );
    }

    /// That `holds`, `holds_before`, and `applies` agree with the
    /// evaluator for each of `pool` on each step of `universe` it judges,
    /// whose kinds' instances sit in `slots`.
    fn agrees(groups: &[Group], universe: &[Trace], pool: &[Formal], slots: &Slots) {
        let steps: Vec<&Trace> = universe.iter().filter(|t| judged(groups, t)).collect();
        for formal in pool {
            let mut encoding = Encoding::step(slots);
            let holds = encoding.holds(formal);
            let before = encoding.holds_before(formal);
            let applied = encoding.applies(formal);
            for &trace in &steps {
                let verdict = evaluate(formal, groups, trace) == Verdict::Holds;
                assert_eq!(
                    encoding.value(holds, trace),
                    verdict,
                    "{formal:?} {trace:?}"
                );
                let pre = holds_before(formal, trace);
                assert_eq!(encoding.value(before, trace), pre, "{formal:?} {trace:?}");
                let on = applies(formal, trace);
                assert_eq!(encoding.value(applied, trace), on, "{formal:?} {trace:?}");
            }
        }
    }

    #[test]
    fn a_pinned_encoding_agrees_with_the_evaluator() {
        // Pinned to one step's side, the formula is over the other side:
        // it agrees with the evaluator on every step that shares the pin.
        let groups = groups();
        let universe = universe();
        let pool = pool();
        let mut seed = 7u64;
        for pinned in universe.iter().filter(|t| judged(&groups, t)).step_by(97) {
            for side in [Side::Environment, Side::System] {
                let ticks = pinned.ticks.iter().enumerate();
                let truths = ticks
                    .flat_map(|(t, facts)| facts.iter().map(move |fact| (fact.clone(), t)))
                    .filter(|(fact, t)| crate::smt::side(fact, *t) == side)
                    .collect();
                let mut encoding = Encoding::step(&Slots::default());
                encoding.fix_components(&pinned.components);
                encoding.pin(Some(Pin {
                    side,
                    truths,
                    slots: BTreeMap::new(),
                }));
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let formal = &pool[(seed >> 33) as usize % pool.len()];
                let holds = encoding.holds(formal);
                let shares = |trace: &Trace| {
                    trace.components == pinned.components
                        && [PRE, POST].into_iter().all(|t| {
                            let mine = |facts: &BTreeSet<Fact>| -> BTreeSet<Fact> {
                                facts
                                    .iter()
                                    .filter(|fact| crate::smt::side(fact, t) == side)
                                    .cloned()
                                    .collect()
                            };
                            mine(&trace.ticks[t]) == mine(&pinned.ticks[t])
                        })
                };
                for trace in universe.iter().filter(|t| judged(&groups, t) && shares(t)) {
                    let verdict = evaluate(formal, &groups, trace) == Verdict::Holds;
                    assert_eq!(
                        encoding.value(holds, trace),
                        verdict,
                        "{formal:?} {trace:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_step_assumptions_agree_with_the_evaluator() {
        let groups = groups();
        let mut encoding = Encoding::step(&Slots::default());
        let exclusive = encoding.exclusive(&groups);
        let pre = encoding.exclusive_at(&groups, PRE);
        let two = [event("E"), event("F")].map(|e| Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: match e {
                Fact::Event(name) => Some(Trigger::Event(name)),
                _ => None,
            },
            negated: true,
            response: Vec::from([x()]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        });
        let single = encoding.single_event(&two);
        let none = encoding.single_event(&two[..1]);
        for trace in universe() {
            let one_value = [PRE, POST]
                .iter()
                .all(|&t| mixed(&groups, &trace, t).is_none());
            assert_eq!(encoding.value(exclusive, &trace), one_value, "{trace:?}");
            let at_pre = mixed(&groups, &trace, PRE).is_none();
            assert_eq!(encoding.value(pre, &trace), at_pre, "{trace:?}");
            let both =
                trace.ticks[POST].contains(&event("E")) && trace.ticks[POST].contains(&event("F"));
            assert_eq!(encoding.value(single, &trace), !both, "{trace:?}");
            assert!(encoding.value(none, &trace));
        }
    }

    #[test]
    fn the_frame_agrees_with_the_evaluator() {
        frames_agree(&groups(), universe(), pool(), &Slots::default());
    }

    #[test]
    fn the_frame_agrees_with_the_evaluator_on_values_with_kinds() {
        frames_agree(
            &kind_groups(),
            kind_universe(),
            kind_pool(),
            &Slots::default(),
        );
    }

    /// That `frame` agrees with `moved` for a spread of `pool`, alone and
    /// in pairs, on each step of `universe` the evaluator judges, whose
    /// kinds' instances sit in `slots`.
    fn frames_agree(groups: &[Group], universe: Vec<Trace>, pool: Vec<Formal>, slots: &Slots) {
        let universe: Vec<Trace> = universe.into_iter().filter(|t| judged(groups, t)).collect();
        // Only triggered state responses set a group; take a spread of
        // them and of the rest, alone and in pairs.
        let pool: Vec<Formal> = pool.into_iter().step_by(5).collect();
        let mut sets: Vec<Vec<Formal>> = Vec::from([Vec::new()]);
        for (i, a) in pool.iter().enumerate() {
            sets.push(Vec::from([a.clone()]));
            for b in pool[i + 1..].iter().step_by(3) {
                sets.push(Vec::from([a.clone(), b.clone()]));
            }
        }
        for formals in sets {
            let mut encoding = Encoding::step(slots);
            let frame = encoding.frame(&formals, groups);
            for trace in &universe {
                let kept = moved(&formals, groups, trace).is_none();
                assert_eq!(encoding.value(frame, trace), kept, "{formals:?} {trace:?}");
            }
        }
    }

    #[test]
    fn prints_an_smt_lib_script() {
        let formal = Formal {
            components: Vec::from([s("D")]),
            scope: Vec::from([Vec::from([state("On")])]),
            trigger: Some(Trigger::Event(s("E"))),
            negated: false,
            response: Vec::from([Fact::Action {
                system: s("T"),
                action: s("log"),
                object: Some(s("Reading")),
            }]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let mut encoding = Encoding::step(&Slots::default());
        let holds = encoding.holds(&formal);
        let broken = encoding.not(holds);
        let script = encoding.smt_lib(&[broken]);
        let expected = "\
(set-logic QF_UF)
(declare-const |E@1| Bool)
(declare-const |T=On@0| Bool)
(define-fun |#4| () Bool (and |E@1| |T=On@0|))
(declare-const |T.log(Reading)@1| Bool)
(define-fun |#6| () Bool (not |#4|))
(define-fun |#7| () Bool (or |T.log(Reading)@1| |#6|))
(declare-const |component D| Bool)
(define-fun |#9| () Bool (not |component D|))
(define-fun |#10| () Bool (or |#7| |#9|))
(define-fun |#11| () Bool (not |#10|))
(assert |#11|)
(check-sat)
";
        assert_eq!(script, expected);
    }

    #[test]
    fn folds_constants_and_builds_each_node_once() {
        let mut encoding = Encoding::step(&Slots::default());
        let (a, b) = (
            encoding.at(&state("On"), PRE),
            encoding.at(&event("E"), POST),
        );
        // A constant drops out, or decides the whole.
        assert_eq!(encoding.and(Vec::from([a, TRUE])), a);
        assert_eq!(encoding.and(Vec::from([b, FALSE, a])), FALSE);
        assert_eq!(encoding.or(Vec::from([a, FALSE])), a);
        assert_eq!(encoding.or(Vec::from([b, TRUE, a])), TRUE);
        assert_eq!(encoding.and(Vec::new()), TRUE);
        assert_eq!(encoding.or(Vec::new()), FALSE);
        assert_eq!(
            (encoding.negate(TRUE), encoding.negate(FALSE)),
            (FALSE, TRUE)
        );
        // Equal formulas are one node, whatever the order of their parts.
        let both = encoding.and(Vec::from([a, b]));
        assert_eq!(encoding.and(Vec::from([b, a, b])), both);
        assert_ne!(encoding.or(Vec::from([a, b])), both);
        let either = encoding.or(Vec::from([a, b]));
        assert_eq!(encoding.or(Vec::from([b, a, b])), either);
        let not = encoding.negate(a);
        assert_eq!((encoding.negate(a), encoding.negate(not)), (not, a));
        assert_eq!(encoding.at(&state("On"), PRE), a);
        // With the system pinned to do nothing, a triggered action leaves
        // only that no `E` comes.
        let formal = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: Some(Trigger::Event(s("E"))),
            negated: false,
            response: Vec::from([x()]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        encoding.pin(Some(Pin {
            side: Side::System,
            truths: BTreeSet::new(),
            slots: BTreeMap::new(),
        }));
        let holds = encoding.holds(&formal);
        assert_eq!(holds.0, encoding.negate(b));
        // A pinned state is a constant: `T=On@1` false.
        assert_eq!(encoding.at(&state("On"), POST), FALSE);
        // A script prints only what its assertions reach, and declares
        // every constant all the same.
        let script = encoding.smt_lib(&[Term(not), Term(TRUE), Term(FALSE)]);
        let expected = "\
(set-logic QF_UF)
(declare-const |T=On@0| Bool)
(declare-const |E@1| Bool)
(define-fun |#6| () Bool (not |T=On@0|))
(assert |#6|)
(assert true)
(assert false)
(check-sat)
";
        assert_eq!(script, expected);
    }

    #[test]
    fn binds_one_side_by_forall() {
        let formal = Formal {
            components: Vec::new(),
            scope: Vec::from([Vec::from([state("On")])]),
            trigger: Some(Trigger::Event(s("E"))),
            negated: false,
            response: Vec::from([x()]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let mut encoding = Encoding::step(&Slots::default());
        let fired = encoding.event("E");
        let holds = encoding.holds(&formal);
        let broken = encoding.not(holds);
        encoding.bind(Some(Bound { side: Side::System }));
        assert_eq!(encoding.constants(), ["|E@1|", "|T=On@0|"]);
        let values = encoding.trace(&[true, false]).ticks;
        assert_eq!(values[POST], BTreeSet::from([event("E")]));
        assert_eq!(values[PRE], BTreeSet::new());
        let script = encoding.smt_lib(&[fired, broken]);
        let expected = "\
(set-logic UF)
(declare-const |E@1| Bool)
(declare-const |T=On@0| Bool)
(define-fun |#4| () Bool (and |E@1| |T=On@0|))
(define-fun |#6| () Bool (not |#4|))
(assert |E@1|)
(assert (forall ((|T.x@1| Bool)) (let ((|#7| (or |T.x@1| |#6|))) (let ((|#8| (not |#7|))) |#8|))))
(check-sat-using (then qe-light smt))
";
        assert_eq!(script, expected);
    }

    #[test]
    fn binds_slots_with_the_environment() {
        // Where each slot sits is the environment's, so binding that side
        // binds the slots too, and binding the system's leaves them free.
        let mut encoding = Encoding::step(&tree_slots());
        let _ = encoding.tree(&[]);
        let slots = |encoding: &Encoding| {
            let constants = encoding.constants();
            constants.iter().filter(|c| c.contains(" in ")).count()
        };
        encoding.bind(Some(Bound { side: Side::System }));
        assert_eq!(slots(&encoding), 4);
        encoding.bind(Some(Bound {
            side: Side::Environment,
        }));
        assert_eq!(slots(&encoding), 0);
    }

    #[test]
    fn names_each_kind_of_fact() {
        assert_eq!(symbol(&Atom::At(state("On"), 0)), "|T=On@0|");
        assert_eq!(symbol(&Atom::At(x(), 1)), "|T.x@1|");
        let object = Fact::Action {
            system: s("T"),
            action: s("log"),
            object: Some(s("Reading")),
        };
        assert_eq!(symbol(&Atom::At(object, 1)), "|T.log(Reading)@1|");
        assert_eq!(symbol(&Atom::At(event("E"), 1)), "|E@1|");
        assert_eq!(symbol(&Atom::Component(s("D"))), "|component D|");
    }

    #[test]
    fn each_fact_has_its_side() {
        assert_eq!(side(&state("On"), PRE), Side::Environment);
        assert_eq!(side(&state("On"), POST), Side::System);
        assert_eq!(side(&event("E"), POST), Side::Environment);
        assert_eq!(side(&x(), POST), Side::System);
    }
}
