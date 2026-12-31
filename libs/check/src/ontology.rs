//! Checks the names a project defines and the names its files use.
//!
//! Definitions: objects and enums share one namespace across the project,
//! so a name defined twice clashes even in two modules. Property names are
//! scoped by their object and values by their enum or state group. Within
//! one object a value names one state group, so `while Door is Open` finds
//! it: a value two of an object's groups share is flagged. A state group's
//! type must be an enum, a component's an object, and an action's argument
//! an enum. An object is a component of at most one owner, and no object
//! is a component of itself, so the components form a forest whose roots
//! are the objects nothing has.
//!
//! References, in definitions and requirements: each name must be defined,
//! be the kind of term its place needs, and be defined in the file itself
//! or in a module it imports directly. A spec file names one `subject`,
//! the only object its requirements make do or be something, and `object`
//! lines for the others it reads. A `while` value must be a state of its
//! object, a trigger an event of the subject or of the object it names,
//! and a response an action or a state of the subject. A requirement that
//! names an optional object, one that is or sits below an optional
//! component, needs `where` for it, unless it is the file's subject.
//!
//! Every walk is iterative and every table is linear in the number of
//! definitions and references, because a long chain of components is the
//! easiest way for an input to blow the stack or the fuzz target's memory
//! bound. A diagnostic that can repeat once per reference names only text
//! at its own reference, never an object's or group's name from elsewhere.

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use entail_dsl::{
    Article, Definition, Diagnostic, Enum, Membership, Object, Property, PropertyKind, Quantifier,
    Reach, Refinement, Related, Relation, Requirement, Response, Span, StateCondition, Text, Union,
    Value,
};

use crate::Link;

/// One source as these checks see it, at the same index as the source.
pub(crate) struct File<'a> {
    /// The name imports find it by, if any.
    pub module: Option<&'a str>,
    /// Its definitions, or none if its role forbids them.
    pub definitions: &'a [Definition],
    /// Its refinements, or none if its role forbids them.
    pub refinements: &'a [Refinement],
    /// Its requirements, or none if its role forbids them.
    pub requirements: &'a [Requirement],
    /// Its `subject` lines, or none if its role forbids them.
    pub subjects: &'a [Text],
    /// The objects its `object Name` lines name, or none if its role
    /// forbids them.
    pub named: &'a [Text],
    /// The sources it imports, sorted.
    pub imports: Vec<usize>,
    /// Whether names this file uses may be defined where these checks
    /// cannot see, such as in a module no import finds. A name defined
    /// nowhere is then not flagged, because its cause is flagged already.
    pub incomplete: bool,
}

/// A definition and the index of the source it is in.
type Placed<'a> = (usize, &'a Definition);

/// A diagnostic and the index of the source it belongs in.
type Found = (usize, Diagnostic);

/// A link and the index of the source its reference is in.
type Linked = (usize, Link);

/// Marks an object [`Ontology::walk`] has not entered.
const UNSEEN: usize = usize::MAX;

/// Checks the definitions and requirements of `files`, in order. Returns
/// each diagnostic, and a link from each name that names a definition, with
/// the index of the source it belongs in.
pub(crate) fn check(files: &[File]) -> (Vec<Found>, Vec<Linked>) {
    let mut diagnostics = Vec::new();
    // The first definition of each name. Later ones are duplicates, and the
    // checks below skip them so one mistake gives one diagnostic.
    let mut defined: BTreeMap<&str, Placed> = BTreeMap::new();
    let mut ontology = Ontology::default();
    for (source, file) in files.iter().enumerate() {
        for definition in file.definitions {
            let name = definition.name();
            if let Some(&(at, first)) = defined.get(name.text.as_str()) {
                let message = format!(
                    "`{}` is already defined as {}",
                    name.text,
                    with_article(first.kind())
                );
                let first_here = vec![related(at, first.name(), "first defined here")];
                let found = self::at(
                    name,
                    message,
                    "rename or remove this definition",
                    first_here,
                );
                diagnostics.push((source, found));
                continue;
            }
            defined.insert(&name.text, (source, definition));
            match definition {
                Definition::Object(object) => {
                    ontology
                        .object_index
                        .insert(&name.text, ontology.objects.len());
                    ontology.objects.push((source, object));
                }
                Definition::Enum(e) => {
                    ontology.enum_index.insert(&name.text, ontology.enums.len());
                    ontology.enums.push((source, e));
                }
                Definition::Union(union) => {
                    ontology
                        .union_index
                        .insert(&name.text, ontology.unions.len());
                    ontology.unions.push((source, union));
                }
            }
        }
    }
    // The first value of each name, only so a reference to it as another
    // kind of term can say what it is.
    let mut value_names: BTreeMap<&str, (usize, &Text)> = BTreeMap::new();
    ontology.tree = vec![Vec::new(); ontology.enums.len()];
    for (i, &(source, e)) in ontology.enums.iter().enumerate() {
        for value in &e.values {
            value_names.entry(&value.text).or_insert((source, value));
            if let Some(&(_, first)) = ontology.enum_values.get(&(i, value.text.as_str())) {
                // Names only the value, so many repeats keep memory linear.
                let message = format!("`{}` is already a value of this enum", value.text);
                let first_here = vec![related(source, first, "first defined here")];
                let found = at(value, message, "rename or remove this value", first_here);
                diagnostics.push((source, found));
                continue;
            }
            ontology
                .enum_values
                .insert((i, &value.text), (source, value));
            ontology.holding.entry(&value.text).or_default().push(i);
            ontology.tree[i].push((source, value));
        }
    }
    for &(source, object) in &ontology.objects {
        for property in &object.properties {
            if let PropertyKind::Values(values) = &property.kind {
                for value in values {
                    value_names.entry(&value.text).or_insert((source, value));
                }
            }
        }
    }
    let mut names = Names {
        files,
        defined,
        value_names,
        told: BTreeMap::new(),
        found: diagnostics,
        links: Vec::new(),
    };
    ontology.refine(&mut names);
    ontology.alternatives(&mut names);
    let n = ontology.objects.len();
    ontology.typed = vec![BTreeSet::new(); n];
    ontology.owner = vec![None; n];
    ontology.lists = vec![Vec::new(); n];
    ontology.held = vec![None; n];
    for object in 0..n {
        ontology.properties(object, &mut names);
    }
    ontology.kind_rules(&mut names);
    names.found.extend(ontology.cycles());
    ontology.walk();
    ontology.hold();
    names.found.extend(ontology.argued_kinds());
    for (source, file) in files.iter().enumerate() {
        names.file(source, file, &ontology);
    }
    (names.found, names.links)
}

/// "an object", "an enum", and so on.
fn with_article(kind: &str) -> String {
    let article = if kind.starts_with(['a', 'e', 'o']) {
        "an"
    } else {
        "a"
    };
    format!("{article} {kind}")
}

/// A label at `at`, in source `source`.
fn related(source: usize, at: &Text, label: &str) -> Related {
    Related {
        source,
        span: at.span.clone(),
        label: label.to_string(),
    }
}

/// A diagnostic at `at`.
fn at(at: &Text, message: String, label: &str, related: Vec<Related>) -> Diagnostic {
    Diagnostic {
        message,
        label: label.to_string(),
        span: at.span.clone(),
        related,
    }
}

/// A `const` state that a `while` reads, or, when `configured`, another
/// state that a `where` reads, at `value` of `subject`.
fn misread(subject: &Text, value: &Text, configured: bool) -> Diagnostic {
    let (message, label) = if configured {
        (
            format!(
                "`{}` is a state that can change in a run, so `where` cannot read it",
                value.text
            ),
            format!(
                "write `while {} is {}`; `where` reads `const` states, which a product decides",
                subject.text, value.text
            ),
        )
    } else {
        (
            format!(
                "`{}` is a `const` state, so it is product configuration",
                value.text
            ),
            format!("write `where {} is {}`", subject.text, value.text),
        )
    };
    at(value, message, &label, Vec::new())
}

/// What a property is, as an author would say it.
fn what(property: &Property) -> &'static str {
    match property.kind {
        PropertyKind::Values(_) | PropertyKind::Typed(_) => "a state group",
        PropertyKind::Component { .. } => "a component",
        PropertyKind::Action(_) => "an action",
        PropertyKind::Event => "an event",
        PropertyKind::List { .. } => "a list",
    }
}

/// What a type names: an object or a union of objects.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Target {
    Object(usize),
    Union(usize),
}

/// The project's objects and enums, first definitions only, and what their
/// properties resolve to.
#[derive(Default)]
struct Ontology<'a> {
    /// Each object, with its source.
    objects: Vec<(usize, &'a Object)>,
    /// Each object's index in `objects`, by name.
    object_index: BTreeMap<&'a str, usize>,
    /// Each enum, with its source.
    enums: Vec<(usize, &'a Enum)>,
    /// Each enum's index in `enums`, by name.
    enum_index: BTreeMap<&'a str, usize>,
    /// Each union, with its source.
    unions: Vec<(usize, &'a Union)>,
    /// Each union's index in `unions`, by name.
    union_index: BTreeMap<&'a str, usize>,
    /// Each union's objects, each once, by index, in source order.
    members: Vec<Vec<usize>>,
    /// Each union and object it lists.
    member: BTreeSet<(usize, usize)>,
    /// Each object's lists: the property, what its type names, and
    /// whether it owns its instances.
    lists: Vec<Vec<(&'a Property, Target, bool)>>,
    /// What each object's lists hold, by the object and the list's name.
    listed: BTreeMap<(usize, &'a str), Target>,
    /// For each kind, an object that an owning list holds, the type at
    /// the first such list, with its source.
    held: Vec<Option<(usize, &'a Text)>>,
    /// Each object's index, so one object can be a slice like a union's.
    ids: Vec<usize>,
    /// The first value of each name in each enum, by the enum's index,
    /// with its source: the enum's own values and the kinds its
    /// refinements add below them.
    enum_values: BTreeMap<(usize, &'a str), (usize, &'a Text)>,
    /// Each enum's values, as `enum_values` holds them, in the order a
    /// walk from the enum's own values down its refinements finds them.
    tree: Vec<Vec<(usize, &'a Text)>>,
    /// The refinement of each value of each enum that has kinds below it,
    /// with its source.
    refined: BTreeMap<(usize, &'a str), (usize, &'a Refinement)>,
    /// The first property of each name in each object, by the object's
    /// index, with the index of the enum or object its type names, if it
    /// names one of the right kind.
    properties: BTreeMap<(usize, &'a str), (&'a Property, Option<usize>)>,
    /// The object or union each action that takes one takes, by its
    /// object and name, as in `send(Car)`.
    taken: BTreeMap<(usize, &'a str), Target>,
    /// The values of each object's own state groups, `mode = A | B`.
    inline: BTreeMap<(usize, &'a str), &'a Text>,
    /// The values of each object's `const` groups of its own values, and
    /// the enums that type its `const` groups.
    constant_values: BTreeSet<(usize, &'a str)>,
    constant_enums: BTreeSet<(usize, usize)>,
    /// The enums that type each object's state groups.
    typed: Vec<BTreeSet<usize>>,
    /// The enums that have each value.
    holding: BTreeMap<&'a str, Vec<usize>>,
    /// Each object's owner, if it is a component: the owner's index, the
    /// property's type, which names the object, and whether it is optional.
    owner: Vec<Option<(usize, &'a Text, bool)>>,
    /// When [`Ontology::walk`] entered and left each object, counting
    /// objects entered, so an object sits below another exactly when it
    /// was entered while the other was being walked.
    enter: Vec<usize>,
    leave: Vec<usize>,
    /// The lowest optional component at or above each object: it is
    /// present exactly when that one is.
    optional: Vec<Option<usize>>,
}

impl<'a> Ontology<'a> {
    /// Checks `object`'s properties: names unique, types of the right
    /// kind, values unique among its state groups, and a component's
    /// object owned once. Records what each resolves to.
    fn properties(&mut self, object: usize, names: &mut Names<'a>) {
        let (source, definition) = self.objects[object];
        let mut seen = Seen {
            values: BTreeMap::new(),
            enums: BTreeMap::new(),
        };
        for property in &definition.properties {
            let name = &property.name;
            if let Some(&(first, _)) = self.properties.get(&(object, name.text.as_str())) {
                let message = format!("`{}` is already a property of this object", name.text);
                let first_here = vec![related(source, &first.name, "first defined here")];
                let found = at(name, message, "rename or remove this property", first_here);
                names.found.push((source, found));
                continue;
            }
            let resolved = match &property.kind {
                PropertyKind::Values(values) => {
                    for value in values {
                        if let Some(&(at_source, first)) = seen.values.get(value.text.as_str()) {
                            let message =
                                format!("`{}` is already a value of this object", value.text);
                            let label = "a value must be unique among an object's state groups";
                            let first_here = vec![related(at_source, first, "first defined here")];
                            names
                                .found
                                .push((source, at(value, message, label, first_here)));
                            continue;
                        }
                        seen.values.insert(&value.text, (source, value));
                        self.inline.insert((object, &value.text), value);
                        if property.constant {
                            self.constant_values.insert((object, &value.text));
                        }
                    }
                    None
                }
                PropertyKind::Typed(reference) => {
                    let label = "a state group's type must be an enum; write `has` before the \
                                 property for a component";
                    let e = names.enumeration(source, reference, label, self);
                    if let Some(e) = e {
                        if property.constant && !seen.enums.contains_key(&e) {
                            self.constant_enums.insert((object, e));
                        }
                        self.typed_group(object, e, reference, &mut seen, names);
                    }
                    e
                }
                PropertyKind::Component {
                    object: reference, ..
                } => {
                    let label = "a component must be an object; remove `has` for a state typed \
                                 by an enum";
                    let component = names.object(source, reference, label, self);
                    if let Some(component) = component {
                        self.own(object, component, property, reference, names);
                    }
                    component
                }
                PropertyKind::Action(Some(reference)) => {
                    let label = "an action takes a value of an enum, or an object";
                    match names.taken(source, reference, label, self) {
                        Some(Ok(e)) => Some(e),
                        Some(Err(target)) => {
                            self.taken.insert((object, name.text.as_str()), target);
                            None
                        }
                        None => None,
                    }
                }
                PropertyKind::List {
                    element: reference,
                    owning,
                } => {
                    let label = "a list holds an object, or a union of objects";
                    let target = names.target(source, reference, label, self);
                    if let Some(target) = target {
                        self.lists[object].push((property, target, *owning));
                        self.listed.insert((object, &name.text), target);
                        if *owning {
                            for held in self.objects_of(target).to_vec() {
                                self.held[held].get_or_insert((source, reference));
                            }
                        }
                    }
                    None
                }
                PropertyKind::Action(None) | PropertyKind::Event => None,
            };
            self.properties
                .insert((object, &name.text), (property, resolved));
        }
    }

    /// Resolves each union's objects, flagging an alternative that is no
    /// object and one listed twice.
    fn alternatives(&mut self, names: &mut Names<'a>) {
        for u in 0..self.unions.len() {
            let (source, union) = self.unions[u];
            let mut seen: BTreeMap<usize, &Text> = BTreeMap::new();
            let mut members = Vec::new();
            for alternative in &union.alternatives {
                let label = "a union lists objects; write `enum` for a choice of values";
                let Some(object) = names.object(source, alternative, label, self) else {
                    continue;
                };
                if let Some(&first) = seen.get(&object) {
                    let message = format!("`{}` is already in this union", alternative.text);
                    let first_here = vec![related(source, first, "first listed here")];
                    let found = at(alternative, message, "remove this", first_here);
                    names.found.push((source, found));
                    continue;
                }
                seen.insert(object, alternative);
                members.push(object);
                self.member.insert((u, object));
            }
            self.members.push(members);
        }
        self.ids = (0..self.objects.len()).collect();
    }

    /// The objects `target` names: the object, or the union's objects.
    fn objects_of(&self, target: Target) -> &[usize] {
        match target {
            Target::Object(object) => &self.ids[object..=object],
            Target::Union(union) => &self.members[union],
        }
    }

    /// Whether `target` names a kind, which a list holds: a union names
    /// one when its objects are kinds, which they all are or none is.
    fn is_kind(&self, target: Target) -> bool {
        self.objects_of(target)
            .first()
            .is_some_and(|&object| self.held[object].is_some())
    }

    /// Whether some instance of `a` is an instance of `b`.
    fn meets(&self, a: Target, b: Target) -> bool {
        match (a, b) {
            (Target::Object(x), Target::Object(y)) => x == y,
            (Target::Union(u), Target::Object(x)) | (Target::Object(x), Target::Union(u)) => {
                self.member.contains(&(u, x))
            }
            (Target::Union(u), Target::Union(v)) => {
                u == v
                    || self.members[u]
                        .iter()
                        .any(|&x| self.member.contains(&(v, x)))
            }
        }
    }

    /// Whether every instance of `inner` is an instance of `outer`.
    fn contains(&self, outer: Target, inner: Target) -> bool {
        match (outer, inner) {
            (Target::Union(u), Target::Object(x)) => self.member.contains(&(u, x)),
            _ => outer == inner,
        }
    }

    /// Whether an owning list of one of `from` holds an instance of `to`,
    /// or, when `deep`, of an object such lists hold, at any depth. Each
    /// object is walked once, so the walk is linear in the lists.
    fn reaches(&self, from: &[usize], to: Target, deep: bool) -> bool {
        let mut seen = vec![false; self.objects.len()];
        let mut stack: Vec<usize> = from.to_vec();
        while let Some(holder) = stack.pop() {
            for &(_, element, owning) in &self.lists[holder] {
                if !owning {
                    continue;
                }
                for &kind in self.objects_of(element) {
                    if self.meets(Target::Object(kind), to) {
                        return true;
                    }
                    // Two tests, so that no change to one operator can
                    // push an object twice and loop on a cycle of lists.
                    if !deep {
                        continue;
                    }
                    if seen[kind] {
                        continue;
                    }
                    seen[kind] = true;
                    stack.push(kind);
                }
            }
        }
        false
    }

    /// Flags what a kind cannot be or have: a component, a component of
    /// its own, or a `const` group; and a union that lists kinds and
    /// single objects together.
    fn kind_rules(&self, names: &mut Names<'a>) {
        for (object, &(source, definition)) in self.objects.iter().enumerate() {
            if let (Some((owner, reference, _)), Some((held_source, held))) =
                (self.owner[object], self.held[object])
            {
                let message = format!(
                    "`{}` is held by a list, so it cannot also be a component",
                    reference.text
                );
                let label = "an object is one thing or a kind with many instances, not both";
                let held_here = vec![related(held_source, held, "held by a list here")];
                let found = at(reference, message, label, held_here);
                names.found.push((self.objects[owner].0, found));
            }
            if self.held[object].is_none() {
                continue;
            }
            for property in &definition.properties {
                // Only the first property of a name, which is checked.
                let first = self.properties.get(&(object, property.name.text.as_str()));
                if !first.is_some_and(|&(p, _)| core::ptr::eq(p, property)) {
                    continue;
                }
                if let PropertyKind::Component {
                    object: reference, ..
                } = &property.kind
                {
                    let message =
                        "this object is a kind, which a list holds, so it has no components"
                            .to_string();
                    let label = format!(
                        "hold `{}` in a list instead, as in `has {}: {}[]`",
                        reference.text, property.name.text, reference.text
                    );
                    names
                        .found
                        .push((source, at(reference, message, &label, Vec::new())));
                } else if property.constant {
                    let message =
                        "this object is a kind, which a list holds, so it has no `const` group"
                            .to_string();
                    let label = "remove `const`; only a single object is product configuration";
                    names
                        .found
                        .push((source, at(&property.name, message, label, Vec::new())));
                }
            }
        }
        self.reference_lists(names);
        for (u, &(source, union)) in self.unions.iter().enumerate() {
            let members = &self.members[u];
            let kinds = members.iter().filter(|&&o| self.held[o].is_some()).count();
            if kinds != 0 && kinds != members.len() {
                let message = format!(
                    "`{}` lists kinds and single objects together",
                    union.name.text
                );
                let label = "a union's objects are all held by lists, or none is";
                names
                    .found
                    .push((source, at(&union.name, message, label, Vec::new())));
            }
        }
    }

    /// Flags each reference list that holds no kind, since it picks from
    /// instances an owning list holds, and each that a kind has, which
    /// the verifier cannot number yet.
    fn reference_lists(&self, names: &mut Names<'a>) {
        for (object, lists) in self.lists.iter().enumerate() {
            let source = self.objects[object].0;
            for &(property, target, owning) in lists {
                let PropertyKind::List { element, .. } = &property.kind else {
                    continue;
                };
                if owning {
                    continue;
                }
                let name = &property.name.text;
                let unowned = self
                    .objects_of(target)
                    .iter()
                    .find(|&&o| self.held[o].is_none());
                if unowned.is_some() {
                    let message = format!(
                        "no list owns `{}`, so `{name}` has nothing to refer to",
                        element.text
                    );
                    let label = format!(
                        "write `has {name}: {}[]` if this object owns them, or add an owning \
                         list to the object that does",
                        element.text
                    );
                    names
                        .found
                        .push((source, at(element, message, &label, Vec::new())));
                } else if self.held[object].is_some() {
                    let message = format!(
                        "`{name}` is a reference list of a kind, which entail does not check yet"
                    );
                    let label = "move it to a single object, one that no list holds";
                    names
                        .found
                        .push((source, at(&property.name, message, label, Vec::new())));
                }
            }
        }
    }

    /// Sets the lowest optional component above each kind, from the lists
    /// that hold it: the lowest one that every holder sits below, or none
    /// when a holder is in every product, since a product without that
    /// component still holds instances.
    fn hold(&mut self) {
        let n = self.objects.len();
        // What each kind's holders agree on so far: nothing yet, or the
        // optional component, if any, they all sit below.
        let mut agreed: Vec<Option<Option<usize>>> = vec![None; n];
        // A round carries what holders agree on one list further, so after
        // `n` rounds it has crossed every chain of lists, and a cycle of
        // lists adds nothing. Rounds allocate nothing.
        for _ in 0..=n {
            let mut changed = false;
            for holder in 0..n {
                let above = if self.held[holder].is_some() {
                    agreed[holder]
                } else {
                    Some(self.optional[holder])
                };
                let Some(above) = above else {
                    continue;
                };
                for &(_, target, owning) in &self.lists[holder] {
                    if !owning {
                        continue;
                    }
                    for &kind in self.objects_of(target) {
                        let next = match agreed[kind] {
                            None => above,
                            Some(seen) => self.meet(seen, above),
                        };
                        changed |= agreed[kind] != Some(next);
                        agreed[kind] = Some(next);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for (kind, agreed) in agreed.into_iter().enumerate() {
            if self.held[kind].is_some() {
                self.optional[kind] = agreed.flatten();
            }
        }
    }

    /// The lowest optional component that `a` and `b`, each one or none,
    /// both sit at or below: none when either is none.
    fn meet(&self, a: Option<usize>, b: Option<usize>) -> Option<usize> {
        let (mut at, b) = (a?, b?);
        // Each step climbs to a lower optional component's owner's, so a
        // chain ends within `n` steps.
        for _ in 0..self.objects.len() {
            if self.within(b, at) {
                return Some(at);
            }
            let (owner, _, _) = self.owner[at]?;
            at = self.optional[owner]?;
        }
        None
    }

    /// Flags a state group of `object` typed by `e`, at `reference`, that
    /// repeats a value an earlier group of the object has, then adds `e`'s
    /// values to `seen`. An enum the object already uses repeats every
    /// value, so it is flagged without reading them.
    fn typed_group(
        &mut self,
        object: usize,
        e: usize,
        reference: &'a Text,
        seen: &mut Seen<'a>,
        names: &mut Names<'a>,
    ) {
        let source = self.objects[object].0;
        if let Some(&first) = seen.enums.get(&e) {
            let message = format!(
                "this object already has a state group of `{}`",
                reference.text
            );
            let label = "a value must be unique among an object's state groups, so use one \
                         group of each enum";
            let first_here = vec![related(source, first, "first used here")];
            names
                .found
                .push((source, at(reference, message, label, first_here)));
            return;
        }
        seen.enums.insert(e, reference);
        self.typed[object].insert(e);
        let mut clash = None;
        for &(value_source, value) in &self.tree[e] {
            match seen.values.get(value.text.as_str()) {
                Some(&earlier) => {
                    clash.get_or_insert((value_source, value, earlier));
                }
                None => {
                    seen.values.insert(&value.text, (value_source, value));
                }
            }
        }
        if let Some((value_source, value, (at_source, earlier))) = clash {
            // Names only the type at the reference, never the value, so
            // many objects that use the enum keep memory linear.
            let message = format!(
                "`{}` shares a value with another state group of this object",
                reference.text
            );
            let label = "a value must be unique among an object's state groups";
            let places = vec![
                related(value_source, value, "this value"),
                related(at_source, earlier, "is already a value of the object here"),
            ];
            names
                .found
                .push((source, at(reference, message, label, places)));
        }
    }

    /// Records that `owner` has `component` through `property`, whose type
    /// is `reference`, unless another object has it already.
    fn own(
        &mut self,
        owner: usize,
        component: usize,
        property: &Property,
        reference: &'a Text,
        names: &mut Names<'a>,
    ) {
        let optional = matches!(
            property.kind,
            PropertyKind::Component { optional: true, .. }
        );
        if let Some((first, earlier, _)) = self.owner[component] {
            let message = format!(
                "`{}` is already a component of another object",
                reference.text
            );
            let label = "an object is a component of one owner; define another object for this one";
            let first_here = vec![related(
                self.objects[first].0,
                earlier,
                "first a component here",
            )];
            let source = self.objects[owner].0;
            names
                .found
                .push((source, at(reference, message, label, first_here)));
            return;
        }
        self.owner[component] = Some((owner, reference, optional));
    }

    /// The text at which `object` is a component, and its owner's index.
    fn up(&self, object: usize) -> Option<(usize, &'a Text)> {
        self.owner[object].map(|(owner, reference, _)| (owner, reference))
    }

    /// Flags each cycle of components once, at the component of the object
    /// in it that comes first in the sources. Each object has at most one
    /// owner, so every object is walked once, and the walk keeps one path.
    fn cycles(&self) -> Vec<Found> {
        let mut visit = vec![Visit::Not; self.objects.len()];
        let mut path = Vec::new();
        let mut diagnostics = Vec::new();
        for start in 0..self.objects.len() {
            let mut at = Some(start);
            while let Some(i) = at {
                match visit[i] {
                    Visit::Done => break,
                    Visit::OnPath => {
                        // The walk has come back to `i`, so the path from
                        // `i` on is a cycle.
                        let from = path.iter().rposition(|&p| p == i).unwrap_or(0);
                        diagnostics.extend(self.cycle(&path[from..]));
                        break;
                    }
                    Visit::Not => {
                        visit[i] = Visit::OnPath;
                        path.push(i);
                        at = self.up(i).map(|(owner, _)| owner);
                    }
                }
            }
            for i in path.drain(..) {
                visit[i] = Visit::Done;
            }
        }
        diagnostics
    }

    /// The diagnostic for `cycle`, the indices of objects that are each a
    /// component of the next, at the component of the object that comes
    /// first in the sources, with a related label at each other one.
    fn cycle(&self, cycle: &[usize]) -> Option<Found> {
        // Indices follow the sources, so the smallest came first.
        let start = (0..cycle.len()).min_by_key(|&k| cycle[k])?;
        let mut steps = cycle[start..].iter().chain(&cycle[..start]).map(|&i| {
            let (owner, reference) = self.up(i)?;
            let (source, object) = self.objects[owner];
            Some((source, &object.name.text, reference))
        });
        let (source, _, reference) = steps.next()??;
        let name = &reference.text;
        let related_labels: Vec<Related> = steps
            .flatten()
            .map(|(at_source, owner, component)| {
                let label = format!("`{owner}` has `{}`", component.text);
                related(at_source, component, &label)
            })
            .collect();
        let (message, label) = if related_labels.is_empty() {
            (
                format!("`{name}` is a component of itself"),
                "an object cannot have itself as a component".to_string(),
            )
        } else {
            (
                format!("`{name}` is a component of itself"),
                format!("this component leads back to `{name}`"),
            )
        };
        Some((source, at(reference, message, &label, related_labels)))
    }

    /// Walks down from each object that is no component, so each object
    /// learns when it was entered and left and the lowest optional
    /// component at or above it. An object in or below a cycle is never
    /// entered.
    fn walk(&mut self) {
        let n = self.objects.len();
        let mut children = vec![Vec::new(); n];
        for (object, owner) in self.owner.iter().enumerate() {
            if let Some((owner, _, _)) = owner {
                children[*owner].push(object);
            }
        }
        self.enter = vec![UNSEEN; n];
        self.leave = vec![UNSEEN; n];
        self.optional = vec![None; n];
        let mut entered = 0;
        // Each object being walked, with the children it has yet to enter.
        // Each object is entered at most once, so no mutant of the
        // conditions below can grow this forever.
        let mut stack = Vec::new();
        for root in 0..n {
            if self.owner[root].is_some() || self.enter[root] != UNSEEN {
                continue;
            }
            let mut next = Some(root);
            loop {
                if let Some(object) = next.take() {
                    self.enter[object] = entered;
                    entered += 1;
                    self.optional[object] = match self.owner[object] {
                        Some((_, _, true)) => Some(object),
                        Some((owner, _, false)) => self.optional[owner],
                        None => None,
                    };
                    stack.push((object, children[object].iter()));
                }
                let Some((object, rest)) = stack.last_mut() else {
                    break;
                };
                if let Some(&child) = rest.next() {
                    if self.enter[child] == UNSEEN {
                        next = Some(child);
                    }
                    continue;
                }
                self.leave[*object] = entered;
                stack.pop();
            }
        }
    }

    /// Whether `object` is `above` or sits below it, by the walk.
    fn within(&self, object: usize, above: usize) -> bool {
        let (enter, leave) = (self.enter[above], self.leave[above]);
        enter != UNSEEN && enter <= self.enter[object] && self.enter[object] < leave
    }

    /// Where `value` is defined among `object`'s state groups, and the
    /// source it is in.
    fn value(&self, object: usize, value: &str) -> Option<(usize, &'a Text)> {
        if let Some(&text) = self.inline.get(&(object, value)) {
            return Some((self.objects[object].0, text));
        }
        // Only the enums that have the value are read, so an object with
        // many groups costs nothing per lookup.
        let e = self.typing(object, value)?;
        Some(self.enum_values[&(e, value)])
    }

    /// Whether `value`, a value of `object`'s state groups, is in a
    /// `const` one.
    fn constant(&self, object: usize, value: &str) -> bool {
        if self.inline.contains_key(&(object, value)) {
            return self.constant_values.contains(&(object, value));
        }
        self.typing(object, value)
            .is_some_and(|e| self.constant_enums.contains(&(object, e)))
    }

    /// The enum of the state group of `object` that has `value`, if a
    /// typed one does.
    fn typing(&self, object: usize, value: &str) -> Option<usize> {
        let holding = self.holding.get(value)?;
        holding
            .iter()
            .find(|e| self.typed[object].contains(e))
            .copied()
    }

    /// Adds the kinds each refinement lists to its enum's values, from
    /// the enum's own values down, and flags a refinement outside the
    /// enum's file, one of a value its enum lacks, a value refined twice,
    /// and a kind its enum already has.
    /// A cycle of refinements is never reached from the enum's own values,
    /// so it is flagged as refining values the enum lacks. Each refinement
    /// is read once.
    fn refine(&mut self, names: &mut Names<'a>) {
        let mut first: BTreeMap<(usize, &'a str), (usize, &'a Refinement)> = BTreeMap::new();
        let mut written = Vec::new();
        let files = names.files;
        for (source, file) in files.iter().enumerate() {
            for refinement in file.refinements {
                let label = "a refinement names an enum before its `.`";
                let Some(e) = names.enumeration(source, &refinement.enumeration, label, self)
                else {
                    continue;
                };
                let (enum_source, definition) = self.enums[e];
                if enum_source != source {
                    // Every file that reads the enum loads its own module,
                    // so its values are the same in a run over a few files.
                    let name = &refinement.enumeration;
                    let message = format!(
                        "`{}` is defined in another module, so it cannot be refined here",
                        name.text
                    );
                    let label = format!(
                        "move this refinement to the file that defines `enum {}`",
                        name.text
                    );
                    let defined_here = vec![related(enum_source, &definition.name, "defined here")];
                    names
                        .found
                        .push((source, at(name, message, &label, defined_here)));
                    continue;
                }
                let value = &refinement.value;
                if let Some(&(at_source, earlier)) = first.get(&(e, value.text.as_str())) {
                    let message = format!("`{}` is already refined", value.text);
                    let label = "a value is refined in one place; add these kinds there";
                    let first_here = vec![related(at_source, &earlier.value, "first refined here")];
                    names
                        .found
                        .push((source, at(value, message, label, first_here)));
                    continue;
                }
                first.insert((e, &value.text), (source, refinement));
                written.push((source, e, refinement));
            }
        }
        for e in 0..self.enums.len() {
            // A value joins the queue once, when it first becomes a value
            // of the enum, so no change to a step can make the walk loop.
            let mut queue: VecDeque<(usize, &'a Text)> = self.tree[e].iter().copied().collect();
            while let Some((value_source, value)) = queue.pop_front() {
                let Some(&(source, refinement)) = first.get(&(e, value.text.as_str())) else {
                    continue;
                };
                names.link(source, &refinement.value, value_source, value);
                self.refined.insert((e, &value.text), (source, refinement));
                for kind in &refinement.values {
                    if let Some(&(at_source, earlier)) =
                        self.enum_values.get(&(e, kind.text.as_str()))
                    {
                        // Names only the kind, so many repeats keep memory
                        // linear.
                        let message = format!("`{}` is already a value of this enum", kind.text);
                        let first_here = vec![related(at_source, earlier, "first defined here")];
                        let found = at(kind, message, "rename or remove this value", first_here);
                        names.found.push((source, found));
                        continue;
                    }
                    self.enum_values.insert((e, &kind.text), (source, kind));
                    self.holding.entry(&kind.text).or_default().push(e);
                    self.tree[e].push((source, kind));
                    names
                        .value_names
                        .entry(&kind.text)
                        .or_insert((source, kind));
                    queue.push_back((source, kind));
                }
            }
        }
        for (source, e, refinement) in written {
            let value = &refinement.value;
            if self.refined.contains_key(&(e, value.text.as_str())) {
                continue;
            }
            let message = format!(
                "`{}` is not a value of `{}`",
                value.text, refinement.enumeration.text
            );
            let label = format!(
                "refine a value that `enum {}` lists, or a kind below one",
                refinement.enumeration.text
            );
            names
                .found
                .push((source, at(value, message, &label, Vec::new())));
        }
    }

    /// The refinement below `value`, a value of `object`'s state groups,
    /// if it has kinds, with its source.
    fn kinds_of_state(&self, object: usize, value: &str) -> Option<(usize, &'a Refinement)> {
        let e = self.typing(object, value)?;
        self.refined.get(&(e, value)).copied()
    }

    /// `object`'s property `name`, and what its type resolved to.
    /// Flags each value of an enum an action takes that is spelled like a
    /// kind, once per enum, at the value: the verifier could not tell
    /// doing the action with the value from doing it to an instance.
    fn argued_kinds(&self) -> Vec<Found> {
        let mut taken = BTreeSet::new();
        for &(property, e) in self.properties.values() {
            if let (PropertyKind::Action(Some(_)), Some(e)) = (&property.kind, e) {
                taken.insert(e);
            }
        }
        let mut found = Vec::new();
        for e in taken {
            for &(source, value) in &self.tree[e] {
                let kind = self.object_index.get(value.text.as_str());
                if kind.is_some_and(|&o| self.held[o].is_some()) {
                    let message = format!(
                        "`{}` is a value an action takes, and also a kind",
                        value.text
                    );
                    let label = "rename the value, so an action done with it cannot be read as \
                                 one done to an instance";
                    found.push((source, at(value, message, label, Vec::new())));
                }
            }
        }
        found
    }

    fn property(&self, object: usize, name: &str) -> Option<(&'a Property, Option<usize>)> {
        self.properties.get(&(object, name)).copied()
    }
}

/// What one object's state groups hold so far, as
/// [`Ontology::properties`] reads them.
struct Seen<'a> {
    /// Each value, with its source and where it is defined.
    values: BTreeMap<&'a str, (usize, &'a Text)>,
    /// Each enum that types a group, with the reference to it.
    enums: BTreeMap<usize, &'a Text>,
}

/// Where a walk up the owners has been.
#[derive(Clone, Copy, PartialEq)]
enum Visit {
    Not,
    /// On the walk now under way.
    OnPath,
    Done,
}

/// The project's names, what each file can see, and the diagnostics found.
struct Names<'a> {
    files: &'a [File<'a>],
    defined: BTreeMap<&'a str, Placed<'a>>,
    value_names: BTreeMap<&'a str, (usize, &'a Text)>,
    /// Each file and source a diagnostic has told to import, with that
    /// diagnostic's index in `found`, so a file that uses many names from
    /// one module hears of it once, at the first of them.
    told: BTreeMap<(usize, usize), usize>,
    found: Vec<Found>,
    /// A link from each reference to the definition it names, even one of
    /// the wrong kind, so an editor can jump to what a name really is.
    links: Vec<Linked>,
}

/// What a file's requirements are checked against: its subject and the
/// objects it names.
struct Context<'a> {
    file: usize,
    /// The `subject` line, with the objects it names: one, a union's, or
    /// none when it names neither; or `None` when the file has no subject
    /// line.
    line: Option<(&'a [usize], &'a Text)>,
    /// The objects the file names, its subject among them.
    named: BTreeSet<usize>,
}

impl<'a> Names<'a> {
    /// Links `reference`, in `file`, to `definition`, a name in `source`.
    fn link(&mut self, file: usize, reference: &Text, source: usize, definition: &Text) {
        let link = Link {
            span: reference.span.clone(),
            source,
            target: definition.span.clone(),
        };
        self.links.push((file, link));
    }

    /// Whether `file` can name what `source` defines.
    fn sees(&self, file: usize, source: usize) -> bool {
        file == source || self.files[file].imports.binary_search(&source).is_ok()
    }

    /// Flags `reference` in `file`, which names `definition` in `source`,
    /// unless the file can see it. A file is told once per source, at its
    /// first reference to it, because references are not checked in the
    /// order they are written.
    fn imported(&mut self, file: usize, reference: &Text, source: usize, definition: &Text) {
        if self.sees(file, source) {
            return;
        }
        let earlier = self.told.get(&(file, source)).copied();
        if let Some(i) = earlier
            && self.found[i].1.span.start <= reference.span.start
        {
            return;
        }
        let name = &reference.text;
        // At most once per file and module, so a long module name cannot
        // repeat once per reference.
        let (message, label) = match self.files[source].module {
            Some(module) => (
                format!("`{name}` is defined in `{module}`; add `import {module}`"),
                "this file does not import that module",
            ),
            None => (
                format!("`{name}` is defined in a file no import can name"),
                "this file cannot use it",
            ),
        };
        let found = at(
            reference,
            message,
            label,
            vec![related(source, definition, "defined here")],
        );
        // Replaced, not added, so each file still hears of a source once.
        match earlier {
            Some(i) => self.found[i] = (file, found),
            None => {
                self.told.insert((file, source), self.found.len());
                self.found.push((file, found));
            }
        }
    }

    /// The definition `reference` in `file` names, if it is a `kind`,
    /// flagging it, labeled `label`, if it is not. A definition the file
    /// does not import is flagged too, and still returned, so the checks
    /// that follow do not depend on the import.
    fn resolve(
        &mut self,
        file: usize,
        reference: &Text,
        kinds: &[&str],
        label: &str,
    ) -> Option<Placed<'a>> {
        let name = &reference.text;
        let kind = kinds
            .iter()
            .map(|kind| with_article(kind))
            .collect::<Vec<_>>()
            .join(" or ");
        let Some(&(source, definition)) = self.defined.get(name.as_str()) else {
            // Names only the kind, never the value's owner, so many such
            // references keep memory linear.
            if let Some(&(source, value)) = self.value_names.get(name.as_str()) {
                self.link(file, reference, source, value);
                let message = format!("`{name}` is a value, not {kind}");
                let defined_here = vec![related(source, value, "defined here")];
                self.found
                    .push((file, at(reference, message, label, defined_here)));
            } else if !self.files[file].incomplete {
                let message = format!("`{name}` is not defined");
                self.found
                    .push((file, at(reference, message, label, Vec::new())));
            }
            return None;
        };
        self.link(file, reference, source, definition.name());
        if !kinds.contains(&definition.kind()) {
            let message = format!(
                "`{name}` is {}, not {kind}",
                with_article(definition.kind())
            );
            let defined_here = vec![related(source, definition.name(), "defined here")];
            self.found
                .push((file, at(reference, message, label, defined_here)));
            return None;
        }
        self.imported(file, reference, source, definition.name());
        Some((source, definition))
    }

    /// The object `reference` in `file` names, as its index, if it is one.
    fn object(
        &mut self,
        file: usize,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<usize> {
        let (_, definition) = self.resolve(file, reference, &["object"], label)?;
        ontology
            .object_index
            .get(definition.name().text.as_str())
            .copied()
    }

    /// The object or union `reference` in `file` names, if it names one.
    fn target(
        &mut self,
        file: usize,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<Target> {
        let (_, definition) = self.resolve(file, reference, &["object", "union"], label)?;
        let name = definition.name().text.as_str();
        match definition {
            Definition::Union(_) => ontology.union_index.get(name).copied().map(Target::Union),
            _ => ontology.object_index.get(name).copied().map(Target::Object),
        }
    }

    /// What an action's argument type `reference` in `file` names, if it
    /// names an enum, as its index, or an object or a union.
    fn taken(
        &mut self,
        file: usize,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<Result<usize, Target>> {
        let kinds = ["enum", "object", "union"];
        let (_, definition) = self.resolve(file, reference, &kinds, label)?;
        let name = definition.name().text.as_str();
        match definition {
            Definition::Enum(_) => ontology.enum_index.get(name).copied().map(Ok),
            Definition::Union(_) => ontology
                .union_index
                .get(name)
                .map(|&u| Err(Target::Union(u))),
            Definition::Object(_) => ontology
                .object_index
                .get(name)
                .map(|&o| Err(Target::Object(o))),
        }
    }

    /// The enum `reference` in `file` names, as its index, if it is one.
    fn enumeration(
        &mut self,
        file: usize,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<usize> {
        let (_, definition) = self.resolve(file, reference, &["enum"], label)?;
        ontology
            .enum_index
            .get(definition.name().text.as_str())
            .copied()
    }

    /// Checks `file`'s subject and object lines, then each of its
    /// requirements.
    fn file(&mut self, source: usize, file: &'a File<'a>, ontology: &Ontology<'a>) {
        let mut context = Context {
            file: source,
            line: None,
            named: BTreeSet::new(),
        };
        for subject in file.subjects {
            let label = "a subject must be an object or a union";
            let target = self.target(source, subject, label, ontology);
            let Some((_, first)) = context.line else {
                let objects = target.map_or(&[][..], |t| ontology.objects_of(t));
                context.line = Some((objects, subject));
                context.named.extend(objects);
                continue;
            };
            let message = "a spec file has one subject".to_string();
            let label = format!(
                "move the requirements about `{}` to a file of their own",
                subject.text
            );
            let first_here = vec![related(source, first, "the file's subject")];
            self.found
                .push((source, at(subject, message, &label, first_here)));
        }
        for named in file.named {
            let label = "an `object` line names an object or a union";
            if let Some(target) = self.target(source, named, label, ontology) {
                context.named.extend(ontology.objects_of(target));
            }
        }
        if context.line.is_none()
            && let Some(first) = file.requirements.first()
        {
            let message = "this file has no `subject` line".to_string();
            let label = format!(
                "add `subject {}` after the imports, to name what its requirements are about",
                first.system.text
            );
            self.found
                .push((source, at(&first.system, message, &label, Vec::new())));
        }
        for requirement in file.requirements {
            self.requirement(&context, requirement, ontology);
        }
    }

    /// Flags `reference`, which names `target`, unless the file names it
    /// or has no subject line.
    fn named(&mut self, context: &Context, reference: &Text, target: Target, ontology: &Ontology) {
        let objects = ontology.objects_of(target);
        let named = objects.iter().all(|o| context.named.contains(o));
        if context.line.is_some() && !named {
            let message = format!("`{}` is not named in this file", reference.text);
            let label = format!("add `object {}` after the subject", reference.text);
            self.found
                .push((context.file, at(reference, message, &label, Vec::new())));
        }
    }

    /// The object `reference` names, as one a trigger reads, which the
    /// file must name unless it has no subject line.
    fn read(
        &mut self,
        context: &Context,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<usize> {
        let object = self.object(context.file, reference, label, ontology)?;
        self.named(context, reference, Target::Object(object), ontology);
        Some(object)
    }

    /// Checks every term `requirement` names against the ontology and the
    /// file's subject.
    fn requirement(
        &mut self,
        context: &Context,
        requirement: &'a Requirement,
        ontology: &Ontology<'a>,
    ) {
        let file = context.file;
        let system = &requirement.system;
        // What the requirement's `where` covers: its own objects and the
        // file's subject, which counts as one.
        let line: &[usize] = context.line.map_or(&[], |(objects, _)| objects);
        let label = "the system must be an object or a union";
        let resolved = self.target(file, system, label, ontology);
        // With no subject line, the system stands in for the subject.
        let mut covers: Vec<usize> = match (context.line, resolved) {
            (None, Some(target)) => ontology.objects_of(target).to_vec(),
            _ => line.to_vec(),
        };
        for component in &requirement.components {
            let label = "`where` names an optional component";
            let Some(object) = self.object(file, component, label, ontology) else {
                continue;
            };
            if ontology.held[object].is_some() {
                let message = format!(
                    "`{}` is a kind, which a list holds, not a component",
                    component.text
                );
                self.found
                    .push((file, at(component, message, label, Vec::new())));
            } else if ontology.enter[object] != UNSEEN && ontology.optional[object].is_none() {
                let message = format!(
                    "`{}` is in every product, so `where` cannot depend on it",
                    component.text
                );
                let label = "`where` names an optional component, one marked `has name?:`";
                self.found
                    .push((file, at(component, message, label, Vec::new())));
            }
            covers.push(object);
        }
        let mut needs = Needs {
            covers,
            told: BTreeSet::new(),
            bound: None,
        };
        // The trigger comes first, because the instance it brings is the
        // one the requirement binds.
        if let Some(trigger) = &requirement.trigger {
            let event = trigger.event();
            let owner = match &event.owner {
                None => self.receiver(file, line, event, ontology),
                Some(reference) => {
                    let label = "a trigger's object must be an object";
                    let owner = self.read(context, reference, label, ontology);
                    if let Some(owner) = owner {
                        self.need(file, &mut needs, owner, reference, false, ontology);
                    }
                    owner
                }
            };
            if let Some(owner) = owner {
                // An action trigger binds its argument when that is a
                // kind, and otherwise, as an event does, its object.
                let argument = self.event(context, &mut needs, owner, event, ontology);
                let argument = argument
                    .filter(|&t| ontology.is_kind(t))
                    .zip(event.argument.as_ref());
                let actor = ontology.held[owner].is_some();
                match argument {
                    Some((_, text)) if actor => {
                        let name = &event.name.text;
                        let message = format!("`{name}` would bind two instances");
                        let label = "a trigger binds one instance, and the object doing \
                                     this action and its argument are both kinds";
                        self.found
                            .push((file, at(text, message, label, Vec::new())));
                    }
                    Some((target, text)) => needs.bound = Some((target, text, true)),
                    None if actor => {
                        needs.bound = Some((Target::Object(owner), &event.name, true));
                    }
                    None => {}
                }
            }
        }
        let configured = requirement.configured.iter().map(|c| (c, true));
        let states = requirement.states.iter().map(|c| (c, false));
        // `and Idle` shares the subject before it, at the same span, so it
        // takes what that resolved to, and a problem with it shows once.
        let mut before: Option<(&Span, Option<Target>)> = None;
        for (condition, configured) in configured.chain(states) {
            let reference = &condition.subject;
            let label = "a state's subject must be an object or a union";
            let reach = &condition.reach;
            let target = match before {
                Some((span, target)) if *span == reference.span => target,
                _ => self.reference(context, &mut needs, reference, reach, label, ontology),
            };
            before = Some((&reference.span, target));
            let Some(target) = target else {
                continue;
            };
            let value = &condition.value;
            if let Some(membership) = &condition.membership {
                self.membership(context, &mut needs, target, condition, membership, ontology);
                continue;
            }
            let Some(objects) = self.state(file, target, reference, value, false, ontology) else {
                continue;
            };
            // Each of a union's objects must read the value as `where` or
            // `while` does.
            let misread_by = |&o: &usize| ontology.constant(o, &value.text) != configured;
            if objects.iter().any(misread_by) {
                self.found
                    .push((file, misread(reference, value, configured)));
            }
        }
        let reach = &requirement.reach;
        // The response's subject needs no `where`: unless it is flagged,
        // it is the file's subject, which counts as one.
        if let Some(target) = resolved {
            // A state or membership response takes only `each`.
            let offers: &[&str] = match requirement.response {
                Response::Action { .. } => &["a", "each"],
                _ => &["each"],
            };
            self.reach(context, &mut needs, target, system, reach, offers, ontology);
        }
        // The objects the response is checked against: the system's, when
        // the file's subject has them or the file names none.
        let subject = match (context.line, resolved) {
            (_, None) => return,
            (None, Some(target)) => target,
            (Some(([], _)), Some(_)) => return,
            (Some((line, first)), Some(target)) => {
                if !ontology.objects_of(target).iter().all(|o| line.contains(o)) {
                    let message = format!("`{}` is not this file's subject", system.text);
                    let label = "a requirement makes only its file's subject do or be something";
                    let subject_here = vec![related(file, first, "the subject is named here")];
                    self.found
                        .push((file, at(system, message, label, subject_here)));
                    return;
                }
                target
            }
        };
        let negated = requirement.negated;
        match &requirement.response {
            Response::Member { member, list, .. } => {
                let Target::Object(owner) = subject else {
                    let message = format!("`{}` is a union, so it has no lists", system.text);
                    let label = format!("name the object that holds `{}`", list.text);
                    self.found
                        .push((file, at(system, message, &label, Vec::new())));
                    return;
                };
                if !self.list(file, owner, system, list, true, ontology) {
                    return;
                }
                let name = &member.name;
                let label = "a list's member must be an object or a union";
                let Some(target) = self.target(file, name, label, ontology) else {
                    return;
                };
                self.named(context, name, target, ontology);
                self.needs(file, &mut needs, target, name, ontology);
                self.held_by(file, owner, list, name, target, ontology);
                match &member.quantifier {
                    None if ontology.is_kind(target) => {
                        self.bind(file, &mut needs, target, name, &["each"], ontology);
                    }
                    Some((Quantifier::Some | Quantifier::One, span)) => {
                        let word = member.quantifier_word().unwrap_or_default();
                        let found = Diagnostic {
                            message: format!(
                                "a membership response sets every instance it names, so it \
                                 cannot take `{word}`"
                            ),
                            label: "write `each`, or name the bound instance".to_string(),
                            span: span.clone(),
                            related: Vec::new(),
                        };
                        self.found.push((file, found));
                    }
                    _ => {}
                }
            }
            Response::Action { action, object } => {
                let argument =
                    self.action(file, subject, system, action, object.as_ref(), ontology);
                match (argument, object) {
                    (Some(Argument::Object(target)), Some(object)) => {
                        self.instances(context, &mut needs, negated, object, target, ontology);
                    }
                    (Some(Argument::Value(kinds)), Some(object)) => {
                        self.unarticled(file, object.article.as_ref(), &object.name);
                        self.quantified(file, negated, object, kinds, false);
                    }
                    (None, Some(object)) => self.quantified(file, negated, object, None, false),
                    (_, None) => {}
                }
            }
            Response::State(written) => {
                if let Some((Quantifier::Some | Quantifier::One, span)) = &reach.quantifier {
                    let word = reach.quantifier_word().unwrap_or_default();
                    let found = Diagnostic {
                        message: format!(
                            "a state response sets every instance it names, so it cannot take \
                             `{word}`"
                        ),
                        label: "write `each`, or name the bound instance".to_string(),
                        span: span.clone(),
                        related: Vec::new(),
                    };
                    self.found.push((file, found));
                }
                let value = &written.name;
                let Some(objects) = self.state(file, subject, system, value, true, ontology) else {
                    return;
                };
                if objects.iter().any(|&o| ontology.constant(o, &value.text)) {
                    let message = format!(
                        "`{}` is a `const` state: a product decides it, and no requirement may \
                         set it",
                        value.text
                    );
                    let label = "remove this response, or pin the value in a product in \
                                 `entail.toml`";
                    self.found
                        .push((file, at(value, message, label, Vec::new())));
                }
                // A value with kinds in any of a union's objects needs a
                // quantifier.
                let kinds = objects
                    .iter()
                    .find_map(|&o| ontology.kinds_of_state(o, &value.text));
                self.quantified(file, negated, written, kinds, true);
            }
        }
    }

    /// Checks `condition`, a `while` membership, `subject` `is in` a list
    /// `of` an object, where its subject names `target`.
    fn membership(
        &mut self,
        context: &Context,
        needs: &mut Needs<'a>,
        target: Target,
        condition: &StateCondition,
        membership: &Membership,
        ontology: &Ontology,
    ) {
        let (reference, list) = (&condition.subject, &condition.value);
        let file = context.file;
        let of = &membership.of;
        let label = "a list's owner must be an object";
        let Some(owner) = self.read(context, of, label, ontology) else {
            return;
        };
        self.need(file, needs, owner, of, false, ontology);
        if self.list(file, owner, of, list, false, ontology) {
            self.held_by(file, owner, list, reference, target, ontology);
        }
    }

    /// Whether `list` of `owner`, named at `of`, is a reference list,
    /// flagging it if not. `changes` says whether a response changes it,
    /// rather than a `while` reading it.
    fn list(
        &mut self,
        file: usize,
        owner: usize,
        of: &Text,
        list: &Text,
        changes: bool,
        ontology: &Ontology,
    ) -> bool {
        let (source, definition) = ontology.objects[owner];
        let Some((property, _)) = ontology.property(owner, &list.text) else {
            if !self.files[file].incomplete {
                let message = format!("`{}` is not a property of `{}`", list.text, of.text);
                let defined_here = vec![related(
                    source,
                    &definition.name,
                    "the object is defined here",
                )];
                let label = "expected a reference list of the object";
                self.found
                    .push((file, at(list, message, label, defined_here)));
            }
            return false;
        };
        self.link(file, list, source, &property.name);
        let flag = |message: String, label: &str| {
            let defined_here = vec![related(source, &property.name, "defined here")];
            at(list, message, label, defined_here)
        };
        let found = match &property.kind {
            PropertyKind::List { owning: false, .. } => return true,
            PropertyKind::List { owning: true, .. } => {
                let message = format!(
                    "`{}` owns what it holds, and a run's tree is fixed",
                    list.text
                );
                let label = if changes {
                    "to change who is in it, make it a reference list, without `has`"
                } else {
                    "`is in` reads a reference list; reach an owning list's instances with a \
                     scope, as in `some child`"
                };
                flag(message, label)
            }
            _ => {
                let message = format!(
                    "`{}` is {} of `{}`, not a list",
                    list.text,
                    what(property),
                    of.text
                );
                flag(message, "expected a reference list of the object")
            }
        };
        self.found.push((file, found));
        false
    }

    /// Flags `reference`, naming `target`, when `list` of `owner` cannot
    /// hold it.
    fn held_by(
        &mut self,
        file: usize,
        owner: usize,
        list: &Text,
        reference: &Text,
        target: Target,
        ontology: &Ontology,
    ) {
        let element = ontology.listed.get(&(owner, list.text.as_str()));
        if element.is_none_or(|&element| ontology.contains(element, target)) {
            return;
        }
        let message = format!("`{}` does not hold `{}`", list.text, reference.text);
        let label = "name what the list holds, or one of the union's objects it holds";
        let source = ontology.objects[owner].0;
        let property = ontology.property(owner, &list.text).map(|(p, _)| &p.name);
        let defined_here = property
            .map(|name| related(source, name, "the list is defined here"))
            .into_iter()
            .collect();
        self.found
            .push((file, at(reference, message, label, defined_here)));
    }

    /// The object among `line`, the file's subject, that receives
    /// `event`, a short trigger's: the one that declares it. When none
    /// does, the first is checked, so the trigger is flagged.
    fn receiver(
        &mut self,
        file: usize,
        line: &[usize],
        event: &entail_dsl::EventName,
        ontology: &Ontology,
    ) -> Option<usize> {
        let name = &event.name;
        let declares = |&&object: &&usize| {
            ontology.property(object, &name.text).is_some_and(|(p, _)| {
                matches!(p.kind, PropertyKind::Event | PropertyKind::Action(_))
            })
        };
        let mut found = line.iter().filter(declares);
        let Some(&first) = found.next() else {
            return line.first().copied();
        };
        if let Some(&second) = found.next() {
            let message = format!(
                "`{}` is an event of more than one of this file's subjects",
                name.text
            );
            let label = format!(
                "name the object that receives it, as in `when Object.{}`",
                name.text
            );
            let places = [first, second].map(|o| {
                let (source, object) = ontology.objects[o];
                related(source, &object.name, "receives it")
            });
            self.found
                .push((file, at(name, message, &label, Vec::from(places))));
            return None;
        }
        Some(first)
    }

    /// Checks `reference`, which `reach` reaches, as a `while` state or the
    /// response names it, and returns what it names. A bare kind is the
    /// bound instance; a quantifier or scope reaches others.
    fn reference(
        &mut self,
        context: &Context,
        needs: &mut Needs<'a>,
        reference: &'a Text,
        reach: &'a Reach,
        label: &str,
        ontology: &Ontology,
    ) -> Option<Target> {
        let file = context.file;
        let target = self.target(file, reference, label, ontology)?;
        self.named(context, reference, target, ontology);
        self.needs(file, needs, target, reference, ontology);
        let offers = &["each", "some"];
        self.reach(context, needs, target, reference, reach, offers, ontology);
        Some(target)
    }

    /// Checks how `reach` reaches `target`, named at `reference`, where
    /// `offers` are the quantifiers that may reach another instance.
    #[expect(clippy::too_many_arguments, reason = "one reference's whole setting")]
    fn reach(
        &mut self,
        context: &Context,
        needs: &mut Needs<'a>,
        target: Target,
        reference: &'a Text,
        reach: &'a Reach,
        offers: &[&str],
        ontology: &Ontology,
    ) {
        let file = context.file;
        let kind = ontology.is_kind(target);
        match (&reach.quantifier, &reach.scope) {
            (_, Some(_)) => self.scope(context, needs, target, reference, reach, ontology),
            (None, None) => {
                if kind {
                    self.bind(file, needs, target, reference, offers, ontology);
                }
            }
            (Some((_, span)), None) => {
                if !kind {
                    let found = Diagnostic {
                        message: format!(
                            "`{}` is one object, so it takes no quantifier",
                            reference.text
                        ),
                        label: format!("write `the {}`", reference.text),
                        span: span.clone(),
                        related: Vec::new(),
                    };
                    self.found.push((file, found));
                }
            }
        }
    }

    /// Records `reference`, a bare kind naming `target`, as the instance
    /// the requirement binds, or flags it if it binds another already,
    /// offering the words in `offers` that reach another instance there.
    fn bind(
        &mut self,
        file: usize,
        needs: &mut Needs<'a>,
        target: Target,
        reference: &'a Text,
        offers: &[&str],
        ontology: &Ontology,
    ) {
        let Some((first, at_first, trigger)) = needs.bound else {
            needs.bound = Some((target, reference, false));
            return;
        };
        if ontology.contains(target, first) {
            return;
        }
        // A union bound first narrows to the object a later bare name
        // gives, unless its trigger bound it.
        if !trigger && ontology.contains(first, target) {
            needs.bound = Some((target, reference, false));
            return;
        }
        let name = &reference.text;
        let message = format!("`{name}` would bind a second instance");
        let written: Vec<String> = offers.iter().map(|w| format!("`{w} {name}`")).collect();
        let label = format!(
            "a requirement binds one instance; write {}",
            written.join(" or ")
        );
        let what = if trigger {
            "the trigger binds the instance that receives it, or that its action is done with"
        } else {
            "the instance it binds"
        };
        let first_here = vec![related(file, at_first, what)];
        self.found
            .push((file, at(reference, message, &label, first_here)));
    }

    /// Checks the scope of `reach`, such as `child … of the Folder`, that
    /// reaches instances of `target`, named at `reference`.
    fn scope(
        &mut self,
        context: &Context,
        needs: &mut Needs<'a>,
        target: Target,
        reference: &'a Text,
        reach: &'a Reach,
        ontology: &Ontology,
    ) {
        let Some(scope) = &reach.scope else {
            return;
        };
        let quantifier = reach.quantifier.as_ref();
        let file = context.file;
        let of = &scope.of;
        let label = "a scope starts from an object, or the instance the requirement binds";
        let Some(from) = self.target(file, of, label, ontology) else {
            return;
        };
        self.named(context, of, from, ontology);
        self.needs(file, needs, from, of, ontology);
        let from_kind = ontology.is_kind(from);
        if from_kind {
            self.bind(file, needs, from, of, &["each", "some"], ontology);
        }
        let name = &reference.text;
        if !ontology.is_kind(target) {
            let message = format!("`{name}` is one object, so no scope reaches it");
            let label = format!("a scope reaches instances a list holds; write `the {name}`");
            self.found
                .push((file, at(reference, message, &label, Vec::new())));
            return;
        }
        let word = scope.relation.word();
        let flag = |span: &entail_dsl::Span, message: String, label: String| Diagnostic {
            message,
            label,
            span: span.clone(),
            related: Vec::new(),
        };
        let found = match (&scope.relation, quantifier) {
            (Relation::Parent, Some((_, span))) => Some(flag(
                span,
                "an instance has one parent, so `parent` takes no quantifier".to_string(),
                format!("write `the parent {name}`"),
            )),
            (Relation::Parent, None) => None,
            (_, None) => Some(flag(
                &scope.span,
                format!("`{word}` can reach many instances, so it needs a quantifier"),
                format!("write `each {word}` or `some {word}`"),
            )),
            _ => None,
        };
        if let Some(found) = found {
            self.found.push((file, found));
            return;
        }
        let objects = ontology.objects_of(from);
        let deep = matches!(scope.relation, Relation::Ancestor | Relation::Descendant);
        let found = match &scope.relation {
            Relation::Parent | Relation::Ancestor if !from_kind => Some(at(
                of,
                format!("`{}` is held by no list, so it has no {word}", of.text),
                "a parent holds a kind in a list",
                Vec::new(),
            )),
            Relation::Parent | Relation::Ancestor
                if !ontology.reaches(ontology.objects_of(target), from, deep) =>
            {
                Some(at(
                    reference,
                    format!("no `{name}` holds `{}`, so none is its {word}", of.text),
                    "name a kind whose lists hold the object after `of`",
                    Vec::new(),
                ))
            }
            Relation::Descendant if !ontology.reaches(objects, target, true) => Some(at(
                reference,
                format!("`{}` holds no `{name}` at any depth", of.text),
                "a descendant sits in a list of it, or of one of its descendants",
                Vec::new(),
            )),
            Relation::Child => self.child(from, target, reference, of, ontology),
            Relation::List(list) => {
                let named = |&o: &usize| ontology.listed.get(&(o, list.text.as_str())).copied();
                let referring = |&o: &usize| {
                    let p = ontology.property(o, &list.text);
                    p.is_some_and(|(p, _)| {
                        matches!(p.kind, PropertyKind::List { owning: false, .. })
                    })
                };
                let union = matches!(from, Target::Union(_));
                if union && objects.iter().any(referring) {
                    Some(at(
                        list,
                        format!(
                            "`{}` is a reference list, which only a single object has",
                            list.text
                        ),
                        "name one object of the union after `of`",
                        Vec::new(),
                    ))
                } else {
                    let holds = |o: &usize| named(o).is_some_and(|e| ontology.meets(e, target));
                    (!objects.iter().any(holds)).then(|| {
                        at(
                            list,
                            format!("`{}` is not a list of `{name}` in `{}`", list.text, of.text),
                            "name a list of the object after `of` that holds them",
                            Vec::new(),
                        )
                    })
                }
            }
            _ => None,
        };
        self.found.extend(found.map(|found| (file, found)));
    }

    /// What is wrong with `child`, reaching `target`, named at
    /// `reference`, from `from`, named at `of`: no owning list of it holds
    /// `target`, or one of its objects has two.
    fn child(
        &self,
        from: Target,
        target: Target,
        reference: &Text,
        of: &Text,
        ontology: &Ontology,
    ) -> Option<Diagnostic> {
        let mut any = false;
        for &object in ontology.objects_of(from) {
            let holding = ontology.lists[object]
                .iter()
                .filter(|&&(_, element, owning)| owning && ontology.meets(element, target))
                .count();
            if holding > 1 {
                let (source, definition) = ontology.objects[object];
                let message = format!(
                    "`{}` has more than one list of `{}`",
                    of.text, reference.text
                );
                let label = format!(
                    "name one, as in `each <list> {} of the {}`",
                    reference.text, of.text
                );
                let lists_here = vec![related(source, &definition.name, "its lists are here")];
                return Some(at(reference, message, &label, lists_here));
            }
            any |= holding == 1;
        }
        (!any).then(|| {
            let message = format!("`{}` has no list of `{}`", of.text, reference.text);
            let label = "a child sits in a list the object after `of` owns, marked `has`";
            at(reference, message, label, Vec::new())
        })
    }

    /// `target`'s objects, each of which has `value` in a state group,
    /// named at `reference`; or `None` after flagging a value the first
    /// lacks, or one that not every object of a union has.
    fn state<'o>(
        &mut self,
        file: usize,
        target: Target,
        reference: &Text,
        value: &Text,
        subject: bool,
        ontology: &'o Ontology,
    ) -> Option<&'o [usize]> {
        let objects = ontology.objects_of(target);
        let &object = objects.first()?;
        let Some((source, defined)) = ontology.value(object, &value.text) else {
            if !self.files[file].incomplete {
                let message = format!("`{}` is not a state of `{}`", value.text, reference.text);
                let (label, defined_label) = if subject {
                    (
                        "expected a value of one of the subject's state groups",
                        "the subject is defined here",
                    )
                } else {
                    (
                        "expected a value of one of its state groups",
                        "the object is defined here",
                    )
                };
                if let Target::Union(union) = target {
                    let (source, union) = ontology.unions[union];
                    return self.missing(file, source, &union.name, value, message, label);
                }
                let (source, defined) = ontology.objects[object];
                let defined_here = vec![related(source, &defined.name, defined_label)];
                self.found
                    .push((file, at(value, message, label, defined_here)));
            }
            return None;
        };
        self.link(file, value, source, defined);
        if let Target::Union(union) = target
            && objects[1..]
                .iter()
                .any(|&o| ontology.value(o, &value.text).is_none())
        {
            let message = format!(
                "`{}` is not a state every `{}` has",
                value.text, reference.text
            );
            let label = "expected a value that each of the union's objects has";
            let (source, union) = ontology.unions[union];
            return self.missing(file, source, &union.name, value, message, label);
        }
        Some(objects)
    }

    /// Flags `value`, which the union defined at `union` lacks.
    fn missing<T>(
        &mut self,
        file: usize,
        source: usize,
        union: &Text,
        value: &Text,
        message: String,
        label: &str,
    ) -> Option<T> {
        let union_here = vec![related(source, union, "the union is defined here")];
        self.found
            .push((file, at(value, message, label, union_here)));
        None
    }

    /// Flags `reference`, naming `target`, as [`Names::need`] does: for a
    /// union, through the first of its objects that is optional.
    fn needs(
        &mut self,
        file: usize,
        needs: &mut Needs<'a>,
        target: Target,
        reference: &Text,
        ontology: &Ontology,
    ) {
        let objects = ontology.objects_of(target);
        let optional = objects.iter().find(|&&o| ontology.optional[o].is_some());
        if let Some(&object) = optional.or(objects.first()) {
            let union = matches!(target, Target::Union(_));
            self.need(file, needs, object, reference, union, ontology);
        }
    }

    /// Flags `reference`, in `file`, which names `object`, if the object
    /// is optional and the requirement's `where` does not cover it. A
    /// requirement hears of each object once.
    fn need(
        &mut self,
        file: usize,
        needs: &mut Needs<'a>,
        object: usize,
        reference: &Text,
        union: bool,
        ontology: &Ontology,
    ) {
        let Some(optional) = ontology.optional[object] else {
            return;
        };
        // An object it covers is present only with that object's lowest
        // optional component, so it covers what that one sits below.
        let covered = |&w: &usize| {
            ontology.optional[w].is_some_and(|lowest| ontology.within(lowest, optional))
        };
        if !needs.told.insert(object) || needs.covers.iter().any(covered) {
            return;
        }
        let name = &reference.text;
        if ontology.held[object].is_none() && !union {
            let message = format!("`{name}` is optional, so this requirement needs `where {name}`");
            let label = format!("add `where {name}`, so it applies only in products with it");
            self.found
                .push((file, at(reference, message, &label, Vec::new())));
            return;
        }
        // A kind is no component, so `where` names the one it sits in.
        let message =
            format!("`{name}` sits in an optional component, so this requirement needs `where`");
        let label = "add `where` with the optional component it sits in";
        let places = ontology.owner[optional]
            .map(|(owner, component, _)| {
                let source = ontology.objects[owner].0;
                related(source, component, "the optional component")
            })
            .into_iter()
            .collect();
        self.found
            .push((file, at(reference, message, label, places)));
    }

    /// Checks that `event` is an event of `owner`, or an action of it with
    /// the argument it takes, if any. Returns the object or union the
    /// argument names, when it names one.
    fn event(
        &mut self,
        context: &Context,
        needs: &mut Needs<'a>,
        owner: usize,
        event: &'a entail_dsl::EventName,
        ontology: &Ontology,
    ) -> Option<Target> {
        let file = context.file;
        let name = &event.name;
        let (source, object) = ontology.objects[owner];
        match ontology.property(owner, &name.text) {
            Some((property, takes)) => {
                self.link(file, name, source, &property.name);
                match (&property.kind, &event.argument) {
                    (PropertyKind::Event, None) => {}
                    (PropertyKind::Event, Some(argument)) => {
                        let message =
                            format!("`{}` is an event, which takes no argument", name.text);
                        let defined_here = vec![related(source, &property.name, "defined here")];
                        self.found
                            .push((file, at(argument, message, "remove this", defined_here)));
                    }
                    (PropertyKind::Action(_), argument) => {
                        let argument = argument.as_ref();
                        let taken = (owner, property, takes);
                        let found = self.argument(file, taken, name, argument, ontology);
                        // The argument is the one the action is done with,
                        // so `a` or a quantifier says nothing; what to
                        // write instead depends on whether it names a
                        // value or a thing.
                        let counted = match (&event.quantifier, &event.article) {
                            (Some((quantifier, span)), _) => Some((quantifier.word(), span)),
                            (None, Some((article @ (Article::A | Article::An), span))) => {
                                Some((article.word(), span))
                            }
                            _ => None,
                        };
                        if let (Some(found), Some((word, span))) = (&found, counted)
                            && let Some(text) = argument
                        {
                            let value = matches!(found, Argument::Value(_));
                            self.found.push((file, refused_a(word, span, text, value)));
                        }
                        match (found, argument) {
                            (Some(Argument::Object(target)), Some(text)) => {
                                self.named(context, text, target, ontology);
                                self.needs(file, needs, target, text, ontology);
                                return Some(target);
                            }
                            (Some(Argument::Value(_)), Some(text)) => {
                                self.unarticled(file, event.article.as_ref(), text);
                            }
                            _ => {}
                        }
                    }
                    _ => {
                        let message = format!(
                            "`{}` is {}, not an event or action",
                            name.text,
                            what(property)
                        );
                        let label = "a trigger names an event, declared with `on` in its \
                                     object's block, or an action";
                        let defined_here = vec![related(source, &property.name, "defined here")];
                        self.found
                            .push((file, at(name, message, label, defined_here)));
                    }
                }
            }
            None => {
                let (message, label) = match &event.owner {
                    None => (
                        format!("`{}` is not an event of this file's subject", name.text),
                        format!(
                            "declare it with `on {0}()` in the subject's block, or write \
                             `Owner.{0}` for another object's event or action",
                            name.text
                        ),
                    ),
                    Some(reference) => (
                        format!(
                            "`{}` is not an event or action of `{}`",
                            name.text, reference.text
                        ),
                        "expected an event declared with `on` in its object's block, or an \
                         action"
                            .to_string(),
                    ),
                };
                let defined_here =
                    vec![related(source, &object.name, "the object is defined here")];
                self.found
                    .push((file, at(name, message, &label, defined_here)));
            }
        }
        None
    }

    /// Checks `value`, an action's argument that names `target`: a bare
    /// kind is the instance the requirement binds, and a quantifier
    /// reaches others, except after `shall not`; a single object takes
    /// none.
    fn instances(
        &mut self,
        context: &Context,
        needs: &mut Needs<'a>,
        negated: bool,
        value: &'a Value,
        target: Target,
        ontology: &Ontology,
    ) {
        let file = context.file;
        let name = &value.name;
        self.named(context, name, target, ontology);
        self.needs(file, needs, target, name, ontology);
        let kind = ontology.is_kind(target);
        let Some((_, span)) = &value.quantifier else {
            if kind {
                // `shall not` takes no quantifier, so it keeps the old offer.
                let offers: &[&str] = if negated {
                    &["each", "some"]
                } else {
                    &["a", "each"]
                };
                self.bind(file, needs, target, name, offers, ontology);
            }
            return;
        };
        let word = value.quantifier_word().unwrap_or_default();
        let (message, label) = if !kind {
            let message = format!("`{}` is one object, so it takes no quantifier", name.text);
            (message, format!("remove `{word}`"))
        } else if negated {
            let label = format!(
                "remove `{word}`: `shall not` rules out each `{}` it binds",
                name.text
            );
            (String::from("`shall not` takes no quantifier"), label)
        } else {
            return;
        };
        let found = Diagnostic {
            message,
            label,
            span: span.clone(),
            related: Vec::new(),
        };
        self.found.push((file, found));
    }

    /// Flags `the` before `value`, an action's argument that names a
    /// value: `the` marks a thing, and a value is a state or a message.
    fn unarticled(&mut self, file: usize, article: Option<&(Article, Span)>, value: &Text) {
        let Some((Article::The, span)) = article else {
            return;
        };
        let name = &value.text;
        let found = Diagnostic {
            message: format!("`{name}` is a value, which takes no `the`"),
            label: "remove `the`".to_string(),
            span: span.clone(),
            related: Vec::new(),
        };
        self.found.push((file, found));
    }

    /// Flags a quantifier after `shall not`; and, in a positive response,
    /// a value with `kinds` below it that has none, or in a state
    /// response one other than `some`, since a state holds one value.
    fn quantified(
        &mut self,
        file: usize,
        negated: bool,
        value: &Value,
        kinds: Option<(usize, &Refinement)>,
        state: bool,
    ) {
        let name = &value.name.text;
        let found = match (&value.quantifier, kinds) {
            (Some((quantifier, span)), _) if negated => {
                let word = value.quantifier_word().unwrap_or_default();
                Diagnostic {
                    message: "`shall not` takes no quantifier".to_string(),
                    label: format!("remove `{word}`: `shall not` rules out every kind of `{name}`"),
                    span: span.clone(),
                    related: Vec::new(),
                }
            }
            (None, Some((source, refinement))) if !negated => {
                let label = if state {
                    format!(
                        "write `some {name}` to let the system choose, or name one of its kinds"
                    )
                } else {
                    format!(
                        "write `some {name}`, `each {name}`, or `one {name}`, or name one of its \
                         kinds"
                    )
                };
                let kinds_here = vec![related(
                    source,
                    &refinement.value,
                    "its kinds are listed here",
                )];
                let message =
                    format!("`{name}` has kinds below it, so the response must say which");
                at(&value.name, message, &label, kinds_here)
            }
            (Some((quantifier, span)), Some(_)) if state && *quantifier != Quantifier::Some => {
                let word = value.quantifier_word().unwrap_or_default();
                Diagnostic {
                    message: format!(
                        "a state holds one value at a time, so `shall be {word} {name}` is never \
                         what it says"
                    ),
                    label: format!("write `some {name}`"),
                    span: span.clone(),
                    related: Vec::new(),
                }
            }
            _ => return,
        };
        self.found.push((file, found));
    }

    /// Checks that `action` is an action of `subject`, named `system`,
    /// given an argument exactly when it takes one, and that the argument
    /// is a value of its enum or an object it takes. Returns what the
    /// argument names.
    fn action<'o>(
        &mut self,
        file: usize,
        target: Target,
        system: &Text,
        action: &Text,
        argument: Option<&Value>,
        ontology: &Ontology<'o>,
    ) -> Option<Argument<'o>> {
        let objects = ontology.objects_of(target);
        let &subject = objects.first()?;
        // Each other object of a union must have the same action.
        let key = |o: usize| (o, action.text.as_str());
        let same = |&o: &usize| {
            let theirs = ontology.property(o, &action.text);
            let ours = ontology.property(subject, &action.text);
            let taken = ontology.taken.get(&key(o)) == ontology.taken.get(&key(subject));
            matches!((theirs, ours), (Some((p, t)), Some((_, u)))
                if matches!(p.kind, PropertyKind::Action(_)) && t == u && taken)
        };
        if let Target::Union(union) = target
            && ontology.property(subject, &action.text).is_some()
            && !objects[1..].iter().all(same)
        {
            let message = format!(
                "`{}` is not an action every `{}` has",
                action.text, system.text
            );
            let label = "expected an action each of the union's objects declares alike";
            let (source, union) = ontology.unions[union];
            let union_here = vec![related(source, &union.name, "the union is defined here")];
            self.found
                .push((file, at(action, message, label, union_here)));
            return None;
        }
        let argument = argument.map(|value| &value.name);
        let (source, object) = ontology.objects[subject];
        let Some((property, takes)) = ontology.property(subject, &action.text) else {
            let message = format!("`{}` is not an action of `{}`", action.text, system.text);
            let label = "expected an action declared in the subject's block";
            let defined_here = vec![related(source, &object.name, "the subject is defined here")];
            self.found
                .push((file, at(action, message, label, defined_here)));
            return None;
        };
        self.link(file, action, source, &property.name);
        if !matches!(property.kind, PropertyKind::Action(_)) {
            let message = format!("`{}` is {}, not an action", action.text, what(property));
            let label = "expected an action declared in the subject's block";
            let defined_here = vec![related(source, &property.name, "defined here")];
            self.found
                .push((file, at(action, message, label, defined_here)));
            return None;
        }
        self.argument(file, (subject, property, takes), action, argument, ontology)
    }

    /// Checks `argument`, given to `action`, the action `property` of the
    /// object at `owner` whose type resolves to the enum `takes`, if any:
    /// present exactly when it takes one, and a value of its enum or an
    /// object it takes. Returns what it names.
    fn argument<'o>(
        &mut self,
        file: usize,
        (owner, property, takes): (usize, &Property, Option<usize>),
        action: &Text,
        argument: Option<&Text>,
        ontology: &Ontology<'o>,
    ) -> Option<Argument<'o>> {
        let PropertyKind::Action(written) = &property.kind else {
            return None;
        };
        let source = ontology.objects[owner].0;
        let taken = ontology.taken.get(&(owner, action.text.as_str())).copied();
        match (written, argument) {
            (None, Some(argument)) => {
                let message = format!("`{}` takes no argument", action.text);
                let defined_here =
                    vec![related(source, &property.name, "defined without one here")];
                self.found
                    .push((file, at(argument, message, "remove this", defined_here)));
            }
            (Some(written), None) => {
                let (message, label, it) = match taken {
                    None => (
                        "a value",
                        "add a value of its enum after it",
                        "it takes this enum",
                    ),
                    Some(_) => (
                        "an object",
                        "add the object it takes after it",
                        "it takes this",
                    ),
                };
                let message = format!("`{}` needs {message}", action.text);
                let takes_this = vec![related(source, written, it)];
                self.found
                    .push((file, at(action, message, label, takes_this)));
            }
            (Some(written), Some(argument)) => {
                if let Some(taken) = taken {
                    let label = "expected the object the action takes";
                    let target = self.target(file, argument, label, ontology)?;
                    if ontology.contains(taken, target) {
                        return Some(Argument::Object(target));
                    }
                    let message = format!(
                        "`{}` is not an object `{}` takes",
                        argument.text, action.text
                    );
                    let label = "expected the object the action takes";
                    let takes_this = vec![related(source, written, "it takes this")];
                    self.found
                        .push((file, at(argument, message, label, takes_this)));
                    return None;
                }
                // An argument whose enum is not defined is flagged at the
                // action's definition.
                let e = takes?;
                let (enum_source, definition) = ontology.enums[e];
                let key = (e, argument.text.as_str());
                if let Some(&(source, value)) = ontology.enum_values.get(&key) {
                    self.link(file, argument, source, value);
                    return Some(Argument::Value(ontology.refined.get(&key).copied()));
                }
                let message = format!("`{}` is not a value `{}` takes", argument.text, action.text);
                let label = "expected a value of the action's enum";
                let enum_here = vec![related(enum_source, &definition.name, "it takes this enum")];
                self.found
                    .push((file, at(argument, message, label, enum_here)));
            }
            (None, None) => {}
        }
        None
    }
}

/// The diagnostic for `word`, `a`, `an`, or a quantifier, at `span`
/// before `name`, a trigger's argument, which names a `value` or else an
/// instance.
fn refused_a(word: &str, span: &Span, name: &Text, value: bool) -> Diagnostic {
    let name = &name.text;
    let label = if value {
        format!("remove `{word}`")
    } else {
        format!("write `the {name}`")
    };
    Diagnostic {
        message: format!(
            "a trigger's argument is the one its action is done with, so it takes no `{word}`"
        ),
        label,
        span: span.clone(),
        related: Vec::new(),
    }
}

/// What an action's argument names, as [`Names::argument`] finds it.
enum Argument<'o> {
    /// A value of the action's enum, with the refinement below it, and
    /// its source, if it has kinds.
    Value(Option<(usize, &'o Refinement)>),
    /// An object, or a union, of what the action takes.
    Object(Target),
}

/// The optional objects one requirement's `where` covers, those it has
/// been told to add, and the instance it binds so far: what it names, the
/// text that first named it, and whether that is the trigger's event.
struct Needs<'a> {
    covers: Vec<usize>,
    told: BTreeSet<usize>,
    bound: Option<(Target, &'a Text, bool)>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;

    /// Checks `src` as one file, as source 0, sorted by where each starts.
    fn checked(src: &str) -> Vec<Diagnostic> {
        let (spec, parsed) = entail_dsl::parse(src);
        assert_eq!(parsed, [], "{src:?}");
        let file = File {
            module: None,
            definitions: &spec.definitions,
            refinements: &spec.refinements,
            requirements: &spec.requirements,
            subjects: &spec.subjects,
            named: &spec.named,
            imports: Vec::new(),
            incomplete: false,
        };
        let (found, _) = check(&[file]);
        assert!(found.iter().all(|&(source, _)| source == 0), "{found:?}");
        let mut diagnostics: Vec<Diagnostic> = found.into_iter().map(|(_, d)| d).collect();
        diagnostics.sort_by_key(|d| d.span.start);
        diagnostics
    }

    /// Each diagnostic as its message, the text and label at its span, and
    /// the text and label at each related span.
    fn shown<'a>(src: &'a str, diagnostics: &[Diagnostic]) -> Vec<(String, &'a str, String)> {
        let mut shown = Vec::new();
        for d in diagnostics {
            shown.push((d.message.clone(), &src[d.span.clone()], d.label.clone()));
            for r in &d.related {
                assert_eq!(r.source, 0);
                shown.push((String::new(), &src[r.span.clone()], r.label.clone()));
            }
        }
        shown
    }

    fn line(message: &str, at: &'static str, label: &str) -> (String, &'static str, String) {
        (message.to_string(), at, label.to_string())
    }

    /// Each diagnostic's message and the text at its span.
    fn brief(src: &str) -> Vec<(String, String)> {
        checked(src)
            .iter()
            .map(|d| (d.message.clone(), src[d.span.clone()].to_string()))
            .collect()
    }

    fn pair(message: &str, at: &str) -> (String, String) {
        (message.to_string(), at.to_string())
    }

    /// A thermostat with an optional display, which holds a required light,
    /// which holds an optional bulb.
    const ONTOLOGY: &str = "enum Health = Healthy | Faulted\nenum Message = Reading | Error\n\
                            object Thermostat {\n  health: Health\n  mode = Idle | Heating\n  \
                            on reading()\n  log(Message)\n  heat()\n  has display?: Display\n}\n\
                            object Display {\n  screen = Lit | Dark\n  show(Message)\n  on press()\n  has light: Light\n}\n\
                            object Light {\n  glow = Dim | Bright\n  has bulb?: Bulb\n}\n\
                            object Bulb {\n  on blow()\n  life = New | Worn\n}\n";

    /// `ONTOLOGY`, a subject line, and `rest`.
    fn spec(subject: &str, rest: &str) -> String {
        format!("{ONTOLOGY}subject {subject}\n{rest}")
    }

    /// Checks `sources` together, each seeing every other, and returns
    /// each diagnostic as its source, message, and the text at its span.
    fn across(sources: &[&str]) -> Vec<(usize, String, String)> {
        let parsed: Vec<_> = sources.iter().map(|src| entail_dsl::parse(src)).collect();
        for (spec, diagnostics) in &parsed {
            assert_eq!(diagnostics, &[], "{spec:?}");
        }
        let files: Vec<File> = parsed
            .iter()
            .enumerate()
            .map(|(i, (spec, _))| File {
                module: None,
                definitions: &spec.definitions,
                refinements: &spec.refinements,
                requirements: &spec.requirements,
                subjects: &spec.subjects,
                named: &spec.named,
                imports: (0..sources.len()).filter(|&j| j != i).collect(),
                incomplete: false,
            })
            .collect();
        let (mut found, _) = check(&files);
        found.sort_by_key(|(source, d)| (*source, d.span.start));
        found
            .into_iter()
            .map(|(i, d)| (i, d.message, sources[i][d.span].to_string()))
            .collect()
    }

    /// The proposal's shared drive: folders hold files and folders.
    const DRIVE: &str = "enum Access = Writable | ReadOnly\n\
                         union Item = Folder | File\n\
                         object Drive {\n  has items: Item[]\n}\n\
                         object Folder {\n  access: Access\n  has items: Item[]\n  warn()\n  \
                         on lock()\n  on unlock()\n}\n\
                         object File {\n  access: Access\n  changes = Clean | Dirty\n  backup()\n  \
                         on edit()\n  on save()\n}\n";

    #[test]
    fn the_shared_drive_checks() {
        let folder = "subject Folder\nobject File\n\
             requirement FS-001 { when lock the Folder shall be ReadOnly }\n\
             requirement FS-002 { while each ancestor Folder of the Folder is Writable \
             when unlock the Folder shall be Writable }\n\
             requirement FS-003 { while some descendant File of the Folder is Dirty \
             when lock the Folder shall warn }";
        let item = "subject Item\n\
             invariant FS-010 { while Folder is ReadOnly each child Item of the Folder shall be ReadOnly }\n\
             requirement FS-011 { when lock each descendant Item of the Folder shall be ReadOnly }\n\
             requirement FS-012 { while each ancestor Folder of the Folder is Writable when unlock \
             each descendant Item of the Folder shall be Writable }";
        let file = "subject File\nobject Folder\n\
             requirement FS-020 { while File is Writable when edit the File shall be Dirty }\n\
             requirement FS-021 { when save the File shall be Clean }\n\
             requirement FS-022 { when save the File shall backup }\n\
             requirement FS-023 { while the parent Folder of the File is ReadOnly \
             when edit the File shall not be Dirty }";
        assert_eq!(across(&[DRIVE, folder, item, file]), []);
    }

    #[test]
    fn lists_make_kinds_and_unions_list_objects() {
        let src = "enum Access = Writable | ReadOnly\n\
                   union Item = Folder | File | Folder | Access\n\
                   union Mixed = Drive | File\n\
                   object Drive {\n  has items: Item[]\n  allowed: File[]\n  has spare: File\n  \
                   has codes: Access[]\n}\n\
                   object Folder {\n  has items: Item[]\n  const tier = Gold | Free\n  has meta: Meta\n}\n\
                   object Meta {}\nobject File {}\n";
        let brief = |(_, message, at): (usize, String, String)| (message, at);
        let found: Vec<(String, String)> = across(&[src]).into_iter().map(brief).collect();
        assert_eq!(
            found,
            [
                pair("`Folder` is already in this union", "Folder"),
                pair("`Access` is an enum, not an object", "Access"),
                pair("`Mixed` lists kinds and single objects together", "Mixed"),
                pair(
                    "`File` is held by a list, so it cannot also be a component",
                    "File"
                ),
                pair("`Access` is an enum, not an object or a union", "Access"),
                pair(
                    "this object is a kind, which a list holds, so it has no `const` group",
                    "tier"
                ),
                pair(
                    "this object is a kind, which a list holds, so it has no components",
                    "Meta"
                ),
            ]
        );
    }

    /// The proposal's door, with lists of the users it allows and denies.
    const ACCESS: &str = "object Site {\n  has users: User[]\n  has door: Door\n  has badges: Badge[]\n}\n\
                          object Door {\n  allowed: User[]\n  denied: User[]\n  has keys: Badge[]\n  \
                          lock = Shut | Ajar\n  open()\n}\n\
                          object User {\n  on grant()\n  on ban()\n}\nobject Badge {}\n";

    #[test]
    fn reference_lists_hold_instances_owned_elsewhere() {
        let door = "subject Door\nobject User\n\
             requirement A { while the User is not in denied of the Door when User.grant \
             the Door shall add the User to allowed }\n\
             requirement B { when User.ban the Door shall remove each User from allowed }\n\
             invariant C { while the User is in denied of the Door \
             the Door shall remove the User from allowed }\n\
             requirement D { while some allowed User of the Door is in denied of the Door \
             when User.ban the Door shall open }";
        assert_eq!(across(&[ACCESS, door]), []);
        // A reference list picks from instances an owning list holds, in a
        // single object.
        let defined = "object Site {\n  has users: User[]\n}\n\
                       object User {\n  friends: User[]\n}\n\
                       object Door {\n  allowed: Guest[]\n  denied: Mode[]\n}\n\
                       object Guest {}\nenum Mode = A | B\n";
        let brief = |(_, message, at): (usize, String, String)| (message, at);
        let found: Vec<(String, String)> = across(&[defined]).into_iter().map(brief).collect();
        assert_eq!(
            found,
            [
                pair(
                    "`friends` is a reference list of a kind, which entail does not check yet",
                    "friends"
                ),
                pair(
                    "no list owns `Guest`, so `allowed` has nothing to refer to",
                    "Guest"
                ),
                pair("`Mode` is an enum, not an object or a union", "Mode"),
            ]
        );
        let label = &checked(defined)[1].label;
        assert_eq!(
            label,
            "write `has allowed: Guest[]` if this object owns them, or add an owning list to \
             the object that does"
        );
        // Each membership names a reference list of the object, which holds
        // the member, and sets every member it names.
        for (requirement, message, at) in [
            (
                "requirement A { while the User is in banned of the Door when User.grant the Door shall open }",
                "`banned` is not a property of `Door`",
                "banned",
            ),
            (
                "requirement A { while the User is in lock of the Door when User.grant the Door shall open }",
                "`lock` is a state group of `Door`, not a list",
                "lock",
            ),
            (
                "requirement A { while some Badge is in keys of the Door when User.grant the Door shall open }",
                "`keys` owns what it holds, and a run's tree is fixed",
                "keys",
            ),
            (
                "requirement A { when User.grant the Door shall add each Badge to keys }",
                "`keys` owns what it holds, and a run's tree is fixed",
                "keys",
            ),
            (
                "requirement A { when User.grant the Door shall add each Badge to allowed }",
                "`allowed` does not hold `Badge`",
                "Badge",
            ),
            (
                "requirement A { while some Badge is in denied of the Door when User.grant the Door shall open }",
                "`denied` does not hold `Badge`",
                "Badge",
            ),
            (
                "requirement A { when User.grant the Door shall add the Door to allowed }",
                "`allowed` does not hold `Door`",
                "Door",
            ),
            (
                "requirement A { when User.grant the Door shall add some User to allowed }",
                "a membership response sets every instance it names, so it cannot take `some`",
                "some",
            ),
            (
                "requirement A { when User.grant the Door shall remove one User from allowed }",
                "a membership response sets every instance it names, so it cannot take `one`",
                "one",
            ),
            (
                "requirement A { while the User is in allowed of the Door when User.grant \
                 the Door shall add each Badge to allowed }",
                "`allowed` does not hold `Badge`",
                "Badge",
            ),
        ] {
            let spec = format!("subject Door\nobject User\nobject Badge\n{requirement}");
            let found: Vec<(String, String)> =
                across(&[ACCESS, &spec]).into_iter().map(brief).collect();
            assert_eq!(found, [pair(message, at)], "{requirement}");
        }
        // The member binds the instance, as a bare kind does.
        let spec = "subject Door\nobject User\nobject Badge\n\
             invariant A { while the Badge is Lost the Door shall add the User to allowed }";
        let ontology = ACCESS.replace(
            "object Badge {}",
            "object Badge {\n  state = Lost | Found\n}",
        );
        let found: Vec<(String, String)> =
            across(&[&ontology, spec]).into_iter().map(brief).collect();
        assert_eq!(found, [pair("`User` would bind a second instance", "User")]);
        // A union owns no lists.
        let union = format!("{ACCESS}union Gate = Door | Site\n");
        let spec = "subject Gate\nobject User\n\
             requirement A { when User.grant the Gate shall add the User to allowed }";
        let found: Vec<(String, String)> = across(&[&union, spec]).into_iter().map(brief).collect();
        assert_eq!(
            found,
            [pair("`Gate` is a union, so it has no lists", "Gate")]
        );
        // Nor does a scope reach into a union's reference lists.
        let spec = "subject User\nobject Gate\n\
             invariant A { each allowed User of the Gate shall be On }";
        let union = union.replace("object User {", "object User {\n  mode = On | Off");
        let found: Vec<(String, String)> = across(&[&union, spec]).into_iter().map(brief).collect();
        assert_eq!(
            found,
            [pair(
                "`allowed` is a reference list, which only a single object has",
                "allowed"
            )]
        );
        // An owning list of a union's objects is reached as before.
        let spec = "subject User\nobject Gate\n\
             invariant A { each users User of the Gate shall be On }";
        let found: Vec<(String, String)> = across(&[&union, spec]).into_iter().map(brief).collect();
        assert_eq!(found, []);
    }

    /// The drive with a second list of files, a state of its own, and an
    /// event both kinds receive.
    const LISTS: &str = "enum Access = Writable | ReadOnly\n\
                         union Item = Folder | File\n\
                         object Drive {\n  online = Up | Down\n  has items: Item[]\n  \
                         has archived: File[]\n}\n\
                         object Folder {\n  access: Access\n  has items: Item[]\n  warn()\n  \
                         on lock()\n  on rename()\n}\n\
                         object File {\n  access: Access\n  changes = Clean | Dirty\n  backup()\n  \
                         on rename()\n}\n";

    #[test]
    fn a_requirement_binds_one_instance_and_scopes_reach_others() {
        let cases = [
            (
                "subject Folder\nobject File\nobject Drive",
                "requirement A { while each Drive is Up when lock the Folder shall warn }",
                pair("`Drive` is one object, so it takes no quantifier", "each"),
            ),
            (
                "subject Folder\nobject File",
                "requirement A { while File is Dirty when lock the Folder shall warn }",
                pair("`File` would bind a second instance", "File"),
            ),
            (
                "subject Folder\nobject File",
                "requirement A { while Folder is ReadOnly and File is Dirty the Folder shall not warn }",
                pair("`File` would bind a second instance", "File"),
            ),
            (
                "subject Folder\nobject File",
                "requirement A { while the child File of the Folder is Dirty when lock the Folder shall warn }",
                pair(
                    "`child` can reach many instances, so it needs a quantifier",
                    "child",
                ),
            ),
            (
                "subject Folder",
                "requirement A { while each parent Folder of the Folder is ReadOnly when lock the Folder shall warn }",
                pair(
                    "an instance has one parent, so `parent` takes no quantifier",
                    "each",
                ),
            ),
            (
                "subject Folder\nobject Drive",
                "requirement A { while the parent Folder of the Drive is ReadOnly when lock the Folder shall warn }",
                pair("`Drive` is held by no list, so it has no parent", "Drive"),
            ),
            (
                "subject File",
                "requirement A { while some descendant File of the File is Dirty the File shall not backup }",
                pair("`File` holds no `File` at any depth", "File"),
            ),
            (
                "subject Drive\nobject File",
                "requirement A { while some child File of the Drive is Dirty the Drive shall be Down }",
                pair("`Drive` has more than one list of `File`", "File"),
            ),
            (
                "subject Drive\nobject Folder",
                "invariant A { while some archived Folder of the Drive is ReadOnly the Drive shall be Down }",
                pair(
                    "`archived` is not a list of `Folder` in `Drive`",
                    "archived",
                ),
            ),
            (
                "subject Folder\nobject Drive",
                "requirement A { while some child Drive of the Folder is Up when lock the Folder shall warn }",
                pair("`Drive` is one object, so no scope reaches it", "Drive"),
            ),
            (
                "subject Item",
                "requirement A { when lock some child Item of the Folder shall be ReadOnly }",
                pair(
                    "a state response sets every instance it names, so it cannot take `some`",
                    "some",
                ),
            ),
            (
                "subject Item",
                "requirement A { when lock the Item shall warn }",
                pair("`warn` is not an action every `Item` has", "warn"),
            ),
            (
                "subject Item",
                "requirement A { while some Item is Dirty when lock the Folder shall warn }",
                pair("`Dirty` is not a state of `Item`", "Dirty"),
            ),
            (
                "subject Item",
                "requirement A { when rename the Item shall be ReadOnly }",
                pair(
                    "`rename` is an event of more than one of this file's subjects",
                    "rename",
                ),
            ),
            (
                "subject Folder",
                "requirement A { where Folder when lock the Folder shall warn }",
                pair(
                    "`Folder` is a kind, which a list holds, not a component",
                    "Folder",
                ),
            ),
        ];
        for (head, body, expected) in cases {
            let spec = format!("{head}\n{body}");
            let found: Vec<(String, String)> = across(&[LISTS, &spec])
                .into_iter()
                .map(|(_, message, at)| (message, at))
                .collect();
            assert_eq!(found, [expected], "{body}");
        }
        // Each scope that reaches what it names checks.
        let fine = "subject Drive\nobject Folder\nobject File\n\
             invariant A { while some child Folder of the Drive is ReadOnly the Drive shall be Down }\n\
             invariant B { while some archived File of the Drive is Dirty the Drive shall be Down }\n\
             requirement C { when Folder.lock the Drive shall be Down }\n\
             requirement D { when File.rename the Drive shall be Up }\n\
             requirement E { while some descendant File of the Folder is Dirty when Folder.lock \
             the Drive shall be Down }";
        assert_eq!(across(&[LISTS, fine]), []);
    }

    #[test]
    fn a_kind_in_an_optional_component_needs_where() {
        let ontology = "object Thermostat {\n  heat()\n  has display?: Display\n}\n\
                        object Display {\n  has buttons: Button[]\n}\n\
                        object Button {\n  on press()\n}\n";
        let spec = "subject Thermostat\nobject Button\nobject Display\n\
                    requirement A { when Button.press the Thermostat shall heat }\n\
                    requirement B { where Display when Button.press the Thermostat shall heat }";
        let parsed = [ontology, spec].map(entail_dsl::parse);
        let files: Vec<File> = parsed
            .iter()
            .enumerate()
            .map(|(i, (s, _))| File {
                module: None,
                definitions: &s.definitions,
                refinements: &s.refinements,
                requirements: &s.requirements,
                subjects: &s.subjects,
                named: &s.named,
                imports: Vec::from([1 - i]),
                incomplete: false,
            })
            .collect();
        let (found, _) = check(&files);
        let shown: Vec<(&str, &str, &str, Vec<&str>)> = found
            .iter()
            .map(|(_, d)| {
                let related = d
                    .related
                    .iter()
                    .map(|r| &ontology[r.span.clone()])
                    .collect();
                (
                    d.message.as_str(),
                    &spec[d.span.clone()],
                    d.label.as_str(),
                    related,
                )
            })
            .collect();
        assert_eq!(
            shown,
            [(
                "`Button` sits in an optional component, so this requirement needs `where`",
                "Button",
                "add `where` with the optional component it sits in",
                Vec::from(["Display"]),
            )]
        );
    }

    /// The text each of `spec`'s diagnostics marks, checked with
    /// `ontology`, as its message and that text.
    fn with(ontology: &str, spec: &str) -> Vec<(String, String)> {
        across(&[ontology, spec])
            .into_iter()
            .map(|(_, message, at)| (message, at))
            .collect()
    }

    #[test]
    fn a_kind_is_optional_with_the_lowest_component_all_its_lists_sit_below() {
        let needs = |name: &str| {
            pair(
                &format!(
                    "`{name}` sits in an optional component, so this requirement needs `where`"
                ),
                name,
            )
        };
        // Lists in `A` and in `B`, which sits in `A`, both need `A`; the
        // kind's events are declared after its holders, and a kind it
        // holds is optional with it.
        // `Item` comes before its holders, so what it passes to `Leaf`
        // takes a second round.
        let nested = "object Leaf {\n  on tap()\n}\n\
                      object Item {\n  on press()\n  has files: Leaf[]\n}\n\
                      object Root {\n  heat()\n  has aa?: A\n  has p: P\n}\n\
                      object A {\n  has b?: B\n  has items: Item[]\n}\n\
                      object B {\n  has items: Item[]\n  has more: Item[]\n}\n\
                      object P {\n  has loose: Loose[]\n}\n\
                      object C {\n  has loose: Loose[]\n}\n\
                      object Loose {\n  on drop()\n}\n";
        let spec = "subject Root\nobject Item\nobject Leaf\nobject Loose\n\
                    requirement R { when Item.press the Root shall heat }\n\
                    requirement S { when Leaf.tap the Root shall heat }\n\
                    requirement T { where A when Leaf.tap the Root shall heat }\n\
                    requirement U { when Loose.drop the Root shall heat }";
        assert_eq!(with(nested, spec), [needs("Item"), needs("Leaf")]);
        // With one holder, the first round only sets what was unset, and
        // still the kind `Item` holds needs a second.
        let single = "object Leaf {\n  on tap()\n}\n\
                      object Item {\n  has files: Leaf[]\n}\n\
                      object Root {\n  heat()\n  has aa?: A\n}\n\
                      object A {\n  has items: Item[]\n}\n";
        let spec = "subject Root\nobject Leaf\n\
                    requirement S { when Leaf.tap the Root shall heat }";
        assert_eq!(with(single, spec), [needs("Leaf")]);
        // Holders in two sibling optional components share no component.
        let siblings = "object Root {\n  heat()\n  has aa?: A\n  has b?: B\n}\n\
                        object A {\n  has items: Item[]\n}\n\
                        object B {\n  has items: Item[]\n}\n\
                        object Item {\n  on press()\n}\n";
        let spec = "subject Root\nobject Item\n\
                    requirement R { when Item.press the Root shall heat }";
        assert_eq!(with(siblings, spec), []);
        // A union's objects need `where` too, at the union's name.
        let keys = "union Key = Button | Knob\n\
                    object Root {\n  heat()\n  on tick()\n  has display?: Display\n}\n\
                    object Display {\n  has keys: Key[]\n}\n\
                    object Button {\n  state = Up | Down\n}\n\
                    object Knob {\n  state = Up | Down\n}\n";
        let spec = "subject Root\nobject Key\n\
                    requirement R { while some Key is Down when tick the Root shall heat }\n\
                    requirement S { where Display while some Key is Down when tick the Root shall heat }";
        assert_eq!(with(keys, spec), [needs("Key")]);
    }

    #[test]
    fn a_file_without_a_subject_line_lets_the_system_cover_itself() {
        let src = format!(
            "{ONTOLOGY}requirement A {{ while Display is Lit when press the Display shall show Reading }}"
        );
        assert_eq!(
            brief(&src),
            [pair("this file has no `subject` line", "Display")]
        );
    }

    #[test]
    fn tree_scopes_follow_the_lists_that_connect_their_kinds() {
        let tree = "object Drive {\n  has folders: Folder[]\n  has files: File[]\n  heat()\n}\n\
                    object Folder {\n  mode = Open | Shut\n  has folders: Folder[]\n  on lock()\n}\n\
                    object File {\n  changes = Clean | Dirty\n  on edit()\n}\n";
        let head = "subject Drive\nobject Folder\nobject File\n";
        for (body, expected) in [
            (
                "requirement A { while the parent Folder of the File is Open when File.edit the Drive shall heat }",
                Some(pair(
                    "no `Folder` holds `File`, so none is its parent",
                    "Folder",
                )),
            ),
            (
                "requirement A { while each ancestor Folder of the File is Open when File.edit the Drive shall heat }",
                Some(pair(
                    "no `Folder` holds `File`, so none is its ancestor",
                    "Folder",
                )),
            ),
            (
                "requirement A { while some descendant File of the Folder is Dirty when Folder.lock the Drive shall heat }",
                Some(pair("`Folder` holds no `File` at any depth", "File")),
            ),
            (
                "requirement A { while some child File of the Folder is Dirty when Folder.lock the Drive shall heat }",
                Some(pair("`Folder` has no list of `File`", "File")),
            ),
            (
                "requirement A { while the parent Folder of the Folder is Open when Folder.lock the Drive shall heat }",
                None,
            ),
            (
                "requirement A { while each ancestor Folder of the Folder is Open when Folder.lock the Drive shall heat }",
                None,
            ),
        ] {
            let spec = format!("{head}{body}");
            assert_eq!(with(tree, &spec), Vec::from_iter(expected), "{body}");
        }
        // Deeper: a file two lists down is a descendant, not a child.
        let deep = "object Drive {\n  has folders: Folder[]\n  heat()\n}\n\
                    object Folder {\n  mode = Open | Shut\n  has boxes: Box[]\n  on lock()\n}\n\
                    object Box {\n  has files: File[]\n}\n\
                    object File {\n  changes = Clean | Dirty\n}\n";
        let spec = "subject Drive\nobject Folder\nobject File\n\
                    requirement A { while some descendant File of the Folder is Dirty when Folder.lock the Drive shall heat }\n\
                    requirement B { while each ancestor Folder of the File is Open the Drive shall not heat }\n\
                    requirement C { while the parent Folder of the File is Open the Drive shall not heat }";
        assert_eq!(
            with(deep, spec),
            [pair(
                "no `Folder` holds `File`, so none is its parent",
                "Folder"
            )]
        );
    }

    #[test]
    fn unions_meet_through_a_shared_object() {
        // `Folder` is in both unions, so a list of `Lockable` holds the
        // `Item`s the scope names; `Volume` alone holds none.
        let src = "union Item = Folder | File\nunion Lockable = Folder | Volume\n\
                   union Loose = Disk | Tape\n\
                   object Drive {\n  has items: Item[]\n  has locks: Lockable[]\n  has spares: Loose[]\n  \
                   heat()\n  on tick()\n}\n\
                   object Folder {\n  mode = Open | Shut\n  lit = On | Off\n}\n\
                   object File {\n  mode = Open | Shut\n}\n\
                   object Volume {\n  mode = Open | Shut\n}\nobject Disk {\n  mode = Open | Shut\n}\n\
                   object Tape {\n  mode = Open | Shut\n}\n";
        let spec = "subject Drive\nobject Item\nobject Loose\n\
                    requirement A { while some locks Item of the Drive is Open when tick the Drive shall heat }\n\
                    requirement B { while some locks Loose of the Drive is Open when tick the Drive shall heat }\n\
                    requirement C { while some Item is On when tick the Drive shall heat }";
        assert_eq!(
            with(src, spec),
            [
                pair("`locks` is not a list of `Loose` in `Drive`", "locks"),
                pair("`On` is not a state every `Item` has", "On"),
            ]
        );
    }

    #[test]
    fn a_union_reads_each_of_its_objects_states() {
        // Only `Remote`, the second object, has a `const` group and a value
        // with kinds, and each is still checked.
        let src = "enum Level = Low | High\nenum Level.High = Max | Peak\n\
                   union Panel = Display | Remote\n\
                   object Root {\n  has display: Display\n  has remote: Remote\n}\n\
                   object Display {\n  mode = On | Off\n  level = Low | High\n  on tick()\n}\n\
                   object Remote {\n  const mode = On | Off\n  level: Level\n}\n";
        let spec = "subject Panel\n\
                    requirement A { when tick the Panel shall be On }\n\
                    requirement B { while Panel is Off when tick the Panel shall be Low }\n\
                    requirement C { when tick the Panel shall be High }\n\
                    requirement D { when tick the Panel shall be some High }";
        assert_eq!(
            with(src, spec),
            [
                pair(
                    "`On` is a `const` state: a product decides it, and no requirement may set it",
                    "On"
                ),
                pair(
                    "`Off` is a `const` state, so it is product configuration",
                    "Off"
                ),
                pair(
                    "`High` has kinds below it, so the response must say which",
                    "High"
                ),
            ]
        );
    }

    #[test]
    fn a_union_bound_first_narrows_to_one_of_its_objects() {
        let spec = "subject Item\n\
                    requirement A { while Item is ReadOnly and Folder is Writable when lock the Folder shall warn }\n\
                    requirement B { while Folder is Writable and Item is ReadOnly when lock the Folder shall warn }\n\
                    invariant C { while Item is ReadOnly and File is Dirty the Item shall be ReadOnly }\n\
                    invariant D { while Item is ReadOnly and File is Dirty and Folder is Writable \
                    the Item shall be ReadOnly }";
        assert_eq!(
            with(LISTS, spec),
            [pair("`Folder` would bind a second instance", "Folder")]
        );
    }

    #[test]
    fn every_kind_of_term_in_its_place_has_no_problems() {
        let src = spec(
            "Thermostat",
            "object Display\n\
             invariant A { while Thermostat is Idle the Thermostat shall be Healthy }\n\
             requirement B { when reading the Thermostat shall log Reading }\n\
             requirement C { if Thermostat.reading then the Thermostat shall heat }\n\
             requirement D { where Display while Display is Lit and Thermostat is Faulted \
             when Display.press the Thermostat shall not be Heating }\n\
             requirement E { while Thermostat is Heating the Thermostat shall not heat }",
        );
        assert_eq!(checked(&src), []);
    }

    #[test]
    fn objects_and_enums_share_one_namespace() {
        let src = "object X {}\nenum X = A\nenum Y = B\nobject Y {}\nobject X {}";
        let at: Vec<usize> = src.match_indices('X').map(|(i, _)| i).collect();
        let diagnostics = checked(src);
        let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        assert_eq!(starts, [at[1], src.rfind('Y').unwrap(), at[2]]);
        assert_eq!(
            shown(src, &diagnostics[..2]),
            [
                line(
                    "`X` is already defined as an object",
                    "X",
                    "rename or remove this definition"
                ),
                line("", "X", "first defined here"),
                line(
                    "`Y` is already defined as an enum",
                    "Y",
                    "rename or remove this definition"
                ),
                line("", "Y", "first defined here"),
            ]
        );
        assert_eq!(diagnostics[0].related[0].span.start, at[0]);
        // A duplicate's properties are not checked.
        assert_eq!(checked("object X {}\nobject X { m: Ghost }").len(), 1);
    }

    #[test]
    fn properties_and_values_are_unique_where_they_are_scoped() {
        let src = "enum E = A | B | A\nobject O { m = X | Y\nn = Z | X\nm = W }\n\
                   object P { m = X | A }";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line(
                    "`A` is already a value of this enum",
                    "A",
                    "rename or remove this value"
                ),
                line("", "A", "first defined here"),
                line(
                    "`X` is already a value of this object",
                    "X",
                    "a value must be unique among an object's state groups"
                ),
                line("", "X", "first defined here"),
                line(
                    "`m` is already a property of this object",
                    "m",
                    "rename or remove this property"
                ),
                line("", "m", "first defined here"),
            ]
        );
        // The repeats point at the first of each.
        let d = checked(src);
        assert_eq!(d[0].related[0].span.start, src.find('A').unwrap());
        assert_eq!(d[1].span.start, src.rfind("X\nm").unwrap());
        assert_eq!(d[1].related[0].span.start, src.find("X |").unwrap());
        // Each object and enum has its own values.
        assert_eq!(checked("enum E = A\nenum F = A\nobject O { m = A }"), []);
    }

    #[test]
    fn a_state_group_shares_no_value_with_another_of_its_object() {
        let src = "enum E = A | B\nenum F = C | B | A\n\
                   object O { m = X | B\nn: E\no: E\np: F\nq = A }";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line(
                    "`E` shares a value with another state group of this object",
                    "E",
                    "a value must be unique among an object's state groups"
                ),
                line("", "B", "this value"),
                line("", "B", "is already a value of the object here"),
                line(
                    "this object already has a state group of `E`",
                    "E",
                    "a value must be unique among an object's state groups, so use one \
                     group of each enum"
                ),
                line("", "E", "first used here"),
                line(
                    "`F` shares a value with another state group of this object",
                    "F",
                    "a value must be unique among an object's state groups"
                ),
                line("", "B", "this value"),
                line("", "B", "is already a value of the object here"),
                line(
                    "`A` is already a value of this object",
                    "A",
                    "a value must be unique among an object's state groups"
                ),
                line("", "A", "first defined here"),
            ]
        );
        let d = checked(src);
        // `n`'s `B` is the enum's, which clashes with `m`'s own.
        let m = src.find("X | B").unwrap() + 4;
        assert_eq!(d[0].related[0].span.start, src.find('B').unwrap());
        assert_eq!(d[0].related[1].span.start, m);
        assert_eq!(d[1].related[0].span.start, src.find("n: E").unwrap() + 3);
        // `F`'s first clash is `B`, which `m` has; its `A` came with `E`.
        assert_eq!(d[2].related[0].span.start, src.find("C | B").unwrap() + 4);
        assert_eq!(d[2].related[1].span.start, m);
        assert_eq!(d[3].related[0].span.start, src.find("A |").unwrap());
        // Another object may use the same enum and values.
        assert_eq!(
            checked("enum E = A\nobject O { m: E }\nobject P { m: E\nn = B }"),
            []
        );
    }

    #[test]
    fn each_type_must_be_the_kind_its_place_needs() {
        let src = "enum E = V\nobject O {}\nobject P { aa: O\nhas b: E\nc(O)\nd: Ghost\n\
                   has e?: V\nf(E)\nhas g: O }";
        let state = "a state group's type must be an enum; write `has` before the property \
                     for a component";
        let component = "a component must be an object; remove `has` for a state typed by an \
                         enum";
        // An action takes a value of an enum, as `f(E)` does, or an object,
        // as `c(O)` does.
        assert_eq!(
            shown(src, &checked(src)),
            [
                line("`O` is an object, not an enum", "O", state),
                line("", "O", "defined here"),
                line("`E` is an enum, not an object", "E", component),
                line("", "E", "defined here"),
                line("`Ghost` is not defined", "Ghost", state),
                line("`V` is a value, not an object", "V", component),
                line("", "V", "defined here"),
            ]
        );
    }

    #[test]
    fn an_object_is_a_component_of_one_owner() {
        let src = "object A { has c: C }\nobject B { has c?: C }\nobject C {}";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line(
                    "`C` is already a component of another object",
                    "C",
                    "an object is a component of one owner; define another object for this one"
                ),
                line("", "C", "first a component here"),
            ]
        );
        assert_eq!(
            checked(src)[0].span.start,
            src.rfind("C }\nobject").unwrap()
        );
        // Its first owner counts: the second's `?` does not make it optional.
        let src = format!(
            "{src}\nsubject A\nobject C\n\
                           requirement R {{ while C is X the A shall not y }}"
        );
        let messages: Vec<String> = checked(&src).into_iter().map(|d| d.message).collect();
        assert!(
            !messages.iter().any(|m| m.contains("optional")),
            "{messages:?}"
        );
    }

    #[test]
    fn reports_a_cycle_of_components_once_at_its_first_object() {
        let src = "object A { has aa: A }";
        assert_eq!(
            shown(src, &checked(src)),
            [line(
                "`A` is a component of itself",
                "A",
                "an object cannot have itself as a component"
            )]
        );
        let src =
            "object Z {}\nobject B { has c: C }\nobject C { has d: D }\nobject D { has b: B }";
        let diagnostics = checked(src);
        // The labels go up the owners: `D` has `B`, `C` has `D`, and so on.
        assert_eq!(
            shown(src, &diagnostics),
            [
                line(
                    "`B` is a component of itself",
                    "B",
                    "this component leads back to `B`"
                ),
                line("", "D", "`C` has `D`"),
                line("", "C", "`B` has `C`"),
            ]
        );
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].span.start, src.rfind('B').unwrap());
        // A chain into a cycle, or to an object no one has, is no cycle.
        let src = "object B { has c: C\nhas aa: A }\nobject C { has b: B }\nobject A {}";
        assert_eq!(checked(src).len(), 1);
        assert_eq!(
            checked("object A { has b: B }\nobject B { has c: C }\nobject C {}"),
            []
        );
    }

    #[test]
    fn walks_a_deep_chain_and_cycle_without_recursion() {
        let n = 20_000;
        let mut src = String::new();
        for i in 0..n {
            src.push_str(&format!("object O{i} {{ has c: O{} }}\n", i + 1));
        }
        src.push_str(&format!("object O{n} {{ has c?: O0 }}\n"));
        let diagnostics = checked(&src);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].related.len(), n);
        // The same chain with an end walks down without recursion too, and
        // finds the optional component at its foot.
        let src = src.replace(&format!("object O{n} {{ has c?: O0 }}\n"), "")
            + &format!(
                "object O{n} {{ has d?: D }}\nobject D {{ m = X }}\nsubject O0\n\
                        object D\nrequirement R {{ while D is X the O0 shall not y }}"
            );
        let d = checked(&src);
        assert_eq!(
            d.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(),
            [
                "`D` is optional, so this requirement needs `where D`",
                "`y` is not an action of `O0`"
            ]
        );
    }

    #[test]
    fn a_spec_file_names_one_subject_and_the_objects_it_reads() {
        let src = format!("{ONTOLOGY}requirement R {{ when reading the Thermostat shall heat }}");
        assert_eq!(
            shown(&src, &checked(&src)),
            [line(
                "this file has no `subject` line",
                "Thermostat",
                "add `subject Thermostat` after the imports, to name what its requirements \
                 are about"
            )]
        );
        // With no requirements, no subject is needed.
        assert_eq!(checked(ONTOLOGY), []);
        let src = spec(
            "Thermostat",
            "subject Display\nsubject Health\nobject Ghost\nobject Message\n\
             requirement R { while Display is Lit the Thermostat shall heat }",
        );
        assert_eq!(
            brief(&src),
            [
                pair("a spec file has one subject", "Display"),
                pair("`Health` is an enum, not an object or a union", "Health"),
                pair("a spec file has one subject", "Health"),
                pair("`Ghost` is not defined", "Ghost"),
                pair("`Message` is an enum, not an object or a union", "Message"),
                pair("`Display` is not named in this file", "Display"),
                pair(
                    "`Display` is optional, so this requirement needs `where Display`",
                    "Display"
                ),
            ]
        );
        let d = checked(&src);
        assert_eq!(
            d[0].label,
            "move the requirements about `Display` to a file of their own"
        );
        assert_eq!(&src[d[0].related[0].span.clone()], "Thermostat");
        assert_eq!(d[0].related[0].label, "the file's subject");
        assert_eq!(d[5].label, "add `object Display` after the subject");
    }

    #[test]
    fn only_the_subject_is_made_to_do_or_be_something() {
        let src = spec(
            "Thermostat",
            "object Display\nrequirement R { when reading the Display shall show Ghost }\n\
             requirement S { when reading the Message shall show Ghost }",
        );
        let diagnostics = checked(&src);
        assert_eq!(
            shown(&src, &diagnostics[..1]),
            [
                line(
                    "`Display` is not this file's subject",
                    "Display",
                    "a requirement makes only its file's subject do or be something"
                ),
                line("", "Thermostat", "the subject is named here"),
            ]
        );
        // Neither response is checked further: one mistake, one diagnostic.
        assert_eq!(
            brief(&src)[1..],
            [pair(
                "`Message` is an enum, not an object or a union",
                "Message"
            )]
        );
        // A subject line that names no object checks no response.
        let src = spec(
            "Ghost",
            "requirement R { when reading the Thermostat shall fly }",
        );
        assert_eq!(brief(&src), [pair("`Ghost` is not defined", "Ghost")]);
    }

    #[test]
    fn a_while_value_is_a_state_of_its_object() {
        let src = spec(
            "Thermostat",
            "object Display\nobject Light\n\
             requirement R { where Display while Thermostat is Healthy and Light is Idle \
             and Display is Dim and Message is Reading the Thermostat shall not heat }",
        );
        assert_eq!(
            shown(&src, &checked(&src)),
            [
                line(
                    "`Idle` is not a state of `Light`",
                    "Idle",
                    "expected a value of one of its state groups"
                ),
                line("", "Light", "the object is defined here"),
                line(
                    "`Dim` is not a state of `Display`",
                    "Dim",
                    "expected a value of one of its state groups"
                ),
                line("", "Display", "the object is defined here"),
                line(
                    "`Message` is an enum, not an object or a union",
                    "Message",
                    "a state's subject must be an object or a union"
                ),
                line("", "Message", "defined here"),
            ]
        );
    }

    #[test]
    fn a_trigger_is_an_event_of_the_object_it_names() {
        let src = spec(
            "Thermostat",
            "object Display\n\
             requirement B { when press the Thermostat shall log Reading }\n\
             requirement C { where Display when Display.reading the Thermostat shall heat }\n\
             requirement D { where Display if Display.light then the Thermostat shall heat }\n\
             requirement E { when Message.x the Thermostat shall heat }",
        );
        let short = "declare it with `on press()` in the subject's block, or write \
                     `Owner.press` for another object's event or action";
        let declared = "a trigger names an event, declared with `on` in its object's block, or \
                        an action";
        assert_eq!(
            shown(&src, &checked(&src)),
            [
                line(
                    "`press` is not an event of this file's subject",
                    "press",
                    short
                ),
                line("", "Thermostat", "the object is defined here"),
                line(
                    "`reading` is not an event or action of `Display`",
                    "reading",
                    "expected an event declared with `on` in its object's block, or an action"
                ),
                line("", "Display", "the object is defined here"),
                line(
                    "`light` is a component, not an event or action",
                    "light",
                    declared
                ),
                line("", "light", "defined here"),
                line(
                    "`Message` is an enum, not an object",
                    "Message",
                    "a trigger's object must be an object"
                ),
                line("", "Message", "defined here"),
            ]
        );
    }

    /// A lift bank: the dispatcher sends cars, which are kinds, and parks
    /// at its optional lobby, a single object.
    const LIFTS: &str = "enum Status = Idle | Busy\n\
                         object Dispatcher { has cars: Car[]\n has floors: Floor[]\n \
                         has lobby?: Lobby\n send(Car)\n park(Lobby)\n refuse()\n log(Status) }\n\
                         object Car { status: Status\n tow(Car)\n on arrive() }\n\
                         object Floor { on call() }\nobject Lobby {}\n";

    #[test]
    fn a_shared_subject_is_checked_once() {
        let src = spec(
            "Thermostat",
            "requirement A { while Thermostat is Idle and Healthy when reading \
             the Thermostat shall heat }\n\
             requirement B { while Ghost is On and Idle when reading the Thermostat shall heat }\n\
             requirement C { while Display is Lit and Dark when reading the Thermostat shall heat }",
        );
        assert_eq!(
            brief(&src),
            [
                pair("`Ghost` is not defined", "Ghost"),
                pair("`Display` is not named in this file", "Display"),
                pair(
                    "`Display` is optional, so this requirement needs `where Display`",
                    "Display"
                ),
            ]
        );
        // A subject written again is checked again.
        let src = spec(
            "Thermostat",
            "requirement A { while Ghost is On and Ghost is Idle when reading \
             the Thermostat shall heat }",
        );
        let ghost = pair("`Ghost` is not defined", "Ghost");
        assert_eq!(brief(&src), [ghost.clone(), ghost]);
    }

    #[test]
    fn a_is_refused_where_it_cannot_say_how_many() {
        let car = format!(
            "{LIFTS}subject Car\nobject Dispatcher\nobject Floor\n\
             requirement A {{ when Dispatcher.send a Car the Car shall be Busy }}\n\
             requirement B {{ when arrive a Car shall be Idle }}\n\
             requirement C {{ when arrive an Car shall tow the Car }}\n\
             requirement D {{ while a Car is Busy when arrive the Car shall be a Idle }}\n\
             requirement E {{ when Dispatcher.log a Busy each Car shall be Idle }}\n\
             requirement F {{ when arrive a child Car of the Dispatcher shall be Idle }}\n\
             requirement G {{ when Dispatcher.send some Car, the Car shall be Busy }}\n\
             requirement H {{ when Dispatcher.log one Busy, each Car shall be Idle }}\n\
             requirement I {{ when Floor.call the Car shall be Idle }}\n\
             requirement J {{ when Floor.call the Car shall tow each Car }}"
        );
        let dispatch = format!(
            "{LIFTS}subject Dispatcher\nobject Car\nobject Floor\nobject Lobby\n\
             requirement A {{ while a Car is Idle when Floor.call the Dispatcher shall send a Car }}\n\
             requirement B {{ while the Car is Busy the Dispatcher shall not send a Car }}\n\
             requirement C {{ where Lobby when Floor.call the Dispatcher shall park a Lobby }}\n\
             requirement D {{ when Floor.call a Dispatcher shall refuse }}\n\
             requirement E {{ when Floor.call the Dispatcher shall send the Car }}"
        );
        let shown = |src: &str| {
            let found = checked(src);
            let at = |d: &Diagnostic| {
                (
                    d.message.clone(),
                    src[d.span.clone()].to_string(),
                    d.label.clone(),
                )
            };
            found.iter().map(at).collect::<Vec<_>>()
        };
        let row = |message: &str, at: &str, label: &str| {
            (message.to_string(), at.to_string(), label.to_string())
        };
        assert_eq!(
            shown(&car),
            [
                row(
                    "a trigger's argument is the one its action is done with, so it takes no `a`",
                    "a",
                    "write `the Car`"
                ),
                // A state response refuses `a` as it refuses `one`, and an
                // action response reads `an Car` as `one Car`.
                row(
                    "a state response sets every instance it names, so it cannot take `a`",
                    "a",
                    "write `each`, or name the bound instance"
                ),
                // Before a value, `a` is only removed.
                row(
                    "a trigger's argument is the one its action is done with, so it takes no `a`",
                    "a",
                    "remove `a`"
                ),
                row(
                    "a state response sets every instance it names, so it cannot take `a`",
                    "a",
                    "write `each`, or name the bound instance"
                ),
                // A quantifier is refused there as `a` is.
                row(
                    "a trigger's argument is the one its action is done with, so it takes no `some`",
                    "some",
                    "write `the Car`"
                ),
                row(
                    "a trigger's argument is the one its action is done with, so it takes no `one`",
                    "one",
                    "remove `one`"
                ),
                // Another car is reached with what a state response takes.
                row(
                    "`Car` would bind a second instance",
                    "Car",
                    "a requirement binds one instance; write `each Car`"
                ),
                // An action response takes `a` too.
                row(
                    "`Car` would bind a second instance",
                    "Car",
                    "a requirement binds one instance; write `a Car` or `each Car`"
                ),
            ]
        );
        // A quantifier's messages quote the `a` written for it.
        assert_eq!(
            shown(&dispatch),
            [
                row(
                    "`shall not` takes no quantifier",
                    "a",
                    "remove `a`: `shall not` rules out each `Car` it binds"
                ),
                row(
                    "`Lobby` is one object, so it takes no quantifier",
                    "a",
                    "remove `a`"
                ),
                row(
                    "`Dispatcher` is one object, so it takes no quantifier",
                    "a",
                    "write `the Dispatcher`"
                ),
                // Another car is reached with what an action response takes.
                row(
                    "`Car` would bind a second instance",
                    "Car",
                    "a requirement binds one instance; write `a Car` or `each Car`"
                ),
            ]
        );
        let door = "object Site { has users: User[]\n has door: Door }\n\
                    object Door { allowed: User[] }\nobject User { on grant() }\n\
                    subject Door\nobject User\n\
                    requirement A { when User.grant the Door shall add a User to allowed }";
        assert_eq!(
            shown(door),
            [row(
                "a membership response sets every instance it names, so it cannot take `a`",
                "a",
                "write `each`, or name the bound instance"
            )]
        );
    }

    #[test]
    fn the_names_an_instance_or_an_object_never_a_value() {
        let car = format!(
            "{LIFTS}subject Car\nobject Dispatcher\n\
             requirement A {{ when Dispatcher.send the Car the Car shall be Busy }}\n\
             requirement B {{ when Dispatcher.log the Busy each Car shall be Idle }}"
        );
        let dispatch = format!(
            "{LIFTS}subject Dispatcher\nobject Car\nobject Floor\nobject Lobby\n\
             requirement A {{ while the Car is Busy the Dispatcher shall not send the Car }}\n\
             requirement B {{ where the Lobby when Floor.call the Dispatcher shall park the Lobby }}\n\
             requirement C {{ when Floor.call the Dispatcher shall log the Idle }}"
        );
        let shown = |src: &str| {
            let found = checked(src);
            let at = |d: &Diagnostic| (d.message.clone(), d.span.start, d.label.clone());
            found.iter().map(at).collect::<Vec<_>>()
        };
        let the = |src: &str, before: &str| src.find(&format!("the {before}")).unwrap();
        let value = |name: &str, at| {
            (
                format!("`{name}` is a value, which takes no `the`"),
                at,
                "remove `the`".to_string(),
            )
        };
        assert_eq!(shown(&car), [value("Busy", the(&car, "Busy"))]);
        assert_eq!(shown(&dispatch), [value("Idle", the(&dispatch, "Idle"))]);
    }

    #[test]
    fn an_action_takes_an_object_and_may_trigger_a_requirement() {
        let file = |subject: &str, named: &str, rest: &str| {
            format!("{LIFTS}subject {subject}\n{named}{rest}")
        };
        // The lift bank's own requirements check.
        let dispatch = file(
            "Dispatcher",
            "object Car\nobject Floor\nobject Lobby\n",
            "requirement A { while some Car is Idle when Floor.call \
             the Dispatcher shall send one Car }\n\
             requirement B { while Car is Busy the Dispatcher shall not send Car }\n\
             requirement C { where Lobby when send Car the Dispatcher shall park Lobby }",
        );
        assert_eq!(brief(&dispatch), []);
        let car = file(
            "Car",
            "object Dispatcher\n",
            "requirement A { when Dispatcher.send Car the Car shall be Busy }\n\
             requirement B { when Dispatcher.log Busy each Car shall be Idle }",
        );
        assert_eq!(brief(&car), []);
        // An argument is the object the action takes, given exactly when
        // it takes one, bare in a trigger, and only a kind's takes a
        // quantifier, which `shall not` takes none of.
        let dispatch = file(
            "Dispatcher",
            "object Car\nobject Floor\nobject Lobby\n",
            "requirement A { when Dispatcher.send Floor the Dispatcher shall refuse }\n\
             requirement B { when Floor.call Car the Dispatcher shall refuse }\n\
             requirement C { when send the Dispatcher shall refuse }\n\
             requirement D { when refuse Car the Dispatcher shall log Idle }\n\
             requirement E { where Lobby when Floor.call the Dispatcher shall park some Lobby }\n\
             requirement F { while some Car is Busy the Dispatcher shall not send some Car }\n\
             requirement G { when Floor.call the Dispatcher shall send Car }\n\
             requirement H { when Floor.call the Dispatcher shall send Floor }",
        );
        assert_eq!(
            brief(&dispatch),
            [
                pair("`Floor` is not an object `send` takes", "Floor"),
                pair("`call` is an event, which takes no argument", "Car"),
                pair("`send` needs an object", "send"),
                pair("`refuse` takes no argument", "Car"),
                pair("`Lobby` is one object, so it takes no quantifier", "some"),
                pair("`shall not` takes no quantifier", "some"),
                pair("`Car` would bind a second instance", "Car"),
                pair("`Floor` is not an object `send` takes", "Floor"),
            ]
        );
        // A trigger binds one instance, and its argument and the one a
        // response's argument names must be named in the file and covered
        // by `where`.
        let car = file(
            "Car",
            "object Dispatcher\n",
            "requirement A { when Car.tow Car the Car shall be Busy }\n\
             requirement B { when Dispatcher.park Lobby the Car shall be Idle }\n\
             requirement C { when arrive the Car shall tow Car }",
        );
        assert_eq!(
            brief(&car),
            [
                pair("`tow` would bind two instances", "Car"),
                pair("`Lobby` is not named in this file", "Lobby"),
                pair(
                    "`Lobby` is optional, so this requirement needs `where Lobby`",
                    "Lobby"
                ),
            ]
        );
        // A value an action takes may not be spelled like a kind, and a
        // value that is a kind's name in another enum's tree is fine.
        let src = "enum Sort = Car | Bike\nenum Size = Floor\n\
                   object Bank { has cars: Car[]\n log(Sort)\n on call() }\n\
                   object Car {}\nobject Floor {}\n";
        assert_eq!(
            brief(src),
            [pair(
                "`Car` is a value an action takes, and also a kind",
                "Car"
            )]
        );
        // A union's objects do an action alike only when they take the
        // same object.
        let src = "union Item = A | B\nobject Drive { has items: Item[] }\n\
                   object A { on e()\n mark(A)\n tag(A) }\nobject B { mark(A)\n tag(B) }\n\
                   subject Item\n\
                   requirement R1 { when A.e the Item shall mark A }\n\
                   requirement R2 { when A.e the Item shall tag A }";
        assert_eq!(
            brief(src),
            [pair("`tag` is not an action every `Item` has", "tag")]
        );
        let dispatch = file(
            "Dispatcher",
            "",
            "requirement A { when send Car the Dispatcher shall park Lobby }",
        );
        assert_eq!(
            brief(&dispatch),
            [
                pair("`Car` is not named in this file", "Car"),
                pair("`Lobby` is not named in this file", "Lobby"),
                pair(
                    "`Lobby` is optional, so this requirement needs `where Lobby`",
                    "Lobby"
                ),
            ]
        );
    }

    #[test]
    fn a_response_is_an_action_or_a_state_of_the_subject() {
        let src = spec(
            "Thermostat",
            "requirement A { when reading the Thermostat shall show Reading }\n\
             requirement B { when reading the Thermostat shall mode }\n\
             requirement C { when reading the Thermostat shall heat Reading }\n\
             requirement D { when reading the Thermostat shall log }\n\
             requirement E { when reading the Thermostat shall log Healthy }\n\
             requirement F { when reading the Thermostat shall be Dim }",
        );
        assert_eq!(
            shown(&src, &checked(&src)),
            [
                line(
                    "`show` is not an action of `Thermostat`",
                    "show",
                    "expected an action declared in the subject's block"
                ),
                line("", "Thermostat", "the subject is defined here"),
                line(
                    "`mode` is a state group, not an action",
                    "mode",
                    "expected an action declared in the subject's block"
                ),
                line("", "mode", "defined here"),
                line("`heat` takes no argument", "Reading", "remove this"),
                line("", "heat", "defined without one here"),
                line(
                    "`log` needs a value",
                    "log",
                    "add a value of its enum after it"
                ),
                line("", "Message", "it takes this enum"),
                line(
                    "`Healthy` is not a value `log` takes",
                    "Healthy",
                    "expected a value of the action's enum"
                ),
                line("", "Message", "it takes this enum"),
                line(
                    "`Dim` is not a state of `Thermostat`",
                    "Dim",
                    "expected a value of one of the subject's state groups"
                ),
                line("", "Thermostat", "the subject is defined here"),
            ]
        );
        // An argument whose enum is not defined is flagged only there.
        let src = "object T { log(Ghost) }\nsubject T\n\
                   requirement A { when e the T shall log X }";
        assert_eq!(
            brief(src),
            [
                pair("`Ghost` is not defined", "Ghost"),
                pair("`e` is not an event of this file's subject", "e"),
            ]
        );
    }

    #[test]
    fn a_refinement_adds_kinds_below_a_value_its_enum_lists() {
        let src = "enum Health = Healthy | Faulted\n\
                   enum Health.SensorFailed = Probe | Wire\n\
                   enum Health.Faulted = SensorFailed | PowerLost\n\
                   enum Health.Ghost = X\n\
                   enum Health.Faulted = Y\n\
                   enum Health.PowerLost = Healthy\n\
                   enum Health.Loop = Back\n\
                   enum Health.Back = Loop\n\
                   enum Mode.Idle = Z\n\
                   object T { health: Health\n mode = Idle | Busy }\n\
                   object U { kind = Wire\n health: Health }\n\
                   subject T\n\
                   requirement A { while T is Probe when e the T shall be Wire }\n\
                   requirement B { when e the T shall be Y }";
        assert_eq!(
            brief(src),
            [
                pair("`Ghost` is not a value of `Health`", "Ghost"),
                pair("`Faulted` is already refined", "Faulted"),
                pair("`Healthy` is already a value of this enum", "Healthy"),
                pair("`Loop` is not a value of `Health`", "Loop"),
                pair("`Back` is not a value of `Health`", "Back"),
                pair("`Mode` is not defined", "Mode"),
                // A kind is a value of its enum's groups, however deep.
                pair(
                    "`Health` shares a value with another state group of this object",
                    "Health"
                ),
                pair("`e` is not an event of this file's subject", "e"),
                pair("`e` is not an event of this file's subject", "e"),
                // A kind of a refinement that was flagged is no value.
                pair("`Y` is not a state of `T`", "Y"),
            ]
        );
        let shown = shown(src, &checked(src));
        assert_eq!(
            shown[..5],
            [
                line(
                    "`Ghost` is not a value of `Health`",
                    "Ghost",
                    "refine a value that `enum Health` lists, or a kind below one"
                ),
                line(
                    "`Faulted` is already refined",
                    "Faulted",
                    "a value is refined in one place; add these kinds there"
                ),
                line("", "Faulted", "first refined here"),
                line(
                    "`Healthy` is already a value of this enum",
                    "Healthy",
                    "rename or remove this value"
                ),
                line("", "Healthy", "first defined here"),
            ]
        );
    }

    #[test]
    fn a_value_with_kinds_takes_a_quantifier_in_a_positive_response() {
        let src = "enum Message = Reading | Error\nenum Message.Error = SensorError | PowerError\n\
                   enum Health = Healthy | Faulted\nenum Health.Faulted = SensorFailed | PowerLost\n\
                   object T { health: Health\n mode = Idle | Busy\n log(Message)\n on e() }\n\
                   subject T\n\
                   requirement A { when e the T shall log Error }\n\
                   requirement B { when e the T shall log some Error }\n\
                   requirement C { when e the T shall log each Error }\n\
                   requirement D { when e the T shall log one Error }\n\
                   requirement E { when e the T shall be Faulted }\n\
                   requirement F { when e the T shall be some Faulted }\n\
                   requirement G { when e the T shall be each Faulted }\n\
                   requirement H { when e the T shall be one Faulted }\n\
                   requirement I { when e the T shall not log some Error }\n\
                   requirement J { when e the T shall not be Faulted }\n\
                   requirement K { when e the T shall not log Error }\n\
                   requirement L { when e the T shall log some Reading }\n\
                   requirement M { while T is Faulted when e the T shall be each Idle }\n\
                   requirement N { when e the T shall be SensorFailed }";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line(
                    "`Error` has kinds below it, so the response must say which",
                    "Error",
                    "write `some Error`, `each Error`, or `one Error`, or name one of its kinds"
                ),
                line("", "Error", "its kinds are listed here"),
                line(
                    "`Faulted` has kinds below it, so the response must say which",
                    "Faulted",
                    "write `some Faulted` to let the system choose, or name one of its kinds"
                ),
                line("", "Faulted", "its kinds are listed here"),
                line(
                    "a state holds one value at a time, so `shall be each Faulted` is never \
                     what it says",
                    "each",
                    "write `some Faulted`"
                ),
                line(
                    "a state holds one value at a time, so `shall be one Faulted` is never \
                     what it says",
                    "one",
                    "write `some Faulted`"
                ),
                line(
                    "`shall not` takes no quantifier",
                    "some",
                    "remove `some`: `shall not` rules out every kind of `Error`"
                ),
            ]
        );
    }

    #[test]
    fn where_reads_const_states_and_nothing_sets_them() {
        let src = "enum Market = EU | US\nenum Market.EU = Germany | France\n\
                   object T {\n  const market: Market\n  const tier = Gold | Free\n  \
                   mode = On | Off\n  on e()\n  x()\n}\nsubject T\n\
                   requirement A { where T is Germany and T is Gold when e the T shall x }\n\
                   requirement B { while T is EU when e the T shall x }\n\
                   requirement C { where T is On when e the T shall x }\n\
                   requirement D { when e the T shall be US }\n\
                   requirement E { when e the T shall not be Free }\n\
                   requirement F { where T is Ghost when e the T shall x }";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line(
                    "`EU` is a `const` state, so it is product configuration",
                    "EU",
                    "write `where T is EU`"
                ),
                line(
                    "`On` is a state that can change in a run, so `where` cannot read it",
                    "On",
                    "write `while T is On`; `where` reads `const` states, which a product decides"
                ),
                line(
                    "`US` is a `const` state: a product decides it, and no requirement may set it",
                    "US",
                    "remove this response, or pin the value in a product in `entail.toml`"
                ),
                line(
                    "`Free` is a `const` state: a product decides it, and no requirement may \
                     set it",
                    "Free",
                    "remove this response, or pin the value in a product in `entail.toml`"
                ),
                line(
                    "`Ghost` is not a state of `T`",
                    "Ghost",
                    "expected a value of one of its state groups"
                ),
                line("", "T", "the object is defined here"),
            ]
        );
        // A `where` state's object is read like a `while` state's: named in
        // the file, and covered by `where` when it is optional.
        let src = spec(
            "Thermostat",
            "requirement A { where Display is Lit when reading the Thermostat shall heat }",
        );
        let found = brief(&src);
        assert!(
            found.contains(&pair("`Display` is not named in this file", "Display")),
            "{found:?}"
        );
        assert!(
            found.contains(&pair(
                "`Display` is optional, so this requirement needs `where Display`",
                "Display"
            )),
            "{found:?}"
        );
    }

    #[test]
    fn a_requirement_says_where_for_each_optional_object_it_names() {
        let req = |subject: &str, objects: &str, body: &str| {
            let src = spec(subject, &format!("{objects}\nrequirement R {{ {body} }}"));
            brief(&src)
                .into_iter()
                .map(|(m, _)| m)
                .collect::<Vec<String>>()
        };
        let needs =
            |name: &str| format!("`{name}` is optional, so this requirement needs `where {name}`");
        // The subject counts as a `where`, and so does everything above it.
        assert_eq!(
            req(
                "Bulb",
                "object Display\nobject Light",
                "while Display is Lit and Light \
                 is Dim when blow the Bulb shall be Worn"
            ),
            Vec::<String>::new()
        );
        // Elsewhere each optional object needs one, said once per object.
        assert_eq!(
            req(
                "Thermostat",
                "object Light\nobject Bulb",
                "while Light is Dim and Light \
                 is Bright and Bulb is New when Bulb.blow the Thermostat shall heat"
            ),
            [needs("Light"), needs("Bulb")]
        );
        // `where Bulb` covers the Light above it, but `where Light` does not
        // cover the optional Bulb below.
        assert_eq!(
            req(
                "Thermostat",
                "object Light\nobject Bulb",
                "where Bulb while Light is Dim \
                 when Bulb.blow the Thermostat shall heat"
            ),
            Vec::<String>::new()
        );
        assert_eq!(
            req(
                "Thermostat",
                "object Light\nobject Bulb",
                "where Light while Light is Dim \
                 and Bulb is New the Thermostat shall not heat"
            ),
            [needs("Bulb")]
        );
        // A required component below an optional one goes with it.
        assert_eq!(
            req(
                "Thermostat",
                "object Light",
                "where Display while Light is Dim \
                 the Thermostat shall not heat"
            ),
            Vec::<String>::new()
        );
        // A `where` must name something optional.
        assert_eq!(
            req(
                "Display",
                "",
                "where Thermostat when press the Display shall show Error"
            ),
            ["`Thermostat` is in every product, so `where` cannot depend on it"]
        );
        // A `where` beside a subject below it adds nothing, but is allowed.
        assert_eq!(
            req("Bulb", "", "where Display when blow the Bulb shall be Worn"),
            Vec::<String>::new()
        );
        // A sibling entered just after an optional component's subtree does
        // not cover it.
        let src = "object T { has d?: D\nhas e?: E\nheat() }\nobject D { m = X }\n\
                   object E {}\nsubject T\nobject D\n\
                   requirement R { where E while D is X the T shall not heat }";
        assert_eq!(
            brief(src),
            [pair(
                "`D` is optional, so this requirement needs `where D`",
                "D"
            )]
        );
        let src = spec(
            "Thermostat",
            "object Light\n\
                       requirement R { while Light is Dim the Thermostat shall not heat }",
        );
        let d = checked(&src);
        assert_eq!(&src[d[0].span.clone()], "Light");
        assert_eq!(
            d[0].label,
            "add `where Light`, so it applies only in products with it"
        );
    }

    #[test]
    fn a_where_in_a_cycle_is_not_flagged_again() {
        let src = "object A { has b: B }\nobject B { has aa: A }\nsubject A\n\
                   requirement R { where B the A shall not x }";
        assert_eq!(
            brief(src)
                .iter()
                .map(|(m, _)| m.as_str())
                .collect::<Vec<_>>(),
            [
                "`A` is a component of itself",
                "`x` is not an action of `A`"
            ]
        );
    }

    #[test]
    fn many_failing_references_do_not_repeat_a_long_name() {
        // Each diagnostic names only text at its reference, so the total
        // grows with the input, not with references times a long name.
        let long = "L".repeat(4_000);
        let mut src = format!("enum {long} = V | W\nobject O {{ has o: P }}\n");
        for i in 0..200 {
            src.push_str(&format!(
                "object P{i} {{ aa: {long}\nb: {long}\nhas o: P }}\n"
            ));
        }
        src.push_str("object P {}\n");
        let total: usize = checked(&src)
            .iter()
            .map(|d| {
                d.message.len()
                    + d.label.len()
                    + d.related.iter().map(|r| r.label.len()).sum::<usize>()
            })
            .sum();
        assert!(
            total < src.len(),
            "{total} bytes of diagnostics for {}",
            src.len()
        );
    }

    #[test]
    fn each_reference_links_to_what_it_names() {
        let src = spec(
            "Thermostat",
            "object Display\n\
             requirement R { where Display while Display is Lit and Thermostat is Healthy \
             when Display.press the Thermostat shall log Error }\n\
             requirement S { when reading the Thermostat shall be Idle }",
        );
        let (spec, _) = entail_dsl::parse(&src);
        let file = File {
            module: None,
            definitions: &spec.definitions,
            refinements: &spec.refinements,
            requirements: &spec.requirements,
            subjects: &spec.subjects,
            named: &spec.named,
            imports: Vec::new(),
            incomplete: false,
        };
        let (found, links) = check(&[file]);
        assert_eq!(found, []);
        let mut shown: Vec<(&str, usize)> = links
            .iter()
            .map(|(_, l)| (&src[l.span.clone()], l.target.start))
            .collect();
        shown.sort_by_key(|&(_, target)| target);
        shown.dedup();
        let def = |text: &str| src.find(text).unwrap();
        let object = |name: &str| src.find(&format!("object {name} {{")).unwrap() + 7;
        let expected = [
            ("Health", def("Health")),
            ("Healthy", def("Healthy")),
            ("Message", def("Message")),
            ("Error", def("Error")),
            ("Thermostat", def("Thermostat")),
            ("Idle", def("Idle")),
            ("reading", def("reading")),
            ("log", def("log")),
            ("Display", object("Display")),
            ("press", def("press")),
            ("Light", object("Light")),
            ("Lit", def("Lit")),
            ("Bulb", object("Bulb")),
        ];
        for item in expected {
            assert!(shown.contains(&item), "{item:?} in {shown:?}");
        }
        // Every reference after the ontology links somewhere: the two
        // lines, ten names in `R`, and three in `S`.
        let in_specs = links
            .iter()
            .filter(|(_, l)| l.span.start > src.find("subject").unwrap())
            .count();
        assert_eq!(in_specs, 2 + 10 + 3);
    }
}
