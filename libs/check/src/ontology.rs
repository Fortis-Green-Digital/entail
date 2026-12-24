//! Checks the names a project defines and the names its files use.
//!
//! Definitions: duplicate names, duplicate state values, subclass cycles,
//! and a subclass that reuses a state group name or value of a class above
//! it. Names are unique across the project, so a definition in one module
//! clashes with one in another. State group names are scoped by owner
//! instead, like their values, so `Door` and `Valve` may both have a `Mode`.
//!
//! References, in definitions and requirements: each name must be defined,
//! be the kind of term its place needs, and be defined in the file itself
//! or in a module it imports directly. A `while` value must be a state of
//! its subject or of a class above it, as must a `shall be` value of its
//! system, and an action's object must be given exactly when the action
//! takes one, and be that class or a subclass.
//!
//! Every walk is iterative and every table is linear in the number of
//! definitions and references, because a long subclass chain is the easiest
//! way for an input to blow the stack or the fuzz target's memory bound. A
//! diagnostic that can repeat once per reference names only text at its own
//! reference, never a class's or owner's name from elsewhere.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use entail_dsl::{
    Action, Class, Definition, Diagnostic, Related, Requirement, Response, StateGroup, Text,
    TimingKind, Trigger,
};

use crate::Link;

/// One source as these checks see it, at the same index as the source.
pub(crate) struct File<'a> {
    /// The name imports find it by, if any.
    pub module: Option<&'a str>,
    /// Its definitions, or none if its role forbids them.
    pub definitions: &'a [Definition],
    /// Its requirements, or none if its role forbids them.
    pub requirements: &'a [Requirement],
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

/// Checks the definitions and requirements of `files`, in order. Returns
/// each diagnostic, and a link from each name that names a definition, with
/// the index of the source it belongs in.
pub(crate) fn check(files: &[File]) -> (Vec<Found>, Vec<Linked>) {
    let mut diagnostics = Vec::new();
    // The first definition of each name. Later ones are duplicates, and the
    // checks below skip them so one mistake gives one diagnostic.
    let mut defined: BTreeMap<&str, Placed> = BTreeMap::new();
    // State groups, by owner and name, apart from every other name.
    let mut groups: BTreeMap<(&str, &str), Placed> = BTreeMap::new();
    // The first group of each name, only so a reference to it as another
    // kind of term can say what it is.
    let mut group_names: BTreeMap<&str, Placed> = BTreeMap::new();
    let mut firsts = Vec::new();
    // Groups that repeat an owner's group name. They are flagged here, and
    // the walk only lends their values to `while` conditions.
    let mut repeats = Vec::new();
    for (source, file) in files.iter().enumerate() {
        for definition in file.definitions {
            let name = definition.name();
            if let Definition::State(group) = definition {
                let key = (group.owner.text.as_str(), name.text.as_str());
                if let Some(&(at, first)) = groups.get(&key) {
                    // Names only the group, never its owner, so many repeats
                    // under a long owner name keep memory linear.
                    let diagnostic = Diagnostic {
                        message: format!("`{}` is already a state group of this owner", name.text),
                        label: "rename or remove this definition".to_string(),
                        span: name.span.clone(),
                        related: vec![related(at, first.name(), "first defined here")],
                    };
                    diagnostics.push((source, diagnostic));
                    repeats.push((source, group));
                    continue;
                }
                groups.insert(key, (source, definition));
                group_names
                    .entry(&name.text)
                    .or_insert((source, definition));
                firsts.push((source, definition));
                continue;
            }
            if let Some(&(at, first)) = defined.get(name.text.as_str()) {
                let message = format!(
                    "`{}` is already defined as {}",
                    name.text,
                    with_article(first.kind())
                );
                diagnostics.push((
                    source,
                    Diagnostic {
                        message,
                        label: "rename or remove this definition".to_string(),
                        span: name.span.clone(),
                        related: vec![related(at, first.name(), "first defined here")],
                    },
                ));
                continue;
            }
            defined.insert(&name.text, (source, definition));
            firsts.push((source, definition));
        }
    }
    // The first state value of each name, only so a reference to it as
    // another kind of term can say what it is.
    let mut value_names: BTreeMap<&str, (usize, &Text)> = BTreeMap::new();
    for &(source, definition) in &firsts {
        if let Definition::State(group) = definition {
            for value in &group.values {
                value_names.entry(&value.text).or_insert((source, value));
            }
        }
    }
    let mut names = Names {
        files,
        defined,
        group_names,
        value_names,
        told: BTreeMap::new(),
        found: diagnostics,
        links: Vec::new(),
    };
    for &(source, definition) in &firsts {
        let (reference, label) = match definition {
            Definition::Class(Class {
                superclass: Some(superclass),
                ..
            }) => (superclass, "a superclass must be a class"),
            Definition::Action(action) => match &action.object {
                Some(object) => (object, "an action's object must be a class"),
                None => continue,
            },
            Definition::State(group) => (&group.owner, "a state group's owner must be a class"),
            _ => continue,
        };
        names.resolve(source, reference, "class", label);
    }
    names.found.extend(duplicate_values(&firsts));
    let forest = Forest::of(&firsts);
    names.found.extend(subclass_cycles(&forest));
    let mut queries = Queries {
        states: Vec::new(),
        objects: Vec::new(),
    };
    for (source, file) in files.iter().enumerate() {
        for requirement in file.requirements {
            names.requirement(source, requirement, &forest, &mut queries);
        }
    }
    let (enter, leave) = names.walk(&forest, &firsts, &repeats, &queries.states);
    for query in &queries.objects {
        names.subclass(query, &enter, &leave);
    }
    (names.found, names.links)
}

/// "a class", "an action", and so on.
fn with_article(kind: &str) -> String {
    let article = if kind.starts_with(['a', 'e']) {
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

/// The project's names, what each file can see, and the diagnostics found.
struct Names<'a> {
    files: &'a [File<'a>],
    defined: BTreeMap<&'a str, Placed<'a>>,
    group_names: BTreeMap<&'a str, Placed<'a>>,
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

/// What [`Names::walk`] and [`Names::subclass`] check after the references.
struct Queries<'a> {
    /// Each state named of a class, by a `while` condition or a `shall
    /// be` response.
    states: Vec<StateQuery<'a>>,
    /// Each object that must be a given class or a subclass.
    objects: Vec<ObjectQuery<'a>>,
}

/// A state value named of a class, which must be a state of that class or
/// of one above it.
#[derive(Clone, Copy)]
struct StateQuery<'a> {
    /// The class's index in the forest.
    class: usize,
    file: usize,
    subject: &'a Text,
    /// Whether it is a `shall be` or `shall not be` response, which is the
    /// system's to meet, rather than a `while` condition.
    response: bool,
    value: &'a Text,
}

/// A requirement's object, which must be the class its action takes or a
/// subclass of it.
struct ObjectQuery<'a> {
    file: usize,
    /// The object, and its class's index in the forest.
    object: (&'a Text, usize),
    /// The requirement's action.
    action: &'a Text,
    /// Where the action's definition names the class it takes, and that
    /// class's index in the forest.
    takes: (usize, &'a Text, usize),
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
        kind: &str,
        label: &str,
    ) -> Option<Placed<'a>> {
        let name = &reference.text;
        let found = self
            .defined
            .get(name.as_str())
            .or_else(|| self.group_names.get(name.as_str()))
            .copied();
        let Some((source, definition)) = found else {
            // Names only the kind, never the value's owner, so many such
            // references keep memory linear.
            if let Some(&(source, value)) = self.value_names.get(name.as_str()) {
                self.link(file, reference, source, value);
                let message = format!("`{name}` is a state value, not {}", with_article(kind));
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
        if definition.kind() != kind {
            let message = format!(
                "`{name}` is {}, not {}",
                with_article(definition.kind()),
                with_article(kind)
            );
            let defined_here = vec![related(source, definition.name(), "defined here")];
            self.found
                .push((file, at(reference, message, label, defined_here)));
            return None;
        }
        self.imported(file, reference, source, definition.name());
        Some((source, definition))
    }

    /// The class `reference` in `file` names, as its index in `forest`, if
    /// it is one, flagging it, labeled `label`, if it is not.
    fn class(
        &mut self,
        file: usize,
        reference: &Text,
        label: &str,
        forest: &Forest,
    ) -> Option<usize> {
        let (_, definition) = self.resolve(file, reference, "class", label)?;
        forest.index.get(definition.name().text.as_str()).copied()
    }

    /// Checks every term `requirement`, in `file`, names, and adds what
    /// needs the class forest to `queries`.
    fn requirement(
        &mut self,
        file: usize,
        requirement: &'a Requirement,
        forest: &Forest,
        queries: &mut Queries<'a>,
    ) {
        for feature in &requirement.features {
            self.resolve(file, feature, "feature", "expected a feature");
        }
        for condition in &requirement.states {
            let label = "a state's subject must be a class";
            let subject = &condition.subject;
            if let Some(class) = self.class(file, subject, label, forest) {
                let value = &condition.value;
                queries.states.push(StateQuery {
                    class,
                    file,
                    subject,
                    response: false,
                    value,
                });
            }
        }
        if let Some(Trigger::When(event) | Trigger::If(event)) = &requirement.trigger {
            self.resolve(file, event, "event", "expected an event");
        }
        let system = &requirement.system;
        let class = self.class(file, system, "the system must be a class", forest);
        let timing = requirement.timing.as_ref().map(|t| &t.kind);
        if let Some(TimingKind::Before(event) | TimingKind::Until(event)) = timing {
            self.resolve(file, event, "event", "expected an event");
        }
        let (action, object) = match &requirement.response {
            Response::Action { action, object } => (action, object),
            Response::State(value) => {
                if let Some(class) = class {
                    queries.states.push(StateQuery {
                        class,
                        file,
                        subject: system,
                        response: true,
                        value,
                    });
                }
                return;
            }
        };
        let takes = match self.resolve(file, action, "action", "expected an action") {
            Some((source, Definition::Action(definition))) => Some((source, definition)),
            _ => None,
        };
        match (takes, object) {
            (
                Some((
                    source,
                    Action {
                        object: None, name, ..
                    },
                )),
                Some(object),
            ) => {
                let message = format!("`{}` takes no object", action.text);
                let defined_here = vec![related(source, name, "defined without an object here")];
                let found = at(object, message, "remove this object", defined_here);
                self.found.push((file, found));
            }
            (
                Some((
                    source,
                    Action {
                        object: Some(class),
                        ..
                    },
                )),
                None,
            ) => {
                let message = format!("`{}` needs an object", action.text);
                let label = "add the object it acts on after it";
                let takes_this = vec![related(source, class, "it takes this class")];
                self.found
                    .push((file, at(action, message, label, takes_this)));
            }
            (takes, Some(object)) => {
                let label = "an action's object must be a class";
                let Some(found) = self.class(file, object, label, forest) else {
                    return;
                };
                let Some((
                    source,
                    Action {
                        object: Some(class),
                        ..
                    },
                )) = takes
                else {
                    return;
                };
                if let Some(&taken) = forest.index.get(class.text.as_str()) {
                    queries.objects.push(ObjectQuery {
                        file,
                        object: (object, found),
                        action,
                        takes: (source, class, taken),
                    });
                }
            }
            _ => {}
        }
    }

    /// Flags the object of `query` unless it is the class its action takes
    /// or a subclass, given when [`Names::walk`] entered and left each
    /// class. A class it never entered is in or below a subclass cycle,
    /// which is flagged already, so it is not checked.
    fn subclass(&mut self, query: &ObjectQuery, enter: &[usize], leave: &[usize]) {
        let (object, class) = query.object;
        let (source, takes, taken) = query.takes;
        if enter[class] == UNSEEN || enter[taken] == UNSEEN {
            return;
        }
        if enter[taken] <= enter[class] && enter[class] < leave[taken] {
            return;
        }
        let message = format!(
            "`{}` is not the class `{}` takes, or a subclass of it",
            object.text, query.action.text
        );
        let label = "expected the action's class or a subclass";
        let takes_this = vec![related(source, takes, "the action takes this class")];
        self.found
            .push((query.file, at(object, message, label, takes_this)));
    }

    /// Walks down from each class with no superclass, keeping in scope the
    /// state group names and values of the classes above, so each class's
    /// groups are checked against them and each `while` condition in
    /// `states` finds its value. Returns when each class was entered, and
    /// when it was left, counting classes entered, so a class is below
    /// another exactly when it was entered while the other was being
    /// walked. A class in or below a subclass cycle is never entered.
    fn walk(
        &mut self,
        forest: &Forest,
        firsts: &[Placed<'a>],
        repeats: &[(usize, &'a StateGroup)],
        states: &[StateQuery<'a>],
    ) -> (Vec<usize>, Vec<usize>) {
        let n = forest.classes.len();
        let mut children = vec![Vec::new(); n];
        for (class, parent) in forest.parents.iter().enumerate() {
            if let Some((parent, _)) = parent {
                children[*parent].push(class);
            }
        }
        // Each class's state groups, and whether each is checked: a
        // repeated group is flagged already, and only lends its values.
        let mut owned: Vec<Vec<Owned>> = vec![Vec::new(); n];
        let groups = firsts
            .iter()
            .filter_map(|&(source, definition)| match definition {
                Definition::State(group) => Some((source, group, true)),
                _ => None,
            });
        let repeated = repeats
            .iter()
            .map(|&(source, group)| (source, group, false));
        for (source, group, checked) in groups.chain(repeated) {
            if let Some(&owner) = forest.index.get(group.owner.text.as_str()) {
                owned[owner].push((source, group, checked));
            }
        }
        let mut asked: Vec<Vec<StateQuery>> = vec![Vec::new(); n];
        for &query in states {
            asked[query.class].push(query);
        }
        let mut scope = Scope {
            groups: BTreeMap::new(),
            values: BTreeMap::new(),
            added: Vec::new(),
        };
        let mut enter = vec![UNSEEN; n];
        let mut leave = vec![UNSEEN; n];
        let mut entered = 0;
        // Each class being walked, with the children it has yet to enter
        // and how much it had added to scope before it. Each class is
        // entered at most once, so no mutant of the conditions below can
        // grow this forever.
        let mut stack = Vec::new();
        for root in 0..n {
            if forest.parents[root].is_some() || enter[root] != UNSEEN {
                continue;
            }
            let mut next = Some(root);
            loop {
                if let Some(class) = next.take() {
                    enter[class] = entered;
                    entered += 1;
                    let before = scope.added.len();
                    self.found.extend(scope.enter(&owned[class]));
                    for query in &asked[class] {
                        self.state(query, &scope, forest);
                    }
                    stack.push((class, children[class].iter(), before));
                }
                let Some((class, rest, before)) = stack.last_mut() else {
                    break;
                };
                if let Some(&child) = rest.next() {
                    if enter[child] == UNSEEN {
                        next = Some(child);
                    }
                    continue;
                }
                leave[*class] = entered;
                scope.leave(*before);
                stack.pop();
            }
        }
        (enter, leave)
    }

    /// Flags `query`'s value unless it is in `scope`, which holds the
    /// states of its class and the classes above.
    fn state(&mut self, query: &StateQuery, scope: &Scope, forest: &Forest) {
        let StateQuery {
            class,
            file,
            subject,
            response,
            value,
        } = *query;
        if let Some(&(source, defined, group)) = scope.values.get(value.text.as_str()) {
            self.link(file, value, source, defined);
            self.imported(file, value, source, defined);
            // A response is the system's to meet, and the environment sets
            // an input group.
            if group.input && response {
                let message = format!(
                    "`{}` is an input state, which the system cannot set",
                    value.text
                );
                let label = "use it in a `while` condition, or remove `input` from its group";
                let marked = vec![related(source, &group.name, "marked `input` here")];
                self.found.push((file, at(value, message, label, marked)));
            }
            return;
        }
        // The value may be in a module no import finds, which is flagged.
        if self.files[file].incomplete {
            return;
        }
        let message = format!("`{}` is not a state of `{}`", value.text, subject.text);
        let role = if response { "system" } else { "subject" };
        let label = format!("expected a state of the {role} or of a class above it");
        let (source, subject) = forest.classes[class];
        let here = format!("the {role} is defined here");
        let defined_here = vec![related(source, &subject.name, &here)];
        self.found
            .push((file, at(value, message, &label, defined_here)));
    }
}

/// A class's state group, its source, and whether it is checked.
type Owned<'a> = (usize, &'a StateGroup, bool);

/// Marks a class [`Names::walk`] has not entered.
const UNSEEN: usize = usize::MAX;

/// The state group names and values of the classes on the walk, each with
/// its source and where it is defined.
struct Scope<'a> {
    groups: BTreeMap<&'a str, (usize, &'a Text)>,
    /// Each value's group too, for whether it is an input.
    values: BTreeMap<&'a str, (usize, &'a Text, &'a StateGroup)>,
    /// Each name added, as whether it is a group's, and the name, so
    /// leaving a class can take its names out again.
    added: Vec<(bool, &'a str)>,
}

impl<'a> Scope<'a> {
    /// Flags each of `groups`, the groups of a class being entered, whose
    /// name or value a class above already has, then adds them. A group
    /// whose name is flagged, or that is not checked, has its values added
    /// unchecked, so one mistake gives one diagnostic and a `while` can
    /// still find them.
    fn enter(&mut self, groups: &[Owned<'a>]) -> Vec<Found> {
        let mut diagnostics = Vec::new();
        let mut fresh = Vec::new();
        // This class's values so far. `duplicate_values` flags a repeat
        // among them, so it is not flagged again here.
        let mut own = BTreeSet::new();
        for &(source, group, checked) in groups {
            let name = &group.name;
            if !checked {
                fresh.push((source, group));
                continue;
            }
            if let Some(&(at_source, first)) = self.groups.get(name.text.as_str()) {
                let message = format!("`{}` is already a state group of a superclass", name.text);
                let label = "rename this group, or use the superclass's";
                let first_here = vec![related(at_source, first, "first defined here")];
                diagnostics.push((source, at(name, message, label, first_here)));
                own.extend(group.values.iter().map(|v| v.text.as_str()));
                fresh.push((source, group));
                continue;
            }
            for value in &group.values {
                if !own.insert(value.text.as_str()) {
                    continue;
                }
                let Some(&(at_source, first, _)) = self.values.get(value.text.as_str()) else {
                    continue;
                };
                let message = format!("`{}` is already a state of a superclass", value.text);
                let label = "a value must be unique among its owner's and superclasses' states";
                let first_here = vec![related(at_source, first, "first defined here")];
                diagnostics.push((source, at(value, message, label, first_here)));
            }
            fresh.push((source, group));
        }
        // Added only now, so this class's values are checked only against
        // the classes above.
        // A group added unchecked always finds its name here already: a
        // class above has it, or this class's first group of that name.
        for (source, group) in fresh {
            if !self.groups.contains_key(group.name.text.as_str()) {
                self.groups.insert(&group.name.text, (source, &group.name));
                self.added.push((true, &group.name.text));
            }
            for value in &group.values {
                if !self.values.contains_key(value.text.as_str()) {
                    self.values.insert(&value.text, (source, value, group));
                    self.added.push((false, &value.text));
                }
            }
        }
        diagnostics
    }

    /// Takes out every name added since `added` held `before` names.
    fn leave(&mut self, before: usize) {
        for (group, name) in self.added.drain(before..) {
            if group {
                self.groups.remove(name);
            } else {
                self.values.remove(name);
            }
        }
    }
}

/// Flags a state value that an earlier group of the same owner, or the
/// same group, already has. Values are scoped by owner, so two owners may
/// share one.
fn duplicate_values(firsts: &[Placed]) -> Vec<Found> {
    let mut diagnostics = Vec::new();
    let mut seen: BTreeMap<(&str, &str), (usize, &Text)> = BTreeMap::new();
    for &(source, definition) in firsts {
        let Definition::State(group) = definition else {
            continue;
        };
        let owner = group.owner.text.as_str();
        // Each diagnostic names only the value at its own span, never the
        // owner or group, so many repeats of a value cannot multiply a long
        // name: memory stays linear in the input.
        for value in &group.values {
            let Some(&(at_source, earlier)) = seen.get(&(owner, value.text.as_str())) else {
                seen.insert((owner, &value.text), (source, value));
                continue;
            };
            let diagnostic = Diagnostic {
                message: format!("`{}` is already a state of this owner", value.text),
                label: "a value must be unique among its owner's state groups".to_string(),
                span: value.span.clone(),
                related: vec![related(at_source, earlier, "first defined here")],
            };
            diagnostics.push((source, diagnostic));
        }
    }
    diagnostics
}

/// A class and the index of the source it is in.
type PlacedClass<'a> = (usize, &'a Class);

/// The project's classes, first definitions only, and their superclasses.
struct Forest<'a> {
    classes: Vec<PlacedClass<'a>>,
    /// Each class's index in `classes`, by name.
    index: BTreeMap<&'a str, usize>,
    /// Each class's superclass, as its index and the text that names it,
    /// if that names a class.
    parents: Vec<Option<(usize, &'a Text)>>,
}

impl<'a> Forest<'a> {
    /// The classes among `firsts`.
    fn of(firsts: &[Placed<'a>]) -> Forest<'a> {
        let classes: Vec<PlacedClass> = firsts
            .iter()
            .filter_map(|&(source, definition)| match definition {
                Definition::Class(class) => Some((source, class)),
                _ => None,
            })
            .collect();
        let index: BTreeMap<&str, usize> = classes
            .iter()
            .enumerate()
            .map(|(i, (_, class))| (class.name.text.as_str(), i))
            .collect();
        let parents = classes
            .iter()
            .map(|(_, class)| {
                let reference = class.superclass.as_ref()?;
                Some((*index.get(reference.text.as_str())?, reference))
            })
            .collect();
        Forest {
            classes,
            index,
            parents,
        }
    }
}

/// Where a walk up the superclasses has been.
#[derive(Clone, Copy, PartialEq)]
enum Visit {
    Not,
    /// On the walk now under way.
    OnPath,
    Done,
}

/// Flags each subclass cycle once, at the superclass of its class that
/// comes first in the sources. Each class has at most one superclass, so
/// every class is walked once, and the walk keeps one path.
fn subclass_cycles(forest: &Forest) -> Vec<Found> {
    let classes = &forest.classes;
    let parents = &forest.parents;
    let next = |i: usize| parents[i].map(|(parent, _)| parent);
    let mut visit = vec![Visit::Not; classes.len()];
    let mut path = Vec::new();
    let mut diagnostics = Vec::new();
    for start in 0..classes.len() {
        let mut at = Some(start);
        while let Some(i) = at {
            match visit[i] {
                Visit::Done => break,
                Visit::OnPath => {
                    // The walk has come back to `i`, so the path from `i`
                    // on is a cycle.
                    let from = path.iter().rposition(|&p| p == i).unwrap_or(0);
                    diagnostics.extend(cycle_diagnostic(classes, parents, &path[from..]));
                    break;
                }
                Visit::Not => {
                    visit[i] = Visit::OnPath;
                    path.push(i);
                    at = next(i);
                }
            }
        }
        for i in path.drain(..) {
            visit[i] = Visit::Done;
        }
    }
    diagnostics
}

/// The diagnostic for `cycle`, the indices of classes that each have the
/// next as superclass, at the superclass of the class that comes first in
/// the sources, with a related label at each other superclass.
fn cycle_diagnostic(
    classes: &[PlacedClass],
    parents: &[Option<(usize, &Text)>],
    cycle: &[usize],
) -> Option<Found> {
    // Indices follow the sources, so the smallest came first.
    let start = (0..cycle.len()).min_by_key(|&k| cycle[k])?;
    let mut steps = cycle[start..]
        .iter()
        .chain(&cycle[..start])
        .map(|&i| Some((classes[i].0, &classes[i].1.name.text, parents[i]?.1)));
    let (source, name, reference) = steps.next()??;
    let related_labels: Vec<Related> = steps
        .flatten()
        .map(|(at_source, class, parent)| {
            let label = format!("`{class}` is a subclass of `{}`", parent.text);
            related(at_source, parent, &label)
        })
        .collect();
    let (message, label) = if related_labels.is_empty() {
        (
            format!("`{name}` is its own superclass"),
            "a class cannot be its own superclass".to_string(),
        )
    } else {
        (
            format!("`{name}` is a subclass of itself"),
            format!("this superclass leads back to `{name}`"),
        )
    };
    let diagnostic = Diagnostic {
        message,
        label,
        span: reference.span.clone(),
        related: related_labels,
    };
    Some((source, diagnostic))
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;
    use entail_dsl::Spec;

    /// Checks one file's definitions, as source 0.
    fn one_file(spec: &Spec) -> Vec<Diagnostic> {
        let file = File {
            module: None,
            definitions: &spec.definitions,
            requirements: &spec.requirements,
            imports: Vec::new(),
            incomplete: false,
        };
        let (found, _) = check(&[file]);
        assert!(found.iter().all(|&(source, _)| source == 0), "{found:?}");
        found.into_iter().map(|(_, d)| d).collect()
    }

    fn checked(src: &str) -> Vec<Diagnostic> {
        let (spec, parsed) = entail_dsl::parse(src);
        assert_eq!(parsed, [], "{src:?}");
        let mut diagnostics = one_file(&spec);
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

    #[test]
    fn the_plan_example_has_no_problems() {
        let src = "class Device\nclass Thermostat : Device \"note\"\nclass Reading\n\
                   state Mode of Thermostat = Idle | Heating\n\
                   state Power of Thermostat = On | Off\nstate Power2 of Reading = On | Idle\n\
                   event E\nfeature F\naction log(Reading)\naction shut-down";
        assert_eq!(checked(src), []);
    }

    #[test]
    fn every_kind_but_state_groups_shares_one_namespace() {
        let src = "class X\naction X\nstate X of X = A\nevent X\nfeature X\nevent Y\nclass Y";
        let at: Vec<usize> = src.match_indices('X').map(|(i, _)| i).collect();
        let diagnostics = checked(src);
        let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        // The state group `X` is scoped by its owner, so it clashes with
        // nothing, and its owner `X` is a class.
        assert_eq!(starts, [at[1], at[4], at[5], src.rfind('Y').unwrap()]);
        for d in &diagnostics[..3] {
            assert_eq!(d.message, "`X` is already defined as a class");
            assert_eq!(d.related[0].span.start, at[0]);
        }
        assert_eq!(
            shown(src, &diagnostics[3..]),
            [
                line(
                    "`Y` is already defined as an event",
                    "Y",
                    "rename or remove this definition"
                ),
                line("", "Y", "first defined here"),
            ]
        );
    }

    #[test]
    fn names_the_kind_of_the_first_definition() {
        for (src, kind) in [
            ("action a\nclass a", "an action"),
            ("feature a\nclass a", "a feature"),
        ] {
            let diagnostics = checked(src);
            let message = format!("`a` is already defined as {kind}");
            assert_eq!(diagnostics.last().unwrap().message, message, "{src:?}");
        }
    }

    #[test]
    fn superclasses_owners_and_objects_must_be_classes() {
        let src = "event E\nclass A : Ghost\nclass B : E\nstate S of Nobody = V\n\
                   state T of E = V\naction a(None)\naction b(E)\naction c(A)\nstate U of A = V";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line(
                    "`Ghost` is not defined",
                    "Ghost",
                    "a superclass must be a class"
                ),
                line(
                    "`E` is an event, not a class",
                    "E",
                    "a superclass must be a class"
                ),
                line("", "E", "defined here"),
                line(
                    "`Nobody` is not defined",
                    "Nobody",
                    "a state group's owner must be a class"
                ),
                line(
                    "`E` is an event, not a class",
                    "E",
                    "a state group's owner must be a class"
                ),
                line("", "E", "defined here"),
                line(
                    "`None` is not defined",
                    "None",
                    "an action's object must be a class"
                ),
                line(
                    "`E` is an event, not a class",
                    "E",
                    "an action's object must be a class"
                ),
                line("", "E", "defined here"),
            ]
        );
    }

    #[test]
    fn a_value_is_unique_among_its_owners_groups() {
        let src = "class T\nclass U\nstate M of T = Idle | On | Idle\n\
                   state P of T = On | Off\nstate Q of U = On | Off";
        let diagnostics = checked(src);
        let label = "a value must be unique among its owner's state groups";
        assert_eq!(
            shown(src, &diagnostics),
            [
                line("`Idle` is already a state of this owner", "Idle", label),
                line("", "Idle", "first defined here"),
                line("`On` is already a state of this owner", "On", label),
                line("", "On", "first defined here"),
            ]
        );
        let idle = src.find("Idle").unwrap();
        assert_eq!(diagnostics[0].related[0].span.start, idle);
        assert_eq!(diagnostics[0].span.start, src.rfind("Idle").unwrap());
        assert_eq!(diagnostics[1].span.start, src.find("On | Off").unwrap());
    }

    #[test]
    fn repeated_values_do_not_repeat_a_long_owner_or_group_name() {
        // Each `| A` costs 4 bytes, so a diagnostic that copied the owner's
        // or group's name per repeat would grow with n * n.
        let n = 2000;
        let long = "O".repeat(n);
        let src = format!(
            "class {long}\nstate G{long} of {long} = A{}",
            " | A".repeat(n)
        );
        let diagnostics = checked(&src);
        assert_eq!(diagnostics.len(), n);
        let text: usize = diagnostics
            .iter()
            .map(|d| {
                let related: usize = d.related.iter().map(|r| r.label.len()).sum();
                d.message.len() + d.label.len() + related
            })
            .sum();
        assert!(
            text <= 64 * src.len(),
            "{text} bytes of text for {} of input",
            src.len()
        );
    }

    #[test]
    fn a_duplicate_definition_gets_no_other_diagnostic() {
        for src in [
            "class B\nclass B : Ghost",
            "event A\nclass A : A",
            "class C\naction a\naction a(Ghost)",
        ] {
            let messages: Vec<String> = checked(src).into_iter().map(|d| d.message).collect();
            let [message] = messages.as_slice() else {
                panic!("{src:?}: {messages:?}");
            };
            assert!(
                message.contains("is already defined as"),
                "{src:?}: {message}"
            );
        }
    }

    #[test]
    fn a_duplicate_group_reports_only_its_name() {
        let src = "class T\nstate M of T = A\nstate M of T = A";
        let diagnostics = checked(src);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(
            diagnostics[0].message,
            "`M` is already a state group of this owner"
        );
        assert_eq!(diagnostics[0].span.start, src.rfind('M').unwrap());
        assert_eq!(diagnostics[0].related[0].span.start, src.find('M').unwrap());
    }

    #[test]
    fn state_group_names_are_scoped_by_owner() {
        // Two owners may each have a `Mode`, and a group may share a name
        // with a class, because group names live under their owner.
        let src = "class Door\nclass Valve\nclass Mode\n\
                   state Mode of Door = Open | Shut\nstate Mode of Valve = Open | Shut";
        assert_eq!(checked(src), []);
        // A group's name is not a class, and the message says what it is,
        // pointing at the first group of that name.
        let src = "class Door\nclass Valve\nstate Mode of Door = Open\n\
                   state Mode of Valve = Shut\naction set(Mode)";
        let diagnostics = checked(src);
        let [d] = diagnostics.as_slice() else {
            panic!("{diagnostics:?}");
        };
        assert_eq!(d.message, "`Mode` is a state group, not a class");
        assert_eq!(d.span.start, src.rfind("Mode").unwrap());
        assert_eq!(d.related[0].span.start, src.find("Mode").unwrap());
    }

    #[test]
    fn reports_a_class_that_is_its_own_superclass() {
        let src = "class A : A";
        assert_eq!(
            shown(src, &checked(src)),
            [line(
                "`A` is its own superclass",
                "A",
                "a class cannot be its own superclass"
            )]
        );
        assert_eq!(checked(src)[0].span, 10..11);
    }

    #[test]
    fn reports_a_cycle_once_at_its_first_class() {
        // The walk from X enters the cycle at B, but A comes first.
        let src = "class X : B\nclass A : C\nclass B : A\nclass C : B\nclass D : X";
        let diagnostics = checked(src);
        assert_eq!(
            shown(src, &diagnostics),
            [
                line(
                    "`A` is a subclass of itself",
                    "C",
                    "this superclass leads back to `A`"
                ),
                line("", "B", "`C` is a subclass of `B`"),
                line("", "A", "`B` is a subclass of `A`"),
            ]
        );
        assert_eq!(diagnostics[0].span.start, src.find("A : C").unwrap() + 4);
        assert_eq!(
            diagnostics[0].related[0].span.start,
            src.find("C : B").unwrap() + 4
        );
        assert_eq!(
            diagnostics[0].related[1].span.start,
            src.find("B : A").unwrap() + 4
        );
    }

    #[test]
    fn reports_each_of_two_cycles_and_no_chain_into_them() {
        let src = "class A : B\nclass B : A\nclass C : C\nclass D : A\nclass E : D\nclass F : E";
        let messages: Vec<String> = checked(src).into_iter().map(|d| d.message).collect();
        assert_eq!(
            messages,
            ["`A` is a subclass of itself", "`C` is its own superclass"]
        );
    }

    #[test]
    fn a_tree_or_a_chain_to_an_unknown_class_is_no_cycle() {
        let src =
            "class R\nclass A : R\nclass B : A\nclass C : A\nclass D : B\nclass E : Z\nclass F : E";
        let messages: Vec<String> = checked(src).into_iter().map(|d| d.message).collect();
        assert_eq!(messages, ["`Z` is not defined"]);
    }

    #[test]
    fn only_the_first_definition_of_a_class_has_a_superclass() {
        // The second B, a duplicate, would close a cycle.
        let src = "class A : B\nclass B\nclass B : A";
        let messages: Vec<String> = checked(src).into_iter().map(|d| d.message).collect();
        assert_eq!(messages, ["`B` is already defined as a class"]);
    }

    #[test]
    fn walks_a_deep_chain_and_cycle_without_recursion() {
        // A recursive walk would overflow the test thread's stack here.
        let depth = 100_000;
        // The first walk starts at the deep end and runs the whole chain.
        let mut src = format!("class Y : C{}\n", depth - 1);
        for i in (1..depth).rev() {
            src.push_str(&format!("class C{i} : C{}\n", i - 1));
        }
        src.push_str("class C0 : X\nclass X : C0\n");
        let (spec, _) = entail_dsl::parse(&src);
        let diagnostics = one_file(&spec);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].message, "`C0` is a subclass of itself");
    }

    /// The ontology the requirement tests below use.
    const TERMS: &str = "class Device\nclass Thermostat : Device\nclass Probe : Thermostat\n\
                         class Reading\nclass Fast : Reading\nclass Error\n\
                         state Health of Device = Healthy | Faulted\n\
                         state Mode of Thermostat = Idle | Heating\nstate Tip of Probe = Hot\n\
                         event Arrives\nfeature Display\n\
                         action log(Reading)\naction shut-down\n";

    /// The diagnostics for `reqs` after [`TERMS`], each as its message and
    /// the text at its span.
    fn terms(reqs: &str) -> Vec<(String, String)> {
        let src = format!("{TERMS}{reqs}");
        checked(&src)
            .into_iter()
            .map(|d| (d.message, src[d.span].to_string()))
            .collect()
    }

    fn pair(message: &str, at: &str) -> (String, String) {
        (message.to_string(), at.to_string())
    }

    #[test]
    fn every_ears_pattern_with_good_terms_has_no_problems() {
        let reqs = "req A { the Thermostat shall log Reading every 1 s }\n\
                    req B { when Arrives the Probe shall log Fast \"note\" }\n\
                    req C { while the Probe is Hot and Probe is Heating and Probe is Faulted \
                            the Device shall shut-down every 1 s }\n\
                    req D { if Arrives then the Thermostat shall shut-down }\n\
                    req E { where Display while Device is Healthy when Arrives \
                            the Thermostat shall log Reading }";
        assert_eq!(terms(reqs), []);
    }

    #[test]
    fn each_place_needs_its_kind_of_term() {
        let reqs = "req A { where Device while Mode is Idle when Display \
                            the Arrives shall Reading Error }\n\
                    req B { if Thermostat then the Ghost shall log Display }\n\
                    req C { the Thermostat shall Nothing Error every 1 s }";
        assert_eq!(
            terms(reqs),
            [
                pair("`Device` is a class, not a feature", "Device"),
                pair("`Mode` is a state group, not a class", "Mode"),
                pair("`Display` is a feature, not an event", "Display"),
                pair("`Arrives` is an event, not a class", "Arrives"),
                pair("`Reading` is a class, not an action", "Reading"),
                pair("`Thermostat` is a class, not an event", "Thermostat"),
                pair("`Ghost` is not defined", "Ghost"),
                pair("`Display` is a feature, not a class", "Display"),
                pair("`Nothing` is not defined", "Nothing"),
            ]
        );
        // The action is wrong, so its object is only checked as a class.
        let src = format!("{TERMS}req A {{ the Device shall Reading Error every 1 s }}");
        let diagnostics = checked(&src);
        assert_eq!(diagnostics[0].label, "expected an action");
        assert_eq!(&src[diagnostics[0].related[0].span.clone()], "Reading");
        assert_eq!(diagnostics[0].related[0].label, "defined here");
        assert_eq!(
            diagnostics[0].related[0].span.start,
            src.find("Reading").unwrap()
        );
        assert_eq!(diagnostics.len(), 1);
    }

    #[test]
    fn a_state_response_is_its_systems_and_a_timing_names_an_event() {
        let reqs = "req A { when Arrives the Probe shall be Faulted within 1 s }\n\
                    req B { the Probe shall be Hot until Arrives }\n\
                    req C { the Device shall be Heating }\n\
                    req D { when Arrives the Thermostat shall be Hot before Reading }\n\
                    req E { the Thermostat shall log Reading before Ghost }\n\
                    req F { the Thermostat shall not be Idle }\n\
                    req G { the Thermostat shall be Idle until Display }\n\
                    req H { the Arrives shall be Idle }";
        assert_eq!(
            terms(reqs),
            [
                pair("`Heating` is not a state of `Device`", "Heating"),
                pair("`Hot` is not a state of `Thermostat`", "Hot"),
                pair("`Reading` is a class, not an event", "Reading"),
                pair("`Ghost` is not defined", "Ghost"),
                pair("`Display` is a feature, not an event", "Display"),
                pair("`Arrives` is an event, not a class", "Arrives"),
            ]
        );
    }

    #[test]
    fn a_shall_be_value_is_checked_against_the_system() {
        let src = format!("{TERMS}req A {{ the Device shall be Heating }}");
        assert_eq!(
            shown(&src, &checked(&src)),
            [
                line(
                    "`Heating` is not a state of `Device`",
                    "Heating",
                    "expected a state of the system or of a class above it"
                ),
                line("", "Device", "the system is defined here"),
            ]
        );
    }

    #[test]
    fn the_system_cannot_be_made_to_hold_an_input_state() {
        let src = "class Device\nclass Probe : Device\nevent E\n\
                   input state Health of Device = Healthy | Faulted\n\
                   state Mode of Probe = On | Off\n\
                   req A { when E the Probe shall be Faulted within 1 s }\n\
                   req B { the Device shall not be Healthy }\n\
                   req C { while Probe is Faulted the Probe shall be Off }\n\
                   req D { when E the Probe shall be On within 1 s }";
        let input = "`Faulted` is an input state, which the system cannot set";
        let label = "use it in a `while` condition, or remove `input` from its group";
        let healthy = "`Healthy` is an input state, which the system cannot set";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line(input, "Faulted", label),
                line("", "Health", "marked `input` here"),
                line(healthy, "Healthy", label),
                line("", "Health", "marked `input` here"),
            ]
        );
    }

    #[test]
    fn labels_say_what_each_place_needs() {
        let reqs = "req A { where X while Y is Idle when Z the W shall V U }\nreq B { if T then \
                    the Device shall shut-down }";
        let src = format!("{TERMS}{reqs}");
        let labels: Vec<(String, String)> = checked(&src)
            .into_iter()
            .map(|d| (src[d.span].to_string(), d.label))
            .collect();
        let expected = [
            ("X", "expected a feature"),
            ("Y", "a state's subject must be a class"),
            ("Z", "expected an event"),
            ("W", "the system must be a class"),
            ("V", "expected an action"),
            ("U", "an action's object must be a class"),
            ("T", "expected an event"),
        ];
        let expected: Vec<(String, String)> = expected
            .iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect();
        assert_eq!(labels, expected);
    }

    #[test]
    fn an_object_is_given_exactly_when_the_action_takes_one() {
        let src = format!(
            "{TERMS}req A {{ the Device shall shut-down Reading every 1 s }}\n\
             req B {{ the Device shall log every 1 s }}"
        );
        assert_eq!(
            shown(&src, &checked(&src)),
            [
                line(
                    "`shut-down` takes no object",
                    "Reading",
                    "remove this object"
                ),
                line("", "shut-down", "defined without an object here"),
                line(
                    "`log` needs an object",
                    "log",
                    "add the object it acts on after it"
                ),
                line("", "Reading", "it takes this class"),
            ]
        );
        let diagnostics = checked(&src);
        assert_eq!(
            diagnostics[0].related[0].span.start,
            src.find("shut-down\n").unwrap()
        );
        assert_eq!(
            diagnostics[1].related[0].span.start,
            src.find("Reading)").unwrap()
        );
    }

    #[test]
    fn an_object_is_the_class_the_action_takes_or_below_it() {
        // `Reading` itself and `Fast` below it are fine. `Error` is entered
        // just after `Fast`'s walk ends, and `Device` just before.
        let reqs = "req A { the Device shall log Reading every 1 s }\nreq B { the Device shall log Fast every 1 s }\n\
                    req C { the Device shall log Error every 1 s }\nreq D { the Device shall log Probe every 1 s }";
        let src = format!("{TERMS}{reqs}");
        let diagnostics = checked(&src);
        assert_eq!(
            shown(&src, &diagnostics),
            [
                line(
                    "`Error` is not the class `log` takes, or a subclass of it",
                    "Error",
                    "expected the action's class or a subclass"
                ),
                line("", "Reading", "the action takes this class"),
                line(
                    "`Probe` is not the class `log` takes, or a subclass of it",
                    "Probe",
                    "expected the action's class or a subclass"
                ),
                line("", "Reading", "the action takes this class"),
            ]
        );
        assert_eq!(
            diagnostics[0].related[0].span.start,
            src.find("Reading)").unwrap()
        );
        // A superclass of the class taken is not one.
        let src = "class R\nclass S : R\naction go(S)\nreq A { the R shall go R every 1 s }";
        assert_eq!(
            checked(src)[0].message,
            "`R` is not the class `go` takes, or a subclass of it"
        );
    }

    #[test]
    fn a_class_in_or_below_a_cycle_is_not_checked_as_an_object() {
        // The cycle is flagged, and nothing about objects or states.
        let src = "class A : B\nclass B : A\nclass C : A\nclass R\nstate M of R = On\n\
                   action take-a(A)\naction take-r(R)\n\
                   req X { the R shall take-a R every 1 s }\nreq Y { the R shall take-r C every 1 s }\n\
                   req Z { while C is On the R shall take-r R every 1 s }";
        let messages: Vec<String> = checked(src).into_iter().map(|d| d.message).collect();
        assert_eq!(messages, ["`A` is a subclass of itself"]);
    }

    #[test]
    fn a_state_is_its_subjects_or_a_superclasss() {
        let src = format!(
            "{TERMS}req A {{ while Device is Idle and Thermostat is Hot and Reading is Idle \
             the Device shall shut-down every 1 s }}"
        );
        let diagnostics = checked(&src);
        let label = "expected a state of the subject or of a class above it";
        assert_eq!(
            shown(&src, &diagnostics),
            [
                line("`Idle` is not a state of `Device`", "Idle", label),
                line("", "Device", "the subject is defined here"),
                line("`Hot` is not a state of `Thermostat`", "Hot", label),
                line("", "Thermostat", "the subject is defined here"),
                line("`Idle` is not a state of `Reading`", "Idle", label),
                line("", "Reading", "the subject is defined here"),
            ]
        );
        let class = |name: &str| src.find(&format!("class {name}")).unwrap() + 6;
        let related: Vec<usize> = diagnostics
            .iter()
            .map(|d| d.related[0].span.start)
            .collect();
        assert_eq!(
            related,
            [class("Device"), class("Thermostat"), class("Reading")]
        );
    }

    #[test]
    fn a_subclass_cannot_reuse_a_group_name_or_value_from_above() {
        // `Sub` comes before its superclasses, so a walk that started at
        // it would not see theirs. `Mode` is flagged once, values and all.
        let src = "class Sub : Mid\nclass Mid : Top\nclass Top\n\
                   state Mode of Top = Idle | Busy | Away\nstate Power of Mid = On | Off\n\
                   state Mode of Sub = Idle | Busy\nstate Lamp of Sub = Lit | On | Away | Idle";
        let diagnostics = checked(src);
        assert_eq!(
            shown(src, &diagnostics),
            [
                line(
                    "`Mode` is already a state group of a superclass",
                    "Mode",
                    "rename this group, or use the superclass's"
                ),
                line("", "Mode", "first defined here"),
                line(
                    "`On` is already a state of a superclass",
                    "On",
                    "a value must be unique among its owner's and superclasses' states"
                ),
                line("", "On", "first defined here"),
                line(
                    "`Away` is already a state of a superclass",
                    "Away",
                    "a value must be unique among its owner's and superclasses' states"
                ),
                line("", "Away", "first defined here"),
                // Also in the flagged `Mode` of its own class, so it gets
                // only the diagnostic for that.
                line(
                    "`Idle` is already a state of this owner",
                    "Idle",
                    "a value must be unique among its owner's state groups"
                ),
                line("", "Idle", "first defined here"),
            ]
        );
        assert_eq!(diagnostics[0].span.start, src.rfind("Mode").unwrap());
        assert_eq!(
            diagnostics[0].related[0].span.start,
            src.find("Mode").unwrap()
        );
        assert_eq!(
            diagnostics[1].related[0].span.start,
            src.find("On").unwrap()
        );
        assert_eq!(
            diagnostics[2].related[0].span.start,
            src.find("Away").unwrap()
        );
    }

    #[test]
    fn siblings_and_their_children_may_share_names() {
        // Each walk takes its class's names out of scope as it leaves.
        let src = "class Top\nclass A : Top\nclass B : Top\nclass C : A\nclass D : B\n\
                   state G of A = X\nstate X of B = G\nstate G of B = Y\nstate G of D = Z\n\
                   state H of C = Y\nstate H of D = X | Y";
        let messages: Vec<String> = checked(src).into_iter().map(|d| d.message).collect();
        assert_eq!(
            messages,
            [
                "`G` is already a state group of a superclass",
                "`Y` is already a state of a superclass"
            ]
        );
        let diagnostics = checked(src);
        assert_eq!(diagnostics[0].span.start, src.find("G of D").unwrap());
        assert_eq!(diagnostics[1].span.start, src.rfind('Y').unwrap());
    }

    #[test]
    fn many_failing_references_do_not_repeat_a_long_name() {
        // A message per reference may name only text at that reference.
        let n = 2000;
        let long = "O".repeat(n);
        let mut src = format!(
            "class {long}\nclass C : {long}\nclass R\nstate S{long} of {long} = A\n\
             action go({long})\naction stop\n"
        );
        for i in 0..n {
            src.push_str(&format!(
                "req R{i} {{ while C is B the C shall go R every 1 s }}\nreq Q{i} {{ the R shall go every 1 s }}\n"
            ));
        }
        let diagnostics = checked(&src);
        assert_eq!(diagnostics.len(), 3 * n);
        let text: usize = diagnostics
            .iter()
            .map(|d| {
                let related: usize = d.related.iter().map(|r| r.label.len()).sum();
                d.message.len() + d.label.len() + related
            })
            .sum();
        assert!(text <= 64 * src.len(), "{text} bytes for {}", src.len());
    }

    #[test]
    fn walks_a_deep_chain_down_without_recursion() {
        // A value at the top, used and reused at the bottom.
        let depth = 100_000;
        let mut src = String::from("class C0\nstate M of C0 = On\n");
        for i in 1..depth {
            src.push_str(&format!("class C{i} : C{}\n", i - 1));
        }
        let last = depth - 1;
        src.push_str(&format!(
            "state N of C{last} = On\naction go(C0)\n\
             req A {{ while C{last} is On the C{last} shall go C{last} }}\n"
        ));
        let (spec, _) = entail_dsl::parse(&src);
        let messages: Vec<String> = one_file(&spec).into_iter().map(|d| d.message).collect();
        assert_eq!(messages, ["`On` is already a state of a superclass"]);
    }

    #[test]
    fn a_flagged_groups_values_are_still_states_of_its_owner() {
        // Each group is flagged once, and a `while` still finds its values.
        let src = "class Top\nstate Mode of Top = Idle\nclass Sub : Top\n\
                   state Mode of Sub = Fresh\nstate Lamp of Top = Lit\nstate Lamp of Top = Dim\n\
                   action go\nreq A { while Sub is Fresh and Top is Dim the Sub shall go every 1 s }\n\
                   req B { while Top is Fresh the Top shall go every 1 s }";
        let messages: Vec<String> = checked(src).into_iter().map(|d| d.message).collect();
        assert_eq!(
            messages,
            [
                "`Mode` is already a state group of a superclass",
                "`Lamp` is already a state group of this owner",
                "`Fresh` is not a state of `Top`",
            ]
        );
    }

    #[test]
    fn a_state_value_in_another_place_says_it_is_a_state_value() {
        let src = "class T\nstate M of T = Idle\nclass U\nstate N of U = Idle\nclass S : Idle\n\
                   action go\nreq A { while Idle is On when Idle the Idle shall go }";
        let diagnostics = checked(src);
        let first = src.find("Idle").unwrap();
        let shown: Vec<(&str, &str, usize)> = diagnostics
            .iter()
            .map(|d| {
                (
                    d.message.as_str(),
                    d.label.as_str(),
                    d.related[0].span.start,
                )
            })
            .collect();
        assert_eq!(
            shown,
            [
                (
                    "`Idle` is a state value, not a class",
                    "a superclass must be a class",
                    first
                ),
                (
                    "`Idle` is a state value, not a class",
                    "a state's subject must be a class",
                    first
                ),
                (
                    "`Idle` is a state value, not an event",
                    "expected an event",
                    first
                ),
                (
                    "`Idle` is a state value, not a class",
                    "the system must be a class",
                    first
                ),
            ]
        );
        assert!(
            diagnostics
                .iter()
                .all(|d| d.related[0].label == "defined here")
        );
        // A name that is a class as well as a value is the class.
        let src = "class Idle\nclass T\nstate M of T = Idle\naction go\nreq A { the Idle shall go every 1 s }";
        assert_eq!(checked(src), []);
    }
}
