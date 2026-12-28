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
    Definition, Diagnostic, Enum, Object, Property, PropertyKind, Quantifier, Refinement, Related,
    Requirement, Response, Text, Value,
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
    ontology.typed = vec![BTreeSet::new(); ontology.objects.len()];
    ontology.owner = vec![None; ontology.objects.len()];
    for object in 0..ontology.objects.len() {
        ontology.properties(object, &mut names);
    }
    names.found.extend(ontology.cycles());
    ontology.walk();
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
    }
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
                    let label = "an action takes a value of an enum";
                    names.enumeration(source, reference, label, self)
                }
                PropertyKind::Action(None) | PropertyKind::Event => None,
            };
            self.properties
                .insert((object, &name.text), (property, resolved));
        }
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
    /// The `subject` line, with the object it names if it names one, or
    /// `None` when the file has no subject line.
    line: Option<(Option<usize>, &'a Text)>,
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
        kind: &str,
        label: &str,
    ) -> Option<Placed<'a>> {
        let name = &reference.text;
        let Some(&(source, definition)) = self.defined.get(name.as_str()) else {
            // Names only the kind, never the value's owner, so many such
            // references keep memory linear.
            if let Some(&(source, value)) = self.value_names.get(name.as_str()) {
                self.link(file, reference, source, value);
                let message = format!("`{name}` is a value, not {}", with_article(kind));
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

    /// The object `reference` in `file` names, as its index, if it is one.
    fn object(
        &mut self,
        file: usize,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<usize> {
        let (_, definition) = self.resolve(file, reference, "object", label)?;
        ontology
            .object_index
            .get(definition.name().text.as_str())
            .copied()
    }

    /// The enum `reference` in `file` names, as its index, if it is one.
    fn enumeration(
        &mut self,
        file: usize,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<usize> {
        let (_, definition) = self.resolve(file, reference, "enum", label)?;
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
            let label = "a subject must be an object";
            let object = self.object(source, subject, label, ontology);
            let Some((_, first)) = context.line else {
                context.line = Some((object, subject));
                context.named.extend(object);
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
            let label = "an `object` line names an object";
            context
                .named
                .extend(self.object(source, named, label, ontology));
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

    /// The object `reference` names, as one a `while` or a trigger reads,
    /// which the file must name unless it has no subject line.
    fn read(
        &mut self,
        context: &Context,
        reference: &Text,
        label: &str,
        ontology: &Ontology,
    ) -> Option<usize> {
        let object = self.object(context.file, reference, label, ontology)?;
        if context.line.is_some() && !context.named.contains(&object) {
            let message = format!("`{}` is not named in this file", reference.text);
            let label = format!("add `object {}` after the subject", reference.text);
            self.found
                .push((context.file, at(reference, message, &label, Vec::new())));
        }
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
        let resolved = self.object(file, system, "the system must be an object", ontology);
        // The subject the response is checked against: the system, when it
        // is the file's subject or the file names none.
        let subject = match context.line {
            None => resolved,
            Some((line, first)) => match (resolved, line) {
                (Some(s), Some(l)) if s != l => {
                    let message = format!("`{}` is not this file's subject", system.text);
                    let label = "a requirement makes only its file's subject do or be something";
                    let subject_here = vec![related(file, first, "the subject is named here")];
                    self.found
                        .push((file, at(system, message, label, subject_here)));
                    None
                }
                (Some(_), Some(_)) => resolved,
                _ => None,
            },
        };
        // What the requirement's `where` covers: its own objects and the
        // file's subject, which counts as one.
        let mut covers: Vec<usize> = match context.line {
            Some((line, _)) => line.into_iter().collect(),
            None => resolved.into_iter().collect(),
        };
        for component in &requirement.components {
            let label = "`where` names an optional component";
            let Some(object) = self.object(file, component, label, ontology) else {
                continue;
            };
            if ontology.enter[object] != UNSEEN && ontology.optional[object].is_none() {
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
        };
        let configured = requirement.configured.iter().map(|c| (c, true));
        let states = requirement.states.iter().map(|c| (c, false));
        for (condition, configured) in configured.chain(states) {
            let reference = &condition.subject;
            let label = "a state's subject must be an object";
            let Some(object) = self.read(context, reference, label, ontology) else {
                continue;
            };
            self.need(file, &mut needs, object, reference, ontology);
            let value = &condition.value;
            if let Some((source, defined)) = ontology.value(object, &value.text) {
                self.link(file, value, source, defined);
                let constant = ontology.constant(object, &value.text);
                if constant != configured {
                    self.found
                        .push((file, misread(reference, value, configured)));
                }
            } else if !self.files[file].incomplete {
                let message = format!("`{}` is not a state of `{}`", value.text, reference.text);
                let label = "expected a value of one of its state groups";
                let (source, defined) = ontology.objects[object];
                let defined_here =
                    vec![related(source, &defined.name, "the object is defined here")];
                self.found
                    .push((file, at(value, message, label, defined_here)));
            }
        }
        if let Some(trigger) = &requirement.trigger {
            let event = trigger.event();
            let owner = match &event.owner {
                None => subject,
                Some(reference) => {
                    let label = "a trigger's object must be an object";
                    let owner = self.read(context, reference, label, ontology);
                    if let Some(owner) = owner {
                        self.need(file, &mut needs, owner, reference, ontology);
                    }
                    owner
                }
            };
            if let Some(owner) = owner {
                self.event(file, owner, event, ontology);
            }
        }
        let Some(subject) = subject else {
            return;
        };
        let negated = requirement.negated;
        match &requirement.response {
            Response::Action { action, object } => {
                let kinds = self.action(file, subject, system, action, object.as_ref(), ontology);
                if let Some(object) = object {
                    self.quantified(file, negated, object, kinds, false);
                }
            }
            Response::State(written) => {
                let value = &written.name;
                if let Some((source, defined)) = ontology.value(subject, &value.text) {
                    self.link(file, value, source, defined);
                    if ontology.constant(subject, &value.text) {
                        let message = format!(
                            "`{}` is a `const` state: a product decides it, and no requirement \
                             may set it",
                            value.text
                        );
                        let label = "remove this response, or pin the value in a product in \
                                     `entail.toml`";
                        self.found
                            .push((file, at(value, message, label, Vec::new())));
                    }
                    let kinds = ontology.kinds_of_state(subject, &value.text);
                    self.quantified(file, negated, written, kinds, true);
                } else if !self.files[file].incomplete {
                    let message = format!("`{}` is not a state of `{}`", value.text, system.text);
                    let label = "expected a value of one of the subject's state groups";
                    let (source, defined) = ontology.objects[subject];
                    let defined_here = vec![related(
                        source,
                        &defined.name,
                        "the subject is defined here",
                    )];
                    self.found
                        .push((file, at(value, message, label, defined_here)));
                }
            }
        }
    }

    /// Flags `reference`, in `file`, which names `object`, if the object
    /// is optional and the requirement's `where` does not cover it. A
    /// requirement hears of each object once.
    fn need(
        &mut self,
        file: usize,
        needs: &mut Needs,
        object: usize,
        reference: &Text,
        ontology: &Ontology,
    ) {
        let Some(optional) = ontology.optional[object] else {
            return;
        };
        if !needs.told.insert(object) || needs.covers.iter().any(|&w| ontology.within(w, optional))
        {
            return;
        }
        let name = &reference.text;
        let message = format!("`{name}` is optional, so this requirement needs `where {name}`");
        let label = format!("add `where {name}`, so it applies only in products with it");
        self.found
            .push((file, at(reference, message, &label, Vec::new())));
    }

    /// Checks that `event` is an event of `owner`.
    fn event(
        &mut self,
        file: usize,
        owner: usize,
        event: &entail_dsl::EventName,
        ontology: &Ontology,
    ) {
        let name = &event.name;
        let (source, object) = ontology.objects[owner];
        match ontology.property(owner, &name.text) {
            Some((property, _)) => {
                self.link(file, name, source, &property.name);
                if matches!(property.kind, PropertyKind::Event) {
                    return;
                }
                let message = format!("`{}` is {}, not an event", name.text, what(property));
                let label = "a trigger names an event, declared with `on` in its object's block";
                let defined_here = vec![related(source, &property.name, "defined here")];
                self.found
                    .push((file, at(name, message, label, defined_here)));
            }
            None => {
                let (message, label) = match &event.owner {
                    None => (
                        format!("`{}` is not an event of this file's subject", name.text),
                        format!(
                            "declare it with `on {0}()` in the subject's block, or write \
                             `Owner.{0}` for another object's event",
                            name.text
                        ),
                    ),
                    Some(reference) => (
                        format!("`{}` is not an event of `{}`", name.text, reference.text),
                        "expected an event declared with `on` in its object's block".to_string(),
                    ),
                };
                let defined_here =
                    vec![related(source, &object.name, "the object is defined here")];
                self.found
                    .push((file, at(name, message, &label, defined_here)));
            }
        }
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
                let word = quantifier.word();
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
                let word = quantifier.word();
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
    /// is a value of its enum. Returns the refinement below the argument,
    /// with its source, if it has kinds.
    fn action<'o>(
        &mut self,
        file: usize,
        subject: usize,
        system: &Text,
        action: &Text,
        argument: Option<&Value>,
        ontology: &Ontology<'o>,
    ) -> Option<(usize, &'o Refinement)> {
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
        let PropertyKind::Action(written) = &property.kind else {
            let message = format!("`{}` is {}, not an action", action.text, what(property));
            let label = "expected an action declared in the subject's block";
            let defined_here = vec![related(source, &property.name, "defined here")];
            self.found
                .push((file, at(action, message, label, defined_here)));
            return None;
        };
        match (written, argument) {
            (None, Some(argument)) => {
                let message = format!("`{}` takes no argument", action.text);
                let defined_here =
                    vec![related(source, &property.name, "defined without one here")];
                self.found
                    .push((file, at(argument, message, "remove this", defined_here)));
            }
            (Some(written), None) => {
                let message = format!("`{}` needs a value", action.text);
                let label = "add a value of its enum after it";
                let takes_this = vec![related(source, written, "it takes this enum")];
                self.found
                    .push((file, at(action, message, label, takes_this)));
            }
            (Some(_), Some(argument)) => {
                // An argument whose enum is not defined is flagged at the
                // action's definition.
                let e = takes?;
                let (enum_source, definition) = ontology.enums[e];
                let key = (e, argument.text.as_str());
                if let Some(&(source, value)) = ontology.enum_values.get(&key) {
                    self.link(file, argument, source, value);
                    return ontology.refined.get(&key).copied();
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

/// The optional objects one requirement's `where` covers, and those it
/// has been told to add.
struct Needs {
    covers: Vec<usize>,
    told: BTreeSet<usize>,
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
        let src = "enum E = V\nobject O {}\nobject P { a: O\nhas b: E\nc(O)\nd: Ghost\n\
                   has e?: V\nf(E)\nhas g: O }";
        let state = "a state group's type must be an enum; write `has` before the property \
                     for a component";
        let component = "a component must be an object; remove `has` for a state typed by an \
                         enum";
        let argument = "an action takes a value of an enum";
        assert_eq!(
            shown(src, &checked(src)),
            [
                line("`O` is an object, not an enum", "O", state),
                line("", "O", "defined here"),
                line("`E` is an enum, not an object", "E", component),
                line("", "E", "defined here"),
                line("`O` is an object, not an enum", "O", argument),
                line("", "O", "defined here"),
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
        let src = "object A { has a: A }";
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
        let src = "object B { has c: C\nhas a: A }\nobject C { has b: B }\nobject A {}";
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
                pair("`Health` is an enum, not an object", "Health"),
                pair("a spec file has one subject", "Health"),
                pair("`Ghost` is not defined", "Ghost"),
                pair("`Message` is an enum, not an object", "Message"),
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
            [pair("`Message` is an enum, not an object", "Message")]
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
                    "`Message` is an enum, not an object",
                    "Message",
                    "a state's subject must be an object"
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
             requirement A { when heat the Thermostat shall log Reading }\n\
             requirement B { when press the Thermostat shall log Reading }\n\
             requirement C { where Display when Display.reading the Thermostat shall heat }\n\
             requirement D { where Display if Display.light then the Thermostat shall heat }\n\
             requirement E { when Message.x the Thermostat shall heat }",
        );
        let short = "declare it with `on press()` in the subject's block, or write \
                     `Owner.press` for another object's event";
        let declared = "a trigger names an event, declared with `on` in its object's block";
        assert_eq!(
            shown(&src, &checked(&src)),
            [
                line("`heat` is an action, not an event", "heat", declared),
                line("", "heat", "defined here"),
                line(
                    "`press` is not an event of this file's subject",
                    "press",
                    short
                ),
                line("", "Thermostat", "the object is defined here"),
                line(
                    "`reading` is not an event of `Display`",
                    "reading",
                    "expected an event declared with `on` in its object's block"
                ),
                line("", "Display", "the object is defined here"),
                line("`light` is a component, not an event", "light", declared),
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
        let src = "object A { has b: B }\nobject B { has a: A }\nsubject A\n\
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
                "object P{i} {{ a: {long}\nb: {long}\nhas o: P }}\n"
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
