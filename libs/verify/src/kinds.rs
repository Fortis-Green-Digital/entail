//! The kinds below each value: only leaves happen.
//!
//! `enum Health.Faulted = SensorFailed | PowerLost` makes `SensorFailed`
//! and `PowerLost` kinds of `Faulted`. A state group holds one leaf at each
//! tick, and an action is done with a leaf, so a value with kinds below it
//! stands for any of its leaves. [`Kinds`] finds those leaves, for a value
//! of an object's state group or of the enum an action takes.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::{Definition, PropertyKind, Refinement};

/// Where each value's leaves are, as [`kinds`] reads them.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Kinds {
    /// The kinds each refinement lists, by its enum and the value it
    /// refines.
    below: BTreeMap<(String, String), Vec<String>>,
    /// Each enum's own values, in source order.
    values: BTreeMap<String, Vec<String>>,
    /// The enums that type each object's state groups, in source order.
    typed: BTreeMap<String, Vec<String>>,
    /// The type each action takes, an enum, an object, or a union, by
    /// its object and name.
    takes: BTreeMap<(String, String), String>,
    /// The objects an owning list holds, directly or through a union:
    /// the kinds, which have instances.
    held: BTreeSet<String>,
    /// Each union's objects, in source order.
    unions: BTreeMap<String, Vec<String>>,
    /// Each object's events.
    events: BTreeSet<(String, String)>,
    /// Each object's actions.
    actions: BTreeSet<(String, String)>,
    /// Each owning list, in source order: its owner, its name, and the
    /// objects it holds.
    lists: Vec<(String, String, Vec<String>)>,
    /// Each reference list, by its owner and name.
    references: BTreeSet<(String, String)>,
}

impl Kinds {
    /// The leaves at or below `value` in enum `e`, in source order: the
    /// value itself when it has no kinds below it. The walk keeps one
    /// stack and stops at a value it has seen, so a cycle `entail check`
    /// flags cannot loop.
    pub fn leaves(&self, e: &str, value: &str) -> Vec<String> {
        let mut found = Vec::new();
        let mut seen = BTreeSet::new();
        let mut stack = Vec::from([value]);
        while let Some(at) = stack.pop() {
            if !seen.insert(at) {
                continue;
            }
            match self.below.get(&(String::from(e), String::from(at))) {
                Some(kinds) => stack.extend(kinds.iter().rev().map(String::as_str)),
                None => found.push(String::from(at)),
            }
        }
        found
    }

    /// Every leaf of enum `e`, in source order.
    pub fn all(&self, e: &str) -> Vec<String> {
        let values = self.values.get(e).map_or(&[][..], Vec::as_slice);
        values.iter().flat_map(|v| self.leaves(e, v)).collect()
    }

    /// The leaves at or below `value` among `object`'s state groups, or
    /// the value itself when no enum of the object has it, as for a group
    /// with its own values.
    pub fn state(&self, object: &str, value: &str) -> Vec<String> {
        let enums = self.typed.get(object).map_or(&[][..], Vec::as_slice);
        enums.iter().find(|e| self.has(e, value)).map_or_else(
            || Vec::from([String::from(value)]),
            |e| self.leaves(e, value),
        )
    }

    /// The leaves at or below `value` in the enum `object`'s `action`
    /// takes, or the value itself when it takes none.
    pub fn argument(&self, object: &str, action: &str, value: &str) -> Vec<String> {
        let key = (String::from(object), String::from(action));
        match self.takes.get(&key) {
            Some(e) => self.leaves(e, value),
            None => Vec::from([String::from(value)]),
        }
    }

    /// The objects `name` stands for: a union's, or the object itself.
    pub fn objects(&self, name: &str) -> Vec<String> {
        self.unions
            .get(name)
            .cloned()
            .unwrap_or_else(|| Vec::from([String::from(name)]))
    }

    /// Whether `name` is a kind, which a list holds, or a union of kinds.
    pub fn held(&self, name: &str) -> bool {
        self.objects(name).iter().any(|o| self.held.contains(o))
    }

    /// Each owning list: its owner, its name, and the objects it holds,
    /// in source order.
    pub fn lists(&self) -> &[(String, String, Vec<String>)] {
        &self.lists
    }

    /// Whether `object`'s list `name` is a reference list, which picks
    /// from instances that owning lists hold.
    pub fn refers(&self, object: &str, name: &str) -> bool {
        self.references
            .contains(&(String::from(object), String::from(name)))
    }

    /// Whether `object`'s action `name` takes an object or a union, so
    /// its argument names instances or single objects, not values.
    pub fn takes_instances(&self, object: &str, name: &str) -> bool {
        let key = (String::from(object), String::from(name));
        self.takes
            .get(&key)
            .is_some_and(|t| !self.values.contains_key(t))
    }

    /// Whether `object` declares the action `name`.
    pub fn acts(&self, object: &str, name: &str) -> bool {
        self.actions
            .contains(&(String::from(object), String::from(name)))
    }

    /// The first of the objects `name` stands for that receives `event`,
    /// or does it when it is an action, or, when none does, the first of
    /// them.
    pub fn receiver(&self, name: &str, event: &str) -> String {
        let objects = self.objects(name);
        let declares = |o: &&String| {
            let key = ((*o).clone(), String::from(event));
            self.events.contains(&key) || self.actions.contains(&key)
        };
        let found = objects.iter().find(declares).or(objects.first());
        found.cloned().unwrap_or_else(|| String::from(name))
    }

    /// Whether `value` is a value of enum `e`, its own or a kind below
    /// one, by a walk down from its own values.
    fn has(&self, e: &str, value: &str) -> bool {
        let mut seen = BTreeSet::new();
        let mut stack: Vec<&str> = self
            .values
            .get(e)
            .map_or(Vec::new(), |v| v.iter().map(String::as_str).collect());
        while let Some(at) = stack.pop() {
            if at == value {
                return true;
            }
            if seen.insert(at)
                && let Some(kinds) = self.below.get(&(String::from(e), String::from(at)))
            {
                stack.extend(kinds.iter().map(String::as_str));
            }
        }
        false
    }
}

/// The kinds `definitions` and `refinements` give, as [`Kinds`].
///
/// It expects sources `entail check` passes. The first definition of a
/// name counts, as does the first refinement of a value and the first
/// property of a name.
pub fn kinds<'a>(
    definitions: impl IntoIterator<Item = &'a Definition>,
    refinements: impl IntoIterator<Item = &'a Refinement>,
) -> Kinds {
    let mut found = Kinds::default();
    let mut objects = BTreeSet::new();
    // The type of each owning list, which may be a union defined later.
    let mut lists = Vec::new();
    for definition in definitions {
        match definition {
            Definition::Enum(e) => {
                let values = e.values.iter().map(|v| v.text.clone()).collect();
                found.values.entry(e.name.text.clone()).or_insert(values);
            }
            Definition::Object(object) => {
                if !objects.insert(object.name.text.as_str()) {
                    continue;
                }
                let name = &object.name.text;
                let mut properties = BTreeSet::new();
                for property in &object.properties {
                    if !properties.insert(property.name.text.as_str()) {
                        continue;
                    }
                    match &property.kind {
                        PropertyKind::Typed(e) => {
                            let typed = found.typed.entry(name.clone()).or_default();
                            typed.push(e.text.clone());
                        }
                        PropertyKind::Action(argument) => {
                            let key = (name.clone(), property.name.text.clone());
                            if let Some(e) = argument {
                                found.takes.insert(key.clone(), e.text.clone());
                            }
                            found.actions.insert(key);
                        }
                        PropertyKind::Event => {
                            let key = (name.clone(), property.name.text.clone());
                            found.events.insert(key);
                        }
                        PropertyKind::List {
                            element,
                            owning: true,
                        } => lists.push((
                            name.clone(),
                            property.name.text.clone(),
                            element.text.clone(),
                        )),
                        PropertyKind::List { owning: false, .. } => {
                            let key = (name.clone(), property.name.text.clone());
                            found.references.insert(key);
                        }
                        _ => {}
                    }
                }
            }
            Definition::Union(union) => {
                let alternatives = union.alternatives.iter().map(|a| a.text.clone());
                found
                    .unions
                    .entry(union.name.text.clone())
                    .or_insert_with(|| alternatives.collect());
            }
        }
    }
    for (owner, list, element) in lists {
        let held = found.objects(&element);
        found.held.extend(held.iter().cloned());
        found.lists.push((owner, list, held));
    }
    for refinement in refinements {
        let key = (
            refinement.enumeration.text.clone(),
            refinement.value.text.clone(),
        );
        let kinds = refinement.values.iter().map(|v| v.text.clone()).collect();
        found.below.entry(key).or_insert(kinds);
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    fn parsed(src: &str) -> Kinds {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        kinds(&spec.definitions, &spec.refinements)
    }

    fn s(values: &[&str]) -> Vec<String> {
        values.iter().map(|v| v.to_string()).collect()
    }

    #[test]
    fn a_value_stands_for_the_leaves_below_it() {
        let kinds = parsed(
            "enum Health = Healthy | Faulted\n\
             enum Health.Faulted = SensorFailed | PowerLost\n\
             enum Health.SensorFailed = Probe | Wire\n\
             enum Health.Faulted = Ignored\n\
             enum Message = Reading | Error\nenum Message.Error = Fault\n\
             object T { mode = Idle | Busy\n health: Health\n log(Message)\n heat() }\n\
             object T { health: Message }",
        );
        assert_eq!(
            kinds.state("T", "Faulted"),
            s(&["Probe", "Wire", "PowerLost"])
        );
        assert_eq!(kinds.state("T", "SensorFailed"), s(&["Probe", "Wire"]));
        assert_eq!(kinds.state("T", "Healthy"), s(&["Healthy"]));
        assert_eq!(
            kinds.all("Health"),
            s(&["Healthy", "Probe", "Wire", "PowerLost"])
        );
        // A group's own values, and a value no enum of the object has,
        // stand for themselves.
        assert_eq!(kinds.state("T", "Idle"), s(&["Idle"]));
        assert_eq!(kinds.state("T", "Error"), s(&["Error"]));
        assert_eq!(kinds.state("U", "Faulted"), s(&["Faulted"]));
        assert_eq!(kinds.argument("T", "log", "Error"), s(&["Fault"]));
        assert_eq!(kinds.argument("T", "log", "Reading"), s(&["Reading"]));
        assert_eq!(kinds.argument("T", "heat", "Error"), s(&["Error"]));
        assert_eq!(kinds.all("Ghost"), s(&[]));
    }

    #[test]
    fn a_cycle_of_refinements_cannot_loop() {
        let kinds = parsed(
            "enum E = A\nenum E.A = B | C\nenum E.B = A\nenum E.C = C\n\
             object T { e: E }",
        );
        assert_eq!(kinds.state("T", "A"), s(&[]));
        assert_eq!(kinds.all("E"), s(&[]));
        // A value only a cycle reaches is not one of the object's.
        let kinds = parsed("enum E = A\nenum E.X = Y\nenum E.Y = X\nobject T { e: E }");
        assert_eq!(kinds.state("T", "X"), s(&["X"]));
        assert_eq!(kinds.state("T", "A"), s(&["A"]));
    }

    #[test]
    fn finds_kinds_unions_and_receivers() {
        let kinds = parsed(
            "union Item = Folder | File\n\
             object Drive { has items: Item[]\n on sync() }\n\
             object Folder { has items: Item[]\n on lock() }\n\
             object File { on edit()\n on lock()\n zip() }\n\
             object Shelf { has cars: Car }\nobject Car { on go() }\n\
             object User { }\nobject Door { allowed: User[] }",
        );
        assert_eq!(kinds.objects("Item"), s(&["Folder", "File"]));
        assert_eq!(kinds.objects("Drive"), s(&["Drive"]));
        let lists: Vec<(&str, &str, Vec<String>)> = kinds
            .lists()
            .iter()
            .map(|(o, l, held)| (o.as_str(), l.as_str(), held.clone()))
            .collect();
        assert_eq!(
            lists,
            [
                ("Drive", "items", s(&["Folder", "File"])),
                ("Folder", "items", s(&["Folder", "File"])),
            ]
        );
        // An owning list's objects are kinds, through a union too; a
        // component's and a reference list's are not.
        for (name, held) in [
            ("Folder", true),
            ("File", true),
            ("Item", true),
            ("Drive", false),
            ("Car", false),
            ("User", false),
        ] {
            assert_eq!(kinds.held(name), held, "{name}");
        }
        // A union's receiver is the first object that declares the event.
        assert_eq!(kinds.receiver("Item", "edit"), "File");
        assert_eq!(kinds.receiver("Item", "lock"), "Folder");
        assert_eq!(kinds.receiver("Item", "ghost"), "Folder");
        assert_eq!(kinds.receiver("Drive", "lock"), "Drive");
        // An action's object is its receiver too, for an action trigger.
        assert_eq!(kinds.receiver("Item", "zip"), "File");
        assert!(kinds.acts("File", "zip"));
        assert!(!kinds.acts("File", "edit") && !kinds.acts("Folder", "zip"));
        let kinds = parsed(
            "enum Car = Sedan\nobject Bank { send(Car)\n log(Car)\n park(Spot) }\n\
                            union Spot = North\nobject North {}\nobject Bank { send(Car) }",
        );
        assert!(kinds.takes_instances("Bank", "park"));
        assert!(!kinds.takes_instances("Bank", "log") && !kinds.takes_instances("Bank", "ghost"));
    }
}
