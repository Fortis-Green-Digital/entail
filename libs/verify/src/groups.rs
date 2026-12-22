//! The state groups a run must keep: one value of each at every tick.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::{Definition, StateGroup};

use crate::formal::{Fact, Formal};

/// One state group of one subject. At every tick of a run, exactly one of
/// its values holds for the subject.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Group {
    /// The class whose state it is, as [`Fact::State`] names it.
    pub subject: String,
    /// The group's name.
    pub name: String,
    /// Its values, in source order.
    pub values: Vec<String>,
    /// Whether the environment sets it, as `input state` says. Otherwise
    /// the system does.
    pub input: bool,
}

/// The groups of each subject that a state of `formals` names: those of
/// the groups `definitions` give the subject's class and every class above
/// it, the subject's own first, that hold a value `formals` names for that
/// subject. Subjects come sorted by name, and each group's values are in
/// source order, each once.
///
/// A group with no named value constrains only facts no requirement reads,
/// so it is left out, which keeps the result linear in the states named
/// rather than in subjects times the depth of the class chain.
///
/// It expects definitions `entail check` passes. A name defined twice
/// counts as its first definition, and the walk up from a subject stops at
/// a class it has seen, so a subclass cycle can neither loop nor repeat a
/// group.
pub fn groups<'a>(
    definitions: impl IntoIterator<Item = &'a Definition>,
    formals: &[Formal],
) -> Vec<Group> {
    let mut superclass: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    let mut owned: BTreeMap<&str, Vec<&StateGroup>> = BTreeMap::new();
    for definition in definitions {
        match definition {
            Definition::Class(class) => {
                let above = class.superclass.as_ref().map(|s| s.text.as_str());
                superclass.entry(&class.name.text).or_insert(above);
            }
            Definition::State(group) => owned.entry(&group.owner.text).or_default().push(group),
            _ => {}
        }
    }
    let facts = formals
        .iter()
        .flat_map(|f| f.scope.iter().map(|mode| &mode.fact).chain([&f.response]));
    // Each subject with the values named for it.
    let mut named: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for fact in facts {
        if let Fact::State { subject, value } = fact {
            named.entry(subject).or_default().insert(value);
        }
    }
    let mut found = Vec::new();
    for (subject, values) in named {
        let mut class = Some(subject);
        let mut seen = BTreeSet::new();
        // The bound is only a backstop: `seen` ends a cycle first.
        for _ in 0..=superclass.len() {
            let Some(name) = class.filter(|&name| seen.insert(name)) else {
                break;
            };
            for group in owned.get(name).into_iter().flatten() {
                let texts = group.values.iter().map(|v| v.text.as_str());
                if !texts.clone().any(|v| values.contains(v)) {
                    continue;
                }
                let mut kept: Vec<String> = Vec::new();
                for text in texts {
                    if !kept.iter().any(|k| k == text) {
                        kept.push(String::from(text));
                    }
                }
                found.push(Group {
                    subject: String::from(subject),
                    name: group.name.text.clone(),
                    values: kept,
                    input: group.input,
                });
            }
            class = superclass.get(name).copied().flatten();
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::{Mode, Timing};
    use alloc::string::ToString;
    use alloc::vec;

    fn state(subject: &str, value: &str) -> Fact {
        Fact::State {
            subject: subject.to_string(),
            value: value.to_string(),
        }
    }

    /// A requirement on `response`, in a scope of `scope`.
    fn formal(scope: &[Fact], response: Fact) -> Formal {
        Formal {
            features: Vec::new(),
            scope: scope
                .iter()
                .map(|fact| Mode {
                    fact: fact.clone(),
                    held: 0,
                })
                .collect(),
            trigger: None,
            timing: Timing::Always,
            response,
        }
    }

    /// Each group as `subject.name=values`, with `!` for an input.
    fn shown(src: &str, formals: &[Formal]) -> Vec<String> {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        groups(&spec.definitions, formals)
            .into_iter()
            .map(|g| {
                let mark = if g.input { "!" } else { "" };
                alloc::format!("{}.{}{mark}={}", g.subject, g.name, g.values.join("|"))
            })
            .collect()
    }

    const ONTOLOGY: &str = "class Device\nclass Probe : Device\nclass Fan\nclass Pump : Fan\n\
                            input state Health of Device = Ok | Bad\n\
                            state Mode of Probe = On | Off\n\
                            state Speed of Fan = Slow | Fast\n\
                            state Load of Pump = Low | High\n\
                            state Power of Probe = Mains | Battery";

    #[test]
    fn gives_each_named_subject_its_groups_and_those_above() {
        let action = Fact::Action {
            system: "Fan".to_string(),
            action: "x".to_string(),
            object: None,
        };
        // A scope and a response both name subjects; an action does not.
        let formals = [
            formal(&[state("Probe", "On")], action),
            formal(&[], state("Device", "Ok")),
        ];
        // Only groups with a value named for the subject: `Probe` names
        // no `Power` or `Health` value.
        assert_eq!(
            shown(ONTOLOGY, &formals),
            ["Device.Health!=Ok|Bad", "Probe.Mode=On|Off"]
        );
        // A class below the subject lends it nothing.
        let formals = [formal(&[], state("Fan", "Slow"))];
        assert_eq!(shown(ONTOLOGY, &formals), ["Fan.Speed=Slow|Fast"]);
        let formals = [formal(&[], state("Pump", "Low"))];
        assert_eq!(shown(ONTOLOGY, &formals), ["Pump.Load=Low|High"]);
        // An inherited group counts once one of its values is named.
        let formals = [
            formal(&[state("Pump", "Fast")], state("Pump", "Low")),
            formal(&[state("Probe", "Bad")], state("Probe", "Off")),
        ];
        assert_eq!(
            shown(ONTOLOGY, &formals),
            [
                "Probe.Mode=On|Off",
                "Probe.Health!=Ok|Bad",
                "Pump.Load=Low|High",
                "Pump.Speed=Slow|Fast",
            ]
        );
        assert_eq!(shown(ONTOLOGY, &[]), Vec::<String>::new());
    }

    #[test]
    fn takes_first_definitions_and_stops_on_a_cycle() {
        let formals = [formal(&[state("A", "Z")], state("A", "X"))];
        let src = "class A : B\nclass B : A\nclass A\nstate M of A = X | Y\nstate N of B = Z";
        assert_eq!(shown(src, &formals), ["A.M=X|Y", "A.N=Z"]);
        let src = "class A : A\nstate M of A = X";
        assert_eq!(shown(src, &formals), ["A.M=X"]);
        // A value repeated in its group, which `entail check` flags, is
        // kept once, so the group can still hold.
        let src = "state M of A = X | Y | X";
        assert_eq!(shown(src, &formals), ["A.M=X|Y"]);
        // A subject that is no class still has the groups it owns.
        let src = "state M of A = X";
        assert_eq!(shown(src, &formals), vec!["A.M=X"]);
    }
}
