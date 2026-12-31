//! The state groups a step must keep: one value of each at every tick.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::{Definition, Object, PropertyKind};

use crate::formal::{Fact, Formal, Relation, Scope, membership};
use crate::kinds::Kinds;

/// One state group of one subject. At every tick of a step, exactly one
/// of its values holds for the subject. The system sets it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Group {
    /// The object whose state it is, as [`Fact::State`] names it.
    pub subject: String,
    /// The group's name: the property that holds it.
    pub name: String,
    /// Its values, in source order.
    pub values: Vec<String>,
    /// Whether it is `const`: a product, never a requirement, decides it,
    /// so it keeps its value through every step of a run.
    pub constant: bool,
}

/// The groups of each subject that a state of `formals` names: the state
/// groups of the subject's object, in source order, that hold a value
/// `formals` names for that subject. Subjects come sorted by name, and
/// each group's values are in source order, each once. A group typed by
/// an enum holds its leaves, as `kinds` gives them, since only leaves
/// happen. After them come its memberships: one group, `{list} of
/// {owner}`, for each reference list that can hold the subject, with the
/// values [`membership`] gives.
///
/// A group with no named value constrains only facts no requirement reads,
/// so it is left out.
///
/// It expects definitions `entail check` passes. A name defined twice
/// counts as its first definition, and so does a property.
pub fn groups<'a>(
    definitions: impl IntoIterator<Item = &'a Definition>,
    kinds: &Kinds,
    formals: &[Formal],
) -> Vec<Group> {
    let objects = index(definitions);
    let objects: BTreeMap<&str, &Object> = objects.into_iter().collect();
    let facts = formals
        .iter()
        .flat_map(|f| f.scope.iter().flatten().chain(&f.response));
    // Each subject with the values named for it.
    let mut named: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for fact in facts {
        if let Fact::State { subject, value } = fact {
            named.entry(subject).or_default().insert(value);
        }
    }
    // A scope over a reference list reads each member's membership too,
    // even when no fact names it.
    let reaches = formals.iter().flat_map(|f| {
        let reach = &f.reach;
        let scope = reach.scope.iter().flatten();
        scope.chain(&reach.response).chain(&reach.argument)
    });
    for reach in reaches {
        if let Some(Scope {
            relation: Relation::Member(value),
            ..
        }) = &reach.scope
        {
            for kind in &reach.kinds {
                named.entry(kind).or_default().insert(value);
            }
        }
    }
    // Each object a reference list holds, with the list and its owner.
    let mut referred: BTreeMap<String, Vec<(&str, &str)>> = BTreeMap::new();
    for (&owner, object) in &objects {
        let mut properties = BTreeSet::new();
        for property in &object.properties {
            if !properties.insert(property.name.text.as_str()) {
                continue;
            }
            if let PropertyKind::List {
                element,
                owning: false,
            } = &property.kind
            {
                for member in kinds.objects(&element.text) {
                    let lists = referred.entry(member).or_default();
                    lists.push((&property.name.text, owner));
                }
            }
        }
    }
    let mut found = Vec::new();
    for (subject, values) in named {
        let Some(object) = objects.get(subject) else {
            continue;
        };
        let memberships = referred.get(subject).into_iter().flatten();
        let memberships = memberships.filter_map(|&(list, owner)| {
            let held = [true, false].map(|held| membership(list, owner, held));
            let named = held.iter().any(|v| values.contains(v.as_str()));
            named.then(|| Group {
                subject: String::from(subject),
                name: alloc::format!("{list} of {owner}"),
                values: Vec::from(held),
                constant: false,
            })
        });
        let memberships: Vec<Group> = memberships.collect();
        let mut properties = BTreeSet::new();
        for property in &object.properties {
            if !properties.insert(property.name.text.as_str()) {
                continue;
            }
            let texts: Vec<String> = match &property.kind {
                PropertyKind::Values(values) => values.iter().map(|v| v.text.clone()).collect(),
                PropertyKind::Typed(e) => kinds.all(&e.text),
                _ => continue,
            };
            if !texts.iter().any(|v| values.contains(v.as_str())) {
                continue;
            }
            let mut kept: Vec<String> = Vec::new();
            for text in texts {
                if !kept.contains(&text) {
                    kept.push(text);
                }
            }
            found.push(Group {
                subject: String::from(subject),
                name: property.name.text.clone(),
                values: kept,
                constant: property.constant,
            });
        }
        found.extend(memberships);
    }
    found
}

/// The leaves of `groups` that a product's `pins` rule out, each pin a
/// `const` group's subject, name, and the value the product gives it: the
/// group's leaves that are not at or below that value, as `kinds` reads
/// it. A pin of a group no requirement reads rules out nothing.
pub fn ruled_out(groups: &[Group], kinds: &Kinds, pins: &[(&str, &str, &str)]) -> BTreeSet<Fact> {
    let mut found = BTreeSet::new();
    for &(subject, name, value) in pins {
        let leaves = kinds.state(subject, value);
        let group = groups
            .iter()
            .find(|g| g.subject == subject && g.name == name);
        for other in group.into_iter().flat_map(|g| &g.values) {
            if !leaves.contains(other) {
                found.insert(Fact::State {
                    subject: String::from(subject),
                    value: other.clone(),
                });
            }
        }
    }
    found
}

/// `formal` in a product whose pins rule out `facts`, which hold at no
/// tick: each state its `where` and `while` clauses read keeps only the
/// leaves the product allows, or `None` when one keeps none, since it then
/// never applies. With [`restrict_groups`], each step of the product is
/// judged as the original is, provided no response names a fact ruled
/// out, as `entail check` holds for the `const` groups pins name.
pub fn restrict(formal: &Formal, facts: &BTreeSet<Fact>) -> Option<Formal> {
    let mut restricted = formal.clone();
    for leaves in &mut restricted.scope {
        leaves.retain(|fact| !facts.contains(fact));
        if leaves.is_empty() {
            return None;
        }
    }
    Some(restricted)
}

/// `groups` in a product whose pins rule out `facts`: each keeps only the
/// values the product allows, so one of them holds at each tick.
pub fn restrict_groups(groups: &[Group], facts: &BTreeSet<Fact>) -> Vec<Group> {
    let restricted = groups.iter().map(|group| {
        let mut group = group.clone();
        group.values.retain(|value| {
            let fact = Fact::State {
                subject: group.subject.clone(),
                value: value.clone(),
            };
            !facts.contains(&fact)
        });
        group
    });
    restricted.collect()
}

/// The project's optional components, which decide the products a
/// requirement can be in. An object is optional when it is an optional
/// component or sits below one.
///
/// It holds two maps, linear in the objects, rather than every object's
/// whole chain, which would grow with the square of a chain's depth.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Optional {
    /// The lowest optional component at or above each optional object.
    lowest: BTreeMap<String, String>,
    /// The lowest optional component above each optional component, if
    /// there is one.
    above: BTreeMap<String, String>,
}

impl Optional {
    /// Every optional component, sorted.
    pub fn components(&self) -> BTreeSet<String> {
        self.lowest
            .iter()
            .filter(|(object, lowest)| object == lowest)
            .map(|(object, _)| object.clone())
            .collect()
    }

    /// The optional components at or above `object`, from the lowest up:
    /// it is present in a product exactly when they all are. None when it
    /// is in every product. The walk stops at a component it has seen, so
    /// a cycle `entail check` flags cannot loop.
    pub fn needs(&self, object: &str) -> Vec<String> {
        let mut found: Vec<String> = Vec::new();
        let mut seen = BTreeSet::new();
        let mut at = self.lowest.get(object);
        while let Some(component) = at.filter(|&c| seen.insert(c)) {
            found.push(component.clone());
            at = self.above.get(component);
        }
        found
    }
}

/// The optional components `definitions` give, as [`Optional`].
///
/// It expects definitions `entail check` passes. An object's first owner
/// counts, and an object in or below a cycle of components counts as not
/// optional, as `entail check` has it, since the cycle is flagged.
pub fn optional<'a>(definitions: impl IntoIterator<Item = &'a Definition>) -> Optional {
    let objects = index(definitions);
    let mut owner: BTreeMap<&str, (&str, bool)> = BTreeMap::new();
    for (name, object) in &objects {
        for property in &object.properties {
            if let PropertyKind::Component {
                object: component,
                optional,
            } = &property.kind
            {
                owner
                    .entry(component.text.as_str())
                    .or_insert((name, *optional));
            }
        }
    }
    // Each object's lowest optional component at or above it, worked out
    // once: a walk up stops at an object already settled, so every object
    // is walked once. `None` inside means it is in every product, or is in
    // or below a cycle.
    let mut lowest: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    let mut cyclic: BTreeSet<&str> = BTreeSet::new();
    for &(name, _) in &objects {
        let mut path = Vec::new();
        let mut on_path = BTreeSet::new();
        let mut at = Some(name);
        let (mut below, in_cycle) = loop {
            let Some(object) = at else {
                break (None, false);
            };
            if let Some(&known) = lowest.get(object) {
                break (known, cyclic.contains(object));
            }
            if !on_path.insert(object) {
                break (None, true);
            }
            path.push(object);
            at = owner.get(object).map(|&(next, _)| next);
        };
        // Settle the walk from the top down.
        for &object in path.iter().rev() {
            if in_cycle {
                cyclic.insert(object);
            } else if let Some(&(_, true)) = owner.get(object) {
                below = Some(object);
            }
            lowest.insert(object, below);
        }
    }
    let mut found = Optional::default();
    for (&object, &component) in &lowest {
        let Some(component) = component else {
            continue;
        };
        found
            .lowest
            .insert(String::from(object), String::from(component));
        if object == component
            && let Some(&(next, _)) = owner.get(object)
            && let Some(Some(up)) = lowest.get(next)
        {
            found.above.insert(String::from(object), String::from(*up));
        }
    }
    found
}

/// The first object of each name, in source order, unless an enum of the
/// name comes first.
fn index<'a>(definitions: impl IntoIterator<Item = &'a Definition>) -> Vec<(&'a str, &'a Object)> {
    let mut defined = BTreeSet::new();
    let mut objects = Vec::new();
    for definition in definitions {
        let name = definition.name().text.as_str();
        if defined.insert(name)
            && let Definition::Object(object) = definition
        {
            objects.push((name, object));
        }
    }
    objects
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::Trace;
    use alloc::string::ToString;
    use entail_dsl::Quantifier;

    fn state(subject: &str, value: &str) -> Fact {
        Fact::State {
            subject: subject.to_string(),
            value: value.to_string(),
        }
    }

    /// A requirement on `response`, in a scope of `scope`.
    fn formal(scope: &[Fact], response: Fact) -> Formal {
        Formal {
            components: Vec::new(),
            scope: scope.iter().map(|fact| Vec::from([fact.clone()])).collect(),
            trigger: None,
            negated: false,
            response: Vec::from([response]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        }
    }

    /// Each group as `subject.name=values`.
    fn shown(src: &str, formals: &[Formal]) -> Vec<String> {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        groups(&spec.definitions, &kinds, formals)
            .into_iter()
            .map(|g| alloc::format!("{}.{}={}", g.subject, g.name, g.values.join("|")))
            .collect()
    }

    const ONTOLOGY: &str = "enum Health = Ok | Bad\nenum Load = Low | High\n\
                            object Probe { mode = On | Off\nhealth: Health\nx()\n\
                            power = Mains | Battery }\n\
                            object Pump { load: Load\nspeed = Slow | Fast\non e() }";

    #[test]
    fn gives_each_named_subject_the_groups_with_a_named_value() {
        let action = Fact::Action {
            system: "Pump".to_string(),
            action: "x".to_string(),
            object: None,
        };
        // A scope and a response both name subjects; an action does not.
        let formals = [
            formal(&[state("Probe", "On")], action),
            formal(&[], state("Probe", "Bad")),
        ];
        // Only groups with a value named for the subject, in source
        // order: `Probe` names no `power` value.
        assert_eq!(
            shown(ONTOLOGY, &formals),
            ["Probe.mode=On|Off", "Probe.health=Ok|Bad"]
        );
        // A group typed by an enum and one with its own values.
        let formals = [formal(&[state("Pump", "Fast")], state("Pump", "Low"))];
        assert_eq!(
            shown(ONTOLOGY, &formals),
            ["Pump.load=Low|High", "Pump.speed=Slow|Fast"]
        );
        // A value of another object's group gives this one nothing.
        let formals = [formal(&[], state("Pump", "On"))];
        assert_eq!(shown(ONTOLOGY, &formals), Vec::<String>::new());
        assert_eq!(shown(ONTOLOGY, &[]), Vec::<String>::new());
    }

    #[test]
    fn a_member_has_one_group_for_each_reference_list_that_can_hold_it() {
        let src = "object Site { has users: User[]\nhas guests: Guest[] }\n\
                   union Person = User | Guest\n\
                   object Door { allowed: Person[]\ndenied: User[]\nhas keys: User[] }\n\
                   object User { mode = On | Off }\nobject Guest {}";
        let member = |subject: &str, value: &str| state(subject, value);
        // A membership named for a subject gives it that list's group,
        // after its own groups; a union's list holds each of its objects.
        let formals = [formal(
            &[member("User", "in denied of Door")],
            member("Guest", "not in allowed of Door"),
        )];
        assert_eq!(
            shown(src, &formals),
            [
                "Guest.allowed of Door=in allowed of Door|not in allowed of Door",
                "User.denied of Door=in denied of Door|not in denied of Door",
            ]
        );
        // A scope over a list reads membership that no fact names.
        let mut scoped = formal(&[state("User", "On")], state("User", "Off"));
        scoped.reach.scope = Vec::from([Some(crate::formal::Reach {
            kinds: Vec::from(["User".to_string()]),
            quantifier: Some(Quantifier::Some),
            scope: Some(Scope {
                relation: Relation::Member("in denied of Door".to_string()),
                of: crate::formal::Of::Object("Door".to_string()),
            }),
        })]);
        assert_eq!(
            shown(src, &[scoped]),
            [
                "User.mode=On|Off",
                "User.denied of Door=in denied of Door|not in denied of Door",
            ]
        );
        let formals = [formal(
            &[state("User", "On")],
            member("User", "in allowed of Door"),
        )];
        assert_eq!(
            shown(src, &formals),
            [
                "User.mode=On|Off",
                "User.allowed of Door=in allowed of Door|not in allowed of Door",
            ]
        );
    }

    #[test]
    fn a_pin_rules_out_the_leaves_its_value_does_not_cover() {
        let src = "enum Market = EU | US\nenum Market.EU = Germany | France\n\
                   object T { const market: Market\n mode = On | Off }";
        let (spec, _) = entail_dsl::parse(src);
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        let formals = [formal(&[state("T", "US")], state("T", "On"))];
        let groups = groups(&spec.definitions, &kinds, &formals);
        assert!(groups[0].constant && !groups[1].constant);
        let shown = |pins: &[(&str, &str, &str)]| -> Vec<String> {
            let out = ruled_out(&groups, &kinds, pins).into_iter();
            out.map(|f| match f {
                Fact::State { value, .. } => value,
                _ => panic!(),
            })
            .collect()
        };
        assert_eq!(shown(&[("T", "market", "EU")]), ["US"]);
        assert_eq!(shown(&[("T", "market", "Germany")]), ["France", "US"]);
        assert_eq!(shown(&[("T", "market", "US")]), ["France", "Germany"]);
        // A pin of a group no requirement reads, or of another subject's.
        assert_eq!(
            shown(&[("T", "tier", "Gold"), ("U", "market", "EU")]),
            Vec::<String>::new()
        );
        assert_eq!(shown(&[]), Vec::<String>::new());
    }

    #[test]
    fn a_restricted_product_judges_each_of_its_steps_as_before() {
        use crate::eval::{Verdict, applies, evaluate, moved};
        use crate::smt::tests::{
            groups, judged, kind_groups, kind_pool, kind_universe, pool, universe,
        };
        let ruled =
            |values: &[&str]| -> BTreeSet<Fact> { values.iter().map(|v| state("T", v)).collect() };
        let cases = [
            (groups(), universe(), pool(), ruled(&["Cold"])),
            (
                kind_groups(),
                kind_universe(),
                kind_pool(),
                ruled(&["High"]),
            ),
            (
                kind_groups(),
                kind_universe(),
                kind_pool(),
                ruled(&["Low", "Off"]),
            ),
        ];
        let mut dropped = 0;
        for (groups, universe, pool, facts) in cases {
            let restricted = restrict_groups(&groups, &facts);
            // The product's steps: none holds a fact it rules out.
            let steps: Vec<&Trace> = universe
                .iter()
                .filter(|t| judged(&groups, t))
                .filter(|t| t.ticks.iter().all(|tick| tick.is_disjoint(&facts)))
                .collect();
            for t in &steps {
                assert!(judged(&restricted, t));
            }
            // A step that holds one leaves the restricted groups no value,
            // so the encoding never finds it.
            let excluded = universe
                .iter()
                .filter(|t| judged(&groups, t) && !steps.contains(t));
            for t in excluded {
                assert!(!judged(&restricted, t), "{t:?}");
            }
            // A response never names a `const` group, so never a fact a
            // pin rules out.
            let pool: Vec<&Formal> = pool
                .iter()
                .filter(|f| f.response.iter().all(|fact| !facts.contains(fact)))
                .collect();
            let narrowed: Vec<Option<Formal>> = pool.iter().map(|f| restrict(f, &facts)).collect();
            dropped += narrowed.iter().filter(|r| r.is_none()).count();
            for (formal, narrowed) in pool.iter().zip(&narrowed) {
                for &t in &steps {
                    let verdict = evaluate(formal, &groups, t);
                    let (now, on) = match narrowed {
                        Some(r) => (evaluate(r, &restricted, t), applies(r, t)),
                        None => (Verdict::Holds, false),
                    };
                    assert_eq!(now, verdict, "{formal:?} {t:?}");
                    assert_eq!(on, applies(formal, t), "{formal:?} {t:?}");
                }
            }
            for (i, a) in pool.iter().enumerate().step_by(7) {
                let original: Vec<Formal> = [*a, pool[(i * 5 + 3) % pool.len()]]
                    .map(Formal::clone)
                    .into();
                let kept: Vec<Formal> = original
                    .iter()
                    .filter_map(|f| restrict(f, &facts))
                    .collect();
                for &t in &steps {
                    assert_eq!(
                        moved(&kept, &restricted, t).is_none(),
                        moved(&original, &groups, t).is_none(),
                        "{original:?} {t:?}"
                    );
                }
            }
        }
        assert!(dropped > 0);
    }

    #[test]
    fn a_group_typed_by_an_enum_holds_its_leaves() {
        let src = "enum Health = Ok | Bad\nenum Health.Bad = Worn | Broken\n\
                   object P { health: Health }";
        let formals = [formal(&[], state("P", "Worn"))];
        assert_eq!(shown(src, &formals), ["P.health=Ok|Worn|Broken"]);
    }

    #[test]
    fn takes_first_definitions_and_skips_what_check_flags() {
        let formals = [formal(&[state("A", "Z")], state("A", "X"))];
        // The first object `A` counts, and so does its first `m`.
        let src = "object A { m = X | Y\nm = Z }\nobject A { n = Z }\nenum A = Z";
        assert_eq!(shown(src, &formals), ["A.m=X|Y"]);
        // An enum first defines `A`, so the object has no groups.
        let src = "enum A = X\nobject A { m = X }";
        assert_eq!(shown(src, &formals), Vec::<String>::new());
        // A type that names no enum gives no group.
        let src = "object A { m: B\nn: A\no = Z }";
        assert_eq!(shown(src, &formals), ["A.o=Z"]);
        // A value repeated in its group, which `entail check` flags, is
        // kept once, so the group can still hold.
        let src = "object A { m = X | Y | X }";
        assert_eq!(shown(src, &formals), ["A.m=X|Y"]);
        let src = "enum E = Z | X | Z\nobject A { m: E }";
        assert_eq!(shown(src, &formals), ["A.m=Z|X"]);
    }

    /// Each object of `src` that is optional, as `object=components`,
    /// from the lowest component up, then every optional component.
    fn optional_of(src: &str) -> (Vec<String>, Vec<String>) {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        let found = optional(&spec.definitions);
        let mut names: Vec<&str> = spec
            .definitions
            .iter()
            .map(|d| d.name().text.as_str())
            .collect();
        names.sort_unstable();
        names.dedup();
        let needs = names
            .into_iter()
            .map(|o| (o, found.needs(o)))
            .filter(|(_, needs)| !needs.is_empty())
            .map(|(o, needs)| alloc::format!("{o}={}", needs.join(",")))
            .collect();
        (needs, found.components().into_iter().collect())
    }

    fn strings(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn lists_the_optional_components_at_or_above_each_object() {
        let src = "object T { has d?: D\nhas p: P }\nobject D { has l: L }\n\
                   object L { has b?: B }\nobject B { has c: C }\nobject C {}\nobject P {}";
        // `P` is in every product, and so is `T`, which nothing has.
        assert_eq!(
            optional_of(src),
            (
                strings(&["B=B,D", "C=B,D", "D=D", "L=D"]),
                strings(&["B", "D"])
            )
        );
        // The first owner counts.
        let src = "object T { has d: D }\nobject U { has d?: D }\nobject D {}";
        assert_eq!(optional_of(src), (Vec::new(), Vec::new()));
        let src = "object U { has d?: D }\nobject T { has d: D }\nobject D {}";
        assert_eq!(optional_of(src), (strings(&["D=D"]), strings(&["D"])));
        // An object in or below a cycle, which `entail check` flags, is
        // not optional, whichever object the walks start from.
        for src in [
            "object A { has b?: B }\nobject B { has aa: A\nhas c?: C }\nobject C {}",
            "object C {}\nobject B { has aa: A\nhas c?: C }\nobject A { has b?: B }",
        ] {
            assert_eq!(optional_of(src), (Vec::new(), Vec::new()), "{src}");
        }
        let src = "object A { has aa?: A }";
        assert_eq!(optional_of(src), (Vec::new(), Vec::new()));
        // Only an object's own first definition has components.
        let src = "object A { has b?: B }\nobject A { has c?: C }\nobject B {}\nobject C {}";
        assert_eq!(optional_of(src), (strings(&["B=B"]), strings(&["B"])));
        // An object that is not optional, or not defined, needs nothing.
        assert_eq!(optional(&[]).needs("X"), Vec::<String>::new());
    }

    #[test]
    fn a_deep_chain_is_settled_once() {
        // Every link optional, read from the top and from the bottom.
        let n = 5_000;
        let mut src = String::new();
        for i in 0..n {
            src.push_str(&alloc::format!("object O{i} {{ has c?: O{} }}\n", i + 1));
        }
        src.push_str(&alloc::format!("object O{n} {{}}\n"));
        let (spec, _) = entail_dsl::parse(&src);
        let found = optional(&spec.definitions);
        assert_eq!(found.components().len(), n);
        let needs = found.needs(&alloc::format!("O{n}"));
        assert_eq!(needs.len(), n);
        assert_eq!(
            (needs[0].as_str(), needs[n - 1].as_str()),
            (&*alloc::format!("O{n}"), "O1")
        );
        let reversed: Vec<Definition> = spec.definitions.into_iter().rev().collect();
        assert_eq!(optional(&reversed), found);
    }
}
