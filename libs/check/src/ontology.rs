//! Checks within one file's ontology definitions: duplicate names, names
//! that do not resolve to a class, duplicate state values, and subclass
//! cycles.
//!
//! Every walk is iterative and every table is linear in the number of
//! definitions, because a long subclass chain is the easiest way for an
//! input to blow the stack or the fuzz target's memory bound.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use entail_dsl::{Class, Definition, Diagnostic, Related, Text};

/// Checks `definitions`, which come in source order.
pub(crate) fn check(definitions: &[Definition]) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    // The first definition of each name. Later ones are duplicates, and the
    // checks below skip them so one mistake gives one diagnostic.
    let mut defined: BTreeMap<&str, &Definition> = BTreeMap::new();
    let mut firsts = Vec::new();
    for definition in definitions {
        let name = definition.name();
        if let Some(first) = defined.get(name.text.as_str()) {
            diagnostics.push(Diagnostic {
                message: format!(
                    "`{}` is already defined as {}",
                    name.text,
                    with_article(first.kind())
                ),
                label: "rename or remove this definition".to_string(),
                span: name.span.clone(),
                related: vec![related(first.name(), "first defined here".to_string())],
            });
            continue;
        }
        defined.insert(&name.text, definition);
        firsts.push(definition);
    }
    for definition in &firsts {
        let (reference, role) = match definition {
            Definition::Class(Class {
                superclass: Some(superclass),
                ..
            }) => (superclass, "a superclass"),
            Definition::Action(action) => match &action.object {
                Some(object) => (object, "an action's object"),
                None => continue,
            },
            Definition::State(group) => (&group.owner, "a state group's owner"),
            _ => continue,
        };
        diagnostics.extend(not_a_class(&defined, reference, role));
    }
    diagnostics.extend(duplicate_values(&firsts));
    diagnostics.extend(subclass_cycles(&firsts));
    diagnostics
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

fn related(at: &Text, label: String) -> Related {
    Related {
        source: 0,
        span: at.span.clone(),
        label,
    }
}

/// The diagnostic for `reference`, which must name a class as `role`,
/// unless it does.
fn not_a_class(
    defined: &BTreeMap<&str, &Definition>,
    reference: &Text,
    role: &str,
) -> Option<Diagnostic> {
    let name = &reference.text;
    let (message, related) = match defined.get(name.as_str()) {
        Some(Definition::Class(_)) => return None,
        Some(other) => (
            format!("`{name}` is {}, not a class", with_article(other.kind())),
            vec![related(other.name(), "defined here".to_string())],
        ),
        None => (format!("`{name}` is not defined"), Vec::new()),
    };
    Some(Diagnostic {
        message,
        label: format!("{role} must be a class"),
        span: reference.span.clone(),
        related,
    })
}

/// Flags a state value that an earlier group of the same owner, or the
/// same group, already has. Values are scoped by owner, so two owners may
/// share one.
fn duplicate_values(firsts: &[&Definition]) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut seen: BTreeMap<(&str, &str), &Text> = BTreeMap::new();
    for definition in firsts {
        let Definition::State(group) = definition else {
            continue;
        };
        let owner = group.owner.text.as_str();
        // Each diagnostic names only the value at its own span, never the
        // owner or group, so many repeats of a value cannot multiply a long
        // name: memory stays linear in the input.
        for value in &group.values {
            let Some(earlier) = seen.get(&(owner, value.text.as_str())) else {
                seen.insert((owner, &value.text), value);
                continue;
            };
            diagnostics.push(Diagnostic {
                message: format!("`{}` is already a state of this owner", value.text),
                label: "a value must be unique among its owner's state groups".to_string(),
                span: value.span.clone(),
                related: vec![related(earlier, "first defined here".to_string())],
            });
        }
    }
    diagnostics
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
/// comes first in the source. Each class has at most one superclass, so
/// every class is walked once, and the walk keeps one path.
fn subclass_cycles(firsts: &[&Definition]) -> Vec<Diagnostic> {
    let classes: Vec<&Class> = firsts
        .iter()
        .filter_map(|definition| match definition {
            Definition::Class(class) => Some(class),
            _ => None,
        })
        .collect();
    let index: BTreeMap<&str, usize> = classes
        .iter()
        .enumerate()
        .map(|(i, class)| (class.name.text.as_str(), i))
        .collect();
    // Each class's superclass, as its index and the text that names it.
    let parents: Vec<Option<(usize, &Text)>> = classes
        .iter()
        .map(|class| {
            let reference = class.superclass.as_ref()?;
            Some((*index.get(reference.text.as_str())?, reference))
        })
        .collect();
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
                    diagnostics.extend(cycle_diagnostic(&classes, &parents, &path[from..]));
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
/// the source, with a related label at each other superclass.
fn cycle_diagnostic(
    classes: &[&Class],
    parents: &[Option<(usize, &Text)>],
    cycle: &[usize],
) -> Option<Diagnostic> {
    // Indices follow the source, so the smallest came first.
    let start = (0..cycle.len()).min_by_key(|&k| cycle[k])?;
    let mut steps = cycle[start..]
        .iter()
        .chain(&cycle[..start])
        .map(|&i| Some((&classes[i].name.text, parents[i]?.1)));
    let (name, reference) = steps.next()??;
    let related_labels: Vec<Related> = steps
        .flatten()
        .map(|(class, parent)| {
            let label = format!("`{class}` is a subclass of `{}`", parent.text);
            related(parent, label)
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
    Some(Diagnostic {
        message,
        label,
        span: reference.span.clone(),
        related: related_labels,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;

    fn checked(src: &str) -> Vec<Diagnostic> {
        let (spec, parsed) = entail_dsl::parse(src);
        assert_eq!(parsed, [], "{src:?}");
        let mut diagnostics = check(&spec.definitions);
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
                   state Power of Thermostat = On | Off\nstate Power2 of Device = On | Idle\n\
                   event E\nfeature F\naction log(Reading)\naction shut-down";
        assert_eq!(checked(src), []);
    }

    #[test]
    fn every_kind_shares_one_namespace() {
        let src = "class X\naction X\nstate X of X = A\nevent X\nfeature X\nevent Y\nclass Y";
        let at: Vec<usize> = src.match_indices('X').map(|(i, _)| i).collect();
        let diagnostics = checked(src);
        let starts: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        // The owner `X` of the state group is a class, so it is fine.
        assert_eq!(
            starts,
            [at[1], at[2], at[4], at[5], src.rfind('Y').unwrap()]
        );
        for d in &diagnostics[..4] {
            assert_eq!(d.message, "`X` is already defined as a class");
            assert_eq!(d.related[0].span.start, at[0]);
        }
        assert_eq!(
            shown(src, &diagnostics[4..]),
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
            ("state a of C = V\nclass C\nclass a", "a state group"),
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
            "`M` is already defined as a state group"
        );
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
        let diagnostics = check(&spec.definitions);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].message, "`C0` is a subclass of itself");
    }
}
