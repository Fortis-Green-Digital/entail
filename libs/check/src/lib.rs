//! Checks on parsed specs. The CLI calls [`check_project`] with every file it
//! loaded, and [`imports`] to learn which files to load.
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use entail_dsl::{Definition, Diagnostic, Related, Spec};

mod ontology;

/// What a file holds, which its extension decides.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// A `.onto.entail` file: ontology definitions, importable as a module.
    Ontology,
    /// A `.spec.entail` file: requirements. Nothing can import it.
    Spec,
}

/// One file of a project, as [`check_project`] takes it.
#[derive(Debug, Clone, Copy)]
pub struct Source<'a> {
    /// The name other files import this one by, such as `hvac.sensors` for
    /// `hvac/sensors.onto.entail` under an ontology root. Only ontology
    /// files can be imported, so a spec's module is ignored.
    pub module: Option<&'a str>,
    pub text: &'a str,
    pub role: Role,
}

/// The modules `text` imports, in source order, so the caller can load them.
pub fn imports(text: &str) -> Vec<String> {
    let (spec, _) = entail_dsl::parse(text);
    spec.imports.into_iter().map(|i| i.module.text).collect()
}

/// Checks one file on its own, as source 0, whatever it holds: its
/// definitions and requirements are checked as if each were in a file of
/// the right kind. The fuzz target checks single files this way.
pub fn check_source(src: &str) -> Vec<Diagnostic> {
    let source = Source {
        module: None,
        text: src,
        role: Role::Spec,
    };
    check_sources(&[source], false).pop().unwrap_or_default()
}

/// Parses and checks `sources` together, returning each one's diagnostics,
/// in order of where they start, at the same index as the source. A
/// [`Related`] label's `source` is an index into `sources`.
///
/// Imports resolve among the sources by module name, so the caller must
/// pass every file the others import. Requirement IDs must be unique across
/// all sources, and so are definition names; the first in `sources` order
/// keeps its ID or name. A requirement in an ontology file, or a definition
/// in a spec file, is an error.
pub fn check_project(sources: &[Source]) -> Vec<Vec<Diagnostic>> {
    check_sources(sources, true)
}

/// Checks `sources` together, holding each to its role if `roles`.
fn check_sources(sources: &[Source], roles: bool) -> Vec<Vec<Diagnostic>> {
    let mut specs = Vec::new();
    let mut diagnostics = Vec::new();
    for source in sources {
        let (spec, found) = entail_dsl::parse(source.text);
        specs.push(spec);
        diagnostics.push(found);
    }
    let modules = modules(sources, &mut diagnostics);
    let targets = resolve_imports(&specs, &modules, &mut diagnostics);
    import_cycles(sources, &specs, &targets, &mut diagnostics);
    if roles {
        misplaced_items(sources, &specs, &mut diagnostics);
    }
    // A definition in a spec file is flagged above and checked no further,
    // so one mistake gives one diagnostic.
    let definitions: Vec<(usize, &[Definition])> = specs
        .iter()
        .enumerate()
        .filter(|&(i, _)| !roles || sources[i].role == Role::Ontology)
        .map(|(i, spec)| (i, spec.definitions.as_slice()))
        .collect();
    for (i, diagnostic) in ontology::check(&definitions) {
        diagnostics[i].push(diagnostic);
    }
    duplicate_ids(&specs, &mut diagnostics);
    for found in &mut diagnostics {
        found.sort_by_key(|d| d.span.start);
    }
    diagnostics
}

/// Maps each module name to the first ontology source with that name, and
/// flags every later one.
fn modules<'a>(
    sources: &[Source<'a>],
    diagnostics: &mut [Vec<Diagnostic>],
) -> BTreeMap<&'a str, usize> {
    let mut modules = BTreeMap::new();
    for (i, source) in sources.iter().enumerate() {
        let Some(module) = source.module.filter(|_| source.role == Role::Ontology) else {
            continue;
        };
        let Some(&first) = modules.get(module) else {
            modules.insert(module, i);
            continue;
        };
        diagnostics[i].push(Diagnostic {
            message: format!("two files are module `{module}`"),
            label: "an import cannot tell them apart; rename or remove one".to_string(),
            span: 0..0,
            related: Vec::from([Related {
                source: first,
                span: 0..0,
                label: format!("imports of `{module}` find this file"),
            }]),
        });
    }
    modules
}

/// Resolves each import of each spec to the source it names, flagging the
/// ones no source answers to.
fn resolve_imports(
    specs: &[Spec],
    modules: &BTreeMap<&str, usize>,
    diagnostics: &mut [Vec<Diagnostic>],
) -> Vec<Vec<Option<usize>>> {
    let mut targets = Vec::new();
    for (i, spec) in specs.iter().enumerate() {
        let mut resolved = Vec::new();
        for import in &spec.imports {
            let module = import.module.text.as_str();
            let target = modules.get(module).copied();
            if target.is_none() {
                let path = module.replace('.', "/");
                diagnostics[i].push(Diagnostic {
                    message: format!("cannot find module `{module}`"),
                    label: format!("expected an ontology file `{path}.onto.entail`"),
                    span: import.module.span.clone(),
                    related: Vec::new(),
                });
            }
            resolved.push(target);
        }
        targets.push(resolved);
    }
    targets
}

/// Flags every import that is part of a cycle, at its `import` line, with a
/// related label at the import in the imported file that leads back.
fn import_cycles(
    sources: &[Source],
    specs: &[Spec],
    targets: &[Vec<Option<usize>>],
    diagnostics: &mut [Vec<Diagnostic>],
) {
    let edges: Vec<Vec<usize>> = targets
        .iter()
        .map(|t| t.iter().flatten().copied().collect())
        .collect();
    let component = components(&edges);
    let name = |i: usize| sources[i].module.unwrap_or_default();
    for (u, spec) in specs.iter().enumerate() {
        for (import, &target) in spec.imports.iter().zip(&targets[u]) {
            let Some(v) = target.filter(|&v| component[v] == component[u]) else {
                continue;
            };
            let span = import.span.clone();
            if u == v {
                diagnostics[u].push(Diagnostic {
                    message: format!("`{}` imports itself", name(u)),
                    label: "remove this import".to_string(),
                    span,
                    related: Vec::new(),
                });
                continue;
            }
            // Show where the cycle goes on from v: its import of u if it has
            // one, or else its first import of another module in the cycle,
            // which leads back to u. A self-import of v never leads back.
            let imports = || specs[v].imports.iter().zip(&targets[v]);
            let step = |pick: &dyn Fn(usize) -> bool| {
                imports().find_map(|(i, &t)| t.filter(|&w| pick(w)).map(|w| (i, w)))
            };
            let next =
                step(&|w| w == u).or_else(|| step(&|w| w != v && component[w] == component[v]));
            let related = next.map(|(import, w)| Related {
                source: v,
                span: import.span.clone(),
                label: format!("`{}` imports `{}` here", name(v), name(w)),
            });
            diagnostics[u].push(Diagnostic {
                message: format!(
                    "import cycle: `{}` already depends on `{}`",
                    name(v),
                    name(u)
                ),
                label: "this import closes the cycle".to_string(),
                span,
                related: related.into_iter().collect(),
            });
        }
    }
}

/// Labels each node of a graph with its strongly connected component, so two
/// nodes share a label exactly when each reaches the other. This is Tarjan's
/// algorithm with an explicit call stack, so a long import chain cannot
/// overflow the real one, and memory stays linear in nodes and edges.
fn components(edges: &[Vec<usize>]) -> Vec<usize> {
    const UNSEEN: usize = usize::MAX;
    let n = edges.len();
    // The order each node was reached in, and the earliest node still on
    // `stack` that it reaches.
    let mut index = vec![UNSEEN; n];
    let mut low = vec![UNSEEN; n];
    let mut component = vec![UNSEEN; n];
    // Nodes reached whose component is not known yet.
    let mut stack = Vec::new();
    // Each node being visited, with the edges it has yet to follow. The
    // walk is written so that no mutant of it can revisit nodes forever,
    // which would grow `calls` until the machine runs out of memory.
    let mut calls = Vec::new();
    let mut reached = 0;
    let mut found = 0;
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        index[root] = reached;
        low[root] = reached;
        reached += 1;
        stack.push(root);
        calls.push((root, edges[root].iter()));
        while let Some((v, rest)) = calls.last_mut() {
            let v = *v;
            if let Some(&w) = rest.next() {
                match index[w] {
                    UNSEEN => {
                        index[w] = reached;
                        low[w] = reached;
                        reached += 1;
                        stack.push(w);
                        calls.push((w, edges[w].iter()));
                    }
                    // Still on `stack`, so in the component being built.
                    _ if component[w] == UNSEEN => low[v] = low[v].min(index[w]),
                    _ => {}
                }
                continue;
            }
            calls.pop();
            if let Some(&(parent, _)) = calls.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                while let Some(w) = stack.pop() {
                    component[w] = found;
                    if w == v {
                        break;
                    }
                }
                found += 1;
            }
        }
    }
    component
}

/// Flags each requirement in an ontology file, at its `req`, and each
/// definition in a spec file, at its keyword.
fn misplaced_items(sources: &[Source], specs: &[Spec], diagnostics: &mut [Vec<Diagnostic>]) {
    for (i, spec) in specs.iter().enumerate() {
        if sources[i].role == Role::Spec {
            for definition in &spec.definitions {
                let (start, keyword) = match definition {
                    Definition::Class(class) => (class.span.start, "class"),
                    Definition::Action(action) => (action.span.start, "action"),
                    Definition::State(group) => (group.span.start, "state"),
                    Definition::Event(term) => (term.span.start, "event"),
                    Definition::Feature(term) => (term.span.start, "feature"),
                };
                diagnostics[i].push(Diagnostic {
                    message: "a spec file cannot hold definitions".to_string(),
                    label: format!("move this {} to a `.onto.entail` file", definition.kind()),
                    span: start..start + keyword.len(),
                    related: Vec::new(),
                });
            }
            continue;
        }
        for req in &spec.requirements {
            let start = req.span.start;
            diagnostics[i].push(Diagnostic {
                message: "an ontology file cannot hold requirements".to_string(),
                label: "move this requirement to a `.spec.entail` file".to_string(),
                span: start..start + "req".len(),
                related: Vec::new(),
            });
        }
    }
}

/// Flags each requirement whose ID an earlier one, in any source, uses.
fn duplicate_ids(specs: &[Spec], diagnostics: &mut [Vec<Diagnostic>]) {
    let mut first = BTreeMap::new();
    for (i, spec) in specs.iter().enumerate() {
        for req in &spec.requirements {
            let Some(&(source, earlier)) = first.get(req.id.text.as_str()) else {
                first.insert(req.id.text.as_str(), (i, &req.id.span));
                continue;
            };
            diagnostics[i].push(Diagnostic {
                message: format!("duplicate requirement ID `{}`", req.id.text),
                label: "an earlier requirement already uses this ID".to_string(),
                span: req.id.span.clone(),
                related: Vec::from([Related {
                    source,
                    span: earlier.clone(),
                    label: "first used here".to_string(),
                }]),
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn ontology<'a>(module: &'a str, text: &'a str) -> Source<'a> {
        Source {
            module: Some(module),
            text,
            role: Role::Ontology,
        }
    }

    fn spec(text: &str) -> Source<'_> {
        Source {
            module: None,
            text,
            role: Role::Spec,
        }
    }

    /// Each diagnostic as its source index and the text under its span.
    fn flagged<'a>(sources: &[Source<'a>], found: &[Vec<Diagnostic>]) -> Vec<(usize, &'a str)> {
        let mut flagged = Vec::new();
        for (i, diagnostics) in found.iter().enumerate() {
            for d in diagnostics {
                flagged.push((i, &sources[i].text[d.span.clone()]));
            }
        }
        flagged
    }

    #[test]
    fn flags_each_repeat_of_an_id_after_the_first() {
        let src = r#"
            req A-1 { the Heater shall turn-on }
            req A-2 { the Heater shall turn-off }
            req A-1 { the Heater shall stay-on }
            req A-1 { the Heater shall stay-off }
        "#;
        let diagnostics = check_source(src);
        let flagged: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        let repeats: Vec<usize> = src.match_indices("A-1").skip(1).map(|(i, _)| i).collect();
        assert_eq!(flagged, repeats);
        assert_eq!(diagnostics[0].message, "duplicate requirement ID `A-1`");
        let first = src.find("A-1").unwrap();
        for d in &diagnostics {
            let [related] = d.related.as_slice() else {
                panic!("expected one related label, got {d:?}");
            };
            assert_eq!((related.source, related.span.start), (0, first));
            assert_eq!(&src[related.span.clone()], "A-1");
            assert_eq!(related.label, "first used here");
        }
    }

    #[test]
    fn reports_parse_and_check_diagnostics_in_source_order() {
        let src = r#"
            req A-1 { the Heater shall turn-on }
            req A-1 { the Heater shall turn-off }
            req A-2 { the Heater "broken" }
        "#;
        let messages: Vec<String> = check_source(src).into_iter().map(|d| d.message).collect();
        assert_eq!(
            messages,
            ["duplicate requirement ID `A-1`", "unexpected \"broken\""]
        );
    }

    #[test]
    fn requirement_ids_are_unique_across_the_project() {
        let sources = [
            spec("req A-1 { the H shall x }"),
            spec("req B-1 { the H shall x }\nreq A-1 { the H shall y }"),
            spec("req B-1 { the H shall z }"),
        ];
        let found = check_project(&sources);
        assert_eq!(flagged(&sources, &found), [(1, "A-1"), (2, "B-1")]);
        let related: Vec<(usize, usize)> = found
            .iter()
            .flatten()
            .flat_map(|d| d.related.iter().map(|r| (r.source, r.span.start)))
            .collect();
        assert_eq!(related, [(0, 4), (1, 4)]);
    }

    #[test]
    fn names_a_missing_module_and_the_file_it_expected() {
        let sources = [
            ontology("devices", ""),
            spec("import devices\nimport hvac.sensors\nimport thermostat\nreq A { the H shall x }"),
            // A spec cannot be imported, whatever module it is given.
            Source {
                module: Some("thermostat"),
                text: "",
                role: Role::Spec,
            },
        ];
        let found = check_project(&sources);
        assert_eq!(
            flagged(&sources, &found),
            [(1, "hvac.sensors"), (1, "thermostat")]
        );
        let d = &found[1][0];
        assert_eq!(d.message, "cannot find module `hvac.sensors`");
        assert_eq!(
            d.label,
            "expected an ontology file `hvac/sensors.onto.entail`"
        );
        assert_eq!(
            imports(sources[1].text),
            ["devices", "hvac.sensors", "thermostat"]
        );
    }

    #[test]
    fn a_second_file_with_the_same_module_is_flagged_and_never_imported() {
        let sources = [
            ontology("a", "import b"),
            ontology("b", "import a"),
            // Were imports of `b` to find this file, `a` would have no cycle.
            ontology("b", ""),
        ];
        let found = check_project(&sources);
        assert_eq!(
            flagged(&sources, &found),
            [(0, "import b"), (1, "import a"), (2, "")]
        );
        let d = &found[2][0];
        assert_eq!(d.message, "two files are module `b`");
        let [related] = d.related.as_slice() else {
            panic!("{d:?}");
        };
        assert_eq!((related.source, related.span.clone()), (1, 0..0));
        assert_eq!(related.label, "imports of `b` find this file");
    }

    #[test]
    fn explains_each_import_in_a_cycle_and_where_it_leads_back() {
        let sources = [
            ontology("a", "import b"),
            ontology("b", "import c\nimport a"),
            ontology("c", "import d\nimport b\nimport c"),
            ontology("d", ""),
            spec("import a"),
        ];
        let found = check_project(&sources);
        // `c` imports `d`, outside the cycle, and the spec only uses it.
        assert_eq!(
            flagged(&sources, &found),
            [
                (0, "import b"),
                (1, "import c"),
                (1, "import a"),
                (2, "import b"),
                (2, "import c")
            ]
        );
        let a = &found[0][0];
        assert_eq!(a.message, "import cycle: `b` already depends on `a`");
        assert_eq!(a.label, "this import closes the cycle");
        let [related] = a.related.as_slice() else {
            panic!("{a:?}");
        };
        // `b` imports `a` itself, which beats its earlier import of `c`.
        assert_eq!(related.source, 1);
        assert_eq!(&sources[1].text[related.span.clone()], "import a");
        assert_eq!(related.label, "`b` imports `a` here");
        // From `b` to `c`, the cycle goes on past `c`'s import of `d`.
        let b = &found[1][0];
        assert_eq!(b.message, "import cycle: `c` already depends on `b`");
        assert_eq!(&sources[2].text[b.related[0].span.clone()], "import b");
        let itself = &found[2][1];
        assert_eq!(itself.message, "`c` imports itself");
        assert_eq!(itself.label, "remove this import");
        assert_eq!(itself.related, []);
    }

    #[test]
    fn a_cycle_goes_on_past_a_self_import_to_another_module() {
        let sources = [
            ontology("x", "import y"),
            ontology("y", "import y\nimport z"),
            ontology("z", "import x"),
        ];
        let found = check_project(&sources);
        let x = &found[0][0];
        assert_eq!(x.message, "import cycle: `y` already depends on `x`");
        let related: Vec<(&str, &str)> = x
            .related
            .iter()
            .map(|r| (&sources[r.source].text[r.span.clone()], r.label.as_str()))
            .collect();
        assert_eq!(related, [("import z", "`y` imports `z` here")]);
    }

    /// A small deterministic random number generator.
    fn next(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *seed >> 33
    }

    #[test]
    fn flags_exactly_the_imports_whose_module_leads_back() {
        let mut seed = 7;
        for round in 0..300 {
            let n = 1 + (next(&mut seed) % 7) as usize;
            let names: Vec<String> = (0..n).map(|i| format!("m{i}")).collect();
            let mut edges = vec![Vec::new(); n];
            let texts: Vec<String> = (0..n)
                .map(|u| {
                    let mut text = String::new();
                    for _ in 0..next(&mut seed) % 4 {
                        let v = (next(&mut seed) % n as u64) as usize;
                        edges[u].push(v);
                        text.push_str(&format!("import m{v}\n"));
                    }
                    text
                })
                .collect();
            let sources: Vec<Source> = (0..n).map(|i| ontology(&names[i], &texts[i])).collect();
            // Which nodes each node reaches, by repeated relaxation.
            let mut reach: Vec<BTreeSet<usize>> =
                edges.iter().map(|e| e.iter().copied().collect()).collect();
            for _ in 0..n {
                for u in 0..n {
                    let more: Vec<usize> =
                        reach[u].iter().flat_map(|&v| reach[v].clone()).collect();
                    reach[u].extend(more);
                }
            }
            let mut expected = Vec::new();
            for (u, targets) in edges.iter().enumerate() {
                for &v in targets {
                    expected.push((u, reach[v].contains(&u)));
                }
            }
            let found = check_project(&sources);
            let mut actual = Vec::new();
            for (u, targets) in edges.iter().enumerate() {
                let lines: Vec<usize> = texts[u].match_indices("import").map(|(i, _)| i).collect();
                for (k, _) in targets.iter().enumerate() {
                    let cyclic = found[u].iter().any(|d| d.span.start == lines[k]);
                    actual.push((u, cyclic));
                }
            }
            assert_eq!(actual, expected, "round {round}: {edges:?}");
        }
    }

    #[test]
    fn a_long_import_chain_does_not_overflow_the_stack() {
        let n = 20_000;
        let names: Vec<String> = (0..n).map(|i| format!("m{i}")).collect();
        let texts: Vec<String> = (0..n).map(|i| format!("import m{}", (i + 1) % n)).collect();
        let sources: Vec<Source> = (0..n).map(|i| ontology(&names[i], &texts[i])).collect();
        let found = check_project(&sources);
        assert!(found.iter().all(|d| d.len() == 1));
        assert_eq!(
            found[n - 1][0].message,
            "import cycle: `m0` already depends on `m19999`"
        );
    }

    #[test]
    fn a_requirement_in_an_ontology_file_is_flagged_at_its_req() {
        let text = "import b\nreq A { the H shall x }";
        let sources = [ontology("a", text), ontology("b", ""), spec(text)];
        let found = check_project(&sources);
        assert_eq!(flagged(&sources, &found), [(0, "req"), (2, "A")]);
        assert_eq!(
            found[0][0].message,
            "an ontology file cannot hold requirements"
        );
        assert_eq!(
            found[0][0].label,
            "move this requirement to a `.spec.entail` file"
        );
    }

    #[test]
    fn a_definition_in_a_spec_file_is_flagged_at_its_keyword_and_nothing_else() {
        let text = "class A : Missing\naction go(Missing)\nstate Mode of Missing = On\n\
                    event E\nfeature F\nreq R { the A shall go }";
        let sources = [spec(text)];
        let found = check_project(&sources);
        assert_eq!(
            flagged(&sources, &found),
            [
                (0, "class"),
                (0, "action"),
                (0, "state"),
                (0, "event"),
                (0, "feature")
            ]
        );
        let labels: Vec<&str> = found[0].iter().map(|d| d.label.as_str()).collect();
        assert_eq!(labels[2], "move this state group to a `.onto.entail` file");
        assert_eq!(labels[0], "move this class to a `.onto.entail` file");
        assert!(
            found[0]
                .iter()
                .all(|d| d.message == "a spec file cannot hold definitions")
        );
        // On its own, a file may hold both, and its definitions are checked.
        let alone: Vec<String> = check_source(text).into_iter().map(|d| d.message).collect();
        assert_eq!(
            alone,
            [
                "`Missing` is not defined",
                "`Missing` is not defined",
                "`Missing` is not defined"
            ]
        );
    }

    #[test]
    fn definitions_are_checked_across_the_project() {
        let sources = [
            ontology(
                "devices",
                "class Device : Gadget\nclass Gadget : Thermostat\nevent E",
            ),
            ontology(
                "thermostat",
                "import devices\nclass Thermostat : Device\nclass E\naction log(Device)",
            ),
            spec("import thermostat\nreq R { the Thermostat shall log Device }"),
        ];
        let found = check_project(&sources);
        // The cycle runs through both modules and is reported once, in the
        // file of the class that comes first.
        assert_eq!(flagged(&sources, &found), [(0, "Gadget"), (1, "E")]);
        let cycle = &found[0][0];
        assert_eq!(cycle.message, "`Device` is a subclass of itself");
        let related: Vec<(usize, &str)> = cycle
            .related
            .iter()
            .map(|r| (r.source, &sources[r.source].text[r.span.clone()]))
            .collect();
        assert_eq!(related, [(0, "Thermostat"), (1, "Device")]);
        let duplicate = &found[1][0];
        assert_eq!(duplicate.message, "`E` is already defined as an event");
        let [first] = duplicate.related.as_slice() else {
            panic!("{duplicate:?}");
        };
        assert_eq!(
            (first.source, &sources[0].text[first.span.clone()]),
            (0, "E")
        );
    }
}
