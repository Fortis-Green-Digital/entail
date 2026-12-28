//! Checks on parsed specs. The CLI calls [`check_project`] with every file it
//! loaded, and [`imports`] to learn which files to load.
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use entail_dsl::{Definition, Diagnostic, Related, Requirement, Response, Span, Spec, Trigger};

mod ontology;

/// A name in one source that names a definition, so an editor can go from
/// one to the other.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    /// The name, in the source it is in.
    pub span: Span,
    /// The index of the source that defines it.
    pub source: usize,
    /// The definition's name in that source, or `0..0`, the start of the
    /// file, for an `import`, which names a whole module.
    pub target: Span,
}

/// What [`check_project`] found, each at the same index as its source.
#[derive(Debug, Clone, Default)]
pub struct Checked {
    /// Each source's diagnostics, in order of where they start.
    pub diagnostics: Vec<Vec<Diagnostic>>,
    /// Each source's links, in order of where they start.
    pub links: Vec<Vec<Link>>,
}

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
    /// Whether the caller shows this file's diagnostics. A problem that
    /// spans several files, such as an import cycle, is reported at one of
    /// them, so the core picks one the caller shows.
    pub reported: bool,
}

/// The modules `text` imports, in source order, so the caller can load them.
pub fn imports(text: &str) -> Vec<String> {
    let (spec, _) = entail_dsl::parse(text);
    spec.imports.into_iter().map(|i| i.module.text).collect()
}

/// One feature a product in `entail.toml` lists, at `span` in that file.
#[derive(Debug, Clone)]
pub struct Listed<'a> {
    pub product: &'a str,
    pub feature: &'a str,
    pub span: Span,
}

/// A diagnostic, with spans into `entail.toml`, for each of `listed` that
/// `sources`' ontology files do not define as a feature, in order of span.
/// A product's features belong to no file, so they follow no imports: a
/// feature anywhere in the ontology counts.
pub fn check_products(sources: &[Source], listed: &[Listed]) -> Vec<Diagnostic> {
    // What each name is, preferring the shared namespace, where a feature
    // lives, to state group names and values, which are scoped by owner.
    let mut kinds: BTreeMap<&str, &'static str> = BTreeMap::new();
    let mut scoped: BTreeMap<String, &'static str> = BTreeMap::new();
    let specs: Vec<Spec> = sources
        .iter()
        .filter(|s| s.role == Role::Ontology)
        .map(|s| entail_dsl::parse(s.text).0)
        .collect();
    for definition in specs.iter().flat_map(|s| &s.definitions) {
        let Definition::State(group) = definition else {
            kinds
                .entry(&definition.name().text)
                .or_insert(definition.kind());
            continue;
        };
        scoped
            .entry(group.name.text.clone())
            .or_insert("state group");
        for value in &group.values {
            scoped.entry(value.text.clone()).or_insert("state value");
        }
    }
    let mut found = Vec::new();
    for item in listed {
        let kind = kinds.get(item.feature).or(scoped.get(item.feature));
        let what = match kind.copied() {
            Some("feature") => continue,
            Some(kind) => {
                let article = if kind.starts_with(['a', 'e']) {
                    "an"
                } else {
                    "a"
                };
                format!("which is {article} {kind}, not a feature")
            }
            None => "which the ontology does not define".to_string(),
        };
        let (product, feature) = (item.product, item.feature);
        found.push(Diagnostic {
            message: format!("product `{product}` lists `{feature}`, {what}"),
            label: "list a feature the ontology defines".to_string(),
            span: item.span.clone(),
            related: Vec::new(),
        });
    }
    found.sort_by_key(|d| d.span.start);
    found
}

/// Checks one file on its own, as source 0, whatever it holds: its
/// definitions and requirements are checked as if each were in a file of
/// the right kind. The fuzz target checks single files this way.
pub fn check_source(src: &str) -> Vec<Diagnostic> {
    let source = Source {
        module: None,
        text: src,
        role: Role::Spec,
        reported: true,
    };
    check_sources(&[source], false)
        .diagnostics
        .pop()
        .unwrap_or_default()
}

/// Parses and checks `sources` together, returning each one's diagnostics
/// and links, in order of where they start, at the same index as the
/// source. A [`Related`] label's `source` and a [`Link`]'s are indices into
/// `sources`. A name links to the definition it names wherever the checks
/// find one, even when they flag the name, as one of the wrong kind or one
/// from a module the file does not import.
///
/// Imports resolve among the sources by module name, so the caller must
/// pass every file the others import. Requirement IDs must be unique across
/// all sources, and so are definition names; the first in `sources` order
/// keeps its ID or name. A requirement in an ontology file, or a definition
/// in a spec file, is an error.
pub fn check_project(sources: &[Source]) -> Checked {
    check_sources(sources, true)
}

/// Checks `sources` together, holding each to its role if `roles`.
fn check_sources(sources: &[Source], roles: bool) -> Checked {
    let mut specs = Vec::new();
    let mut diagnostics = Vec::new();
    for (i, source) in sources.iter().enumerate() {
        let (spec, mut found) = entail_dsl::parse(source.text);
        // The parser sees one file, so its related labels say source 0.
        for related in found.iter_mut().flat_map(|d| &mut d.related) {
            related.source = i;
        }
        specs.push(spec);
        diagnostics.push(found);
    }
    let modules = modules(sources, &mut diagnostics);
    let targets = resolve_imports(&specs, &modules, &mut diagnostics);
    import_cycles(sources, &specs, &targets, &mut diagnostics);
    if roles {
        misplaced_items(sources, &specs, &mut diagnostics);
    }
    // A definition in a spec file, or a requirement in an ontology file, is
    // flagged above and checked no further, so one mistake gives one
    // diagnostic.
    let files: Vec<ontology::File> = specs
        .iter()
        .zip(sources)
        .zip(&targets)
        .enumerate()
        .map(|(i, ((spec, source), targets))| {
            let ontology = !roles || source.role == Role::Ontology;
            let spec_file = !roles || source.role == Role::Spec;
            let mut imports: Vec<usize> = targets.iter().flatten().copied().collect();
            imports.sort_unstable();
            ontology::File {
                // Only the file imports of its module find; another file
                // with that name has none, so no diagnostic says to import it.
                module: source.module.filter(|m| modules.get(m) == Some(&i)),
                definitions: if ontology { &spec.definitions } else { &[] },
                requirements: if spec_file { &spec.requirements } else { &[] },
                imports,
                // Names it uses may be defined where these checks cannot
                // see: in a module no source is, or in definitions it may
                // not hold.
                incomplete: targets.contains(&None) || (!ontology && !spec.definitions.is_empty()),
            }
        })
        .collect();
    let mut links = vec![Vec::new(); sources.len()];
    for ((spec, targets), links) in specs.iter().zip(&targets).zip(&mut links) {
        for (import, target) in spec.imports.iter().zip(targets) {
            if let Some(source) = *target {
                links.push(Link {
                    span: import.module.span.clone(),
                    source,
                    target: 0..0,
                });
            }
        }
    }
    let (found, linked) = ontology::check(&files);
    for (i, diagnostic) in found {
        diagnostics[i].push(diagnostic);
    }
    for (i, link) in linked {
        links[i].push(link);
    }
    for (file, found) in files.iter().zip(&mut diagnostics) {
        for requirement in file.requirements {
            kind(requirement, found);
        }
    }
    duplicate_ids(&specs, &mut diagnostics);
    for found in &mut diagnostics {
        found.sort_by_key(|d| d.span.start);
    }
    for links in &mut links {
        links.sort_by_key(|l| l.span.start);
    }
    Checked { diagnostics, links }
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

/// Flags each import cycle once, at the first file in it that imports
/// another file in it, with related labels at each import that leads back
/// around. A file that imports itself is flagged at each such import.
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
    // The first file of each cycle, by component, with its first import of
    // another file in the cycle: (file, import, imported file). Built with
    // `or_insert`, so no mutant can make every file in a long cycle report
    // it, which with a label per step would grow memory with the square.
    let mut firsts: BTreeMap<usize, (usize, usize, usize)> = BTreeMap::new();
    for (u, spec) in specs.iter().enumerate() {
        for (k, (import, &target)) in spec.imports.iter().zip(&targets[u]).enumerate() {
            let Some(v) = target.filter(|&v| component[v] == component[u]) else {
                continue;
            };
            if u == v {
                diagnostics[u].push(Diagnostic {
                    message: format!("`{}` imports itself", name(u)),
                    label: "remove this import".to_string(),
                    span: import.span.clone(),
                    related: Vec::new(),
                });
                continue;
            }
            // The first file the caller reports on, so checking any one
            // file in a cycle tells its author; failing that, the first.
            let first = firsts.entry(component[u]).or_insert((u, k, v));
            if sources[u].reported && !sources[first.0].reported {
                *first = (u, k, v);
            }
        }
    }
    // Shared by every walk below: each walk stays inside one component,
    // and each component is walked once, so these never need resetting.
    // Both loops stop after one step per file whatever a mutant does to
    // their conditions, so none can grow memory until the machine dies.
    let mut seen = vec![false; specs.len()];
    let mut parent: Vec<(usize, usize)> = vec![(0, 0); specs.len()];
    for (u, k, v) in firsts.into_values() {
        // Walk breadth first from v to u inside the cycle, so the labels
        // show the shortest way back, then read the steps from u.
        let mut queue = VecDeque::from([v]);
        seen[v] = true;
        while let Some(w) = queue.pop_front() {
            for (j, &t) in targets[w].iter().enumerate() {
                let Some(x) = t.filter(|&x| component[x] == component[u]) else {
                    continue;
                };
                if seen[x] {
                    continue;
                }
                seen[x] = true;
                parent[x] = (w, j);
                queue.push_back(x);
            }
        }
        let mut steps = Vec::new();
        let mut at = u;
        for _ in 0..specs.len() {
            if at == v {
                break;
            }
            let (w, j) = parent[at];
            steps.push(Related {
                source: w,
                span: specs[w].imports[j].span.clone(),
                label: format!("`{}` imports `{}` here", name(w), name(at)),
            });
            at = w;
        }
        steps.reverse();
        diagnostics[u].push(Diagnostic {
            message: format!(
                "import cycle: `{}` already depends on `{}`",
                name(v),
                name(u)
            ),
            label: "this import closes the cycle".to_string(),
            span: specs[u].imports[k].span.clone(),
            related: steps,
        });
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

/// Flags each requirement or invariant in an ontology file, at its
/// keyword, and each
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
            let keyword = if req.invariant {
                "invariant"
            } else {
                "requirement"
            };
            diagnostics[i].push(Diagnostic {
                message: "an ontology file cannot hold requirements or invariants".to_string(),
                label: format!("move this {keyword} to a `.spec.entail` file"),
                span: start..start + keyword.len(),
                related: Vec::new(),
            });
        }
    }
}

/// Flags an item whose keyword does not fit its shape. An invariant holds
/// in every state, so it has no trigger and a state response. A
/// requirement answers a trigger, or forbids an action in every step, so
/// with no trigger its response is a `shall not` action.
fn kind(requirement: &Requirement, found: &mut Vec<Diagnostic>) {
    let id = &requirement.id.text;
    let mut flag = |span: &Span, message: String, label: String| {
        found.push(Diagnostic {
            message,
            label,
            span: span.clone(),
            related: Vec::new(),
        });
    };
    if requirement.invariant {
        if let Some(Trigger::When(event) | Trigger::If(event)) = &requirement.trigger {
            flag(
                &event.span,
                "an invariant holds in every state, so nothing triggers it".to_string(),
                format!("write `requirement {id}` to answer `{}`", event.text),
            );
        }
        if let Response::Action { action, .. } = &requirement.response {
            flag(
                &action.span,
                "an invariant is a rule about states, so it names no action".to_string(),
                format!(
                    "write `requirement {id}`, because `{}` happens in a step",
                    action.text
                ),
            );
        }
        return;
    }
    if requirement.trigger.is_some() {
        return;
    }
    match &requirement.response {
        Response::State(_) => flag(
            &requirement.id.span,
            format!("`{id}` has no trigger, so it holds in every state and is an invariant"),
            format!("write `invariant {id}`"),
        ),
        Response::Action { action, .. } if !requirement.negated => flag(
            &action.span,
            format!(
                "`{}` needs a trigger, because an action happens in response to an event",
                action.text
            ),
            "add a `when` or `if` clause, such as `when Login`".to_string(),
        ),
        Response::Action { .. } => {}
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
    use alloc::collections::BTreeSet;

    fn ontology<'a>(module: &'a str, text: &'a str) -> Source<'a> {
        Source {
            module: Some(module),
            text,
            role: Role::Ontology,
            reported: true,
        }
    }

    fn spec(text: &str) -> Source<'_> {
        Source {
            module: None,
            text,
            role: Role::Spec,
            reported: true,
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
            class Heater
            action turn-on
            action turn-off
            action stay-on
            action stay-off
            requirement A-1 { the Heater shall not turn-on }
            requirement A-2 { the Heater shall not turn-off }
            requirement A-1 { the Heater shall not stay-on }
            requirement A-1 { the Heater shall not stay-off }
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
    fn each_keyword_fits_its_shape() {
        let src = "class T\nevent E\nstate M of T = On | Off\naction log\naction heat\n\
                   requirement A { the T shall log }\n\
                   requirement B { while T is On the T shall heat }\n\
                   requirement C { when E the T shall log }\n\
                   requirement D { if E then the T shall heat }\n\
                   requirement F { the T shall not log }\n\
                   requirement G { while T is On the T shall not be Off }\n\
                   requirement H { when E the T shall be Off }\n\
                   invariant I { while T is On the T shall be Off }\n\
                   invariant J { when E the T shall be Off }\n\
                   invariant K { if E then the T shall not log }\n\
                   invariant L { the T shall not heat }";
        let diagnostics = check_source(src);
        let flagged: Vec<(&str, &str, &str)> = diagnostics
            .iter()
            .map(|d| (&src[d.span.clone()], d.message.as_str(), d.label.as_str()))
            .collect();
        let untimely = "add a `when` or `if` clause, such as `when Login`";
        let unstated = "an invariant holds in every state, so nothing triggers it";
        let actionless = "an invariant is a rule about states, so it names no action";
        assert_eq!(
            flagged,
            [
                (
                    "log",
                    "`log` needs a trigger, because an action happens in response to an event",
                    untimely
                ),
                (
                    "heat",
                    "`heat` needs a trigger, because an action happens in response to an event",
                    untimely
                ),
                (
                    "G",
                    "`G` has no trigger, so it holds in every state and is an invariant",
                    "write `invariant G`"
                ),
                ("E", unstated, "write `requirement J` to answer `E`"),
                ("E", unstated, "write `requirement K` to answer `E`"),
                (
                    "log",
                    actionless,
                    "write `requirement K`, because `log` happens in a step"
                ),
                (
                    "heat",
                    actionless,
                    "write `requirement L`, because `heat` happens in a step"
                ),
            ]
        );
        assert_eq!(diagnostics[0].span.start, src.find("log }").unwrap());
    }

    #[test]
    fn a_product_may_list_only_features() {
        let sources = [
            ontology("a", "class Display\nstate Remote of Display = On | Off"),
            // `Display` clashes with the class above, which comes first.
            ontology("b", "feature Remote\nfeature Display\nevent E\naction act"),
            ontology("c", "state Mode of Display = Idle"),
            // A spec file's definitions are flagged elsewhere, not counted.
            spec("feature Ghost"),
        ];
        let listed: Vec<Listed> = ["Remote", "Off", "Display", "E", "Ghost", "act", "Mode"]
            .iter()
            .enumerate()
            .map(|(i, feature)| Listed {
                product: "full",
                feature,
                // Out of order, so the result must be sorted.
                span: 20 - i..21 - i,
            })
            .collect();
        let found = check_products(&sources, &listed);
        let shown: Vec<(usize, &str)> = found
            .iter()
            .map(|d| (d.span.start, d.message.as_str()))
            .collect();
        let lists = |what: &str| alloc::format!("product `full` lists {what}");
        assert_eq!(
            shown,
            [
                (14, &*lists("`Mode`, which is a state group, not a feature")),
                (15, &*lists("`act`, which is an action, not a feature")),
                (16, &*lists("`Ghost`, which the ontology does not define")),
                (17, &*lists("`E`, which is an event, not a feature")),
                (18, &*lists("`Display`, which is a class, not a feature")),
                (19, &*lists("`Off`, which is a state value, not a feature")),
            ]
        );
        assert_eq!(found[0].label, "list a feature the ontology defines");
        // A feature named like a state group elsewhere is still a feature.
        assert_eq!(check_products(&sources, &listed[..1]), []);
    }

    #[test]
    fn reports_parse_and_check_diagnostics_in_source_order() {
        let src = r#"
            class Heater
            action turn-on
            action turn-off
            requirement A-1 { the Heater shall not turn-on }
            requirement A-1 { the Heater shall not turn-off }
            requirement A-2 { the Heater "broken" }
        "#;
        let messages: Vec<String> = check_source(src).into_iter().map(|d| d.message).collect();
        assert_eq!(
            messages,
            ["duplicate requirement ID `A-1`", "unexpected \"broken\""]
        );
    }

    #[test]
    fn a_parse_diagnostics_related_label_points_into_its_own_file() {
        let sources = [
            ontology("m", "class T\nevent E\nevent F\naction x"),
            spec("import m\nrequirement A { when E when F the T shall x }"),
        ];
        let found = check_project(&sources).diagnostics;
        let related = &found[1][0].related[0];
        assert_eq!(related.source, 1);
        assert_eq!(&sources[1].text[related.span.clone()], "when");
    }

    #[test]
    fn requirement_ids_are_unique_across_the_project() {
        let sources = [
            spec("import h\nrequirement A-1 { the H shall not x }"),
            spec(
                "import h\nrequirement B-1 { the H shall not x }\nrequirement A-1 { the H shall not y }",
            ),
            spec("import h\nrequirement B-1 { the H shall not z }"),
            ontology("h", "class H\naction x\naction y\naction z"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(1, "A-1"), (2, "B-1")]);
        let related: Vec<(usize, usize)> = found
            .iter()
            .flatten()
            .flat_map(|d| d.related.iter().map(|r| (r.source, r.span.start)))
            .collect();
        assert_eq!(related, [(0, 21), (1, 21)]);
    }

    #[test]
    fn names_a_missing_module_and_the_file_it_expected() {
        let sources = [
            ontology("devices", ""),
            spec(
                "import devices\nimport hvac.sensors\nimport thermostat\nrequirement A { the H shall not x }",
            ),
            // A spec cannot be imported, whatever module it is given.
            Source {
                module: Some("thermostat"),
                text: "",
                role: Role::Spec,
                reported: true,
            },
        ];
        let found = check_project(&sources).diagnostics;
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
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(0, "import b"), (2, "")]);
        let d = &found[2][0];
        assert_eq!(d.message, "two files are module `b`");
        let [related] = d.related.as_slice() else {
            panic!("{d:?}");
        };
        assert_eq!((related.source, related.span.clone()), (1, 0..0));
        assert_eq!(related.label, "imports of `b` find this file");
    }

    /// Each related label of `d` as the import's text and its label.
    fn steps<'a>(sources: &'a [Source], d: &'a Diagnostic) -> Vec<(usize, &'a str, &'a str)> {
        d.related
            .iter()
            .map(|r| {
                (
                    r.source,
                    &sources[r.source].text[r.span.clone()],
                    r.label.as_str(),
                )
            })
            .collect()
    }

    #[test]
    fn reports_a_cycle_once_with_the_shortest_way_back() {
        let sources = [
            spec("import a"),
            ontology("a", "import b"),
            ontology("b", "import c\nimport a"),
            ontology("c", "import d\nimport b\nimport c"),
            ontology("d", ""),
        ];
        let found = check_project(&sources).diagnostics;
        // One cycle diagnostic, at its first file, and `c`'s self-import.
        // `c` imports `d`, outside the cycle, and the spec only uses it.
        assert_eq!(
            flagged(&sources, &found),
            [(1, "import b"), (3, "import c")]
        );
        let a = &found[1][0];
        assert_eq!(a.message, "import cycle: `b` already depends on `a`");
        assert_eq!(a.label, "this import closes the cycle");
        // `b` imports `a` itself, which beats the way round through `c`.
        assert_eq!(
            steps(&sources, a),
            [(2, "import a", "`b` imports `a` here")]
        );
        let itself = &found[3][0];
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
        let found = check_project(&sources).diagnostics;
        let x = &found[0][0];
        assert_eq!(x.message, "import cycle: `y` already depends on `x`");
        assert_eq!(
            steps(&sources, x),
            [
                (1, "import z", "`y` imports `z` here"),
                (2, "import x", "`z` imports `x` here")
            ]
        );
    }

    #[test]
    fn a_cycle_is_reported_at_its_first_file_the_caller_shows() {
        // `a` comes first but is only loaded, as when `entail check` names
        // `c` alone, so the cycle must reach `c` or nobody hears of it.
        let mut sources = [
            ontology("a", "import b"),
            ontology("b", "import c"),
            ontology("c", "import a"),
        ];
        sources[0].reported = false;
        sources[1].reported = false;
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "import a")]);
        let d = &found[2][0];
        assert_eq!(d.message, "import cycle: `a` already depends on `c`");
        assert_eq!(
            steps(&sources, d),
            [
                (0, "import b", "`a` imports `b` here"),
                (1, "import c", "`b` imports `c` here")
            ]
        );
        // Shown or not, a file before the one reported keeps its place.
        sources[1].reported = true;
        assert_eq!(
            flagged(&sources, &check_project(&sources).diagnostics),
            [(1, "import c")]
        );
        // With no member shown, the first one still holds the diagnostic.
        sources[1].reported = false;
        sources[2].reported = false;
        assert_eq!(
            flagged(&sources, &check_project(&sources).diagnostics),
            [(0, "import b")]
        );
    }

    #[test]
    fn the_labels_take_the_shortest_way_back() {
        // From `v` there are two ways back to `u`: through `x`, one step,
        // and through `y` and `z`, two. A depth-first walk would take the
        // longer one, because it follows `v`'s last import first.
        let sources = [
            ontology("u", "import v"),
            ontology("v", "import x\nimport y"),
            ontology("x", "import u"),
            ontology("y", "import z"),
            ontology("z", "import u"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(0, "import v")]);
        assert_eq!(
            steps(&sources, &found[0][0]),
            [
                (1, "import x", "`v` imports `x` here"),
                (2, "import u", "`x` imports `u` here")
            ]
        );
    }

    #[test]
    fn a_cycle_is_reported_at_its_first_file_whichever_imports_first() {
        // The diagnostic belongs to `a`, the first file, not to `c`, which
        // starts the cycle in no particular sense.
        let sources = [
            ontology("a", "import b"),
            ontology("c", "import a"),
            ontology("b", "import c"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(0, "import b")]);
        assert_eq!(
            steps(&sources, &found[0][0]),
            [
                (2, "import c", "`b` imports `c` here"),
                (1, "import a", "`c` imports `a` here")
            ]
        );
    }

    /// A small deterministic random number generator.
    fn next(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *seed >> 33
    }

    #[test]
    fn flags_each_cycle_once_and_each_self_import() {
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
            // Expected: each self-import, and for each group of two or
            // more modules that reach each other, its first module's first
            // import of another member.
            let together = |u: usize, v: usize| reach[u].contains(&v) && reach[v].contains(&u);
            let mut expected = Vec::new();
            let mut done: Vec<usize> = Vec::new();
            for (u, targets) in edges.iter().enumerate() {
                for (k, &v) in targets.iter().enumerate() {
                    if u == v {
                        expected.push((u, k));
                    } else if together(u, v) && !done.iter().any(|&w| together(w, u)) {
                        done.push(u);
                        expected.push((u, k));
                    }
                }
            }
            let found = check_project(&sources).diagnostics;
            let mut actual = Vec::new();
            for (u, d) in found.iter().enumerate() {
                let lines: Vec<usize> = texts[u].match_indices("import").map(|(i, _)| i).collect();
                for d in d {
                    actual.push((u, lines.iter().position(|&l| l == d.span.start).unwrap()));
                    // The labels lead from the imported module back to `u`.
                    let mut at = edges[u][actual.last().unwrap().1];
                    for r in &d.related {
                        assert_eq!(r.source, at, "round {round}: {d:?}");
                        let k = texts[at][..r.span.start].matches("import").count();
                        at = edges[at][k];
                    }
                    assert_eq!(at, u, "round {round}: {d:?}");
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
        let found = check_project(&sources).diagnostics;
        assert!(found[1..].iter().all(|d| d.is_empty()));
        let [d] = found[0].as_slice() else {
            panic!("expected one diagnostic");
        };
        assert_eq!(d.message, "import cycle: `m1` already depends on `m0`");
        assert_eq!(d.related.len(), n - 1);
    }

    #[test]
    fn a_requirement_in_an_ontology_file_is_flagged_at_its_keyword() {
        let text = "import b\nrequirement A { the H shall not x }";
        let sources = [
            ontology("a", text),
            ontology("b", "class H\naction x"),
            spec(text),
            // Its terms and timing are not checked, so it gets one
            // diagnostic.
            ontology(
                "c",
                "requirement C { the Ghost shall x }\ninvariant D { the H shall be Off }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(
            flagged(&sources, &found),
            [
                (0, "requirement"),
                (2, "A"),
                (3, "requirement"),
                (3, "invariant")
            ]
        );
        assert_eq!(
            found[0][0].message,
            "an ontology file cannot hold requirements or invariants"
        );
        assert_eq!(
            found[0][0].label,
            "move this requirement to a `.spec.entail` file"
        );
        assert_eq!(
            found[3][1].label,
            "move this invariant to a `.spec.entail` file"
        );
    }

    #[test]
    fn a_definition_in_a_spec_file_is_flagged_at_its_keyword_and_nothing_else() {
        let text = "class A : Missing\naction go(Missing)\nstate Mode of Missing = On\n\
                    event E\nfeature F\nrequirement R { the A shall not go A }";
        let sources = [spec(text)];
        let found = check_project(&sources).diagnostics;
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
            spec("import thermostat\nrequirement R { the Thermostat shall not log Device }"),
        ];
        let found = check_project(&sources).diagnostics;
        // The cycle runs through both modules and is reported once, in the
        // file of the class that comes first. `devices` names `Thermostat`,
        // and the spec `Device`, without importing the module that defines
        // it.
        assert_eq!(
            flagged(&sources, &found),
            [(0, "Gadget"), (0, "Thermostat"), (1, "E"), (2, "Device")]
        );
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

    #[test]
    fn a_file_names_only_terms_from_itself_and_its_direct_imports() {
        let sources = [
            ontology("devices", "class Device\nevent Fault"),
            ontology(
                "thermostat",
                "import devices\nclass Thermostat : Device\naction log",
            ),
            ontology(
                "modes",
                "import thermostat\nstate Mode of Thermostat = Idle | Heating",
            ),
            // Imports out of order, so a lookup must not assume they are.
            spec(
                "import thermostat\nimport devices\nimport modes\n\
                 requirement A { while Thermostat is Heating when Fault the Device shall log }",
            ),
            spec(
                "import thermostat\n\
                 requirement C { while Thermostat is Idle when Fault the Device shall log }\n\
                 requirement D { the Device shall not log }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        // `devices` is told once, at its first term, though the file names
        // two of its terms, three times; `modes` is told at its value.
        assert_eq!(flagged(&sources, &found), [(4, "Idle"), (4, "Fault")]);
        let shown: Vec<(&str, &str, usize, &str)> = found[4]
            .iter()
            .map(|d| {
                let r = &d.related[0];
                let at = &sources[r.source].text[r.span.clone()];
                (d.message.as_str(), d.label.as_str(), r.source, at)
            })
            .collect();
        let label = "this file does not import that module";
        assert_eq!(
            shown,
            [
                (
                    "`Idle` is defined in `modes`; add `import modes`",
                    label,
                    2,
                    "Idle"
                ),
                (
                    "`Fault` is defined in `devices`; add `import devices`",
                    label,
                    0,
                    "Fault"
                ),
            ]
        );
        assert_eq!(found[4][0].related[0].label, "defined here");
    }

    #[test]
    fn each_file_is_told_of_each_module_it_misses() {
        let sources = [
            ontology("a", "class A\naction go"),
            ontology("b", "class B"),
            spec("requirement X { the A shall not go }\nrequirement Y { the B shall not go }"),
            spec("requirement X2 { the B shall not go }"),
            // Unnamed, as a file outside the ontology roots is.
            Source {
                module: None,
                text: "class C",
                role: Role::Ontology,
                reported: true,
            },
            spec("import a\nrequirement Z { the C shall not go }"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(
            flagged(&sources, &found),
            [(2, "A"), (2, "B"), (3, "B"), (3, "go"), (5, "C")]
        );
        let messages: Vec<&str> = found.iter().flatten().map(|d| d.message.as_str()).collect();
        assert_eq!(
            messages,
            [
                "`A` is defined in `a`; add `import a`",
                "`B` is defined in `b`; add `import b`",
                "`B` is defined in `b`; add `import b`",
                "`go` is defined in `a`; add `import a`",
                "`C` is defined in a file no import can name",
            ]
        );
        assert_eq!(found[5][0].label, "this file cannot use it");
        assert_eq!(found[5][0].related[0].source, 4);
    }

    #[test]
    fn an_ontology_file_names_only_classes_it_can_see() {
        let sources = [
            ontology("base", "class Base"),
            ontology("mid", "import base\nclass Mid : Base"),
            ontology(
                "top",
                "import mid\nclass Top : Base\nstate S of Base = On\naction a(Mid)",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "Base")]);
        assert_eq!(
            found[2][0].message,
            "`Base` is defined in `base`; add `import base`"
        );
        assert_eq!(
            found[2][0].span.start,
            sources[2].text.find("Base").unwrap()
        );
    }

    #[test]
    fn a_long_module_name_is_named_once_per_file() {
        let n = 2000;
        let module = "m".repeat(n);
        let text: String = (0..n)
            .map(|i| format!("requirement R{i} {{ the X shall not go }}\n"))
            .collect();
        let sources = [ontology(&module, "class X\naction go"), spec(&text)];
        let found = check_project(&sources).diagnostics;
        assert_eq!(found[1].len(), 1);
    }

    #[test]
    fn a_file_that_loses_a_module_clash_is_never_named_as_an_import() {
        let sources = [
            ontology("m", "class A\naction go"),
            ontology("m", "class B"),
            spec("import m\nrequirement R { the B shall not go }"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(1, ""), (2, "B")]);
        assert_eq!(
            found[2][0].message,
            "`B` is defined in a file no import can name"
        );
        assert_eq!(found[2][0].related[0].source, 1);
    }

    #[test]
    fn a_missing_import_silences_a_state_it_may_define() {
        let sources = [
            ontology("m", "class T\nstate S of T = On\naction go"),
            spec(
                "import m\nimport modes\n\
                 requirement A { while T is Heating the T shall not go }\n\
                 requirement B { while T is On and Ghost is On the T shall not go }",
            ),
            // With every import found, the same value is flagged.
            spec("import m\nrequirement C { while T is Heating the T shall not go }"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(1, "modes"), (2, "Heating")]);
    }

    #[test]
    fn the_import_hint_sits_at_the_files_first_reference_to_the_module() {
        // The state value is checked last but written first.
        let sources = [
            ontology("m", "class T\nstate S of T = Idle\naction go"),
            ontology("n", "import m\nclass X : T"),
            spec(
                "import n\nrequirement A { while X is Idle the X shall not go }\nrequirement B { the X shall not go }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "Idle")]);
        let d = &found[2][0];
        assert_eq!(d.message, "`Idle` is defined in `m`; add `import m`");
        let [related] = d.related.as_slice() else {
            panic!("{d:?}");
        };
        assert_eq!(
            (related.source, &sources[0].text[related.span.clone()]),
            (0, "Idle")
        );
        // Written in the other order, the action comes first.
        let sources = [
            sources[0],
            sources[1],
            spec(
                "import n\nrequirement B { the X shall not go }\nrequirement A { while X is Idle the X shall not go }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "go")]);
    }

    /// Each link in `file` as the text it is at, then the source it leads
    /// to and the offset there.
    fn links<'a>(sources: &[Source<'a>], file: usize) -> Vec<(&'a str, usize, usize)> {
        let checked = check_project(sources);
        checked.links[file]
            .iter()
            .map(|l| {
                (
                    &sources[file].text[l.span.clone()],
                    l.source,
                    l.target.start,
                )
            })
            .collect()
    }

    /// The offset of the `nth` `word` in `text`, counting from 0, found
    /// apart from the checks.
    fn nth(text: &str, word: &str, nth: usize) -> usize {
        text.match_indices(word).nth(nth).unwrap().0
    }

    #[test]
    fn each_name_links_to_the_definition_it_names() {
        // Door and Valve both have an `Idle`, so a value links to the one
        // of its subject, and a link from the wrong place shows.
        let shapes = "class Door\nclass Valve\nstate Mode of Door = Idle | Open\n\
                      state Mode of Valve = Shut | Idle\nevent Knock\nfeature Bell\n\
                      action open-up(Door)\naction ring";
        let gates = "import shapes\nclass Gate : Door";
        let extra = "event Thud";
        let reqs = "import shapes\nimport gates\n\
                    requirement A { where Bell while Valve is Idle when Knock the Gate shall open-up Gate }\n\
                    requirement B { when Bell the Door shall be Idle }\n\
                    requirement C { if Open then the Door shall ring }\n\
                    requirement D { when Thud the Door shall ring }";
        let sources = [
            ontology("shapes", shapes),
            ontology("gates", gates),
            ontology("extra", extra),
            spec(reqs),
        ];
        let at = |word, n| nth(shapes, word, n);
        let gate = nth(gates, "Gate", 0);
        assert_eq!(
            links(&sources, 3),
            [
                ("shapes", 0, 0),
                ("gates", 1, 0),
                ("Bell", 0, at("Bell", 0)),
                ("Valve", 0, at("Valve", 0)),
                ("Idle", 0, at("Idle", 1)),
                ("Knock", 0, at("Knock", 0)),
                ("Gate", 1, gate),
                ("open-up", 0, at("open-up", 0)),
                ("Gate", 1, gate),
                // A feature where an event belongs still leads to it.
                ("Bell", 0, at("Bell", 0)),
                ("Door", 0, at("Door", 0)),
                ("Idle", 0, at("Idle", 0)),
                // So does a state value where an event belongs.
                ("Open", 0, at("Open", 0)),
                ("Door", 0, at("Door", 0)),
                ("ring", 0, at("ring", 0)),
                // A module the file does not import is flagged, and still
                // leads to the definition.
                ("Thud", 2, nth(extra, "Thud", 0)),
                ("Door", 0, at("Door", 0)),
                ("ring", 0, at("ring", 0)),
            ]
        );
        assert_eq!(
            links(&sources, 1),
            [("shapes", 0, 0), ("Door", 0, at("Door", 0))]
        );
        // The owners of the state groups, and the class an action takes.
        let door = at("Door", 0);
        let valve = at("Valve", 0);
        assert_eq!(
            links(&sources, 0),
            [("Door", 0, door), ("Valve", 0, valve), ("Door", 0, door)]
        );
    }
}
