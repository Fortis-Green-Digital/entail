//! Checks on parsed specs. The CLI calls [`check_project`] with every file it
//! loaded, [`imports`] to learn which files to load, and [`role`] and
//! [`module_name`] to learn what each file's name makes it.
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use entail_dsl::{
    Definition, Diagnostic, Enum, Object, PropertyKind, Related, Requirement, Response, Span, Spec,
    Text,
};

mod files;
mod ontology;

pub use files::{ONTOLOGY, SPEC, module_name, outside_ontology, role, unknown_role};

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

/// One component a product in `entail.toml` lists, at `span` in that file.
#[derive(Debug, Clone)]
pub struct Listed<'a> {
    pub product: &'a str,
    pub component: &'a str,
    pub span: Span,
}

/// One pin a product in `entail.toml` lists, `owner.group = value`, at
/// `span` in that file.
#[derive(Debug, Clone)]
pub struct Pinned<'a> {
    pub product: &'a str,
    pub owner: &'a str,
    pub group: &'a str,
    pub value: &'a str,
    pub span: Span,
}

/// One entry of a product in `entail.toml`, such as `"Display"` or
/// `"Thermostat.market = EU"`, at `span` in that file.
#[derive(Debug, Clone)]
pub struct Entry<'a> {
    pub product: &'a str,
    pub text: &'a str,
    pub span: Span,
}

/// What `entries` list, in order: an entry with `=` is a pin, and any
/// other a component. Also returns a diagnostic, with spans into
/// `entail.toml`, for each entry with `=` that is not a pin `Owner.group =
/// Value`, each pin of a group its product already set, and each component
/// its product already listed; none of those is returned.
pub fn product_entries<'a>(
    entries: &[Entry<'a>],
) -> (Vec<Listed<'a>>, Vec<Pinned<'a>>, Vec<Diagnostic>) {
    let mut listed: Vec<Listed> = Vec::new();
    let mut pinned: Vec<Pinned> = Vec::new();
    let mut problems = Vec::new();
    // Where each product first listed each component, and set each group.
    let mut seen: BTreeMap<(&str, &str), Span> = BTreeMap::new();
    let mut set: BTreeMap<(&str, &str, &str), Span> = BTreeMap::new();
    for entry in entries {
        let (product, span) = (entry.product, entry.span.clone());
        if !entry.text.contains('=') {
            let component = entry.text;
            if let Some(first) = seen.get(&(product, component)) {
                let message = format!("`{component}` is listed twice in product `{product}`");
                let label = "list each component once";
                problems.push(twice(message, label, span, first.clone(), "listed here"));
                continue;
            }
            seen.insert((product, component), span.clone());
            listed.push(Listed {
                product,
                component,
                span,
            });
            continue;
        }
        let Some((owner, group, value)) = pin(entry.text) else {
            problems.push(Diagnostic {
                message: format!("`{}` is neither a component nor a pin", entry.text),
                label: "write a pin as `Owner.group = Value`, as in `\"Thermostat.market = EU\"`"
                    .to_string(),
                span,
                related: Vec::new(),
            });
            continue;
        };
        if let Some(first) = set.get(&(product, owner, group)) {
            let message = format!("`{owner}.{group}` is set twice in product `{product}`");
            let label = "a product sets each `const` group once";
            problems.push(twice(message, label, span, first.clone(), "set here"));
            continue;
        }
        set.insert((product, owner, group), span.clone());
        pinned.push(Pinned {
            product,
            owner,
            group,
            value,
            span,
        });
    }
    (listed, pinned, problems)
}

/// A diagnostic at `span` for an entry its product already has at `first`.
fn twice(message: String, label: &str, span: Span, first: Span, said: &str) -> Diagnostic {
    Diagnostic {
        message,
        label: label.to_string(),
        span,
        related: Vec::from([Related {
            source: 0,
            span: first,
            label: said.to_string(),
        }]),
    }
}

/// The owner, group, and value `entry` pins, if it is a pin: `Owner.group
/// = Value`, each a name of letters, digits, `_`, and `-`, with spaces
/// allowed around them.
fn pin(entry: &str) -> Option<(&str, &str, &str)> {
    let (left, value) = entry.split_once('=')?;
    let (owner, group) = left.trim().split_once('.')?;
    let name = |part: &str| {
        !part.is_empty()
            && part
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '-')
    };
    let value = value.trim();
    [owner, group, value]
        .into_iter()
        .all(name)
        .then_some((owner, group, value))
}

/// A diagnostic, with spans into `entail.toml`, for each of `listed` that
/// is not an optional component in `sources`' ontology files, or that
/// sits below an optional component its product does not list, and for
/// each of `pinned` that is not a value of a `const` group, in order of
/// span. A product's entries belong to no file, so they follow no
/// imports: a component or group anywhere in the ontology counts.
pub fn check_products(sources: &[Source], listed: &[Listed], pinned: &[Pinned]) -> Vec<Diagnostic> {
    let specs: Vec<Spec> = sources
        .iter()
        .filter(|s| s.role == Role::Ontology)
        .map(|s| entail_dsl::parse(s.text).0)
        .collect();
    // What each name is, and each object's first owner, with whether it
    // is optional there.
    let mut kinds: BTreeMap<&str, &'static str> = BTreeMap::new();
    let mut owner: BTreeMap<&str, (&str, bool)> = BTreeMap::new();
    let mut objects = Vec::new();
    for definition in specs.iter().flat_map(|s| &s.definitions) {
        let name = definition.name().text.as_str();
        if kinds.contains_key(name) {
            continue;
        }
        kinds.insert(name, definition.kind());
        if let Definition::Object(object) = definition {
            objects.push((name, object));
        }
    }
    let by_name: BTreeMap<&str, &Object> = objects.iter().copied().collect();
    // Only a component whose type is an object has an owner; `entail
    // check` flags any other.
    for (name, object) in objects {
        for property in &object.properties {
            if let PropertyKind::Component {
                object: component,
                optional,
            } = &property.kind
                && kinds.get(component.text.as_str()) == Some(&"object")
            {
                owner.entry(&component.text).or_insert((name, *optional));
            }
        }
    }
    // The lowest optional component above `name`, if any. The walk stops
    // at an object it has seen, `name` included, so a cycle `entail check`
    // flags can neither loop nor put an object above itself.
    let above = |name: &str| {
        let mut seen = BTreeSet::from([name]);
        let mut at = owner.get(name).map(|&(o, _)| o);
        while let Some(object) = at.filter(|&o| seen.insert(o)) {
            match owner.get(object) {
                Some(&(_, true)) => return Some(object),
                Some(&(next, false)) => at = Some(next),
                None => return None,
            }
        }
        None
    };
    let mut found = Vec::new();
    for item in listed {
        let (product, component) = (item.product, item.component);
        let flag = |message: String, label: String| Diagnostic {
            message,
            label,
            span: item.span.clone(),
            related: Vec::new(),
        };
        let what = match (kinds.get(component), owner.get(component)) {
            (Some(_), Some(&(_, true))) => {
                let Some(missing) = above(component).filter(|&o| {
                    !listed
                        .iter()
                        .any(|l| l.product == product && l.component == o)
                }) else {
                    continue;
                };
                found.push(flag(
                    format!(
                        "`{component}` is a component of `{missing}`, which product `{product}` \
                         does not list"
                    ),
                    format!("list `{missing}` too, or remove `{component}`"),
                ));
                continue;
            }
            (Some(&"object"), _) => {
                "which is not an optional component, so every product has it".to_string()
            }
            (Some(kind), _) => format!("which is an {kind}, not an optional component"),
            (None, _) => "which the ontology does not define".to_string(),
        };
        found.push(flag(
            format!("product `{product}` lists `{component}`, {what}"),
            "list an optional component, one marked `has name?:` in its owner".to_string(),
        ));
    }
    let enums: BTreeMap<&str, &Enum> = specs
        .iter()
        .flat_map(|s| &s.definitions)
        .filter_map(|d| match d {
            Definition::Enum(e) => Some((e.name.text.as_str(), e)),
            Definition::Object(_) | Definition::Union(_) => None,
        })
        .rev()
        .collect();
    let mut refined: BTreeMap<(&str, &str), &[Text]> = BTreeMap::new();
    for r in specs.iter().flat_map(|s| &s.refinements) {
        let key = (r.enumeration.text.as_str(), r.value.text.as_str());
        refined.entry(key).or_insert(&r.values);
    }
    for pin in pinned {
        if let Some((message, label)) = pin_problem(pin, &by_name, &enums, &refined) {
            found.push(Diagnostic {
                message,
                label,
                span: pin.span.clone(),
                related: Vec::new(),
            });
        }
    }
    found.sort_by_key(|d| d.span.start);
    found
}

/// What is wrong with `pin`, as a message and a label, given the first
/// object and enum of each name and the kinds each refinement lists, or
/// `None` when it names a value of a `const` group.
fn pin_problem(
    pin: &Pinned,
    objects: &BTreeMap<&str, &Object>,
    enums: &BTreeMap<&str, &Enum>,
    refined: &BTreeMap<(&str, &str), &[Text]>,
) -> Option<(String, String)> {
    let (owner, group, value) = (pin.owner, pin.group, pin.value);
    let Some(object) = objects.get(owner) else {
        return Some((
            format!("`{owner}` is not an object the ontology defines"),
            "pin a `const` group of an object, as `Owner.group = Value`".to_string(),
        ));
    };
    let property = object.properties.iter().find(|p| p.name.text == group);
    let const_label = || "pin a group marked `const` in its object's block".to_string();
    let Some(property) = property else {
        return Some((
            format!("`{owner}` has no state group `{group}`"),
            const_label(),
        ));
    };
    // The group's own values, and for one typed by an enum, its name.
    let (own, e): (Vec<&Text>, Option<&str>) = match &property.kind {
        PropertyKind::Values(values) => (values.iter().collect(), None),
        PropertyKind::Typed(e) => match enums.get(e.text.as_str()) {
            Some(found) => (
                found.values.iter().collect(),
                Some(found.name.text.as_str()),
            ),
            None => (Vec::new(), None),
        },
        _ => {
            return Some((
                format!("`{owner}.{group}` is not a state group"),
                const_label(),
            ));
        }
    };
    if !property.constant {
        return Some((
            format!("`{owner}.{group}` is not `const`, so no product can set it"),
            const_label(),
        ));
    }
    // A walk down from the group's own values, each value once.
    let mut seen = BTreeSet::new();
    let mut stack: Vec<&str> = own.iter().map(|v| v.text.as_str()).collect();
    while let Some(at) = stack.pop() {
        if at == value {
            return None;
        }
        if seen.insert(at)
            && let Some(kinds) = e.and_then(|e| refined.get(&(e, at)))
        {
            stack.extend(kinds.iter().map(|k| k.text.as_str()));
        }
    }
    Some((
        format!("`{value}` is not a value of `{owner}.{group}`"),
        "pin one of its values, or a kind below one".to_string(),
    ))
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
                refinements: if ontology { &spec.refinements } else { &[] },
                requirements: if spec_file { &spec.requirements } else { &[] },
                subjects: if spec_file { &spec.subjects } else { &[] },
                named: if spec_file { &spec.named } else { &[] },
                imports,
                // Names it uses may be defined where these checks cannot
                // see: in a module no source is, or in definitions it may
                // not hold.
                incomplete: targets.contains(&None)
                    || (!ontology && !(spec.definitions.is_empty() && spec.refinements.is_empty())),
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
            // The parser flags a module name with `-`, and no file can
            // have one.
            if target.is_none() && !module.contains('-') {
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

/// Flags each definition in a spec file, at its keyword, and each
/// requirement, invariant, `subject` line, and `object` line in an
/// ontology file.
fn misplaced_items(sources: &[Source], specs: &[Spec], diagnostics: &mut [Vec<Diagnostic>]) {
    let flag = |span: Span, message: &str, label: String| Diagnostic {
        message: message.to_string(),
        label,
        span,
        related: Vec::new(),
    };
    for (i, spec) in specs.iter().enumerate() {
        if sources[i].role == Role::Spec {
            for definition in &spec.definitions {
                let (start, keyword) = match definition {
                    Definition::Object(object) => (object.span.start, "object"),
                    Definition::Enum(e) => (e.span.start, "enum"),
                    Definition::Union(union) => (union.span.start, "union"),
                };
                let label = match definition {
                    Definition::Object(_) => "move this block to a `.onto.entail` file, and name \
                                              the object here with `object Name` alone"
                        .to_string(),
                    Definition::Enum(_) => "move this enum to a `.onto.entail` file".to_string(),
                    Definition::Union(_) => "move this union to a `.onto.entail` file".to_string(),
                };
                let message = "a spec file cannot hold definitions";
                diagnostics[i].push(flag(start..start + keyword.len(), message, label));
            }
            for refinement in &spec.refinements {
                let start = refinement.span.start;
                let message = "a spec file cannot hold definitions";
                let label = "move this enum to a `.onto.entail` file".to_string();
                diagnostics[i].push(flag(start..start + "enum".len(), message, label));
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
            let message = "an ontology file cannot hold requirements or invariants";
            let label = format!("move this {keyword} to a `.spec.entail` file");
            diagnostics[i].push(flag(start..start + keyword.len(), message, label));
        }
        for subject in &spec.subjects {
            let message = "an ontology file has no subject";
            let label = "move this line to the `.spec.entail` file whose subject it is".to_string();
            diagnostics[i].push(flag(subject.span.clone(), message, label));
        }
        for named in &spec.named {
            let message = "an object in an ontology file needs a block";
            let label =
                "add its properties in `{ }`; only a spec file names an object alone".to_string();
            diagnostics[i].push(flag(named.span.clone(), message, label));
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
        if let Some(trigger) = &requirement.trigger {
            let event = trigger.event();
            let (span, written) = match &event.owner {
                Some(owner) => (
                    owner.span.start..event.name.span.end,
                    format!("{}.{}", owner.text, event.name.text),
                ),
                None => (event.name.span.clone(), event.name.text.clone()),
            };
            flag(
                &span,
                "an invariant holds in every state, so nothing triggers it".to_string(),
                format!("write `requirement {id}` to answer `{written}`"),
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
        Response::State(_) | Response::Member { .. } => flag(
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
            "add a `when` or `if` clause, such as `when login`".to_string(),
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

    #[test]
    fn reads_product_entries_and_flags_repeats_per_product() {
        let toml = r#"a = ["D", " T.market= EU ", "D", "T.market = US", "T.m-2 = Low_1"]
b = ["D", "T.market = US", "T = A", "T.m = ", "T.m.x = A", "T. = A", "T.m = A B", "T.m="]"#;
        // Each quoted entry, with its product: the table name on its line.
        let mut entries = Vec::new();
        for line in toml.lines() {
            let product = &line[..1];
            let start = line.as_ptr() as usize - toml.as_ptr() as usize;
            let mut at = 0;
            while let Some(open) = line[at..].find('"') {
                let open = at + open;
                let close = open + 1 + line[open + 1..].find('"').unwrap();
                let span = start + open..start + close + 1;
                let text = &line[open + 1..close];
                entries.push(Entry {
                    product,
                    text,
                    span,
                });
                at = close + 1;
            }
        }
        let (listed, pinned, found) = product_entries(&entries);
        let listed: Vec<(&str, &str, &str)> = listed
            .iter()
            .map(|l| (l.product, l.component, &toml[l.span.clone()]))
            .collect();
        // The same component, or the same group, in two products is fine.
        assert_eq!(listed, [("a", "D", "\"D\""), ("b", "D", "\"D\"")]);
        let pinned: Vec<(&str, &str, &str, &str, &str)> = pinned
            .iter()
            .map(|p| (p.product, p.owner, p.group, p.value, &toml[p.span.clone()]))
            .collect();
        let expected = [
            ("a", "T", "market", "EU", "\" T.market= EU \""),
            ("a", "T", "m-2", "Low_1", "\"T.m-2 = Low_1\""),
            ("b", "T", "market", "US", "\"T.market = US\""),
        ];
        assert_eq!(pinned, expected);
        // Each diagnostic's message, label, and text, with its related ones.
        type Shown<'a> = (&'a str, &'a str, &'a str, Vec<(&'a str, &'a str)>);
        let shown: Vec<Shown> = found
            .iter()
            .map(|d| {
                let related = d
                    .related
                    .iter()
                    .map(|r| (&toml[r.span.clone()], r.label.as_str()));
                let related = related.collect();
                (
                    d.message.as_str(),
                    d.label.as_str(),
                    &toml[d.span.clone()],
                    related,
                )
            })
            .collect();
        let neither = |entry: &str| alloc::format!("`{entry}` is neither a component nor a pin");
        let write = "write a pin as `Owner.group = Value`, as in `\"Thermostat.market = EU\"`";
        let malformed = [
            "T = A",
            "T.m = ",
            "T.m.x = A",
            "T. = A",
            "T.m = A B",
            "T.m=",
        ];
        let messages: Vec<String> = malformed.iter().map(|m| neither(m)).collect();
        let mut expected = Vec::from([
            (
                "`D` is listed twice in product `a`",
                "list each component once",
                "\"D\"",
                Vec::from([("\"D\"", "listed here")]),
            ),
            (
                "`T.market` is set twice in product `a`",
                "a product sets each `const` group once",
                "\"T.market = US\"",
                Vec::from([("\" T.market= EU \"", "set here")]),
            ),
        ]);
        let quoted: Vec<String> = malformed
            .iter()
            .map(|m| alloc::format!("\"{m}\""))
            .collect();
        for (message, entry) in messages.iter().zip(&quoted) {
            expected.push((message.as_str(), write, entry.as_str(), Vec::new()));
        }
        assert_eq!(shown, expected);
        // The repeats sit after the first of each, in `a`.
        assert!(found[0].span.start > found[0].related[0].span.start);
        assert!(found[1].span.end < toml.find('\n').unwrap());
    }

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
            object Heater {
              turnOn()
              turnOff()
              stayOn()
              stayOff()
            }
            subject Heater
            requirement A-1 { the Heater shall not turnOn }
            requirement A-2 { the Heater shall not turnOff }
            requirement A-1 { the Heater shall not stayOn }
            requirement A-1 { the Heater shall not stayOff }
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
        let src = "object T {\n  m = On | Off\n  on E()\n  log()\n  heat()\n}\nsubject T\n\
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
                   invariant L { the T shall not heat }\n\
                   invariant M { when T.E the T shall be Off }";
        let diagnostics = check_source(src);
        let flagged: Vec<(&str, &str, &str)> = diagnostics
            .iter()
            .map(|d| (&src[d.span.clone()], d.message.as_str(), d.label.as_str()))
            .collect();
        let untimely = "add a `when` or `if` clause, such as `when login`";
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
                // A dotted trigger is shown, and spanned, as written.
                ("T.E", unstated, "write `requirement M` to answer `T.E`"),
            ]
        );
        assert_eq!(diagnostics[0].span.start, src.find("log }").unwrap());
    }

    #[test]
    fn a_product_pins_only_a_value_of_a_const_group() {
        let sources = [
            ontology(
                "a",
                "enum Market = EU | US\nenum Market.EU = Germany | France\n\
                 object T {\n  const market: Market\n  const tier = Gold | Free\n  \
                 mode = On | Off\n  x()\n}",
            ),
            // A refinement elsewhere is flagged by `entail check`, and
            // still read here, as every product's entry is.
            ontology("b", "enum Market.US = Texas"),
        ];
        let entries = [
            ("T", "market", "Germany"),
            ("T", "market", "EU"),
            ("T", "market", "Texas"),
            ("T", "tier", "Gold"),
            ("T", "market", "UK"),
            ("T", "tier", "Silver"),
            ("T", "mode", "On"),
            ("T", "x", "On"),
            ("T", "speed", "On"),
            ("Market", "a", "B"),
            ("Ghost", "a", "B"),
        ];
        let pinned: Vec<Pinned> = entries
            .iter()
            .enumerate()
            .map(|(i, &(owner, group, value))| Pinned {
                product: "p",
                owner,
                group,
                value,
                // Out of order, so the result must be sorted.
                span: 20 - i..21 - i,
            })
            .collect();
        let found = check_products(&sources, &[], &pinned);
        let shown: Vec<(&str, &str)> = found
            .iter()
            .map(|d| (d.message.as_str(), d.label.as_str()))
            .collect();
        let not_const = "pin a group marked `const` in its object's block";
        let object = "pin a `const` group of an object, as `Owner.group = Value`";
        assert_eq!(
            shown,
            [
                ("`Ghost` is not an object the ontology defines", object),
                ("`Market` is not an object the ontology defines", object),
                ("`T` has no state group `speed`", not_const),
                ("`T.x` is not a state group", not_const),
                (
                    "`T.mode` is not `const`, so no product can set it",
                    not_const
                ),
                (
                    "`Silver` is not a value of `T.tier`",
                    "pin one of its values, or a kind below one"
                ),
                (
                    "`UK` is not a value of `T.market`",
                    "pin one of its values, or a kind below one"
                ),
            ]
        );
    }

    #[test]
    fn a_product_may_list_only_optional_components() {
        let sources = [
            ontology(
                "a",
                "object T { has d?: D\nhas p: P\nmode = On | Off }\nobject D { has l: L }\n\
                 object L { has b?: B }\nobject B {}\nobject P {}",
            ),
            // `T` clashes with the object above, which comes first.
            ontology("b", "enum T = X\nenum E = V\nobject Q { has d?: D }"),
            // A spec file's definitions are flagged elsewhere, not counted.
            spec("object G { has h?: H }\nobject H {}"),
        ];
        let listed = |product, names: &[&'static str]| -> Vec<Listed<'static>> {
            names
                .iter()
                .enumerate()
                .map(|(i, component)| Listed {
                    product,
                    component,
                    // Out of order, so the result must be sorted.
                    span: 20 - i..21 - i,
                })
                .collect()
        };
        let mut all = listed("full", &["D", "T", "E", "H", "On", "P", "L", "B"]);
        let found = check_products(&sources, &all, &[]);
        let shown: Vec<(usize, &str)> = found
            .iter()
            .map(|d| (d.span.start, d.message.as_str()))
            .collect();
        let lists = |what: &str| alloc::format!("product `full` lists {what}");
        let every = "which is not an optional component, so every product has it";
        assert_eq!(
            shown,
            [
                (14, &*lists(&alloc::format!("`L`, {every}"))),
                (15, &*lists(&alloc::format!("`P`, {every}"))),
                (16, &*lists("`On`, which the ontology does not define")),
                (17, &*lists("`H`, which the ontology does not define")),
                (
                    18,
                    &*lists("`E`, which is an enum, not an optional component")
                ),
                (19, &*lists(&alloc::format!("`T`, {every}"))),
            ]
        );
        assert_eq!(
            found[0].label,
            "list an optional component, one marked `has name?:` in its owner"
        );
        // `B` sits below the optional `D`, which `full` lists, so passes;
        // a product without `D` is told to list it.
        all.extend(listed("bare", &["B"]));
        let found = check_products(&sources, &all[all.len() - 1..], &[]);
        let shown: Vec<(&str, &str)> = found
            .iter()
            .map(|d| (d.message.as_str(), d.label.as_str()))
            .collect();
        assert_eq!(
            shown,
            [(
                "`B` is a component of `D`, which product `bare` does not list",
                "list `D` too, or remove `B`"
            )]
        );
        let both = [listed("p", &["D"]), listed("p", &["B"])].concat();
        assert_eq!(check_products(&sources, &both, &[]), []);
        // Another product's `D` does not count.
        let apart = [listed("p", &["D"]), listed("q", &["B"])].concat();
        assert_eq!(check_products(&sources, &apart, &[]).len(), 1);
        // An enum marked as an optional component is still an enum.
        let wrong = [ontology("e", "object T { has h?: H }\nenum H = X")];
        let found = check_products(&wrong, &listed("p", &["H"]), &[]);
        assert_eq!(
            found[0].message,
            "product `p` lists `H`, which is an enum, not an optional component"
        );
        // A cycle, which `entail check` flags, ends the walk up.
        let cycle = [ontology(
            "c",
            "object A { has b?: B }\nobject B { has aa: A }",
        )];
        assert_eq!(check_products(&cycle, &listed("p", &["B"]), &[]), []);
        let cycle = [ontology("c", "object A { has aa?: A }")];
        assert_eq!(check_products(&cycle, &listed("p", &["A"]), &[]), []);
    }

    #[test]
    fn reports_parse_and_check_diagnostics_in_source_order() {
        let src = r#"
            object Heater { turnOn()
              turnOff() }
            subject Heater
            requirement A-1 { the Heater shall not turnOn }
            requirement A-1 { the Heater shall not turnOff }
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
            ontology("m", "object T {\n  on E()\n  on F()\n  x()\n}"),
            spec("import m\nsubject T\nrequirement A { when E when F the T shall x }"),
        ];
        let found = check_project(&sources).diagnostics;
        let related = &found[1][0].related[0];
        assert_eq!(related.source, 1);
        assert_eq!(&sources[1].text[related.span.clone()], "when");
    }

    #[test]
    fn requirement_ids_are_unique_across_the_project() {
        let sources = [
            spec("import h\nsubject H\nrequirement A-1 { the H shall not x }"),
            spec(
                "import h\nsubject H\nrequirement B-1 { the H shall not x }\n\
                 requirement A-1 { the H shall not y }",
            ),
            spec("import h\nsubject H\nrequirement B-1 { the H shall not z }"),
            ontology("h", "object H {\n  x()\n  y()\n  z()\n}"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(1, "A-1"), (2, "B-1")]);
        let related: Vec<(usize, usize)> = found
            .iter()
            .flatten()
            .flat_map(|d| d.related.iter().map(|r| (r.source, r.span.start)))
            .collect();
        assert_eq!(related, [(0, 31), (1, 31)]);
    }

    #[test]
    fn names_a_missing_module_and_the_file_it_expected() {
        let sources = [
            ontology("devices", ""),
            spec(
                "import devices\nimport hvac.sensors\nimport air-con\nimport thermostat\nsubject H\n\
                 requirement A { the H shall not x }",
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
            [(1, "hvac.sensors"), (1, "air-con"), (1, "thermostat")]
        );
        // `air-con` gets only the parser's diagnostic.
        assert_eq!(found[1][1].message, "the name `air-con` contains `-`");
        let d = &found[1][0];
        assert_eq!(d.message, "cannot find module `hvac.sensors`");
        assert_eq!(
            d.label,
            "expected an ontology file `hvac/sensors.onto.entail`"
        );
        assert_eq!(
            imports(sources[1].text),
            ["devices", "hvac.sensors", "air-con", "thermostat"]
        );
    }

    #[test]
    fn a_second_file_with_the_same_module_is_flagged_and_never_imported() {
        let sources = [
            ontology("aa", "import b"),
            ontology("b", "import aa"),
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
            spec("import aa"),
            ontology("aa", "import b"),
            ontology("b", "import c\nimport aa"),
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
        assert_eq!(a.message, "import cycle: `b` already depends on `aa`");
        assert_eq!(a.label, "this import closes the cycle");
        // `b` imports `a` itself, which beats the way round through `c`.
        assert_eq!(
            steps(&sources, a),
            [(2, "import aa", "`b` imports `aa` here")]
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
        // `aa` comes first but is only loaded, as when `entail check` names
        // `c` alone, so the cycle must reach `c` or nobody hears of it.
        let mut sources = [
            ontology("aa", "import b"),
            ontology("b", "import c"),
            ontology("c", "import aa"),
        ];
        sources[0].reported = false;
        sources[1].reported = false;
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "import aa")]);
        let d = &found[2][0];
        assert_eq!(d.message, "import cycle: `aa` already depends on `c`");
        assert_eq!(
            steps(&sources, d),
            [
                (0, "import b", "`aa` imports `b` here"),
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
            ontology("aa", "import b"),
            ontology("c", "import aa"),
            ontology("b", "import c"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(0, "import b")]);
        assert_eq!(
            steps(&sources, &found[0][0]),
            [
                (2, "import c", "`b` imports `c` here"),
                (1, "import aa", "`c` imports `aa` here")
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
        let text = "import b\nsubject H\nrequirement A { the H shall not x }";
        let sources = [
            ontology("aa", text),
            ontology("b", "object H { x() }"),
            spec(text),
            // Its terms are not checked, so each item gets one diagnostic,
            // and an `object` line without a block is flagged as well.
            ontology(
                "c",
                "requirement C { the Ghost shall x }\ninvariant D { the H shall be Off }\n\
                 object Ghost",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(
            flagged(&sources, &found),
            [
                (0, "H"),
                (0, "requirement"),
                (2, "A"),
                (3, "requirement"),
                (3, "invariant"),
                (3, "Ghost")
            ]
        );
        assert_eq!(found[0][0].message, "an ontology file has no subject");
        assert_eq!(
            found[0][0].label,
            "move this line to the `.spec.entail` file whose subject it is"
        );
        assert_eq!(
            found[0][1].message,
            "an ontology file cannot hold requirements or invariants"
        );
        assert_eq!(
            found[0][1].label,
            "move this requirement to a `.spec.entail` file"
        );
        assert_eq!(found[2][0].message, "duplicate requirement ID `A`");
        assert_eq!(
            found[3][1].label,
            "move this invariant to a `.spec.entail` file"
        );
        assert_eq!(
            found[3][2].message,
            "an object in an ontology file needs a block"
        );
        assert_eq!(
            found[3][2].label,
            "add its properties in `{ }`; only a spec file names an object alone"
        );
        // The `object` line is flagged at its name, not the requirement's.
        assert_eq!(
            found[3][2].span.start,
            sources[3].text.rfind("Ghost").unwrap()
        );
    }

    #[test]
    fn a_definition_in_a_spec_file_is_flagged_at_its_keyword_and_nothing_else() {
        let text = "object A {\n  has m: Missing\n  go(Missing)\n}\nenum E = On\nenum E.On = Hot\n\
                    #[description = \"a box\"]\nobject B { mode: Missing }\n\
                    subject A\nrequirement R { the A shall not go On }";
        let sources = [spec(text)];
        let found = check_project(&sources).diagnostics;
        assert_eq!(
            flagged(&sources, &found),
            [(0, "object"), (0, "enum"), (0, "enum"), (0, "object")]
        );
        // The second object's keyword, after its attribute.
        assert_eq!(found[0][3].span.start, text.rfind("object B").unwrap());
        assert_eq!(found[0][2].span.start, text.find("enum E.On").unwrap());
        let labels: Vec<&str> = found[0].iter().map(|d| d.label.as_str()).collect();
        assert_eq!(labels[1], "move this enum to a `.onto.entail` file");
        assert_eq!(labels[2], labels[1]);
        // A refinement alone may be where a name was meant to be defined,
        // so a name defined nowhere is not flagged either.
        let sources = [spec("enum E.On = Hot\nsubject Ghost")];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(0, "enum")]);
        assert_eq!(
            labels[0],
            "move this block to a `.onto.entail` file, and name the object here with \
             `object Name` alone"
        );
        assert!(
            found[0]
                .iter()
                .all(|d| d.message == "a spec file cannot hold definitions")
        );
        let sources = [spec("union U = Ghost")];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(0, "union")]);
        assert_eq!(
            found[0][0].label,
            "move this union to a `.onto.entail` file"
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
    fn a_refinement_sits_in_the_file_of_its_enum() {
        let sources = [
            ontology(
                "health",
                "enum Health = Healthy | Faulted\nenum Health.Faulted = SensorFailed | PowerLost",
            ),
            ontology("faults", "import health\nenum Health.Healthy = Fine"),
            ontology(
                "device",
                "import health\nobject T { health: Health\non e() }",
            ),
            spec(
                "import device\nsubject T\n\
                 requirement R { when e the T shall be SensorFailed }",
            ),
        ];
        let checked = check_project(&sources);
        // The spec reaches `SensorFailed` through `T`'s group, so needs no
        // import of the module that defines it.
        assert_eq!(flagged(&sources, &checked.diagnostics), [(1, "Health")]);
        let refined = &checked.diagnostics[1][0];
        assert_eq!(
            refined.message,
            "`Health` is defined in another module, so it cannot be refined here"
        );
        assert_eq!(
            refined.label,
            "move this refinement to the file that defines `enum Health`"
        );
        assert_eq!(refined.related[0].source, 0);
        // The kind and the refined value link to where they are defined.
        let target = |file: usize, word: &str, nth: usize| {
            let start = sources[file].text.match_indices(word).nth(nth).unwrap().0;
            let link = checked.links[file].iter().find(|l| l.span.start == start);
            link.map(|l| (l.source, &sources[l.source].text[l.target.clone()]))
        };
        assert_eq!(target(3, "SensorFailed", 0), Some((0, "SensorFailed")));
        let faulted = sources[0].text.find("| Faulted").unwrap() + 2;
        let link = checked.links[0]
            .iter()
            .find(|l| l.span.start == sources[0].text.rfind("Faulted").unwrap());
        assert_eq!(link.map(|l| l.target.start), Some(faulted));
        assert_eq!(target(1, "Healthy", 0), None);
    }

    #[test]
    fn definitions_are_checked_across_the_project() {
        let sources = [
            ontology(
                "devices",
                "object Device { has g: Gadget }\nobject Gadget { has t: Thermostat }\n\
                 enum E = V",
            ),
            ontology(
                "thermostat",
                "import devices\nobject Thermostat {\n  has d: Device\n  log(E)\n}\nobject E {}",
            ),
            spec(
                "import thermostat\nsubject Thermostat\nobject Device\n\
                 requirement R { the Thermostat shall not log V }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        // The cycle of components runs through both modules and is
        // reported once, at the component of the object that comes first,
        // `Device`. `devices` names `Thermostat`, and the spec `Device`,
        // without importing the module that defines it; the spec's `V`
        // comes through `Thermostat`'s action, so needs no import.
        assert_eq!(
            flagged(&sources, &found),
            [(0, "Thermostat"), (1, "Device"), (1, "E"), (2, "Device")]
        );
        let cycle = &found[1][0];
        assert_eq!(cycle.message, "`Device` is a component of itself");
        assert_eq!(cycle.label, "this component leads back to `Device`");
        let related: Vec<(usize, &str, &str)> = cycle
            .related
            .iter()
            .map(|r| {
                let at = &sources[r.source].text[r.span.clone()];
                (r.source, at, r.label.as_str())
            })
            .collect();
        assert_eq!(
            related,
            [
                (0, "Thermostat", "`Gadget` has `Thermostat`"),
                (0, "Gadget", "`Device` has `Gadget`")
            ]
        );
        assert_eq!(
            found[0][0].message,
            "`Thermostat` is defined in `thermostat`; add `import thermostat`"
        );
        assert_eq!(
            found[2][0].message,
            "`Device` is defined in `devices`; add `import devices`"
        );
        let duplicate = &found[1][1];
        assert_eq!(duplicate.span.start, sources[1].text.rfind('E').unwrap());
        assert_eq!(duplicate.message, "`E` is already defined as an enum");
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
            ontology(
                "devices",
                "enum Health = Healthy | Faulted\nobject Device {\n  power = On | Off\n  \
                 on fault()\n}\nobject Fan { spin = On | Off }",
            ),
            ontology(
                "thermostat",
                "import devices\nobject Thermostat {\n  health: Health\n  log()\n}",
            ),
            ontology(
                "modes",
                "import thermostat\nobject Panel {\n  mode = Idle | Heating\n  \
                 has t: Thermostat\n}",
            ),
            // Imports out of order, so a lookup must not assume they are.
            spec(
                "import thermostat\nimport devices\nimport modes\nsubject Thermostat\n\
                 object Device\nobject Panel\n\
                 requirement A { while Panel is Heating and Thermostat is Faulted \
                 when Device.fault the Thermostat shall log }",
            ),
            // `Faulted` comes through `Thermostat`, so needs no import.
            spec(
                "import thermostat\nsubject Thermostat\nobject Panel\nobject Device\n\
                 requirement C { while Panel is Idle and Thermostat is Faulted \
                 when Device.fault the Thermostat shall log }\n\
                 requirement D { while Device is On the Thermostat shall not log }\n\
                 requirement E { while Fan is On the Thermostat shall not log }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        // `devices` is told once, at its first object, though the file
        // names two of its objects, four times; `modes` is told at its
        // object line. `Fan` is not named in the file, which is flagged
        // apart from its import.
        assert_eq!(
            flagged(&sources, &found),
            [(4, "Panel"), (4, "Device"), (4, "Fan")]
        );
        assert_eq!(found[4][2].message, "`Fan` is not named in this file");
        let shown: Vec<(&str, &str, usize, &str)> = found[4][..2]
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
                    "`Panel` is defined in `modes`; add `import modes`",
                    label,
                    2,
                    "Panel"
                ),
                (
                    "`Device` is defined in `devices`; add `import devices`",
                    label,
                    0,
                    "Device"
                ),
            ]
        );
        assert_eq!(found[4][0].related[0].label, "defined here");
    }

    #[test]
    fn each_file_is_told_of_each_module_it_misses() {
        let sources = [
            ontology("aa", "object A { go() }\nenum Level = Low | High"),
            // An ontology file is told too, here of the enum its state
            // group names.
            ontology("b", "object B {\n  level: Level\n  go()\n}"),
            spec(
                "subject A\nobject B\n\
                 requirement X { while B is Low the A shall not go }",
            ),
            spec("subject B\nrequirement X2 { the B shall not go }"),
            // Unnamed, as a file outside the ontology roots is.
            Source {
                module: None,
                text: "object C { go() }",
                role: Role::Ontology,
                reported: true,
            },
            spec("import aa\nsubject C\nrequirement Z { the C shall not go }"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(
            flagged(&sources, &found),
            [(1, "Level"), (2, "A"), (2, "B"), (3, "B"), (5, "C")]
        );
        let messages: Vec<&str> = found.iter().flatten().map(|d| d.message.as_str()).collect();
        assert_eq!(
            messages,
            [
                "`Level` is defined in `aa`; add `import aa`",
                "`A` is defined in `aa`; add `import aa`",
                "`B` is defined in `b`; add `import b`",
                "`B` is defined in `b`; add `import b`",
                "`C` is defined in a file no import can name",
            ]
        );
        assert_eq!(found[5][0].label, "this file cannot use it");
        assert_eq!(found[5][0].related[0].source, 4);
    }

    #[test]
    fn an_ontology_file_names_only_definitions_it_can_see() {
        let sources = [
            ontology("base", "object Base {}\nenum Mode = On | Off"),
            ontology("mid", "import base\nobject Mid { has b: Base }"),
            // `Mode` is named twice, as a type and an argument, and `Mid`
            // comes from a module `top` imports.
            ontology(
                "top",
                "import mid\nobject Top {\n  mode: Mode\n  has m: Mid\n  set(Mode)\n}",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "Mode")]);
        assert_eq!(
            found[2][0].message,
            "`Mode` is defined in `base`; add `import base`"
        );
        assert_eq!(
            found[2][0].span.start,
            sources[2].text.find("Mode").unwrap()
        );
    }

    #[test]
    fn a_long_module_name_is_named_once_per_file() {
        let n = 2000;
        let module = "m".repeat(n);
        let requirements: String = (0..n)
            .map(|i| format!("requirement R{i} {{ the X shall not go }}\n"))
            .collect();
        let text = format!("subject X\n{requirements}");
        let sources = [ontology(&module, "object X { go() }"), spec(&text)];
        let found = check_project(&sources).diagnostics;
        assert_eq!(found[1].len(), 1);
    }

    #[test]
    fn a_file_that_loses_a_module_clash_is_never_named_as_an_import() {
        let sources = [
            ontology("m", "object A { go() }"),
            ontology("m", "object B { go() }"),
            spec("import m\nsubject B\nrequirement R { the B shall not go }"),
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
            ontology("m", "object T {\n  s = On\n  go()\n}"),
            spec(
                "import m\nimport modes\nsubject T\nobject Ghost\n\
                 requirement A { while T is Heating the T shall not go }\n\
                 requirement B { while T is On and Ghost is On the T shall not go }",
            ),
            // With every import found, the same value is flagged.
            spec("import m\nsubject T\nrequirement C { while T is Heating the T shall not go }"),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(1, "modes"), (2, "Heating")]);
    }

    #[test]
    fn the_import_hint_sits_at_the_files_first_reference_to_the_module() {
        // The `object` line is checked after the subject but written first.
        // `n` imports `m`, which does not let the spec name `m`'s objects.
        let sources = [
            ontology("m", "object T { go() }\nobject U { s = Idle }"),
            ontology("n", "import m\nobject X { has t: T }"),
            spec(
                "import n\nobject U\nsubject T\n\
                 requirement A { while U is Idle the T shall not go }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "U")]);
        let d = &found[2][0];
        assert_eq!(d.span.start, sources[2].text.find('U').unwrap());
        assert_eq!(d.message, "`U` is defined in `m`; add `import m`");
        let [related] = d.related.as_slice() else {
            panic!("{d:?}");
        };
        assert_eq!(
            (related.source, &sources[0].text[related.span.clone()]),
            (0, "U")
        );
        // Written in the other order, the subject comes first.
        let sources = [
            sources[0],
            sources[1],
            spec(
                "import n\nsubject T\nobject U\n\
                 requirement A { while U is Idle the T shall not go }",
            ),
        ];
        let found = check_project(&sources).diagnostics;
        assert_eq!(flagged(&sources, &found), [(2, "T")]);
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
        // of its object, and a link from the wrong place shows.
        let shapes = "enum Level = Low | High\n\
                      object Door {\n  mode = Idle | Open\n  on knock()\n  openUp(Level)\n  \
                      ring()\n  has bell?: Bell\n}\n\
                      object Valve {\n  mode = Shut | Idle\n  level: Level\n}\n\
                      object Bell { on chime() }";
        let gates = "import shapes\nobject Gate { has valve: Valve }";
        let extra = "object Shed { on thud() }";
        let reqs = "import shapes\nimport gates\nsubject Door\nobject Valve\nobject Bell\n\
                    object Shed\n\
                    requirement A { where Bell while Valve is Idle when Bell.chime \
                    the Door shall openUp High }\n\
                    requirement B { when bell the Door shall be Idle }\n\
                    requirement C { if mode then the Door shall ring }\n\
                    requirement D { when Shed.thud the Door shall ring }";
        let sources = [
            ontology("shapes", shapes),
            ontology("gates", gates),
            ontology("extra", extra),
            spec(reqs),
        ];
        let at = |word, n| nth(shapes, word, n);
        let door = at("Door", 0);
        let valve = at("Valve", 0);
        let bell = shapes.find("object Bell").unwrap() + "object ".len();
        let shed = nth(extra, "Shed", 0);
        assert_eq!(
            links(&sources, 3),
            [
                ("shapes", 0, 0),
                ("gates", 1, 0),
                ("Door", 0, door),
                ("Valve", 0, valve),
                ("Bell", 0, bell),
                ("Shed", 2, shed),
                ("Bell", 0, bell),
                ("Valve", 0, valve),
                ("Idle", 0, at("Idle", 1)),
                ("Bell", 0, bell),
                ("chime", 0, at("chime", 0)),
                ("Door", 0, door),
                ("openUp", 0, at("openUp", 0)),
                ("High", 0, at("High", 0)),
                // A component where an event belongs still leads to it.
                ("bell", 0, at("bell", 0)),
                ("Door", 0, door),
                ("Idle", 0, at("Idle", 0)),
                // So does a state group where an event belongs.
                ("mode", 0, at("mode", 0)),
                ("Door", 0, door),
                ("ring", 0, at("ring", 0)),
                // A module the file does not import is flagged, at the
                // `object` line, and still leads to the definitions.
                ("Shed", 2, shed),
                ("thud", 2, nth(extra, "thud", 0)),
                ("Door", 0, door),
                ("ring", 0, at("ring", 0)),
            ]
        );
        assert_eq!(links(&sources, 1), [("shapes", 0, 0), ("Valve", 0, valve)]);
        // The types of the properties: enums and a component.
        let level = at("Level", 0);
        assert_eq!(
            links(&sources, 0),
            [("Level", 0, level), ("Bell", 0, bell), ("Level", 0, level)]
        );
    }
}
