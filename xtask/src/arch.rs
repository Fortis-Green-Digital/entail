//! Checks that the crates follow the hexagonal layers in AGENTS.md: core
//! crates under `libs/` do no I/O and build only on core crates and
//! crates.io packages; adapters under `adapters/` and apps under `apps/` do
//! the I/O. The fuzz crate in `fuzz/` is test code: it depends only on core
//! crates and its allowlist, by any kind of dependency, and nothing depends
//! on it.
//!
//! Rule 1 reads the resolved crate graph from `cargo metadata`, so a renamed
//! dependency or a `[patch]` is judged by the package it resolves to. Rule 2
//! reads every file rustc compiled for each core library, as its dep-info
//! lists them, so `include!`, `#[path]`, and `[lib] path` cannot hide a file.
//! Each crate root keeps `#![no_std]` and `#![forbid(unsafe_code)]`. Outside
//! tests, no code names `std`, even in a string a derive parses into code;
//! no `cfg` appears but the attribute `#[cfg(test)]`, so the check's build
//! sees all the code any build ships; and no code defines a macro, which
//! could assemble any of these from pieces.

use std::collections::{HashMap, HashSet};

use proc_macro2::{Delimiter, LineColumn, TokenStream, TokenTree};
use serde::Deserialize;
use syn::ext::IdentExt;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::exemptions::{compact, is_cfg_test};

/// The third-party packages a core crate may depend on directly.
const CORE_ALLOWLIST: &[&str] = &["chumsky", "logos", "serde"];

/// The packages outside the workspace a fuzz crate may depend on directly.
/// Resolver 3 unifies features, so a feature the fuzz crate turned on in a
/// package the product shares, such as chumsky, would change the product.
const FUZZ_ALLOWLIST: &[&str] = &["arbitrary", "libfuzzer-sys"];

/// The `source` cargo reports for a package from crates.io. Every package a
/// core or fuzz crate builds with, however indirectly, must come from here.
const CRATES_IO: &str = "registry+https://github.com/rust-lang/crates.io-index";

/// The directory under `$CARGO_HOME/registry/src` that cargo unpacks
/// crates.io packages into, named after the index URL's hash. A mirror
/// behind a `[source]` replacement keeps the crates.io source ID but unpacks
/// into a directory with another hash. The toolchain is pinned, so the hash
/// is stable.
const CRATES_IO_DIR: &str = "index.crates.io-1949cf8c6b5b557f";

/// The target kinds a core package may have. Build scripts and proc macros
/// run arbitrary code at build time and can emit code that uses `std`.
const CORE_TARGET_KINDS: &[&str] = &["lib", "rlib", "test", "bench", "example"];

/// A layer of the hexagon, decided by a package's directory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Layer {
    /// `libs/*`: the domain and its ports.
    Core,
    /// `adapters/*`: implementations of core ports that do I/O.
    Adapter,
    /// `apps/*`: programs that wire adapters to the core.
    App,
    /// `xtask`: project checks, which are not part of the product.
    Tooling,
    /// `fuzz`: fuzz targets, which test the product and are not part of it.
    Fuzz,
}

impl Layer {
    /// The layer of the package in `dir`, relative to the workspace root.
    fn of(dir: &str) -> Option<Layer> {
        match dir.split_once('/') {
            Some(("libs", _)) => Some(Layer::Core),
            Some(("adapters", _)) => Some(Layer::Adapter),
            Some(("apps", _)) => Some(Layer::App),
            None if dir == "xtask" => Some(Layer::Tooling),
            None if dir == "fuzz" => Some(Layer::Fuzz),
            _ => None,
        }
    }

    /// Whether a package in this layer may depend on one in `other`.
    fn may_depend_on(self, other: Layer) -> bool {
        let to_core = other == Layer::Core;
        match self {
            Layer::Core | Layer::Adapter | Layer::Fuzz => to_core,
            Layer::App => to_core || other == Layer::Adapter,
            Layer::Tooling => other != Layer::Fuzz,
        }
    }

    /// The rule a dependency from this layer on one in `other` broke.
    fn rule(self, other: Layer) -> &'static str {
        if other == Layer::Fuzz {
            return "no package may depend on a fuzz package, because fuzz code tests the \
                    product and is not part of it";
        }
        match self {
            Layer::Core => "core crates may depend only on other core crates",
            Layer::Adapter => "adapters may depend only on core crates",
            Layer::App => "apps may depend only on core crates and adapters",
            Layer::Fuzz => "fuzz packages may depend only on core crates",
            Layer::Tooling => "",
        }
    }
}

/// The part of `cargo metadata` output the graph rule reads.
#[derive(Deserialize)]
struct Metadata {
    /// Every package in the resolved graph.
    packages: Vec<Package>,
    /// The IDs of the workspace's own packages.
    workspace_members: Vec<String>,
    /// The resolved graph; absent with `--no-deps`.
    resolve: Option<Resolve>,
    /// The absolute path of the workspace root.
    workspace_root: String,
}

/// One package.
#[derive(Deserialize)]
struct Package {
    /// Its package ID.
    id: String,
    /// Its real name, whatever a dependent renames it to.
    name: String,
    /// Where it comes from; `None` for a local path.
    source: Option<String>,
    /// The absolute path of its `Cargo.toml`.
    manifest_path: String,
    /// Its library, binaries, build script, tests, and so on.
    targets: Vec<Target>,
}

/// One build target of a package.
#[derive(Deserialize)]
struct Target {
    /// Such as `lib`, `bin`, `proc-macro`, or `custom-build`.
    kind: Vec<String>,
}

/// The resolved dependency graph.
#[derive(Deserialize)]
struct Resolve {
    /// One node per package.
    nodes: Vec<Node>,
}

/// A package and what it resolved its dependencies to.
#[derive(Deserialize)]
struct Node {
    /// The package ID.
    id: String,
    /// Its direct dependencies.
    deps: Vec<NodeDep>,
}

/// One resolved direct dependency.
#[derive(Deserialize)]
struct NodeDep {
    /// The ID of the package it resolved to.
    pkg: String,
    /// How it is used: normal, build, or dev, for which targets.
    dep_kinds: Vec<DepKind>,
}

/// One way a dependency is used.
#[derive(Deserialize)]
struct DepKind {
    /// `None` for a normal dependency, else `build` or `dev`.
    kind: Option<String>,
}

impl NodeDep {
    /// Whether the dependency is built into the package, not only its tests.
    fn is_built(&self) -> bool {
        self.dep_kinds
            .iter()
            .any(|k| k.kind.as_deref() != Some("dev"))
    }
}

/// A core package, whose compiled source Rule 2 reads.
#[derive(Debug, PartialEq)]
pub struct CorePackage {
    /// Its package ID, as cargo's build messages give it.
    pub id: String,
    /// Its name, for `cargo check -p`.
    pub name: String,
    /// Its directory, relative to the workspace root.
    pub dir: String,
}

/// What the graph rule found.
#[derive(Debug, PartialEq)]
pub struct Graph {
    /// Each broken rule, as a sentence for whoever must fix it.
    pub problems: Vec<String>,
    /// The core packages, for the source rule.
    pub core: Vec<CorePackage>,
}

/// Checks the resolved graph in `metadata`, the output of `cargo metadata`
/// without `--no-deps`. `registry` is the directory cargo unpacks crates.io
/// packages into, `$CARGO_HOME/registry/src`.
pub fn check_graph(metadata: &str, registry: &str) -> Result<Graph, String> {
    let metadata: Metadata =
        serde_json::from_str(metadata).map_err(|e| format!("cannot read cargo metadata: {e}"))?;
    let resolve = metadata
        .resolve
        .ok_or("cargo metadata has no resolved graph; run it without --no-deps")?;
    let root = format!("{}/", metadata.workspace_root.trim_end_matches('/'));
    let registry = format!("{}/{CRATES_IO_DIR}/", registry.trim_end_matches('/'));
    let packages: HashMap<&str, &Package> = metadata
        .packages
        .iter()
        .map(|p| (p.id.as_str(), p))
        .collect();
    let package = |id: &str| {
        packages
            .get(id)
            .copied()
            .ok_or(format!("cargo metadata does not list package {id}"))
    };
    let nodes: HashMap<&str, &Node> = resolve.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let members: HashSet<&str> = metadata
        .workspace_members
        .iter()
        .map(String::as_str)
        .collect();
    let mut layers = HashMap::new();
    let mut problems = Vec::new();
    for id in &metadata.workspace_members {
        let member = package(id)?;
        let path = member
            .manifest_path
            .strip_prefix(&root)
            .unwrap_or(&member.manifest_path);
        let dir = path
            .trim_end_matches("Cargo.toml")
            .trim_end_matches('/')
            .to_owned();
        match Layer::of(&dir) {
            Some(layer) => {
                layers.insert(id.as_str(), (layer, dir));
            }
            None => problems.push(format!(
                "{} ({dir}/) is in no layer; move it under libs/, adapters/, or apps/",
                member.name
            )),
        }
    }

    let mut core = Vec::new();
    for node in &resolve.nodes {
        let Some((layer, dir)) = layers.get(node.id.as_str()) else {
            continue;
        };
        let from = package(&node.id)?;
        let is_core = *layer == Layer::Core;
        if is_core {
            for kind in from.targets.iter().flat_map(|t| &t.kind) {
                if !CORE_TARGET_KINDS.contains(&kind.as_str()) {
                    problems.push(format!(
                        "{} ({dir}/) is a core crate and has a {kind} target; core crates may \
                         have only a library and its tests, benches, and examples, because \
                         build scripts, proc macros, and programs can bring std back",
                        from.name
                    ));
                }
            }
            core.push(CorePackage {
                id: node.id.clone(),
                name: from.name.clone(),
                dir: dir.clone(),
            });
        }
        let is_fuzz = *layer == Layer::Fuzz;
        for dep in &node.deps {
            let to_layer = layers.get(dep.pkg.as_str());
            let to_fuzz = to_layer.is_some_and(|(l, _)| *l == Layer::Fuzz);
            // Fuzz code is test code, so even a dev-dependency may not carry
            // it into the product or the product's apps into it.
            if !dep.is_built() && !is_fuzz && !to_fuzz {
                continue;
            }
            let to = package(&dep.pkg)?;
            if let Some((to_layer, to_dir)) = to_layer {
                if !layer.may_depend_on(*to_layer) {
                    problems.push(format!(
                        "{} ({dir}/) depends on {} ({to_dir}/); {}",
                        from.name,
                        to.name,
                        layer.rule(*to_layer)
                    ));
                }
                continue;
            }
            let outside = !members.contains(dep.pkg.as_str());
            if is_fuzz && outside && !FUZZ_ALLOWLIST.contains(&to.name.as_str()) {
                let allowed = FUZZ_ALLOWLIST.join(", ");
                problems.push(format!(
                    "{} ({dir}/) is a fuzz crate and depends on {}, which is not on the fuzz \
                     allowlist ({}); a feature it turns on would change the product's build, \
                     so reach it through a core crate, or add it to FUZZ_ALLOWLIST in \
                     xtask/src/arch.rs",
                    from.name, to.name, allowed
                ));
            }
            if is_core && outside && !CORE_ALLOWLIST.contains(&to.name.as_str()) {
                let allowed = CORE_ALLOWLIST.join(", ");
                problems.push(format!(
                    "{} ({dir}/) is a core crate and depends on {}, which is not on the core \
                     allowlist ({}); move this code to an adapter, or add the crate to \
                     CORE_ALLOWLIST in xtask/src/arch.rs",
                    from.name, to.name, allowed
                ));
            }
        }
        if is_core || is_fuzz {
            let kind = if is_core { "core" } else { "fuzz" };
            let reached =
                not_from_crates_io(&node.id, is_fuzz, &nodes, &members, &registry, &package)?;
            for (via, outside) in reached {
                let source = match outside.source.as_deref() {
                    Some(CRATES_IO) => {
                        let at = outside.manifest_path.trim_end_matches("/Cargo.toml");
                        format!("a copy at {at}")
                    }
                    Some(other) => other.to_owned(),
                    None => "a local path".to_owned(),
                };
                problems.push(format!(
                    "{} ({dir}/) is a {kind} crate and builds with {} from {source}, through \
                     {via}; every package a {kind} crate builds with must come from crates.io, \
                     so remove the [patch], the [source] replacement, or the dependency",
                    from.name, outside.name
                ));
            }
        }
    }
    Ok(Graph { problems, core })
}

/// Every package outside the workspace that `start` builds with, directly or
/// not, that does not come from crates.io, each with the name of the direct
/// dependency it is reached through. A package comes from crates.io when its
/// source says so and cargo unpacked it under `registry`, the crates.io
/// directory; a `[source]` replacement, such as `cargo vendor` or a mirror
/// registry, keeps the source and moves the code.
/// With `dev`, the walk also starts from `start`'s dev-dependencies.
/// Workspace members are not entered: each core and fuzz member is walked
/// from its own node.
fn not_from_crates_io<'a>(
    start: &str,
    dev: bool,
    nodes: &HashMap<&str, &'a Node>,
    members: &HashSet<&str>,
    registry: &str,
    package: &impl Fn(&str) -> Result<&'a Package, String>,
) -> Result<Vec<(String, &'a Package)>, String> {
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = Vec::new();
    for dep in nodes.get(start).map_or(&[][..], |n| &n.deps[..]) {
        if (dev || dep.is_built()) && !members.contains(dep.pkg.as_str()) {
            stack.push((package(&dep.pkg)?.name.clone(), dep.pkg.as_str()));
        }
    }
    while let Some((via, id)) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let reached = package(id)?;
        let from_registry = reached.manifest_path.starts_with(registry);
        if reached.source.as_deref() != Some(CRATES_IO) || !from_registry {
            found.push((via.clone(), reached));
        }
        for dep in nodes.get(id).map_or(&[][..], |n| &n.deps[..]) {
            if dep.is_built() && !members.contains(dep.pkg.as_str()) {
                stack.push((via.clone(), dep.pkg.as_str()));
            }
        }
    }
    found.sort_by(|a, b| a.1.name.cmp(&b.1.name));
    Ok(found)
}

/// The part of a cargo JSON message the dep-info lookup reads.
#[derive(Deserialize)]
struct Message {
    /// Such as `compiler-artifact`.
    reason: String,
    /// The package the artifact belongs to.
    package_id: Option<String>,
    /// The target that was built.
    target: Option<MessageTarget>,
    /// The files the build wrote, such as `deps/libfoo-1a2b.rmeta`.
    #[serde(default)]
    filenames: Vec<String>,
}

/// The target of a cargo JSON message.
#[derive(Deserialize)]
struct MessageTarget {
    /// Such as `lib`.
    kind: Vec<String>,
}

/// The dep-info file rustc wrote for each core library, given the JSON
/// messages of `cargo check --message-format=json`. rustc names it after the
/// library's metadata file: `deps/libfoo-1a2b.rmeta` has `deps/foo-1a2b.d`.
pub fn dep_info_files(messages: &str, core: &[CorePackage]) -> Result<Vec<String>, String> {
    let mut files = HashMap::new();
    for line in messages.lines().filter(|l| l.starts_with('{')) {
        let message: Message =
            serde_json::from_str(line).map_err(|e| format!("cannot read a cargo message: {e}"))?;
        let is_lib = message
            .target
            .is_some_and(|t| t.kind.iter().any(|k| k == "lib"));
        if message.reason != "compiler-artifact" || !is_lib {
            continue;
        }
        let Some(id) = message.package_id else {
            continue;
        };
        let rmeta = message.filenames.iter().find(|f| f.ends_with(".rmeta"));
        if let Some(rmeta) = rmeta {
            let (dir, file) = rmeta.rsplit_once('/').unwrap_or(("", rmeta));
            let stem = file.trim_end_matches(".rmeta");
            let stem = stem.strip_prefix("lib").unwrap_or(stem);
            files.insert(id, format!("{dir}/{stem}.d"));
        }
    }
    core.iter()
        .map(|package| {
            files.remove(&package.id).ok_or(format!(
                "cargo check built no library for {}, so its source cannot be read",
                package.name
            ))
        })
        .collect()
}

/// Checks every file the dep-info at `path` lists for the core package in
/// `dir`, crate root first. `read` returns a file's real path, after
/// symlinks, relative to the workspace root, and its contents. Each file
/// must be inside `dir`, so a core crate cannot read a file such as
/// `/etc/hostname` at build time or compile another package's source.
/// Returns the problems and the number of files.
pub fn check_dep_info(
    dir: &str,
    path: &str,
    dep_info: &str,
    mut read: impl FnMut(&str) -> Result<(String, String), String>,
) -> Result<(Vec<String>, usize), String> {
    let sources = dep_info_sources(path, dep_info)?;
    let inside = format!("{dir}/");
    let mut problems = Vec::new();
    for (i, source) in sources.iter().enumerate() {
        let (real, src) = read(source)?;
        if !real.starts_with(&inside) {
            problems.push(format!(
                "{source} is {real}, outside {inside}; a core crate may compile only its own \
                 files, so move it into the crate or pass its contents in from an app"
            ));
            continue;
        }
        problems.extend(check_source(source, &src, i == 0)?);
    }
    Ok((problems, sources.len()))
}

/// The source files the rustc dep-info file at `path` lists, crate root
/// first. Its first rule names them all, such as `out.d: src/lib.rs src/a.rs`,
/// and each then has a rule of its own, such as `src/lib.rs:`. rustc escapes
/// spaces in paths as `\ ` and nothing else, so a path with a newline breaks
/// the format; any line that fits no rule fails, and so does a file whose
/// own rules disagree with its first rule.
fn dep_info_sources(path: &str, dep_info: &str) -> Result<Vec<String>, String> {
    let unreadable = || format!("cannot read {path}: a source path is not one rustc writes");
    let mut listed: Option<Vec<String>> = None;
    let mut sources = Vec::new();
    for line in dep_info.lines() {
        if line.is_empty() || line.starts_with("# ") {
            continue;
        }
        if let Some((_, prerequisites)) = line.split_once(": ") {
            listed.get_or_insert_with(|| split_escaped(prerequisites));
        } else if let Some(source) = line.strip_suffix(':') {
            sources.push(source.replace("\\ ", " "));
        } else {
            return Err(unreadable());
        }
    }
    let agrees = listed.as_ref() == Some(&sources);
    if !agrees || sources.is_empty() {
        return Err(unreadable());
    }
    Ok(sources)
}

/// Splits a dep-info prerequisite list at spaces, keeping escaped `\ `.
fn split_escaped(list: &str) -> Vec<String> {
    let mut paths = vec![String::new()];
    let mut chars = list.chars().peekable();
    while let Some(c) = chars.next() {
        let escaped_space = c == '\\' && chars.peek() == Some(&' ');
        if escaped_space {
            chars.next();
            paths.last_mut().unwrap().push(' ');
        } else if c == ' ' {
            paths.push(String::new());
        } else {
            paths.last_mut().unwrap().push(c);
        }
    }
    paths.retain(|p| !p.is_empty());
    paths
}

/// Checks one file rustc compiled for a core library; `crate_root` says
/// whether it is the library's root, which must keep the no_std header. A
/// file that is not a whole Rust module, such as one `include!` pastes into
/// an expression, is checked token by token with no test-code exemptions.
pub fn check_source(path: &str, src: &str, crate_root: bool) -> Result<Vec<String>, String> {
    let tokens: TokenStream = src.parse().map_err(|_| {
        format!(
            "{path} is not Rust source; core crates may not include data files, so pass the \
             data in from an app or adapter"
        )
    })?;
    let mut tests = TestCode::default();
    let mut problems = Vec::new();
    if let Ok(file) = syn::parse_file(src) {
        if file.attrs.iter().any(is_cfg_test) {
            return Ok(problems);
        }
        if crate_root {
            let attrs: Vec<String> = file.attrs.iter().map(|a| compact(&a.meta)).collect();
            let no_std = attrs.iter().any(|attr| attr == "no_std");
            let forbids_unsafe = attrs.iter().any(|attr| forbids(attr, "unsafe_code"));
            for (present, wanted, why) in [
                (no_std, "no_std", "core crates do no I/O"),
                (
                    forbids_unsafe,
                    "forbid(unsafe_code)",
                    "unsafe code can call I/O through FFI",
                ),
            ] {
                if !present {
                    problems.push(format!("{path}:1: add #![{wanted}]; {why}"));
                }
            }
        }
        tests.visit_file(&file);
    } else if crate_root {
        return Err(format!("cannot parse the crate root {path}"));
    }
    let mut found = Vec::new();
    scan(tokens, Attr::None, &mut found);
    for (at, what) in found {
        if !tests.contains(at) {
            problems.push(format!("{path}:{}: {what}", at.line));
        }
    }
    Ok(problems)
}

/// Whether a compacted attribute, such as `forbid(unsafe_code,missing_docs)`,
/// forbids `lint`.
fn forbids(attr: &str, lint: &str) -> bool {
    let list = attr
        .strip_prefix("forbid(")
        .and_then(|a| a.strip_suffix(')'));
    list.is_some_and(|list| list.split(',').any(|l| l == lint))
}

/// The spans of items marked `#[cfg(test)]`, which may name `std`.
#[derive(Default)]
struct TestCode {
    /// The start and end of each.
    spans: Vec<(LineColumn, LineColumn)>,
}

impl TestCode {
    /// Whether `at` is inside test-only code.
    fn contains(&self, at: LineColumn) -> bool {
        let at = (at.line, at.column);
        self.spans
            .iter()
            .any(|(start, end)| (start.line, start.column) <= at && at < (end.line, end.column))
    }

    /// Records `item` if `attrs` mark it test-only, and says whether it did.
    fn record(&mut self, attrs: &[syn::Attribute], item: &impl Spanned) -> bool {
        let test_only = attrs.iter().any(is_cfg_test);
        if test_only {
            let span = item.span();
            self.spans.push((span.start(), span.end()));
        }
        test_only
    }
}

impl<'ast> Visit<'ast> for TestCode {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !self.record(item_attrs(item), item) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        let attrs = match item {
            syn::ImplItem::Fn(f) => &f.attrs[..],
            syn::ImplItem::Const(c) => &c.attrs[..],
            syn::ImplItem::Type(t) => &t.attrs[..],
            _ => &[],
        };
        if !self.record(attrs, item) {
            syn::visit::visit_impl_item(self, item);
        }
    }
}

/// The attributes of any item.
fn item_attrs(item: &syn::Item) -> &[syn::Attribute] {
    use syn::Item;
    match item {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::ForeignMod(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::TraitAlias(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Union(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// What a token problem says.
const NAMES_STD: &str = "names `std`, which core crates do not link; do the I/O in an app or \
                         adapter and pass the result in";
/// What a token problem says.
const CONDITIONAL: &str = "compiles conditionally; core crates may use only `#[cfg(test)]`, \
                           written out, so every build compiles, and this check reads, the same \
                           code";
/// What a token problem says.
const DEFINES_MACRO: &str = "defines a macro; core crates may not, because a macro can rebuild \
                             from its arguments code this check never sees written out";
/// What a token problem says.
const READS_ENV: &str = "reads the build environment; pass the value in from an app or adapter";
/// What a token problem says.
const SERDE_CODE: &str = "uses a serde key whose value serde compiles as code; core crates may \
                          use only name keys such as `rename`, so shape the format in an app \
                          or adapter";

/// The serde attribute keys whose values serde turns into code: paths,
/// types, or bounds. Name keys such as `rename` and bare flags such as
/// `default` and `flatten` stay allowed.
const SERDE_CODE_KEYS: &[&str] = &[
    "bound",
    "with",
    "serialize_with",
    "deserialize_with",
    "skip_serializing_if",
    "default",
    "from",
    "into",
    "try_from",
    "getter",
    "remote",
    "crate",
];

/// Which attribute the tokens being scanned are inside.
#[derive(Clone, Copy, PartialEq)]
enum Attr {
    /// None: ordinary code, whose strings stay strings.
    None,
    /// `#[doc = ...]`, including doc comments, whose strings are prose.
    Doc,
    /// `#[serde(...)]`, whose strings serde may parse into code.
    Serde,
    /// Any other attribute, whose strings a derive may parse into code.
    Other,
}

/// Finds every token in `tokens`, including inside attributes, that names
/// `std`; names `cfg`, `cfg_attr`, or `cfg_select` outside the attribute
/// `#[cfg(test)]` written out in full; defines a macro; or reads the build
/// environment. Strings inside attributes other than `doc` are scanned as
/// code too, because derives such as serde's parse some back into code, and
/// serde keys that take code are rejected. With no macros of its own, a
/// core crate writes every attribute out where this scan sees it. A
/// lifetime such as `'std` is not a name.
fn scan(tokens: TokenStream, attr: Attr, found: &mut Vec<(LineColumn, &'static str)>) {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    for (i, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(ident) => {
                let name = ident.unraw().to_string();
                let after_quote = i > 0 && is_punct(&trees[i - 1], '\'');
                let next = trees.get(i + 1);
                let bang = next.is_some_and(|t| is_punct(t, '!'));
                let valued = next.is_some_and(|t| is_punct(t, '=') || is_group(t));
                let serde_code = attr == Attr::Serde && valued;
                let problem = match name.as_str() {
                    _ if after_quote => None,
                    "std" => Some(NAMES_STD),
                    "cfg" | "cfg_attr" | "cfg_select" => Some(CONDITIONAL),
                    "macro_rules" if bang => Some(DEFINES_MACRO),
                    "env" | "option_env" if bang => Some(READS_ENV),
                    key if serde_code && SERDE_CODE_KEYS.contains(&key) => Some(SERDE_CODE),
                    _ => None,
                };
                if let Some(what) = problem {
                    found.push((ident.span().start(), what));
                }
            }
            TokenTree::Literal(literal) if matches!(attr, Attr::Serde | Attr::Other) => {
                scan_string(literal, found);
            }
            TokenTree::Group(group) if !is_cfg_test_attribute(&trees[..i], group) => {
                let inner = attribute_kind(&trees[..i], group).unwrap_or(attr);
                scan(group.stream(), inner, found);
            }
            _ => {}
        }
    }
}

/// Scans the code in a string literal, which a derive may parse back into
/// tokens, as if it were written out; its problems point at the literal. A
/// string that is not Rust tokens cannot become code, so it is skipped.
fn scan_string(literal: &proc_macro2::Literal, found: &mut Vec<(LineColumn, &'static str)>) {
    let syn::Lit::Str(text) = syn::Lit::new(literal.clone()) else {
        return;
    };
    let Ok(tokens) = text.value().parse::<TokenStream>() else {
        return;
    };
    let mut inner = Vec::new();
    scan(tokens, Attr::None, &mut inner);
    let at = literal.span().start();
    found.extend(inner.into_iter().map(|(_, what)| (at, what)));
}

/// What attribute `group`, after the tokens `before` it, is, or `None` when
/// it is not an attribute.
fn attribute_kind(before: &[TokenTree], group: &proc_macro2::Group) -> Option<Attr> {
    if !is_attribute(before, group) {
        return None;
    }
    let first = group.stream().into_iter().next();
    let name = match first {
        Some(TokenTree::Ident(ident)) => ident.unraw().to_string(),
        _ => String::new(),
    };
    let kind = match name.as_str() {
        "doc" => Attr::Doc,
        "serde" => Attr::Serde,
        _ => Attr::Other,
    };
    Some(kind)
}

/// Whether `group`, after the tokens `before` it, is an attribute: `#[...]`
/// or `#![...]`.
fn is_attribute(before: &[TokenTree], group: &proc_macro2::Group) -> bool {
    let bang = before.last().is_some_and(|t| is_punct(t, '!'));
    let hash_at = before.len().checked_sub(1 + usize::from(bang));
    let after_hash = hash_at.is_some_and(|j| is_punct(&before[j], '#'));
    group.delimiter() == Delimiter::Bracket && after_hash
}

/// Whether `group`, after the tokens `before` it, is the attribute
/// `#[cfg(test)]` or `#![cfg(test)]`.
fn is_cfg_test_attribute(before: &[TokenTree], group: &proc_macro2::Group) -> bool {
    let contents = group.stream().to_string().replace(' ', "");
    is_attribute(before, group) && contents == "cfg(test)"
}

/// Whether `tree` is a delimited group, such as `(...)`.
fn is_group(tree: &TokenTree) -> bool {
    matches!(tree, TokenTree::Group(_))
}

/// Whether `tree` is the punctuation `c`.
fn is_punct(tree: &TokenTree, c: char) -> bool {
    let TokenTree::Punct(p) = tree else {
        return false;
    };
    p.as_char() == c
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    /// A normal dependency, as `cargo metadata` lists one.
    fn normal() -> Value {
        json!([{"kind": null, "target": null}])
    }

    /// A workspace package in `dir` with one target of each kind.
    fn member(name: &str, dir: &str, kinds: &[&str]) -> Value {
        let targets: Vec<Value> = kinds.iter().map(|kind| json!({"kind": [kind]})).collect();
        json!({
            "id": format!("path+file:///w/{dir}#{name}@0.1.0"),
            "name": name,
            "source": null,
            "manifest_path": format!("/w/{dir}/Cargo.toml"),
            "targets": targets,
        })
    }

    /// A package that is not in the workspace, from `source`.
    fn outside(name: &str, source: Option<&str>) -> Value {
        json!({
            "id": format!("{}#{name}@1.0.0", source.unwrap_or("path+file:///elsewhere")),
            "name": name,
            "source": source,
            "manifest_path": format!("{REGISTRY}{CRATES_IO_DIR}/{name}-1.0.0/Cargo.toml"),
            "targets": [{"kind": ["lib"]}],
        })
    }

    /// A crates.io package.
    fn crates_io(name: &str) -> Value {
        outside(name, Some(CRATES_IO))
    }

    /// Runs the graph rule on these members, other packages, and edges, each
    /// edge being `(from, to, dep_kinds)`.
    fn graph(members: &[&Value], others: &[&Value], edges: &[(&Value, &Value, Value)]) -> Graph {
        let nodes: Vec<Value> = members
            .iter()
            .chain(others)
            .map(|package| {
                let deps: Vec<Value> = edges
                    .iter()
                    .filter(|(from, _, _)| from["id"] == package["id"])
                    .map(|(_, to, kinds)| {
                        // A dependent may rename a package, so the name here
                        // need not be the package's own.
                        json!({"name": "chumsky", "pkg": to["id"], "dep_kinds": kinds})
                    })
                    .collect();
                json!({"id": package["id"], "deps": deps})
            })
            .collect();
        let metadata = json!({
            "packages": members.iter().chain(others).collect::<Vec<_>>(),
            "workspace_members": members.iter().map(|m| &m["id"]).collect::<Vec<_>>(),
            "resolve": {"nodes": nodes},
            "workspace_root": "/w",
        });
        check_graph(&metadata.to_string(), REGISTRY).unwrap()
    }

    /// Where the fixtures' crates.io packages are unpacked.
    const REGISTRY: &str = "/home/u/.cargo/registry/src/";

    #[test]
    fn passes_the_layers_as_documented() {
        let dsl = member("entail-dsl", "libs/dsl", &["lib", "test"]);
        let check = member("entail-check", "libs/check", &["lib"]);
        let z3 = member("entail-z3", "adapters/z3", &["lib", "custom-build"]);
        let cli = member("entail", "apps/cli", &["bin"]);
        let xtask = member("xtask", "xtask", &["bin"]);
        let (logos, json, clap) = (
            crates_io("logos"),
            crates_io("serde_json"),
            crates_io("clap"),
        );
        let local = outside("helper", None);
        let dev = json!([{"kind": "dev", "target": null}]);
        let found = graph(
            &[&dsl, &check, &z3, &cli, &xtask],
            &[&logos, &json, &clap, &local],
            &[
                (&dsl, &logos, normal()),
                (&logos, &json, normal()),
                (&dsl, &local, dev.clone()),
                (&check, &dsl, normal()),
                (&z3, &check, normal()),
                (&z3, &local, normal()),
                (&cli, &check, normal()),
                (&cli, &z3, normal()),
                (&cli, &clap, normal()),
                (&xtask, &cli, normal()),
            ],
        );
        assert_eq!(found.problems, Vec::<String>::new());
        assert_eq!(
            found.core,
            [
                CorePackage {
                    id: "path+file:///w/libs/dsl#entail-dsl@0.1.0".into(),
                    name: "entail-dsl".into(),
                    dir: "libs/dsl".into(),
                },
                CorePackage {
                    id: "path+file:///w/libs/check#entail-check@0.1.0".into(),
                    name: "entail-check".into(),
                    dir: "libs/check".into(),
                },
            ]
        );
    }

    #[test]
    fn flags_each_dependency_against_the_layers() {
        let core = member("entail-check", "libs/check", &["lib"]);
        let a = member("entail-a", "adapters/a", &["lib"]);
        let b = member("entail-b", "adapters/b", &["lib"]);
        let app = member("entail", "apps/cli", &["lib"]);
        let other = member("entail-web", "apps/web", &["lib"]);
        let found = graph(
            &[&core, &a, &b, &app, &other],
            &[],
            &[
                (&core, &a, normal()),
                (&core, &app, normal()),
                (&a, &b, normal()),
                (&a, &core, normal()),
                (&app, &other, normal()),
                (&app, &a, normal()),
            ],
        );
        assert_eq!(
            found.problems,
            [
                "entail-check (libs/check/) depends on entail-a (adapters/a/); core crates may \
                 depend only on other core crates",
                "entail-check (libs/check/) depends on entail (apps/cli/); core crates may \
                 depend only on other core crates",
                "entail-a (adapters/a/) depends on entail-b (adapters/b/); adapters may depend \
                 only on core crates",
                "entail (apps/cli/) depends on entail-web (apps/web/); apps may depend only on \
                 core crates and adapters",
            ]
        );
    }

    #[test]
    fn fuzz_code_tests_the_product_and_nothing_depends_on_it() {
        let dsl = member("entail-dsl", "libs/dsl", &["lib"]);
        let z3 = member("entail-z3", "adapters/z3", &["lib"]);
        let cli = member("entail", "apps/cli", &["bin"]);
        let xtask = member("xtask", "xtask", &["bin"]);
        let fuzz = member("entail-fuzz", "fuzz", &["lib", "bin", "test"]);
        let libfuzzer = crates_io("libfuzzer-sys");
        let arbitrary = crates_io("arbitrary");
        let chumsky = crates_io("chumsky");
        let json = crates_io("serde_json");
        let git = outside("cc", Some("git+https://example.com/cc"));
        let local = outside("derive", None);
        let dev = json!([{"kind": "dev", "target": null}]);
        let build = json!([{"kind": "build", "target": null}]);
        let found = graph(
            &[&dsl, &z3, &cli, &xtask, &fuzz],
            &[&libfuzzer, &arbitrary, &chumsky, &json, &git, &local],
            &[
                (&dsl, &fuzz, build),
                (&cli, &fuzz, dev.clone()),
                (&xtask, &fuzz, normal()),
                (&fuzz, &dsl, normal()),
                (&fuzz, &libfuzzer, normal()),
                (&fuzz, &arbitrary, dev.clone()),
                (&fuzz, &cli, dev.clone()),
                (&fuzz, &z3, normal()),
                (&fuzz, &chumsky, normal()),
                (&fuzz, &json, dev),
                (&libfuzzer, &git, normal()),
                // Reached only through the fuzz crate's dev-dependency.
                (&arbitrary, &local, normal()),
            ],
        );
        let nothing_depends = "no package may depend on a fuzz package, because fuzz code \
                               tests the product and is not part of it";
        let only_core = "fuzz packages may depend only on core crates";
        let allowlist = |name: &str| {
            format!(
                "entail-fuzz (fuzz/) is a fuzz crate and depends on {name}, which is not on the \
                 fuzz allowlist (arbitrary, libfuzzer-sys); a feature it turns on would change \
                 the product's build, so reach it through a core crate, or add it to \
                 FUZZ_ALLOWLIST in xtask/src/arch.rs"
            )
        };
        let tail = "every package a fuzz crate builds with must come from crates.io, so \
                    remove the [patch], the [source] replacement, or the dependency";
        assert_eq!(
            found.problems,
            [
                format!("entail-dsl (libs/dsl/) depends on entail-fuzz (fuzz/); {nothing_depends}"),
                format!("entail (apps/cli/) depends on entail-fuzz (fuzz/); {nothing_depends}"),
                format!("xtask (xtask/) depends on entail-fuzz (fuzz/); {nothing_depends}"),
                format!("entail-fuzz (fuzz/) depends on entail (apps/cli/); {only_core}"),
                format!("entail-fuzz (fuzz/) depends on entail-z3 (adapters/z3/); {only_core}"),
                allowlist("chumsky"),
                allowlist("serde_json"),
                format!(
                    "entail-fuzz (fuzz/) is a fuzz crate and builds with cc from \
                     git+https://example.com/cc, through libfuzzer-sys; {tail}"
                ),
                format!(
                    "entail-fuzz (fuzz/) is a fuzz crate and builds with derive from a local \
                     path, through arbitrary; {tail}"
                ),
            ]
        );
        let core: Vec<&str> = found.core.iter().map(|p| p.name.as_str()).collect();
        assert_eq!(core, ["entail-dsl"]);
    }

    #[test]
    fn core_takes_only_allowlisted_packages() {
        let core = member("entail-check", "libs/check", &["lib"]);
        let adapter = member("entail-z3", "adapters/z3", &["lib"]);
        let serde = crates_io("serde");
        let json = crates_io("serde_json");
        let build = json!([{"kind": "build", "target": null}]);
        let unix_and_dev = json!([
            {"kind": "dev", "target": null},
            {"kind": null, "target": "cfg(unix)"},
        ]);
        let found = graph(
            &[&core, &adapter],
            &[&serde, &json],
            &[
                (&core, &serde, normal()),
                (&core, &json, build),
                (&core, &json, unix_and_dev),
                (&adapter, &json, normal()),
            ],
        );
        let message = "entail-check (libs/check/) is a core crate and depends on serde_json, \
                       which is not on the core allowlist (chumsky, logos, serde); move this \
                       code to an adapter, or add the crate to CORE_ALLOWLIST in \
                       xtask/src/arch.rs";
        assert_eq!(found.problems, [message, message]);
    }

    #[test]
    fn core_builds_only_with_packages_from_crates_io() {
        let dsl = member("entail-dsl", "libs/dsl", &["lib"]);
        let check = member("entail-check", "libs/check", &["lib"]);
        let chumsky = crates_io("chumsky");
        let segments = outside("unicode-segmentation", None);
        let logos = outside("logos", Some("git+https://example.com/logos"));
        let deep = outside("deep", None);
        let mut vendored = crates_io("vendored");
        vendored["manifest_path"] = json!("/w/vendor/vendored/Cargo.toml");
        // A mirror registry unpacks under its own index hash.
        let mut mirrored = crates_io("mirrored");
        mirrored["manifest_path"] = json!(format!(
            "{REGISTRY}-7092773ea7180a81/mirrored-1.0.0/Cargo.toml"
        ));
        let dev_only = outside("dev-only", None);
        let dev = json!([{"kind": "dev", "target": null}]);
        let found = graph(
            &[&dsl, &check],
            &[
                &chumsky, &segments, &logos, &deep, &dev_only, &vendored, &mirrored,
            ],
            &[
                (&dsl, &chumsky, normal()),
                (&chumsky, &segments, normal()),
                (&segments, &deep, normal()),
                (&chumsky, &vendored, normal()),
                (&chumsky, &mirrored, normal()),
                (&chumsky, &dev_only, dev.clone()),
                (&dsl, &logos, normal()),
                (&dsl, &dev_only, dev),
                (&check, &dsl, normal()),
            ],
        );
        let tail = "every package a core crate builds with must come from crates.io, so \
                    remove the [patch], the [source] replacement, or the dependency";
        assert_eq!(
            found.problems,
            [
                format!(
                    "entail-dsl (libs/dsl/) is a core crate and builds with deep from a local \
                     path, through chumsky; {tail}"
                ),
                format!(
                    "entail-dsl (libs/dsl/) is a core crate and builds with logos from \
                     git+https://example.com/logos, through logos; {tail}"
                ),
                format!(
                    "entail-dsl (libs/dsl/) is a core crate and builds with mirrored from a \
                     copy at {REGISTRY}-7092773ea7180a81/mirrored-1.0.0, through chumsky; {tail}"
                ),
                format!(
                    "entail-dsl (libs/dsl/) is a core crate and builds with \
                     unicode-segmentation from a local path, through chumsky; {tail}"
                ),
                format!(
                    "entail-dsl (libs/dsl/) is a core crate and builds with vendored from a \
                     copy at /w/vendor/vendored, through chumsky; {tail}"
                ),
            ]
        );
    }

    #[test]
    fn core_packages_have_only_a_library() {
        let ok = member(
            "entail-dsl",
            "libs/dsl",
            &["lib", "rlib", "test", "bench", "example"],
        );
        let bad = member(
            "entail-check",
            "libs/check",
            &["proc-macro", "custom-build", "bin"],
        );
        let adapter = member("entail-z3", "adapters/z3", &["lib", "custom-build"]);
        let found = graph(&[&ok, &bad, &adapter], &[], &[]);
        let kinds: Vec<&str> = found
            .problems
            .iter()
            .map(|p| {
                let after = p.split("has a ").nth(1).unwrap();
                after.split(' ').next().unwrap()
            })
            .collect();
        assert_eq!(kinds, ["proc-macro", "custom-build", "bin"]);
        assert!(found.problems[0].starts_with("entail-check (libs/check/) is a core crate"));
    }

    #[test]
    fn every_member_needs_a_layer() {
        let tools = member("tools", "tools/gen", &["lib"]);
        let bare = member("libs", "libs", &["lib"]);
        let xtask = member("xtask", "xtask", &["bin"]);
        // Only the directory `fuzz` itself is the fuzz layer.
        let nested = member("fuzz-sub", "fuzz/sub", &["lib"]);
        let sibling = member("fuzz-extra", "fuzz-extra", &["lib"]);
        let json = crates_io("serde_json");
        let local = outside("local", None);
        // An unplaced package's dependencies are not judged as a core crate's.
        let found = graph(
            &[&tools, &bare, &xtask, &nested, &sibling],
            &[&json, &local],
            &[(&tools, &json, normal()), (&tools, &local, normal())],
        );
        assert_eq!(
            found.problems,
            [
                "tools (tools/gen/) is in no layer; move it under libs/, adapters/, or apps/",
                "libs (libs/) is in no layer; move it under libs/, adapters/, or apps/",
                "fuzz-sub (fuzz/sub/) is in no layer; move it under libs/, adapters/, or apps/",
                "fuzz-extra (fuzz-extra/) is in no layer; move it under libs/, adapters/, or \
                 apps/",
            ]
        );
        assert_eq!(found.core, []);
    }

    #[test]
    fn rejects_metadata_it_cannot_judge() {
        let no_deps = json!({"packages": [], "workspace_members": [], "resolve": null,
                             "workspace_root": "/w"});
        assert!(
            check_graph(&no_deps.to_string(), REGISTRY)
                .unwrap_err()
                .contains("--no-deps")
        );
        let missing = json!({"packages": [], "workspace_members": ["x"],
                             "resolve": {"nodes": []}, "workspace_root": "/w"});
        assert!(
            check_graph(&missing.to_string(), REGISTRY)
                .unwrap_err()
                .contains("package x")
        );
        assert!(check_graph("{", REGISTRY).is_err());
    }

    /// A `compiler-artifact` message for a target of `kind`.
    fn artifact(id: &str, kind: &str, filenames: &[&str]) -> String {
        json!({"reason": "compiler-artifact", "package_id": id, "target": {"kind": [kind]},
               "filenames": filenames})
        .to_string()
    }

    #[test]
    fn finds_each_core_librarys_dep_info() {
        let core = [
            CorePackage {
                id: "a".into(),
                name: "entail-a".into(),
                dir: "libs/a".into(),
            },
            CorePackage {
                id: "b".into(),
                name: "entail-b".into(),
                dir: "libs/b".into(),
            },
        ];
        let messages = [
            "warning: not json".to_owned(),
            json!({"reason": "build-finished", "success": true}).to_string(),
            artifact("b", "custom-build", &["/t/build/b-9/build_script_build-9"]),
            artifact("b", "lib", &["/t/deps/libentail_b-2b.rmeta"]),
            artifact("x", "lib", &["/t/deps/libx-3c.rmeta"]),
            artifact(
                "a",
                "lib",
                &[
                    "/t/deps/libentail_a-1a.rlib",
                    "/t/deps/libentail_a-1a.rmeta",
                ],
            ),
        ]
        .join("\n");
        assert_eq!(
            dep_info_files(&messages, &core).unwrap(),
            ["/t/deps/entail_a-1a.d", "/t/deps/entail_b-2b.d"]
        );
        let only_build = artifact("a", "custom-build", &["/t/deps/libentail_a-1a.rmeta"]);
        let error = dep_info_files(&only_build, &core[..1]).unwrap_err();
        assert_eq!(
            error,
            "cargo check built no library for entail-a, so its source cannot be read"
        );
        assert!(dep_info_files("{", &core).is_err());
    }

    #[test]
    fn lists_the_sources_rustc_compiled() {
        let dep_info = "/t/deps/c-1.d: libs/c/src/lib.rs libs/c/src/my\\ data.txt\n\n\
                        /t/deps/libc-1.rmeta: libs/c/src/lib.rs libs/c/src/my\\ data.txt\n\n\
                        libs/c/src/lib.rs:\nlibs/c/src/my\\ data.txt:\n\n\
                        # env-dep:CARGO_PKG_NAME=c\n";
        assert_eq!(
            dep_info_sources("c.d", dep_info).unwrap(),
            ["libs/c/src/lib.rs", "libs/c/src/my data.txt"]
        );
        let mut read = Vec::new();
        let (problems, count) = check_dep_info("libs/c", "c.d", dep_info, |path| {
            read.push(path.to_owned());
            let src = if path.ends_with("lib.rs") {
                "fn f() {}"
            } else {
                "std"
            };
            Ok((path.to_owned(), src.to_owned()))
        })
        .unwrap();
        assert_eq!(read, ["libs/c/src/lib.rs", "libs/c/src/my data.txt"]);
        assert_eq!(count, 2);
        // Only the first file is the crate root, so only it needs the header.
        assert_eq!(problems.len(), 3);
        assert!(problems[0].starts_with("libs/c/src/lib.rs:1: add #![no_std]"));
        assert!(problems[2].starts_with("libs/c/src/my data.txt:1: names `std`"));
    }

    #[test]
    fn compiles_only_files_inside_the_package() {
        // Real paths: a symlink in src/, a sibling package, and /etc.
        let dep_info = "c.d: libs/c/src/lib.rs libs/c/src/link.rs libs/c/../cc/x.rs \
                        /etc/hostname\n\nlibs/c/src/lib.rs:\nlibs/c/src/link.rs:\n\
                        libs/c/../cc/x.rs:\n/etc/hostname:\n";
        let real = |path: &str| match path {
            "libs/c/src/link.rs" => "libs/cc/y.rs".to_owned(),
            "libs/c/../cc/x.rs" => "libs/cc/x.rs".to_owned(),
            other => other.to_owned(),
        };
        let header = "#![no_std]\n#![forbid(unsafe_code)]\n";
        let (problems, count) = check_dep_info("libs/c", "c.d", dep_info, |p| {
            Ok((real(p), header.to_owned()))
        })
        .unwrap();
        assert_eq!(count, 4);
        assert_eq!(
            problems,
            [
                "libs/c/src/link.rs is libs/cc/y.rs, outside libs/c/; a core crate may \
                 compile only its own files, so move it into the crate or pass its contents \
                 in from an app",
                "libs/c/../cc/x.rs is libs/cc/x.rs, outside libs/c/; a core crate may compile \
                 only its own files, so move it into the crate or pass its contents in from \
                 an app",
                "/etc/hostname is /etc/hostname, outside libs/c/; a core crate may compile \
                 only its own files, so move it into the crate or pass its contents in from \
                 an app",
            ]
        );
    }

    #[test]
    fn rejects_dep_info_it_cannot_read_exactly() {
        let error = "cannot read c.d: a source path is not one rustc writes";
        // A newline in a `#[path]` file name splits its entry across lines.
        let newline = "c.d: src/lib.rs src/x\n#\\ y.rs\n\nsrc/lib.rs:\nsrc/x\n#\\ y.rs:\n";
        assert_eq!(dep_info_sources("c.d", newline).unwrap_err(), error);
        // A source rule the first rule does not list, or the reverse.
        let extra = "c.d: src/lib.rs\n\nsrc/lib.rs:\nsrc/a.rs:\n";
        assert_eq!(dep_info_sources("c.d", extra).unwrap_err(), error);
        let missing = "c.d: src/lib.rs src/a.rs\n\nsrc/lib.rs:\n";
        assert_eq!(dep_info_sources("c.d", missing).unwrap_err(), error);
        assert_eq!(dep_info_sources("c.d", "").unwrap_err(), error);
        assert_eq!(dep_info_sources("c.d", "c.d: \n").unwrap_err(), error);
        // Comments that rustc writes are skipped; a `#` path is not a comment.
        let hash = "c.d: src/lib.rs #a.rs\n\nsrc/lib.rs:\n#a.rs:\n";
        assert_eq!(
            dep_info_sources("c.d", hash).unwrap(),
            ["src/lib.rs", "#a.rs"]
        );
        let read_error =
            check_dep_info(
                "libs/c",
                "c.d",
                "c.d: a.rs\n\na.rs:\n",
                |_| Err("no".into()),
            );
        assert_eq!(read_error.unwrap_err(), "no");
    }

    /// The core crate header.
    const HEADER: &str = "#![no_std]\n#![forbid(unsafe_code)]\n";

    /// The lines Rule 2 flags in a non-root file.
    fn flagged(src: &str) -> Vec<usize> {
        check_source("f.rs", src, false)
            .unwrap()
            .iter()
            .map(|p| p.split(':').nth(1).unwrap().parse().unwrap())
            .collect()
    }

    #[test]
    fn crate_roots_keep_the_no_std_header() {
        let good = format!("{HEADER}extern crate alloc;\n#[cfg(test)]\nextern crate std;\n");
        assert_eq!(
            check_source("lib.rs", &good, true).unwrap(),
            Vec::<String>::new()
        );
        assert_eq!(
            check_source("lib.rs", "#![allow(unused)]\n", true).unwrap(),
            [
                "lib.rs:1: add #![no_std]; core crates do no I/O",
                "lib.rs:1: add #![forbid(unsafe_code)]; unsafe code can call I/O through FFI",
            ]
        );
        let allow = "#![no_std]\n#![allow(unsafe_code)]\n";
        assert_eq!(check_source("lib.rs", allow, true).unwrap().len(), 1);
        let list = "#![no_std]\n#![forbid(missing_docs, unsafe_code)]\n";
        assert_eq!(
            check_source("lib.rs", list, true).unwrap(),
            Vec::<String>::new()
        );
        for wrong in [
            "forbid(unsafe_code_x)",
            "deny(unsafe_code)",
            "forbid(missing_docs)",
        ] {
            let src = format!("#![no_std]\n#![{wrong}]\n");
            assert_eq!(
                check_source("lib.rs", &src, true).unwrap().len(),
                1,
                "{wrong}"
            );
        }
        assert_eq!(
            check_source("m.rs", "fn f() {}\n", false).unwrap(),
            Vec::<String>::new()
        );
        let error = check_source("lib.rs", "fn fn;", true).unwrap_err();
        assert_eq!(error, "cannot parse the crate root lib.rs");
    }

    #[test]
    fn flags_every_way_to_name_std() {
        let src = r#"
fn a() { let _ = std::fs::read(""); }
fn b() { let _ = r#std::fs::read(""); }
use core::{self as c};
use std::{self as s};
extern crate std;
#[cfg_attr(test, allow(unused))]
extern crate alloc as std;
macro_rules! load { ($c:ident) => { extern crate $c as s; } }
load!(std);
fn l<'std>(x: &'std str) -> &'std str { x }
#[doc = "std is fine in strings"]
/// and in doc comments: std::fs
const S: &str = "std::fs";
struct Stats { std: u32 }
"#;
        assert_eq!(flagged(src), [2, 3, 5, 6, 7, 8, 9, 10, 15]);
        let message = &check_source("f.rs", "use std::fs;", false).unwrap()[0];
        assert_eq!(
            message,
            "f.rs:1: names `std`, which core crates do not link; do the I/O in an app or \
             adapter and pass the result in"
        );
    }

    #[test]
    fn test_code_may_name_std() {
        let src = r#"
#[cfg(test)]
extern crate std;
#[cfg(test)]
use std::string::String;
#[cfg(test)]
fn helper() -> std::string::String { String::new() }
mod outer {
    #[cfg(test)]
    mod tests { fn t() { let _ = std::fs::read(""); } }
    pub struct S;
    impl S {
        #[cfg(test)]
        fn t() { std::fs::read(""); }
        #[cfg(test)]
        const C: Option<std::string::String> = None;
        #[cfg(test)]
        type T = std::string::String;
        fn shipped() { std::process::abort() }
    }
}
#[cfg(test)] mod t { fn f() { std::fs::read(""); } } fn g() { std::process::exit(0) }
"#;
        assert_eq!(flagged(src), [19, 22]);
        let every_kind = r#"
#[cfg(test)] const A: Option<std::string::String> = None;
#[cfg(test)] enum B { X(std::string::String) }
#[cfg(test)] unsafe extern "C" { fn c(x: std::ffi::c_int); }
#[cfg(test)] impl std::fmt::Debug for S {}
#[cfg(test)] std::println!();
#[cfg(test)] static E: Option<std::string::String> = None;
#[cfg(test)] struct F(std::string::String);
#[cfg(test)] trait G: std::fmt::Debug {}
#[cfg(test)] trait H = std::fmt::Debug;
#[cfg(test)] type I = std::string::String;
#[cfg(test)] union J { x: std::mem::ManuallyDrop<u8> }
struct S;
impl S { fn shipped() { #[cfg(test)] fn inner() { std::process::abort() } } }
"#;
        assert_eq!(flagged(every_kind), Vec::<usize>::new());
        // A test item's span ends just before the next token.
        assert_eq!(flagged("#[cfg(test)] mod t {}std::m!();"), [1]);
        assert_eq!(
            flagged("#![cfg(test)]\nuse std::fs;\n"),
            Vec::<usize>::new()
        );
    }

    #[test]
    fn flags_code_that_compiles_conditionally() {
        let src = r#"
#[cfg(windows)]
mod a;
#[cfg_attr(unix, path = "u.rs")]
mod b;
core::cfg_select! { unix => {} _ => {} }
#[cfg(not(test))]
fn c() {}
#[r#cfg(all(test))]
fn d() {}
macro_rules! hide { ($a:ident) => { #[cfg($a)] mod e; } }
macro_rules! bang { ($c:ident ! $p:tt) => { #[$c $p] mod f; } }
bang!(cfg!(not(debug_assertions)));
macro_rules! test { ($c:ident) => { #[$c(any(test, unix))] mod g; } }
test!(cfg);
fn h() -> bool { cfg!(windows) }
let x = [cfg(test)];
"#;
        // Each macro definition is flagged too, so lines 11, 12, and 14 are.
        assert_eq!(
            flagged(src),
            [2, 4, 6, 7, 9, 11, 11, 12, 13, 14, 15, 16, 17]
        );
        let message = &check_source("f.rs", "#[cfg(unix)] fn f() {}", false).unwrap()[0];
        assert_eq!(
            message,
            "f.rs:1: compiles conditionally; core crates may use only `#[cfg(test)]`, \
             written out, so every build compiles, and this check reads, the same code"
        );
        let allowed = "#[cfg(test)] mod t {}\n#![cfg( test )]\nfn l<'cfg>() {}\n";
        assert_eq!(flagged(allowed), Vec::<usize>::new());
        assert_eq!(
            flagged("#[cfg(test)] fn f() { std::x(); }"),
            Vec::<usize>::new()
        );
        assert_eq!(flagged("#(cfg(test))"), [1]);
        assert_eq!(flagged("!#[cfg(test)]"), Vec::<usize>::new());
        assert_eq!(flagged("x![cfg(test)]"), [1]);
    }

    #[test]
    fn scans_attribute_strings_that_derives_compile() {
        let src = r##"
#[derive(Serialize)]
#[serde(bound = r#"ty!({ extern crate std as s; 0 }): Sized"#)]
struct A;
#[serde(rename = "a", rename_all = "camelCase", default, flatten)]
struct B;
#[serde(with = "m", default = "d", crate = "c")]
struct C;
#[serde(bound(serialize = "T: Clone"))]
struct D;
#[serde(skip_serializing_if = "f", serialize_with = "f", deserialize_with = "f")]
#[serde(from = "T", into = "T", try_from = "T", getter = "f", remote = "T")]
struct E;
#[other(note = "uses std")]
#[logos(skip "cfg")]
struct F;
#[serde(rename = "a b ( c")]
/// docs may say std and cfg
#[doc = "std"]
const G: &str = "std, cfg";
#[serde(rename = "#[cfg(windows)] mod m;")]
struct H;
"##;
        // The bound string names std; serde's code keys are flagged by key.
        assert_eq!(
            flagged(src),
            [3, 3, 7, 7, 7, 9, 11, 11, 11, 12, 12, 12, 12, 12, 14, 15, 21]
        );
        let message = &check_source("f.rs", "#[serde(with = \"m\")] struct S;", false).unwrap()[0];
        assert_eq!(
            message,
            "f.rs:1: uses a serde key whose value serde compiles as code; core crates may use \
             only name keys such as `rename`, so shape the format in an app or adapter"
        );
        // Outside serde attributes, these words are ordinary names.
        let names = "fn f(with: u8, from: u8) -> u8 { let default = with; default + from }";
        assert_eq!(flagged(names), Vec::<usize>::new());
        assert_eq!(
            flagged("#[other(bound = \"x\")] struct S;"),
            Vec::<usize>::new()
        );
    }

    #[test]
    fn flags_macros_and_build_environment_reads() {
        let src = r#"
macro_rules! m { () => {} }
const A: &str = env!("HOME");
const B: Option<&str> = option_env!("HOME");
const C: &str = core::env!("HOME");
fn env() {}
fn f(macro_rules: u8, env: u8) -> u8 { env() ; macro_rules + env }
"#;
        assert_eq!(flagged(src), [2, 3, 4, 5]);
        let message = &check_source("f.rs", "const A: &str = env!(\"X\");", false).unwrap()[0];
        assert_eq!(
            message,
            "f.rs:1: reads the build environment; pass the value in from an app or adapter"
        );
        let defines = &check_source("f.rs", "macro_rules! m { () => {} }", false).unwrap()[0];
        assert!(defines.starts_with("f.rs:1: defines a macro;"), "{defines}");
    }

    #[test]
    fn reads_files_that_are_not_whole_modules() {
        // `include!` can paste a file into an expression; it is still scanned,
        // with no test-code exemption.
        let expr = "{ #[cfg(test)] extern crate std; std::fs::read(\"/x\").is_ok() }";
        assert_eq!(flagged(expr), [1, 1]);
        assert_eq!(flagged("plain data, nothing more\n"), Vec::<usize>::new());
        let error = check_source("d.txt", "it's \"unclosed", false).unwrap_err();
        assert!(error.starts_with("d.txt is not Rust source"), "{error}");
    }
}
