//! Finding entail files, deciding their roles and module names, and loading
//! every module they import. The core does no I/O, so it asks for nothing:
//! this module reads a file, asks the core what it imports, reads those, and
//! repeats until nothing new turns up.

use std::collections::{BTreeSet, HashMap, VecDeque};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use entail_check::{ONTOLOGY, Role};
use entail_dsl::Diagnostic;

/// A file read from disk, or from an editor's unsaved text.
pub struct File {
    /// The path to show the author.
    pub path: String,
    /// The file's real path, which the language server turns into a URI.
    pub real: PathBuf,
    /// The file's text.
    pub text: String,
    /// What the file holds, or `None` when its name has no known extension.
    pub role: Option<Role>,
    /// The module name others import this file by, if it is an ontology
    /// file under a root.
    pub module: Option<String>,
    /// Why no import can name this ontology file, if none can.
    pub unnamed: Option<Diagnostic>,
}

/// Files that are checked together: they resolve imports against the same
/// ontology roots.
pub struct Group {
    /// Folders where module names resolve, in order of preference.
    pub roots: Vec<PathBuf>,
    /// The files to report on, as `(shown path, path)`, sorted.
    pub given: Vec<(String, PathBuf)>,
    /// The products the project's `entail.toml` lists, when the group is
    /// the whole project, so that every component they name is loaded.
    pub products: Option<Listed>,
}

/// A project's `entail.toml` and the products it lists.
pub struct Listed {
    /// The file's path as shown.
    pub path: String,
    /// The file's real path.
    pub real: PathBuf,
    /// The file's text, which diagnostics' spans point into.
    pub text: String,
    /// Each product, as `entail.toml` lists it.
    pub products: Vec<crate::config::Product>,
}

/// What [`load`] read for one group.
pub struct Loaded {
    /// Every file to pass to the core, as indices into the caller's files:
    /// each given file with a role and each module they import, directly or
    /// not, sorted by real path. Which files were named then cannot change
    /// which of two clashing items the core reports.
    pub members: Vec<usize>,
    /// The given files with a role, as indices into `members`.
    pub reported: Vec<usize>,
    /// The given files without a role, as indices into the caller's files.
    pub unknown: Vec<usize>,
    /// Files that could not be read, as `(shown path, error)`.
    pub unreadable: Vec<(String, String)>,
}

/// `path` as the author should see it from `cwd`: relative, going up with
/// `..` where needed, unless the two share only the filesystem's root.
pub fn shown(cwd: &Path, path: &Path) -> String {
    let shared = cwd
        .components()
        .zip(path.components())
        .take_while(|(a, b)| a == b)
        .count();
    if shared <= 1 {
        return path.display().to_string();
    }
    let mut shown = PathBuf::new();
    for _ in shared..cwd.components().count() {
        shown.push("..");
    }
    shown.extend(path.components().skip(shared));
    shown.display().to_string()
}

/// Every `.entail` file under `roots`, sorted, without following symlinks
/// below a root, and each folder that could not be read, with the error. A
/// root that does not exist holds nothing.
pub fn discover(roots: &[PathBuf]) -> (Vec<PathBuf>, Vec<(PathBuf, String)>) {
    let mut found = BTreeSet::new();
    let mut unreadable = Vec::new();
    let mut dirs = roots.to_vec();
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(error) if roots.contains(&dir) && error.kind() == ErrorKind::NotFound => continue,
            Err(error) => {
                unreadable.push((dir, error.to_string()));
                continue;
            }
        };
        for entry in entries {
            let entry = match entry.and_then(|e| Ok((e.file_type()?, e))) {
                Ok(entry) => entry,
                Err(error) => {
                    unreadable.push((dir.clone(), error.to_string()));
                    continue;
                }
            };
            let (kind, entry) = entry;
            let path = entry.path();
            if kind.is_dir() {
                dirs.push(path);
            } else if kind.is_file() && path.to_string_lossy().ends_with(".entail") {
                found.insert(path);
            }
        }
    }
    (found.into_iter().collect(), unreadable)
}

/// The ontology file `module` names under the first root that has it. Every
/// folder on the way and the file itself must be real, not symlinks, as
/// [`discover`] would find them.
fn resolve(roots: &[PathBuf], module: &str) -> Option<PathBuf> {
    let parts: Vec<&str> = module.split('.').collect();
    roots.iter().find_map(|root| {
        let mut path = root.clone();
        path.extend(&parts);
        path.set_file_name(format!("{}{ONTOLOGY}", parts.last()?));
        let mut on_the_way = path.ancestors();
        let file = fs::symlink_metadata(on_the_way.next()?).is_ok_and(|m| m.is_file());
        let dirs = on_the_way
            .take_while(|dir| dir != root)
            .all(|dir| fs::symlink_metadata(dir).is_ok_and(|m| m.is_dir()));
        (file && dirs).then_some(path)
    })
}

/// Why no import can name the ontology file at `canonical`, given the
/// ontology `roots`, or its module name.
fn naming(canonical: &Path, roots: &[PathBuf]) -> Result<String, Diagnostic> {
    let Some(relative) = roots
        .iter()
        .find_map(|root| canonical.strip_prefix(root).ok())
    else {
        return Err(entail_check::outside_ontology(&canonical.to_string_lossy()));
    };
    // The core reads `/` between parts. A part that is not UTF-8 keeps a
    // replacement character, which no import can write either.
    let parts: Vec<_> = relative.iter().map(|part| part.to_string_lossy()).collect();
    entail_check::module_name(&parts.join("/"))
}

/// The text an editor holds for each open file, by real path, which
/// [`load`] reads instead of the file on disk.
pub type Open = HashMap<PathBuf, String>;

/// The text of the file at the real path `canonical`: an editor's, if
/// `open` holds it, else the file's on disk.
fn read(open: &Open, canonical: &Path) -> std::io::Result<String> {
    match open.get(canonical) {
        Some(text) => Ok(text.clone()),
        None => fs::read_to_string(canonical),
    }
}

/// Reads `group`'s given files and every module they import into `files`,
/// with paths shown from `cwd`, taking a file's text from `open` when an
/// editor holds it.
pub fn load(group: &Group, cwd: &Path, open: &Open, files: &mut Vec<File>) -> Loaded {
    // Modules resolve under the roots as written, so their paths show
    // through a symlinked root as the author wrote it, but a given file's
    // module name comes from its real path.
    let canonical_roots: Vec<PathBuf> = group
        .roots
        .iter()
        .filter_map(|root| root.canonicalize().ok())
        .collect();
    let mut loaded = Loaded {
        members: Vec::new(),
        reported: Vec::new(),
        unknown: Vec::new(),
        unreadable: Vec::new(),
    };
    // Each file read, by its canonical path, so none is read twice.
    let mut seen = HashMap::new();
    // Each member's canonical path and whether it is reported on.
    let mut members = Vec::new();
    for (shown, path) in &group.given {
        let canonical = match path.canonicalize() {
            Ok(canonical) => canonical,
            Err(error) => {
                loaded.unreadable.push((shown.clone(), error.to_string()));
                continue;
            }
        };
        if seen.contains_key(&canonical) {
            continue;
        }
        let text = match read(open, &canonical) {
            Ok(text) => text,
            Err(error) => {
                loaded.unreadable.push((shown.clone(), error.to_string()));
                continue;
            }
        };
        let role = path
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(entail_check::role);
        let (module, unnamed) = match role {
            Some(Role::Ontology) => match naming(&canonical, &canonical_roots) {
                Ok(module) => (Some(module), None),
                Err(problem) => (None, Some(problem)),
            },
            _ => (None, None),
        };
        seen.insert(canonical.clone(), files.len());
        if role.is_some() {
            members.push((canonical.clone(), files.len(), true));
        } else {
            loaded.unknown.push(files.len());
        }
        files.push(File {
            path: shown.clone(),
            real: canonical,
            text,
            role,
            module,
            unnamed,
        });
    }
    let mut asked = BTreeSet::new();
    let mut queue: VecDeque<usize> = members.iter().map(|&(_, file, _)| file).collect();
    while let Some(member) = queue.pop_front() {
        for module in entail_check::imports(&files[member].text) {
            if !asked.insert(module.clone()) {
                continue;
            }
            // A missing module is the core's to report, at the import.
            let Some(path) = resolve(&group.roots, &module) else {
                continue;
            };
            let shown = shown(cwd, &path);
            let canonical = match path.canonicalize() {
                Ok(canonical) => canonical,
                Err(error) => {
                    loaded.unreadable.push((shown, error.to_string()));
                    continue;
                }
            };
            if seen.contains_key(&canonical) {
                continue;
            }
            let text = match read(open, &canonical) {
                Ok(text) => text,
                Err(error) => {
                    loaded.unreadable.push((shown, error.to_string()));
                    continue;
                }
            };
            seen.insert(canonical.clone(), files.len());
            queue.push_back(files.len());
            members.push((canonical.clone(), files.len(), false));
            files.push(File {
                path: shown,
                real: canonical,
                text,
                role: Some(Role::Ontology),
                module: Some(module),
                unnamed: None,
            });
        }
    }
    members.sort();
    for (i, &(_, file, reported)) in members.iter().enumerate() {
        if reported {
            loaded.reported.push(i);
        }
        loaded.members.push(file);
    }
    loaded
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::tree;
    use std::os::unix::fs::symlink;

    #[test]
    fn shows_paths_from_the_current_folder() {
        let shown = |cwd: &str, path: &str| shown(Path::new(cwd), Path::new(path));
        assert_eq!(shown("/p/specs", "/p/specs/a/x"), "a/x");
        assert_eq!(shown("/p/specs/b", "/p/ontology/x"), "../../ontology/x");
        assert_eq!(shown("/p", "/p/entail.toml"), "entail.toml");
        assert_eq!(shown("/p/specs", "/q/x"), "/q/x");
    }

    #[test]
    fn discovers_sorted_entail_files_without_following_symlinks() {
        let dir = tree(
            "discover",
            &[
                ("specs/b.spec.entail", ""),
                ("specs/a/z.spec.entail", ""),
                ("specs/old.entail", ""),
                ("specs/notes.md", ""),
                ("ontology/x.onto.entail", ""),
                ("elsewhere/y.spec.entail", ""),
            ],
        );
        symlink(dir.join("elsewhere"), dir.join("specs/linked")).unwrap();
        symlink(
            dir.join("elsewhere/y.spec.entail"),
            dir.join("specs/y.spec.entail"),
        )
        .unwrap();
        let roots = [dir.join("specs"), dir.join("ontology"), dir.join("missing")];
        let (found, unreadable) = discover(&roots);
        assert_eq!(unreadable, []);
        let found: Vec<&Path> = found
            .iter()
            .map(|p| p.strip_prefix(&dir).unwrap())
            .collect();
        let expected = [
            "ontology/x.onto.entail",
            "specs/a/z.spec.entail",
            "specs/b.spec.entail",
            "specs/old.entail",
        ];
        assert_eq!(found, expected.map(Path::new));
        // A root listed twice, or inside another, finds each file once.
        let (twice, _) = discover(&[dir.join("specs"), dir.join("specs/a")]);
        assert_eq!(twice.len(), 3, "{twice:?}");
    }

    #[test]
    fn reports_a_folder_it_cannot_read() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tree(
            "unreadable",
            &[
                ("specs/a.spec.entail", ""),
                ("specs/shut/b.spec.entail", ""),
            ],
        );
        let shut = dir.join("specs/shut");
        fs::set_permissions(&shut, fs::Permissions::from_mode(0o000)).unwrap();
        let (found, unreadable) = discover(&[dir.join("specs")]);
        fs::set_permissions(&shut, fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(found, [dir.join("specs/a.spec.entail")]);
        let folders: Vec<&PathBuf> = unreadable.iter().map(|(f, _)| f).collect();
        assert_eq!(folders, [&shut]);
        // A root that is a file, not a missing one, is reported too.
        let (_, unreadable) = discover(&[dir.join("specs/a.spec.entail")]);
        assert_eq!(unreadable.len(), 1, "{unreadable:?}");
    }

    #[test]
    fn says_why_no_import_can_name_an_ontology_file() {
        let roots = [PathBuf::from("/p/ontology")];
        let naming = |path: &str| naming(Path::new(path), &roots);
        assert_eq!(
            naming("/p/ontology/hvac/fan.onto.entail").ok().as_deref(),
            Some("hvac.fan")
        );
        let dotted = naming("/p/ontology/hvac.fan.onto.entail").unwrap_err();
        assert_eq!(dotted.message, "no import can name `hvac.fan.onto.entail`");
        assert!(
            dotted.label.contains("`hvac/sensors.onto.entail`"),
            "{dotted:?}"
        );
        for path in [
            "/p/ontology/hvac-fan.onto.entail",
            "/p/ontology/air-con/fan.onto.entail",
            "/p/ontology/hvac/_fan.onto.entail",
            "/p/ontology/if.onto.entail",
            "/p/ontology/hvac/fan unit.onto.entail",
            "/p/ontology/hvac/f\u{e9}n.onto.entail",
        ] {
            assert!(naming(path).is_err(), "{path}");
        }
        let outside = naming("/p/specs/fan.onto.entail").unwrap_err();
        assert_eq!(
            outside.message,
            "`fan.onto.entail` is not in an ontology folder, so no import can name it"
        );
        assert_eq!(
            outside.label,
            "move it under a folder that `[paths] ontology` lists"
        );
    }

    #[test]
    fn resolves_a_module_in_the_first_root_that_has_it_without_symlinks() {
        let dir = tree(
            "resolve",
            &[
                ("one/devices.onto.entail", ""),
                ("two/devices.onto.entail", ""),
                ("two/hvac/sensors.onto.entail", ""),
                ("two/hvac/fans.onto.entail/x", ""),
                ("real/pumps.onto.entail", ""),
                ("real/valves.onto.entail", ""),
            ],
        );
        symlink(dir.join("real"), dir.join("two/linked")).unwrap();
        symlink(
            dir.join("real/valves.onto.entail"),
            dir.join("two/valves.onto.entail"),
        )
        .unwrap();
        let roots = [dir.join("one"), dir.join("two")];
        let resolve = |module| resolve(&roots, module);
        assert_eq!(
            resolve("devices"),
            Some(dir.join("one/devices.onto.entail"))
        );
        assert_eq!(
            resolve("hvac.sensors"),
            Some(dir.join("two/hvac/sensors.onto.entail"))
        );
        assert_eq!(resolve("sensors"), None);
        // A folder with an ontology file's name is not one.
        assert_eq!(resolve("hvac.fans"), None);
        assert_eq!(resolve("linked.pumps"), None);
        assert_eq!(resolve("valves"), None);
        // The root itself may be a symlink.
        assert_eq!(
            super::resolve(&[dir.join("two/linked")], "pumps"),
            Some(dir.join("two/linked/pumps.onto.entail"))
        );
    }

    #[test]
    fn loads_every_module_the_given_files_import_once() {
        let dir = tree(
            "load",
            &[
                ("ontology/aa.onto.entail", "import b\nimport hvac.c"),
                ("ontology/b.onto.entail", "import hvac.c\nimport missing"),
                ("ontology/hvac/c.onto.entail", "import aa"),
                ("ontology/bad.onto.entail", ""),
                ("ontology/unused.onto.entail", ""),
                ("specs/s.spec.entail", "import aa\nimport bad"),
                ("specs/t.entail", "import unused"),
            ],
        );
        fs::write(dir.join("ontology/bad.onto.entail"), b"\xff").unwrap();
        let given = |path: &str| (path.to_string(), dir.join(path));
        let group = Group {
            roots: Vec::from([dir.join("ontology")]),
            products: None,
            given: Vec::from([
                given("ontology/hvac/c.onto.entail"),
                given("specs/s.spec.entail"),
                given("specs/t.entail"),
                given("specs/gone.spec.entail"),
                given("specs/../specs/s.spec.entail"),
            ]),
        };
        let mut files = Vec::from([File {
            path: "earlier".into(),
            real: PathBuf::new(),
            text: String::new(),
            role: None,
            module: None,
            unnamed: None,
        }]);
        let loaded = load(&group, &dir, &Open::new(), &mut files);
        let paths: Vec<&str> = files.iter().map(|f| f.path.as_str()).collect();
        assert_eq!(
            paths,
            [
                "earlier",
                "ontology/hvac/c.onto.entail",
                "specs/s.spec.entail",
                "specs/t.entail",
                "ontology/aa.onto.entail",
                "ontology/b.onto.entail",
            ]
        );
        let modules: Vec<Option<&str>> = files.iter().map(|f| f.module.as_deref()).collect();
        assert_eq!(
            modules,
            [None, Some("hvac.c"), None, None, Some("aa"), Some("b")]
        );
        let roles: Vec<Option<Role>> = files.iter().map(|f| f.role).collect();
        let (o, s) = (Some(Role::Ontology), Some(Role::Spec));
        assert_eq!(roles, [None, o, s, None, o, o]);
        assert_eq!(files[4].text, "import b\nimport hvac.c");
        // Sorted by real path: a, b, hvac/c, then the spec.
        assert_eq!(loaded.members, [4, 5, 1, 2]);
        assert_eq!(loaded.reported, [2, 3]);
        assert_eq!(loaded.unknown, [3]);
        let unreadable: Vec<&str> = loaded.unreadable.iter().map(|(p, _)| p.as_str()).collect();
        assert_eq!(
            unreadable,
            ["specs/gone.spec.entail", "ontology/bad.onto.entail"]
        );
    }

    #[test]
    fn shows_modules_through_a_symlinked_root_as_written() {
        let dir = tree(
            "symlinked-root",
            &[
                ("shared/d.onto.entail", ""),
                ("shared/e.onto.entail", "import d"),
            ],
        );
        symlink(dir.join("shared"), dir.join("ontology")).unwrap();
        let group = Group {
            roots: Vec::from([dir.join("ontology")]),
            products: None,
            given: Vec::from([(
                "ontology/e.onto.entail".into(),
                dir.join("ontology/e.onto.entail"),
            )]),
        };
        let mut files = Vec::new();
        load(&group, &dir, &Open::new(), &mut files);
        let shown: Vec<(&str, Option<&str>)> = files
            .iter()
            .map(|f| (f.path.as_str(), f.module.as_deref()))
            .collect();
        assert_eq!(
            shown,
            [
                ("ontology/e.onto.entail", Some("e")),
                ("ontology/d.onto.entail", Some("d"))
            ]
        );
    }
}
