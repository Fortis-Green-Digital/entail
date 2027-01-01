//! What a file's name says about it: its role, from its extension, and,
//! for an ontology file, the module name an import uses, from its path
//! under an ontology root. The CLI reads names from disk and the
//! playground from the page, and both say the same about them.

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use entail_dsl::Diagnostic;

use crate::Role;

/// The extension of an ontology file.
pub const ONTOLOGY: &str = ".onto.entail";
/// The extension of a spec file.
pub const SPEC: &str = ".spec.entail";

/// The last part of `path`, whose parts `/` separates.
fn file_name(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// A problem with a whole file, at its start.
fn whole_file(message: String, label: String) -> Diagnostic {
    Diagnostic {
        message,
        label,
        span: 0..0,
        related: Vec::new(),
    }
}

/// The role the name of the file at `path` gives it, if any.
pub fn role(path: &str) -> Option<Role> {
    let name = file_name(path);
    if name.ends_with(ONTOLOGY) {
        Some(Role::Ontology)
    } else if name.ends_with(SPEC) {
        Some(Role::Spec)
    } else {
        None
    }
}

/// What to say about the file at `path`, whose name gives it no role.
pub fn unknown_role(path: &str) -> Diagnostic {
    let name = file_name(path);
    let stem = name.strip_suffix(".entail").unwrap_or(name);
    whole_file(
        format!("`{name}` does not say whether it holds definitions or requirements"),
        format!("rename it `{stem}{ONTOLOGY}` for definitions or `{stem}{SPEC}` for requirements"),
    )
}

/// What to say about the ontology file at `path`, which is under no
/// ontology root.
pub fn outside_ontology(path: &str) -> Diagnostic {
    whole_file(
        format!(
            "`{}` is not in an ontology folder, so no import can name it",
            file_name(path)
        ),
        "move it under a folder that `[paths] ontology` lists".to_string(),
    )
}

/// The module name of the ontology file at `relative`, its path under an
/// ontology root with parts separated by `/`, such as `hvac.sensors` for
/// `hvac/sensors.onto.entail`; or why no import can name it, when a part
/// is empty, holds a `.`, or is not a name an import can write, such as
/// one with `-` in it or a keyword.
pub fn module_name(relative: &str) -> Result<String, Diagnostic> {
    let unnamed = || {
        whole_file(
            format!("no import can name `{relative}`"),
            "a module's folder and file names must be names that are not keywords: \
             a letter, then letters, digits, and `_`; write `hvac/sensors.onto.entail` for `hvac.sensors`"
                .to_string(),
        )
    };
    let stem = relative.strip_suffix(ONTOLOGY).ok_or_else(unnamed)?;
    if stem
        .split('/')
        .any(|part| part.is_empty() || part.contains('.'))
    {
        return Err(unnamed());
    }
    let module = stem.replace('/', ".");
    // The parser decides what an import can write, so the two never drift.
    let (spec, diagnostics) = entail_dsl::parse(&format!("import {module}"));
    let written = spec
        .imports
        .first()
        .map(|import| import.module.text.as_str());
    if diagnostics.is_empty() && written == Some(module.as_str()) {
        Ok(module)
    } else {
        Err(unnamed())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_files_extension_gives_its_role() {
        assert_eq!(role("a/x.onto.entail"), Some(Role::Ontology));
        assert_eq!(role("a/x.spec.entail"), Some(Role::Spec));
        assert_eq!(role("x.spec.entail"), Some(Role::Spec));
        assert_eq!(role("a/x.entail"), None);
        assert_eq!(role("a/x.onto.entail.txt"), None);
        // Only the file's own name counts, not a folder's.
        assert_eq!(role("a.onto.entail/x"), None);
        assert_eq!(role(".."), None);
    }

    #[test]
    fn a_file_with_no_role_is_told_both_names() {
        let old = unknown_role("specs/old.entail");
        assert_eq!(
            old.message,
            "`old.entail` does not say whether it holds definitions or requirements"
        );
        assert_eq!(
            old.label,
            "rename it `old.onto.entail` for definitions or `old.spec.entail` for requirements"
        );
        assert_eq!(old.span, 0..0);
        assert_eq!(
            unknown_role("notes.txt").label,
            "rename it `notes.txt.onto.entail` for definitions or `notes.txt.spec.entail` for requirements"
        );
    }

    #[test]
    fn an_ontology_file_outside_every_root_names_itself() {
        let outside = outside_ontology("specs/hvac/fan.onto.entail");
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
    fn a_module_is_named_by_its_path_under_a_root() {
        let name = |path: &str| module_name(path).ok();
        assert_eq!(
            name("hvac/sensors.onto.entail").as_deref(),
            Some("hvac.sensors")
        );
        assert_eq!(name("devices.onto.entail").as_deref(), Some("devices"));
        assert_eq!(name("x/b_2/C.onto.entail").as_deref(), Some("x.b_2.C"));
        // No import could name these.
        for path in [
            "a.b.onto.entail",
            "a.b/c.onto.entail",
            ".onto.entail",
            "a//b.onto.entail",
            "/a.onto.entail",
            "x.spec.entail",
            "",
            "hvac-fan.onto.entail",
            "air-con/fan.onto.entail",
            "hvac/_fan.onto.entail",
            "if.onto.entail",
            "hvac/object.onto.entail",
            "a/fan.onto.entail",
            "hvac/fan unit.onto.entail",
            "hvac/f\u{e9}n.onto.entail",
            "2fan.onto.entail",
        ] {
            assert_eq!(name(path), None, "{path}");
        }
        let dotted = module_name("hvac.fan.onto.entail").unwrap_err();
        assert_eq!(dotted.message, "no import can name `hvac.fan.onto.entail`");
        assert!(
            dotted.label.contains("`hvac/sensors.onto.entail`"),
            "{dotted:?}"
        );
        assert_eq!(dotted.span, 0..0);
    }
}
