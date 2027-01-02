//! `entail diagram`: D2 diagrams of a project that `entail check` passes,
//! which [`entail_diagram::project`] draws. This module turns the files the
//! CLI loaded and its `entail.toml` settings into what that takes.

use std::fmt::Display;

use entail_verify::Solver;

use crate::config::Project;
use crate::load::File;

/// The diagrams of `files`, a project that `entail check` passes with
/// settings `project`, as `(file name, D2 text)`, asking `solve`, a solver
/// and the most instances of each kind, for the moves, as
/// [`entail_diagram::project::diagrams`] draws them.
pub fn diagrams<S: Solver>(
    files: &[File],
    project: &Project,
    solve: Option<(&mut S, usize)>,
) -> Result<Vec<(String, String)>, String>
where
    S::Error: Display,
{
    // Only ontology and spec files hold entail; `entail.toml`, which the
    // CLI also loads, has no role.
    let texts: Vec<&str> = files
        .iter()
        .map(|f| {
            if f.role.is_some() {
                f.text.as_str()
            } else {
                ""
            }
        })
        .collect();
    entail_diagram::project::diagrams(&texts, &entail_settings::listed(&project.products), solve)
}
