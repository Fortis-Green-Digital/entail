//! `entail diagram`: D2 diagrams of a project that `entail check` passes.

use entail_check::Role;
use entail_dsl::{Definition, Refinement};
use entail_verify::{Formal, Move, Solver};

use crate::load::File;

/// The diagrams of `files`, a project that `entail check` passes, as
/// `(file name, D2 text)`: `ontology.d2`, then `{Subject}.states.d2` for
/// each subject whose states a requirement names, sorted by subject. With
/// `solve`, a solver and the most instances of each kind, then also
/// `{Subject}.steps.d2` for each, with the moves the solver finds possible
/// in the product with every optional component. Fails with a message
/// when the solver fails or its answer and the evaluator disagree, or when
/// two kinds hold each other through lists.
pub fn diagrams<S: Solver>(
    files: &[File],
    solve: Option<(&mut S, usize)>,
) -> Result<Vec<(String, String)>, String>
where
    S::Error: std::fmt::Display,
{
    let mut definitions: Vec<Definition> = Vec::new();
    let mut refinements: Vec<Refinement> = Vec::new();
    let mut parsed = Vec::new();
    for file in files {
        let (spec, _) = entail_dsl::parse(&file.text);
        match file.role {
            Some(Role::Ontology) => {
                definitions.extend(spec.definitions);
                refinements.extend(spec.refinements);
            }
            Some(Role::Spec) => parsed.push(spec),
            None => {}
        }
    }
    let kinds = entail_verify::kinds(&definitions, &refinements);
    let mut requirements: Vec<(String, Formal)> = Vec::new();
    for spec in &parsed {
        let subject = spec.subjects.first().map(|s| s.text.as_str());
        for requirement in &spec.requirements {
            // `entail check` flags every requirement this cannot formalize.
            if let Some(formal) = entail_verify::formalize(requirement, subject, &kinds) {
                requirements.push((requirement.id.text.clone(), formal));
            }
        }
    }
    let formals: Vec<Formal> = requirements.iter().map(|(_, f)| f.clone()).collect();
    let groups = entail_verify::groups(&definitions, &kinds, &formals);
    let ontology = entail_diagram::ontology(&definitions, &refinements);
    let states = entail_diagram::states(&groups, &requirements);
    let named = |suffix: &str, drawn: Vec<(String, String)>| {
        let suffix = suffix.to_string();
        drawn
            .into_iter()
            .map(move |(subject, text)| (format!("{subject}.{suffix}.d2"), text))
    };
    let mut written: Vec<(String, String)> = std::iter::once(("ontology.d2".to_string(), ontology))
        .chain(named("states", states))
        .collect();
    let Some((solver, bound)) = solve else {
        return Ok(written);
    };
    let optional = entail_verify::optional(&definitions);
    let components = optional.components();
    let slots = entail_verify::slots(&kinds, &optional, &components, bound).map_err(|(a, b)| {
        format!(
            "cannot draw `{a}` and `{b}` yet: each holds the other through a cycle of lists, \
             and the solver numbers the slots of a kind that holds itself only"
        )
    })?;
    let steps = entail_diagram::steps(&groups, &requirements, |g, pair, event| {
        let found = entail_verify::can_move(
            &formals,
            &groups,
            g,
            pair,
            event,
            &components,
            &slots,
            &mut *solver,
        );
        match found {
            Ok(Move::Mismatch { .. }) => {
                Err("the solver's answer and entail's evaluator disagree \
                                             on a step, which is a bug in entail or the solver"
                    .to_string())
            }
            Ok(found) => Ok(found),
            Err(error) => Err(format!("cannot draw: {error}")),
        }
    })?;
    written.extend(named("steps", steps));
    Ok(written)
}
