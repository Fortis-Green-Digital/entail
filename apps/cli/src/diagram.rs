//! `entail diagram`: D2 diagrams of a project that `entail check` passes.

use entail_check::Role;
use entail_dsl::{Definition, Refinement};
use entail_verify::{Formal, Move, Solver};

use crate::config::Project;
use crate::load::File;
use crate::verify::{Scope, listed, products, read, scope};

/// The diagrams of `files`, a project that `entail check` passes with
/// settings `project`, as `(file name, D2 text)`: `ontology.d2`, then
/// `{Subject}.states.d2` for each subject whose states a requirement
/// names, sorted by subject. With `solve`, a solver and the most instances
/// of each kind, then also the moves the solver finds possible, for each
/// such subject a product has, in each product `[products]` lists, as
/// `{Subject}.{product}.steps.d2`, products sorted by name; or with none listed,
/// in the product with every optional component, as `{Subject}.steps.d2`.
/// Fails with a message when the solver fails or its answer and the
/// evaluator disagree, or when two kinds hold each other through lists.
pub fn diagrams<S: Solver>(
    files: &[File],
    project: &Project,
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
    let optional = entail_verify::optional(&definitions);
    let mut requirements: Vec<(String, Formal)> = Vec::new();
    for spec in &parsed {
        let subject = spec.subjects.first().map(|s| s.text.as_str());
        for requirement in &spec.requirements {
            if let Some(formal) = read(requirement, subject, &kinds, &optional) {
                requirements.push((requirement.id.text.clone(), formal));
            }
        }
    }
    let all: Vec<Formal> = requirements.iter().map(|(_, f)| f.clone()).collect();
    let groups = entail_verify::groups(&definitions, &kinds, &all);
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
    for (name, components, pins) in products(&listed(project), &optional) {
        // As `entail verify` checks the product.
        let Scope {
            groups,
            members,
            formals,
            ..
        } = scope(&all, &groups, &kinds, &components, &pins);
        let members: Vec<(String, Formal)> = members
            .iter()
            .map(|&i| requirements[i].0.clone())
            .zip(formals.iter().cloned())
            .collect();
        let slots =
            entail_verify::slots(&kinds, &optional, &components, bound).map_err(|(a, b)| {
                format!(
                    "cannot draw `{a}` and `{b}` yet: each holds the other through a cycle of \
                     lists, and the solver numbers the slots of a kind that holds itself only"
                )
            })?;
        let steps = entail_diagram::steps(&groups, &members, |g, pair, event| {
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
                Ok(Move::Mismatch { .. }) => Err("the solver's answer and entail's evaluator \
                                                  disagree on a step, which is a bug in entail \
                                                  or the solver"
                    .to_string()),
                Ok(found) => Ok(found),
                Err(error) => Err(format!("cannot draw: {error}")),
            }
        })?;
        // A subject the product lacks has no states to draw there: an
        // object below a component it does not ship, or a kind no slot of
        // which can sit anywhere in it.
        let present = |subject: &String| {
            let shipped = optional
                .needs(subject)
                .iter()
                .all(|c| components.contains(c));
            shipped && (!kinds.held(subject) || slots.holdable(subject))
        };
        let steps = steps.into_iter().filter(|(subject, _)| present(subject));
        let suffix = match &name {
            Some(name) => format!("{name}.steps"),
            None => "steps".to_string(),
        };
        written.extend(named(&suffix, steps.collect()));
    }
    Ok(written)
}
