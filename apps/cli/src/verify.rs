//! `entail verify`: the checks across requirements that need a solver.
//!
//! It runs on a project that `entail check` passes. For each product
//! `[products]` lists, or for one product with every component when it lists
//! none, it asks whether some state meets every invariant, whether the
//! system can answer each event from every such state, and whether each
//! requirement can ever apply. The first two together prove the product's
//! requirements can be met in runs of any length. What it finds comes back
//! as [`Finding`]s at requirement IDs, which the caller prints.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Display;

use entail_check::Role;
use entail_dsl::{Definition, Diagnostic, PropertyKind, Related, Requirement, Text};
use entail_verify::{Conflict, Contradiction, Fact, Formal, Group, Solver, Trace, Vacuity};

use crate::config::Project;
use crate::load::File;

/// How bad a finding is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    /// A conflict, or a requirement that can never apply.
    Error,
    /// Something verification left out or could not decide.
    Warning,
}

/// One problem verification found, at a requirement.
#[derive(Debug, Clone)]
pub struct Finding {
    /// How bad it is.
    pub severity: Severity,
    /// The file it is in, as an index into the files given.
    pub file: usize,
    /// What is wrong, at the requirement's ID, with related labels whose
    /// `source` also indexes the files given.
    pub diagnostic: Diagnostic,
    /// More to say, such as the state a conflict starts from.
    pub notes: Vec<String>,
}

/// What the conflict checks found for one product.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// Proven free of conflict: some state meets every invariant, and the
    /// system can answer every event from each such state.
    Clear,
    /// A conflict, which a finding describes.
    Conflict,
    /// The solver found no conflict, and could not prove there is none.
    Unknown,
    /// It has no requirement to check, so nothing was asked.
    Empty,
}

/// One product checked.
#[derive(Debug, Clone)]
pub struct Checked {
    /// Its name in `[products]`, or `None` for the one with every component.
    pub name: Option<String>,
    /// The components it ships.
    pub components: BTreeSet<String>,
    /// The value it gives each `const` group it pins, by `Owner.group`.
    pub pins: BTreeMap<String, String>,
    /// What its conflict checks found.
    pub outcome: Outcome,
}

/// Everything verification found.
#[derive(Debug, Clone)]
pub struct Verified {
    /// Each product checked, in order.
    pub products: Vec<Checked>,
    /// Sorted by file and then by place.
    pub findings: Vec<Finding>,
}

impl Verified {
    /// Whether anything should make the command fail: an error. A product
    /// whose check could not be decided has no conflict found, which does
    /// not fail.
    pub fn failed(&self) -> bool {
        self.findings.iter().any(|f| f.severity == Severity::Error)
    }
}

/// One requirement verified.
struct Kept {
    /// The file it is in.
    file: usize,
    /// Its ID, where findings point.
    id: Text,
    /// It as the verifier reads it.
    formal: Formal,
}

/// A conflicting set, by the indices of its requirements in `kept`, and
/// the event it cannot answer, or `None` for invariants no state meets.
type Key = (Vec<usize>, Option<String>);

/// What a conflict needs said beyond its requirements and event.
struct Found {
    /// The state the step starts from, written out, or empty for invariants
    /// no state meets.
    state: String,
    /// The value of each `const` group the step starts from, as notes.
    settings: Vec<String>,
    /// A note for each group that keeps its value, because no requirement
    /// that applies in the step sets it, and so blocks the step.
    frames: Vec<String>,
    /// The requirements, as indices in `kept`, whose check could not
    /// decide whether they are needed.
    undecided: Vec<usize>,
    /// Each product it is in.
    products: Vec<Option<String>>,
}

/// Verifies `files`, a project that `entail check` passes, with `project`
/// its settings, asking `solver`. Fails with a message when it fails or
/// gives an answer that the evaluator rejects.
pub fn verify<S: Solver>(
    files: &[File],
    project: &Project,
    solver: &mut S,
) -> Result<Verified, String>
where
    S::Error: Display,
{
    let mut definitions: Vec<Definition> = Vec::new();
    let mut refinements = Vec::new();
    // Each requirement, with its file and the file's subject.
    let mut requirements: Vec<(usize, Option<String>, Requirement)> = Vec::new();
    for (i, file) in files.iter().enumerate() {
        let (spec, _) = entail_dsl::parse(&file.text);
        match file.role {
            Some(Role::Ontology) => {
                definitions.extend(spec.definitions);
                refinements.extend(spec.refinements);
            }
            Some(Role::Spec) => {
                let subject = spec.subjects.first().map(|s| s.text.clone());
                let found = spec.requirements.into_iter();
                requirements.extend(found.map(|r| (i, subject.clone(), r)));
            }
            None => {}
        }
    }
    // Lists and unions have instances, which `verify` cannot hold yet.
    let instances = definitions.iter().any(|d| match d {
        Definition::Union(_) => true,
        Definition::Object(o) => o
            .properties
            .iter()
            .any(|p| matches!(p.kind, PropertyKind::List { .. })),
        Definition::Enum(_) => false,
    });
    if instances {
        return Err("cannot verify lists or unions yet; `entail check` checks them".to_string());
    }
    let optional = entail_verify::optional(&definitions);
    let kinds = entail_verify::kinds(&definitions, &refinements);
    let mut kept = Vec::new();
    for (file, subject, requirement) in &requirements {
        // `entail check` flags every requirement this cannot formalize.
        if let Some(mut formal) = entail_verify::formalize(requirement, subject.as_deref(), &kinds)
        {
            // A requirement needs every optional component at or above its
            // `where` objects and its subject, which counts as a `where`.
            let named = formal.components.iter().chain([&requirement.system.text]);
            let needs: BTreeSet<String> = named.flat_map(|o| optional.needs(o)).collect();
            formal.components = needs.into_iter().collect();
            let id = requirement.id.clone();
            let file = *file;
            kept.push(Kept { file, id, formal });
        }
    }
    let formals: Vec<Formal> = kept.iter().map(|k| k.formal.clone()).collect();
    let groups = entail_verify::groups(&definitions, &kinds, &formals);
    let fail = |error: S::Error| format!("cannot verify: {error}");
    let mismatch = || {
        "the solver's answer and entail's evaluator disagree on a step, which is a bug in \
         entail or the solver"
            .to_string()
    };
    let mut conflicts: BTreeMap<Key, Found> = BTreeMap::new();
    // What each product's requirements, by their indices in `kept`, were
    // found to do, with the conflicts found and the requirements a
    // conflict kept from being asked. Products with the same requirements
    // share one check, because components that no requirement names change
    // nothing.
    // Products with the same requirements and pins share one check, so the
    // cache is keyed on the facts the pins rule out as well.
    type Shared = (Vec<usize>, BTreeSet<Fact>);
    let mut done: BTreeMap<Shared, (Outcome, Vec<Key>, Vec<usize>)> = BTreeMap::new();
    // For each kept requirement, whether it applied in some product,
    // whether a product had it, whether a check could not decide, whether
    // a product found it can never apply there, whether one of those had
    // every conflict check that could keep it from applying decided, and
    // each product with a conflict that
    // kept it from being asked: one whose invariants no state meets, or
    // one where its own event conflicts, so that no step it applies in
    // may meet the others.
    let mut applied = vec![false; kept.len()];
    let mut included = vec![false; kept.len()];
    let mut undecided = vec![false; kept.len()];
    let mut vacuous = vec![false; kept.len()];
    let mut sure = vec![false; kept.len()];
    let mut unasked: Vec<Vec<Option<String>>> = vec![Vec::new(); kept.len()];
    let mut checked = Vec::new();
    for (name, components, pins) in products(project, &optional) {
        // What the product's pins rule out holds at no tick, so each
        // requirement and group keeps only what the product allows, and a
        // requirement whose `where` the pins never meet is not in it.
        let pinned: Vec<(&str, &str, &str)> = pins
            .iter()
            .map(|(o, g, v)| (o.as_str(), g.as_str(), v.as_str()))
            .collect();
        let ruled_out = entail_verify::ruled_out(&groups, &kinds, &pinned);
        let groups = entail_verify::restrict_groups(&groups, &ruled_out);
        let restricted: Vec<Option<Formal>> = formals
            .iter()
            .map(|f| entail_verify::restrict(f, &ruled_out))
            .collect();
        let members: Vec<usize> = (0..kept.len())
            .filter(|&i| {
                let has = |f: &String| components.contains(f);
                restricted[i].is_some() && kept[i].formal.components.iter().all(has)
            })
            .collect();
        let pins: BTreeMap<String, String> = pins
            .into_iter()
            .map(|(o, g, v)| (format!("{o}.{g}"), v))
            .collect();
        let shared = (members.clone(), ruled_out);
        for &i in &members {
            included[i] = true;
        }
        let outcome = 'check: {
            if members.is_empty() {
                break 'check Outcome::Empty;
            }
            if let Some((outcome, keys, blocked)) = done.get(&shared) {
                for key in keys {
                    if let Some(found) = conflicts.get_mut(key) {
                        found.products.push(name.clone());
                    }
                }
                for &i in blocked {
                    unasked[i].push(name.clone());
                }
                break 'check *outcome;
            }
            let chosen: Vec<Formal> = members
                .iter()
                .flat_map(|&i| restricted[i].clone())
                .collect();
            let global =
                |local: &[usize]| -> Vec<usize> { local.iter().map(|&i| members[i]).collect() };
            let mut keys = Vec::new();
            // The checks the solver could not decide: `None` for whether the
            // invariants hold, or the event whose conflict check it was.
            let mut doubts: BTreeSet<Option<String>> = BTreeSet::new();
            let found = entail_verify::contradiction(&chosen, &groups, &components, solver)
                .map_err(fail)?;
            match found {
                Contradiction::None { .. } => {
                    // A run keeps each `const` group's value, so invariants
                    // that no state meets with one value contradict, even
                    // when another value lets them hold: ask again for each
                    // leaf of each `const` group. A pinned group's one leaf
                    // asks the question above again.
                    let open = groups.iter().filter(|g| g.constant);
                    for group in open {
                        for value in &group.values {
                            let others = group.values.iter().filter(|v| *v != value);
                            let facts: BTreeSet<Fact> = others
                                .map(|v| Fact::State {
                                    subject: group.subject.clone(),
                                    value: v.clone(),
                                })
                                .collect();
                            // Each requirement still in, by its index in `chosen`.
                            let (at, local): (Vec<usize>, Vec<Formal>) = chosen
                                .iter()
                                .enumerate()
                                .filter_map(|(i, f)| {
                                    entail_verify::restrict(f, &facts).map(|f| (i, f))
                                })
                                .unzip();
                            let narrowed = entail_verify::restrict_groups(&groups, &facts);
                            let found = entail_verify::contradiction(
                                &local,
                                &narrowed,
                                &components,
                                solver,
                            )
                            .map_err(fail)?;
                            let back = |found: &[usize]| -> Vec<usize> {
                                let positions: Vec<usize> = found.iter().map(|&i| at[i]).collect();
                                global(&positions)
                            };
                            match found {
                                Contradiction::None { .. } => {}
                                Contradiction::Unknown => {
                                    doubts.insert(None);
                                }
                                Contradiction::Mismatch { .. } => return Err(mismatch()),
                                Contradiction::Found {
                                    requirements,
                                    undecided,
                                } => {
                                    let key = (back(&requirements), None);
                                    let setting = format!(
                                        "with `{}.{}` = {value}",
                                        group.subject, group.name
                                    );
                                    let found = Found {
                                        state: String::new(),
                                        settings: Vec::from([setting]),
                                        frames: Vec::new(),
                                        undecided: back(&undecided),
                                        products: Vec::new(),
                                    };
                                    record(&mut conflicts, &key, found, &name);
                                    keys.push(key);
                                }
                            }
                        }
                    }
                }
                Contradiction::Unknown => {
                    doubts.insert(None);
                }
                Contradiction::Mismatch { .. } => return Err(mismatch()),
                Contradiction::Found {
                    requirements,
                    undecided,
                } => {
                    let key = (global(&requirements), None);
                    let found = Found {
                        state: String::new(),
                        settings: Vec::new(),
                        frames: Vec::new(),
                        undecided: global(&undecided),
                        products: Vec::new(),
                    };
                    record(&mut conflicts, &key, found, &name);
                    keys.push(key);
                }
            }
            // No state meets the invariants, so no step can start, and
            // nothing else can be asked.
            let contradicts = !keys.is_empty();
            let events = if contradicts {
                Vec::new()
            } else {
                entail_verify::events(&chosen)
            };
            for event in events {
                let found = entail_verify::conflict(&chosen, &groups, &components, &event, solver)
                    .map_err(fail)?;
                match found {
                    Conflict::None => {}
                    Conflict::Unknown => {
                        doubts.insert(Some(event));
                    }
                    Conflict::Mismatch { .. } => return Err(mismatch()),
                    Conflict::Found {
                        requirements,
                        undecided,
                        framed,
                        witness,
                    } => {
                        // No requirement may set a `const` group, so blaming
                        // its frame would ask for a fix the checker forbids.
                        let frames = framed
                            .iter()
                            .filter(|&&g| !groups[g].constant)
                            .map(|&g| kept_note(&groups[g], &witness, &event))
                            .collect();
                        let key = (global(&requirements), Some(event));
                        let found = Found {
                            state: state(&witness, &groups),
                            settings: settings(&witness, &groups),
                            frames,
                            undecided: global(&undecided),
                            products: Vec::new(),
                        };
                        record(&mut conflicts, &key, found, &name);
                        keys.push(key);
                    }
                }
            }
            let outcome = if !keys.is_empty() {
                Outcome::Conflict
            } else if !doubts.is_empty() {
                Outcome::Unknown
            } else {
                Outcome::Clear
            };
            let conflicting: BTreeSet<usize> =
                keys.iter().flat_map(|(set, _)| set).copied().collect();
            // The events with a conflict here.
            let stuck: BTreeSet<String> = keys.iter().filter_map(|(_, e)| e.clone()).collect();
            let mut blocked = Vec::new();
            for (position, &i) in members.iter().enumerate() {
                // A requirement in a conflict has its error already.
                if applied[i] || conflicting.contains(&i) {
                    continue;
                }
                if contradicts {
                    blocked.push(i);
                    continue;
                }
                let found = entail_verify::vacuity(&chosen, position, &groups, &components, solver)
                    .map_err(fail)?;
                match found {
                    // The step meets every requirement here, so each that
                    // applies on it can apply beside the others.
                    Vacuity::Applies { trace } => {
                        for (j, formal) in members.iter().zip(&chosen) {
                            if entail_verify::applies(formal, &trace) {
                                applied[*j] = true;
                            }
                        }
                    }
                    Vacuity::Vacuous
                        if formals[i]
                            .trigger
                            .as_ref()
                            .is_some_and(|e| stuck.contains(e)) =>
                    {
                        blocked.push(i);
                    }
                    Vacuity::Vacuous => {
                        vacuous[i] = true;
                        // Only an undecided check of its own event, or of
                        // the invariants, could hide why it never applies.
                        let own = formals[i].trigger.clone();
                        sure[i] |=
                            !doubts.contains(&None) && (own.is_none() || !doubts.contains(&own));
                    }
                    Vacuity::Unknown => undecided[i] = true,
                    Vacuity::Mismatch { .. } => return Err(mismatch()),
                }
            }
            for &i in &blocked {
                unasked[i].push(name.clone());
            }
            done.insert(shared, (outcome, keys, blocked));
            outcome
        };
        checked.push(Checked {
            name,
            components,
            pins,
            outcome,
        });
    }
    let mut findings = Vec::new();
    let conflicting: BTreeSet<usize> = conflicts.keys().flat_map(|(set, _)| set).copied().collect();
    for ((set, event), found) in &conflicts {
        findings.push(conflict(&kept, set, event.as_deref(), found));
    }
    for (i, k) in kept.iter().enumerate() {
        let finding = if !included[i] {
            let label = "list a product with all of its `where` components, and pins that \
                         meet its `where` states, in `[products]`";
            warning(k.file, &k.id, "is in no product", label.into())
        } else if applied[i] || conflicting.contains(&i) {
            continue;
        } else if undecided[i] {
            let label = "the solver could not decide whether it can ever apply; \
                         a longer `--timeout` may let it"
                .to_string();
            warning(k.file, &k.id, "may never apply", label)
        } else if !unasked[i].is_empty() {
            let label = unchecked(&unasked[i]);
            let what = if vacuous[i] {
                "can never apply where it could be checked"
            } else {
                "was not checked for whether it can apply"
            };
            warning(k.file, &k.id, what, label)
        } else {
            let label = "it should apply in some step that meets the others, from a state \
                         that meets every invariant; check its `while` states, trigger, and \
                         `where` components"
                .to_string();
            let mut finding = warning(k.file, &k.id, "can never apply", label);
            finding.severity = Severity::Error;
            if !sure[i] {
                finding.notes.push(
                    "wherever it was asked, the solver could not decide a conflict check \
                     whose conflict would also keep it from applying"
                        .to_string(),
                );
            }
            finding
        };
        findings.push(finding);
    }
    findings.sort_by_key(|f| (f.file, f.diagnostic.span.start));
    Ok(Verified {
        products: checked,
        findings,
    })
}

/// A product's pins, each as a `const` group's owner, name, and value.
type Pins = Vec<(String, String, String)>;

/// The products to check, each with its name, components, and pins: those
/// `[products]` lists, or one with every optional component and no pins,
/// given `optional`.
fn products(
    project: &Project,
    optional: &entail_verify::Optional,
) -> Vec<(Option<String>, BTreeSet<String>, Pins)> {
    if project.products.is_empty() {
        return Vec::from([(None, optional.components(), Vec::new())]);
    }
    let listed = project.products.iter().map(|p| {
        let components = p.components.iter().map(|(c, _)| c.clone()).collect();
        let pins = p
            .pins
            .iter()
            .map(|pin| (pin.owner.clone(), pin.group.clone(), pin.value.clone()));
        (Some(p.name.clone()), components, pins.collect())
    });
    listed.collect()
}

/// The label for a requirement that `products` had but could not check,
/// because of a conflict in each.
fn unchecked(products: &[Option<String>]) -> String {
    let names: Vec<String> = products
        .iter()
        .map(|name| match name {
            Some(name) => format!("`{name}`"),
            None => "the product with every component".to_string(),
        })
        .collect();
    let names = names.join(", ");
    format!(
        "it could not be checked in {names}, because of the conflict there; resolve it and \
         verify again"
    )
}

/// A warning that requirement `id`, in `file`, `what`.
fn warning(file: usize, id: &Text, what: &str, label: String) -> Finding {
    Finding {
        severity: Severity::Warning,
        file,
        diagnostic: Diagnostic {
            message: format!("`{}` {what}", id.text),
            label,
            span: id.span.clone(),
            related: Vec::new(),
        },
        notes: Vec::new(),
    }
}

/// `items` as `a`, `a and b`, or `a, b and c`.
fn listed(items: &[String]) -> String {
    match items.split_last() {
        None => String::new(),
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} and {last}", rest.join(", ")),
    }
}

/// The values of `witness`'s pre-state of `groups` that are not `const`,
/// as `T is Cold and T is Off`.
fn state(witness: &Trace, groups: &[Group]) -> String {
    let states: Vec<String> = values(witness, groups, false)
        .map(|(group, value)| format!("{} is {value}", group.subject))
        .collect();
    listed(&states)
}

/// Records `found` in `conflicts` under `key` as found in product `name`.
/// A conflict found again keeps its `const` notes only when they match, so
/// no note names a value one of its products does not have.
fn record(conflicts: &mut BTreeMap<Key, Found>, key: &Key, found: Found, name: &Option<String>) {
    let entry = match conflicts.entry(key.clone()) {
        Entry::Vacant(vacant) => vacant.insert(found),
        Entry::Occupied(occupied) => {
            let entry = occupied.into_mut();
            if entry.settings != found.settings {
                entry.settings.clear();
            }
            entry
        }
    };
    entry.products.push(name.clone());
}

/// A note for the value of each `const` group in `witness`'s pre-state, as
/// "with `T.market` = EU".
fn settings(witness: &Trace, groups: &[Group]) -> Vec<String> {
    let notes = values(witness, groups, true)
        .map(|(group, value)| format!("with `{}.{}` = {value}", group.subject, group.name));
    notes.collect()
}

/// Each of `groups` that is `const` exactly when `constant` is, with its
/// value in `witness`'s pre-state.
fn values<'a>(
    witness: &'a Trace,
    groups: &'a [Group],
    constant: bool,
) -> impl Iterator<Item = (&'a Group, &'a String)> {
    let chosen = groups.iter().filter(move |g| g.constant == constant);
    chosen.filter_map(|group| {
        let value = group.values.iter().find(|value| {
            witness.ticks[0].contains(&Fact::State {
                subject: group.subject.clone(),
                value: (*value).clone(),
            })
        });
        value.map(|value| (group, value))
    })
}

/// The note for `group`, which keeps its value in `witness` through a step
/// that `event` starts, because no requirement that applies there sets it.
fn kept_note(group: &Group, witness: &Trace, event: &str) -> String {
    let value = group.values.iter().find(|value| {
        witness.ticks[0].contains(&Fact::State {
            subject: group.subject.clone(),
            value: (*value).clone(),
        })
    });
    // `conflict` checks the witness holds one value of each group.
    let value = value.map_or("", String::as_str);
    let subject = &group.subject;
    format!(
        "`{subject}` keeps `{value}`, because no requirement that applies from this state sets it on `{event}`"
    )
}

/// The finding for the requirements at `set` in `kept`, which conflict on
/// `event`, or with no event, which no state meets together.
fn conflict(kept: &[Kept], set: &[usize], event: Option<&str>, found: &Found) -> Finding {
    let ids: Vec<String> = set
        .iter()
        .map(|&i| format!("`{}`", kept[i].id.text))
        .collect();
    let first = &kept[set[0]];
    let alone = ids.len() == 1;
    let ids = listed(&ids);
    let (message, label, relation) = match event {
        None => (
            if alone {
                format!("{ids} contradicts itself")
            } else {
                format!("{ids} contradict")
            },
            "change one of these, so that some state meets them all".to_string(),
            "contradicts it",
        ),
        Some(event) => (
            if alone {
                format!("{ids} conflicts with itself on `{event}`")
            } else {
                format!("{ids} conflict on `{event}`")
            },
            format!(
                "change one of these, or add an invariant that rules out this state, so \
                 that the system can answer `{event}`"
            ),
            "conflicts with it",
        ),
    };
    let related = set[1..]
        .iter()
        .map(|&i| Related {
            source: kept[i].file,
            span: kept[i].id.span.clone(),
            label: relation.to_string(),
        })
        .collect();
    let mut notes = Vec::new();
    if event.is_some() {
        let state = &found.state;
        notes.push(if state.is_empty() {
            "from any state".to_string()
        } else {
            format!("from the state where {state}")
        });
    }
    notes.push(where_found(kept, set, &found.products));
    notes.extend(found.settings.iter().cloned());
    notes.extend(found.frames.iter().cloned());
    for &i in &found.undecided {
        let id = &kept[i].id.text;
        notes.push(format!(
            "the solver could not decide whether `{id}` is needed"
        ));
    }
    Finding {
        severity: Severity::Error,
        file: first.file,
        diagnostic: Diagnostic {
            message,
            label,
            span: first.id.span.clone(),
            related,
        },
        notes,
    }
}

/// Where the requirements at `set` in `kept` were found in the products
/// `names`: those products, or with none listed, the components it takes.
fn where_found(kept: &[Kept], set: &[usize], names: &[Option<String>]) -> String {
    let listed: Vec<String> = names.iter().flatten().map(|n| format!("`{n}`")).collect();
    if listed.is_empty() {
        let mut needed = BTreeSet::new();
        for &i in set {
            needed.extend(kept[i].formal.components.iter().cloned());
        }
        let needed: Vec<String> = needed.into_iter().map(|f| format!("`{f}`")).collect();
        let needed = needed.join(" and ");
        if needed.is_empty() {
            "in every product".to_string()
        } else {
            format!("only in a product with {needed}")
        }
    } else {
        let s = if listed.len() == 1 { "" } else { "s" };
        let listed = listed.join(", ");
        format!("in product{s} {listed}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Pin, Product};
    use entail_verify::Answer;
    use entail_z3::Z3;

    const ONTOLOGY: &str = "enum Message = Reading | Error\n\
                            enum Message.Error = FaultError | SensorError\n\
                            enum Health = Healthy | Faulted\n\
                            enum Health.Faulted = SensorFailed | PowerLost\n\
                            object T {\n  mode = On | Off\n  heat = Hot | Cold\n  \
                            lone = Only\n  health: Health\n  const market = EU | US\n  \
                            on e()\n  on f()\n  x()\n  y()\n  \
                            show(Message)\n  has d?: D\n  has r?: R\n}\nobject D {}\nobject R {}\n";

    /// The ontology and a spec holding `reqs`, as files.
    fn files(reqs: &str) -> Vec<File> {
        let file = |path: &str, text: String, role| File {
            path: path.to_string(),
            real: std::path::PathBuf::from(path),
            text,
            role: Some(role),
            module: None,
            unnamed: None,
        };
        Vec::from([
            file("t.onto.entail", ONTOLOGY.to_string(), Role::Ontology),
            file(
                "a.spec.entail",
                format!("import t\nsubject T\n{reqs}"),
                Role::Spec,
            ),
        ])
    }

    /// Settings with `products`, whose entries are components, or pins
    /// such as `T.market = EU`.
    fn project(products: &[(&str, &[&str])]) -> Project {
        let product = |(name, entries): &(&str, &[&str])| {
            let (pins, components): (Vec<&str>, Vec<&str>) =
                entries.iter().partition(|e| e.contains('='));
            let pins = pins.iter().map(|pin| {
                let (left, value) = pin.split_once(" = ").unwrap();
                let (owner, group) = left.split_once('.').unwrap();
                Pin {
                    owner: owner.to_string(),
                    group: group.to_string(),
                    value: value.to_string(),
                    span: 0..0,
                }
            });
            Product {
                name: name.to_string(),
                components: components.iter().map(|f| (f.to_string(), 0..0)).collect(),
                pins: pins.collect(),
            }
        };
        Project {
            specs: Vec::new(),
            ontology: Vec::new(),
            products: products.iter().map(product).collect(),
        }
    }

    fn run(reqs: &str, products: &[(&str, &[&str])]) -> Verified {
        verify(&files(reqs), &project(products), &mut Z3::on_path()).unwrap()
    }

    /// Each finding as its severity, message, and notes.
    fn shown(verified: &Verified) -> Vec<(Severity, String, Vec<String>)> {
        let findings = verified.findings.iter();
        findings
            .map(|f| (f.severity, f.diagnostic.message.clone(), f.notes.clone()))
            .collect()
    }

    fn line(severity: Severity, message: &str, notes: &[&str]) -> (Severity, String, Vec<String>) {
        let notes = notes.iter().map(|n| n.to_string()).collect();
        (severity, message.to_string(), notes)
    }

    /// The text of each finding's span in `reqs`'s spec.
    fn at<'a>(verified: &Verified, text: &'a str) -> Vec<&'a str> {
        let findings = verified.findings.iter();
        findings.map(|f| &text[f.diagnostic.span.clone()]).collect()
    }

    fn outcomes(verified: &Verified) -> Vec<(Option<&str>, Outcome)> {
        let products = verified.products.iter();
        products.map(|p| (p.name.as_deref(), p.outcome)).collect()
    }

    #[test]
    fn reports_each_kind_of_finding_per_product() {
        // `A` and `B` conflict where `D` ships, and `C` can never apply,
        // because `G` keeps `T` Off; `H` applies, and `Z` ships nowhere.
        let reqs = "requirement A { where D when e the T shall x }\n\
                    requirement B { the T shall not x }\n\
                    requirement C { while T is On when f the T shall y }\n\
                    invariant G { the T shall be Off }\n\
                    requirement H { when f the T shall y }\n\
                    requirement Z { where R when e the T shall y }";
        let products: &[(&str, &[&str])] = &[("basic", &[]), ("with-d", &["D"])];
        let verified = run(reqs, products);
        use Severity::{Error, Warning};
        assert_eq!(
            shown(&verified),
            [
                line(
                    Error,
                    "`A` and `B` conflict on `T.e`",
                    &["from the state where T is Off", "in product `with-d`"]
                ),
                line(Error, "`C` can never apply", &[]),
                line(Warning, "`Z` is in no product", &[]),
            ]
        );
        let text = &files(reqs)[1].text;
        assert_eq!(at(&verified, text), ["A", "C", "Z"]);
        let conflict = &verified.findings[0].diagnostic;
        assert_eq!(
            conflict.label,
            "change one of these, or add an invariant that rules out this state, so that the \
             system can answer `T.e`"
        );
        let related = &conflict.related;
        assert_eq!((related.len(), &text[related[0].span.clone()]), (1, "B"));
        assert_eq!(
            (related[0].source, related[0].label.as_str()),
            (1, "conflicts with it")
        );
        assert_eq!(
            verified.findings[1].diagnostic.label,
            "it should apply in some step that meets the others, from a state that meets every \
             invariant; check its `while` states, trigger, and `where` components"
        );
        assert_eq!(
            verified.findings[2].diagnostic.label,
            "list a product with all of its `where` components, and pins that meet its `where` \
             states, in `[products]`"
        );
        assert_eq!(
            outcomes(&verified),
            [
                (Some("basic"), Outcome::Clear),
                (Some("with-d"), Outcome::Conflict)
            ]
        );
        assert_eq!(
            verified.products[1].components,
            BTreeSet::from(["D".to_string()])
        );
        assert!(verified.failed());
    }

    #[test]
    fn a_product_pins_a_const_group_for_every_state() {
        // `B` forbids in the EU what `A` needs, so a product that never
        // ships there has no conflict, and one that may has it.
        let reqs = "requirement A { when e the T shall x }\n\
                    requirement B { where T is EU the T shall not x }\n\
                    requirement C { where T is EU and D when f the T shall y }";
        let products: &[(&str, &[&str])] = &[
            ("basic-us", &["T.market = US"]),
            ("eu", &["T.market = EU"]),
            ("global", &[]),
        ];
        let verified = run(reqs, products);
        use Severity::{Error, Warning};
        assert_eq!(
            shown(&verified),
            [
                line(
                    Error,
                    "`A` and `B` conflict on `T.e`",
                    &[
                        "from any state",
                        "in products `eu`, `global`",
                        "with `T.market` = EU"
                    ]
                ),
                line(Warning, "`C` is in no product", &[]),
            ]
        );
        assert_eq!(
            outcomes(&verified),
            [
                (Some("basic-us"), Outcome::Clear),
                (Some("eu"), Outcome::Conflict),
                (Some("global"), Outcome::Conflict),
            ]
        );
        let pins = |i: usize| {
            verified.products[i]
                .pins
                .clone()
                .into_iter()
                .collect::<Vec<_>>()
        };
        assert_eq!(pins(0), [("T.market".to_string(), "US".to_string())]);
        assert_eq!(pins(2), []);
        // Reading the US in `A` answers the EU's rule in every product.
        let fixed = "requirement A { where T is US when e the T shall x }\n\
                     requirement B { where T is EU the T shall not x }";
        let verified = run(fixed, products);
        assert_eq!(shown(&verified), []);
        assert!(!verified.failed());
        // A conflict found from the US and from the EU names neither.
        let reqs = "requirement A { when e the T shall x }\n\
                    requirement B { the T shall not x }";
        let split: &[(&str, &[&str])] = &[("us", &["T.market = US"]), ("eu", &["T.market = EU"])];
        assert_eq!(
            shown(&run(reqs, split)),
            [line(
                Error,
                "`A` and `B` conflict on `T.e`",
                &["from any state", "in products `us`, `eu`"]
            )]
        );
        // An open product may start from the EU, but the `const` group's
        // frame is never blamed, since no requirement may set it.
        let reqs = "invariant I { where T is EU the T shall be Off }\n\
                    requirement J { when e the T shall be On }";
        assert_eq!(
            shown(&run(reqs, &[])),
            [line(
                Error,
                "`I` and `J` conflict on `T.e`",
                &[
                    "from the state where T is Off",
                    "in every product",
                    "with `T.market` = EU"
                ]
            )]
        );
        // A run keeps its market, so invariants no EU state meets
        // contradict in a product that may ship there, even though a US
        // state meets them; the US's own pair does not.
        let reqs = "invariant I { where T is EU the T shall be Off }\n\
                    invariant J { where T is EU the T shall be On }\n\
                    invariant K { where T is US the T shall be Off }\n\
                    invariant L { where T is US the T shall be Hot }";
        let verified = run(reqs, &[]);
        assert_eq!(
            shown(&verified),
            [
                line(
                    Error,
                    "`I` and `J` contradict",
                    &["in every product", "with `T.market` = EU"]
                ),
                line(Warning, "`K` was not checked for whether it can apply", &[]),
                line(Warning, "`L` was not checked for whether it can apply", &[]),
            ]
        );
        assert_eq!(outcomes(&verified), [(None, Outcome::Conflict)]);
    }

    #[test]
    fn refuses_lists_and_unions_until_it_can_hold_instances() {
        for ontology in [
            "object D {\n  has items: F[]\n}\nobject F {}\n",
            "union U = A | B\nobject A {}\nobject B {}\n",
        ] {
            let mut files = files("");
            files[0].text = ontology.to_string();
            let found = verify(&files, &project(&[]), &mut Z3::on_path());
            assert_eq!(
                found.err().as_deref(),
                Some("cannot verify lists or unions yet; `entail check` checks them"),
                "{ontology}"
            );
        }
    }

    #[test]
    fn a_value_stands_for_each_kind_below_it() {
        // Showing `FaultError` shows an `Error`, which `B` forbids; and on
        // `f` from any kind of `Faulted`, `D` forbids what `E` needs.
        let reqs = "requirement A { when e the T shall show FaultError }\n\
                    requirement B { the T shall not show Error }\n\
                    requirement C { when f the T shall be some Faulted }\n\
                    requirement D { while T is Faulted the T shall not x }\n\
                    requirement E { when f the T shall x }";
        let verified = run(reqs, &[]);
        use Severity::Error;
        assert_eq!(
            shown(&verified),
            [
                line(
                    Error,
                    "`A` and `B` conflict on `T.e`",
                    &["from the state where T is Healthy", "in every product"]
                ),
                line(
                    Error,
                    "`D` and `E` conflict on `T.f`",
                    &["from the state where T is SensorFailed", "in every product"]
                ),
            ]
        );
    }

    #[test]
    fn names_the_state_a_requirement_left_unchanged() {
        // On `T.e` from Off, `T` turns Hot but keeps Off, which `B` forbids.
        let reqs = "requirement A { while T is Off when e the T shall be Hot }\n\
                    invariant B { while T is Hot the T shall be On }";
        let verified = run(reqs, &[]);
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`A` and `B` conflict on `T.e`",
                &[
                    "from the state where T is Off and T is Cold",
                    "in every product",
                    "`T` keeps `Off`, because no requirement that applies from this state sets it on `T.e`"
                ]
            )]
        );
        // A requirement that sets it, but not from this state, is not
        // enough.
        let scoped = "requirement A { while T is On when e the T shall be Off }\n\
                      requirement B { when e the T shall be Hot }\n\
                      invariant C { while T is Hot the T shall be On }";
        let verified = run(scoped, &[]);
        assert_eq!(
            verified.findings[1].notes[2],
            "`T` keeps `Off`, because no requirement that applies from this state sets it on `T.e`"
        );
        // Setting it too answers the event.
        let fixed = format!("{reqs}\nrequirement C {{ when e the T shall be On }}");
        let verified = run(&fixed, &[]);
        assert!(verified.findings.is_empty(), "{:?}", shown(&verified));
        assert_eq!(outcomes(&verified), [(None, Outcome::Clear)]);
    }

    #[test]
    fn invariants_no_state_meets_leave_the_others_unasked() {
        // `Z` comes first and is in no product, so the conflict's indices
        // must be mapped past it.
        let reqs = "requirement Z { where D when e the T shall y }\n\
                    invariant A { the T shall be On }\n\
                    invariant B { the T shall be Off }\n\
                    requirement C { when e the T shall y }";
        let verified = run(reqs, &[("basic", &[])]);
        use Severity::{Error, Warning};
        assert_eq!(
            shown(&verified),
            [
                line(Warning, "`Z` is in no product", &[]),
                line(Error, "`A` and `B` contradict", &["in product `basic`"]),
                line(Warning, "`C` was not checked for whether it can apply", &[]),
            ]
        );
        let text = &files(reqs)[1].text;
        assert_eq!(at(&verified, text), ["Z", "A", "C"]);
        let contradiction = &verified.findings[1].diagnostic;
        assert_eq!(
            contradiction.label,
            "change one of these, so that some state meets them all"
        );
        let related = &contradiction.related[0];
        assert_eq!(
            (&text[related.span.clone()], related.label.as_str()),
            ("B", "contradicts it")
        );
        assert_eq!(
            verified.findings[2].diagnostic.label,
            "it could not be checked in `basic`, because of the conflict there; resolve it and \
             verify again"
        );
        assert_eq!(outcomes(&verified), [(Some("basic"), Outcome::Conflict)]);
        // A requirement that can never apply where it was asked says so.
        let reqs = "invariant A { where D the T shall be On }\n\
                    invariant B { where D the T shall be Off }\n\
                    requirement C { while T is On when e the T shall y }\n\
                    invariant G { where R the T shall be Off }";
        let products: &[(&str, &[&str])] = &[("with-d", &["D"]), ("with-r", &["R"])];
        let verified = run(reqs, products);
        assert_eq!(
            verified.findings[1].diagnostic.message,
            "`C` can never apply where it could be checked"
        );
        assert_eq!(
            verified.findings[1].diagnostic.label,
            "it could not be checked in `with-d`, because of the conflict there; resolve it \
             and verify again"
        );
        // Products that share a check share what it could not ask, for a
        // conflicting event and for invariants no state meets alike.
        let shared: &[(&str, &[&str])] = &[("basic", &[]), ("also", &["R"])];
        let both = "it could not be checked in `basic`, `also`, because of the conflict \
                    there; resolve it and verify again";
        for reqs in [
            "requirement A { when e the T shall be On }\nrequirement B { when e the T shall be Off }\n\
             requirement C { while T is On when e the T shall x }\nrequirement G { when f the T shall be Hot }",
            "invariant A { the T shall be On }\ninvariant B { the T shall be Off }\n\
             requirement C { while T is On when e the T shall x }",
        ] {
            let verified = run(reqs, shared);
            let c = &verified.findings[1].diagnostic;
            assert_eq!(
                (c.message.as_str(), c.label.as_str()),
                ("`C` was not checked for whether it can apply", both),
                "{reqs}"
            );
        }
        // Every step on `T.e` breaks `A` or `B`, so `C`, which `T.e` triggers,
        // cannot apply beside them, but that is the conflict's doing.
        let reqs = "requirement A { when e the T shall be On }\n\
                    requirement B { when e the T shall be Off }\n\
                    requirement C { when e the T shall y }\n\
                    requirement H { when f the T shall be Off }";
        let verified = run(reqs, &[("basic", &[])]);
        assert_eq!(
            shown(&verified)[1..],
            [line(
                Warning,
                "`C` was not checked for whether it can apply",
                &[]
            )]
        );
        assert_eq!(
            verified.findings[1].diagnostic.label,
            "it could not be checked in `basic`, because of the conflict there; resolve it and \
             verify again"
        );
    }

    #[test]
    fn names_a_conflict_of_one_or_of_three() {
        let alone = "invariant A { the T shall not be Only }";
        let verified = run(alone, &[]);
        assert_eq!(
            verified.findings[0].diagnostic.message,
            "`A` contradicts itself"
        );
        assert!(verified.findings[0].diagnostic.related.is_empty());
        let three = "invariant A { the T shall be On }\n\
                     invariant B { while T is On the T shall be Hot }\n\
                     invariant C { while T is Hot the T shall be Off }";
        let verified = run(three, &[]);
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`A`, `B` and `C` contradict",
                &["in every product"]
            )]
        );
        assert_eq!(verified.findings[0].diagnostic.related.len(), 2);
        // With no state to read, any state starts the conflict.
        let actions = "requirement A { when e the T shall x }\nrequirement B { the T shall not x }";
        let verified = run(actions, &[]);
        assert_eq!(verified.findings[0].notes[0], "from any state");
    }

    #[test]
    fn with_no_products_listed_names_the_components_a_conflict_needs() {
        let reqs =
            "requirement A { where D when e the T shall x }\nrequirement B { the T shall not x }";
        let verified = run(reqs, &[]);
        assert_eq!(verified.findings[0].notes[1], "only in a product with `D`");
        let product = &verified.products[0];
        assert_eq!(
            (product.name.clone(), product.components.clone()),
            (None, BTreeSet::from(["D".to_string(), "R".to_string()]))
        );
        // A conflict in every product says so, once for all of them,
        // whether its products share their checks or not.
        let reqs = "requirement A { when e the T shall x }\nrequirement B { the T shall not x }";
        let verified = run(reqs, &[]);
        assert_eq!(verified.findings[0].notes[1], "in every product");
        let products: &[(&str, &[&str])] = &[("basic", &[]), ("with-d", &["D"])];
        let verified = run(reqs, products);
        assert_eq!(verified.findings.len(), 1);
        assert_eq!(
            verified.findings[0].notes[1],
            "in products `basic`, `with-d`"
        );
        let split = format!("{reqs}\nrequirement C {{ where D when f the T shall y }}");
        let verified = run(&split, products);
        assert_eq!(verified.findings.len(), 1);
        assert_eq!(
            verified.findings[0].notes[1],
            "in products `basic`, `with-d`"
        );
        let contradiction = "invariant A { the T shall be On }\ninvariant B { the T shall be Off }\n\
                             requirement C { where D when f the T shall y }";
        let verified = run(contradiction, products);
        assert_eq!(
            verified.findings[0].notes,
            ["in products `basic`, `with-d`"]
        );
        // Each event that conflicts is its own finding.
        let both = "requirement A { when e the T shall x }\nrequirement B { when f the T shall x }\n\
                    requirement C { the T shall not x }";
        let messages: Vec<String> = run(both, &[])
            .findings
            .iter()
            .map(|f| f.diagnostic.message.clone())
            .collect();
        assert_eq!(
            messages,
            [
                "`A` and `C` conflict on `T.e`",
                "`B` and `C` conflict on `T.f`"
            ]
        );
    }

    #[test]
    fn a_requirement_needs_the_optional_components_above_its_subject() {
        // `B` sits in `L`, which is required in the optional `D`, and is
        // optional itself, so its spec applies only with `D` and `B`.
        let ontology = "object T { has d?: D }\nobject D { has l: L }\n\
                        object L { has b?: B }\nobject B { on w()\nz() }";
        let mut files = files("");
        files[0].text = ontology.to_string();
        files[1].text = "import t\nsubject B\nrequirement A { when w the B shall z }\n\
                         requirement C { the B shall not z }"
            .to_string();
        let products: &[(&str, &[&str])] = &[("d", &["D"]), ("db", &["D", "B"])];
        let verified = verify(&files, &project(products), &mut Z3::on_path()).unwrap();
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`A` and `C` conflict on `B.w`",
                &["from any state", "in product `db`"]
            )]
        );
        assert_eq!(
            outcomes(&verified),
            [(Some("d"), Outcome::Empty), (Some("db"), Outcome::Conflict)]
        );
        // With no products listed, the one checked has every optional
        // component, and the finding names those it needs.
        let verified = verify(&files, &project(&[]), &mut Z3::on_path()).unwrap();
        assert_eq!(
            verified.products[0].components,
            BTreeSet::from(["B".to_string(), "D".to_string()])
        );
        assert_eq!(
            verified.findings[0].notes[1],
            "only in a product with `B` and `D`"
        );
    }

    #[test]
    fn a_clean_project_passes() {
        let verified = run("requirement A { when e the T shall x }", &[]);
        assert!(verified.findings.is_empty());
        assert_eq!(outcomes(&verified), [(None, Outcome::Clear)]);
        assert!(!verified.failed());
        // When the conflict checks cannot decide, a requirement is still
        // asked, and a conflict the solver missed could be why it never
        // applies.
        let reqs = "requirement C { while T is On when e the T shall y }\ninvariant F { the T shall be Off }";
        let mut z3 = counted();
        let mut undecided = Undecided(&mut z3, None, 0);
        let verified = verify(&files(reqs), &project(&[]), &mut undecided).unwrap();
        assert_eq!(verified.products[0].outcome, Outcome::Unknown);
        let doubted = line(
            Severity::Error,
            "`C` can never apply",
            &[
                "wherever it was asked, the solver could not decide a conflict check \
               whose conflict would also keep it from applying",
            ],
        );
        assert_eq!(shown(&verified), std::slice::from_ref(&doubted));
        // A conflict found on `T.f` does not settle `T.e`, the event `C` needs,
        // and an undecided check of `T.f` alone cannot hide why it never
        // applies.
        let reqs = "requirement C { while T is On when e the T shall y }\ninvariant G { the T shall be Off }\n\
                    requirement A { when f the T shall x }\nrequirement B { the T shall not x }";
        let blamed = |position| {
            let mut z3 = counted();
            let mut undecided = Undecided(&mut z3, Some(position), 0);
            let verified = verify(&files(reqs), &project(&[]), &mut undecided).unwrap();
            (verified.products[0].outcome, shown(&verified))
        };
        let (outcome, found) = blamed(0);
        assert_eq!((outcome, &found[0]), (Outcome::Conflict, &doubted));
        let (outcome, found) = blamed(1);
        assert_eq!(outcome, Outcome::Unknown);
        let mut on_f = doubted.clone();
        on_f.1 = "`A` can never apply".to_string();
        assert_eq!(
            found,
            [line(Severity::Error, "`C` can never apply", &[]), on_f]
        );
        // A requirement no listed product ships is only a warning, and a
        // product with no requirement asks nothing.
        let reqs = "requirement A { where D when e the T shall x }";
        let mut z3 = counted();
        let verified = verify(&files(reqs), &project(&[("basic", &[])]), &mut z3).unwrap();
        assert_eq!(
            shown(&verified),
            [line(Severity::Warning, "`A` is in no product", &[])]
        );
        assert_eq!((verified.products[0].outcome, z3.1), (Outcome::Empty, 0));
        assert!(!verified.failed());
    }

    /// A solver that gives the same answer to every script.
    struct Fixed(Result<Answer, &'static str>);

    impl Solver for Fixed {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            self.0.clone()
        }
    }

    /// z3, counting the scripts it is given, which gives the answer at the
    /// end once it has been given as many as the limit.
    struct Counted(Z3, usize, usize, Answer);

    impl Solver for Counted {
        type Error = entail_z3::Error;

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, Self::Error> {
            self.1 += 1;
            if self.1 > self.2 {
                return Ok(self.3.clone());
            }
            self.0.check(script, constants)
        }
    }

    /// A solver that cannot decide any query with a `forall`, the conflict
    /// checks, and passes every other to the one it wraps.
    /// It cannot decide only the one at the given position, counting from
    /// 0 in the order asked, when there is one.
    struct Undecided<'a>(&'a mut Counted, Option<usize>, usize);

    impl Solver for Undecided<'_> {
        type Error = entail_z3::Error;

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, Self::Error> {
            if script.contains("(forall ") {
                let position = self.2;
                self.2 += 1;
                if self.1.is_none_or(|p| p == position) {
                    return Ok(Answer::Unknown);
                }
            }
            self.0.check(script, constants)
        }
    }

    /// z3 with no limit, counting the scripts it is given.
    fn counted() -> Counted {
        Counted(Z3::on_path(), 0, usize::MAX, Answer::Unknown)
    }

    #[test]
    fn asks_whether_a_requirement_applies_only_while_it_matters() {
        let count = |reqs: &str, products: &[(&str, &[&str])]| {
            let mut z3 = counted();
            verify(&files(reqs), &project(products), &mut z3).unwrap();
            z3.1
        };
        // Whether the invariants hold, whether `T.e` can be answered, and
        // whether `A` can apply.
        let one = "requirement A { when e the T shall x }";
        assert_eq!(count(one, &[("basic", &[])]), 3);
        // Products with the same requirements share their checks.
        assert_eq!(count(one, &[("basic", &[]), ("with-d", &["D"])]), 3);
        // The step where `A` applies meets `B` and `C`, and both of them
        // apply there, so one query answers for all three; `T.f` needs its
        // own two.
        let three = "requirement A { when e the T shall x }\n\
                     requirement B { when e the T shall x }\n\
                     requirement C { when e the T shall y }";
        assert_eq!(count(three, &[]), 3);
        let four = format!("{three}\nrequirement G {{ when f the T shall y }}");
        assert_eq!(count(&four, &[]), 5);
    }

    #[test]
    fn passes_on_what_the_solver_cannot_do() {
        let reqs = "requirement A { when e the T shall x }";
        let spec = files(reqs);
        let project = project(&[]);
        let verified = verify(&spec, &project, &mut Fixed(Ok(Answer::Unknown))).unwrap();
        // No conflict found is not a failure, and the requirement is still
        // asked about.
        assert_eq!(verified.products[0].outcome, Outcome::Unknown);
        assert_eq!(
            shown(&verified),
            [line(Severity::Warning, "`A` may never apply", &[])]
        );
        assert!(!verified.failed());
        // The conflict checks take their two queries, and the next, whether
        // `A` can apply, is not decided: a warning, which does not fail.
        let mut z3 = Counted(Z3::on_path(), 0, 2, Answer::Unknown);
        let verified = verify(&spec, &project, &mut z3).unwrap();
        assert_eq!(verified.products[0].outcome, Outcome::Clear);
        assert_eq!(
            shown(&verified),
            [line(Severity::Warning, "`A` may never apply", &[])]
        );
        assert_eq!(
            verified.findings[0].diagnostic.label,
            "the solver could not decide whether it can ever apply; a longer `--timeout` may \
             let it"
        );
        assert!(!verified.failed());
        let failed = verify(&spec, &project, &mut Fixed(Err("no z3"))).unwrap_err();
        assert_eq!(failed, "cannot verify: no z3");
        // A model that breaks what it should meet, from each check: no
        // state of `T` for whether the invariants hold, no event for the
        // conflict check, and none for whether `A` can apply.
        let wrong = "the solver's answer and entail's evaluator disagree on a step, which is a \
                     bug in entail or the solver";
        let empty = || Answer::Sat(Vec::new());
        let on = files("invariant A { the T shall be On }");
        let found = verify(&on, &project, &mut Fixed(Ok(empty())));
        assert_eq!(found.unwrap_err(), wrong);
        for asked in [1, 2] {
            let mut z3 = Counted(Z3::on_path(), 0, asked, empty());
            let found = verify(&spec, &project, &mut z3);
            assert_eq!(found.unwrap_err(), wrong, "{asked}");
        }
    }

    #[test]
    fn shows_a_conflict_s_doubts() {
        let formal = entail_verify::formalize(
            &entail_dsl::parse("requirement A { when e the T shall x }")
                .0
                .requirements[0],
            None,
            &entail_verify::Kinds::default(),
        )
        .unwrap();
        let id = |name: &str| Text {
            text: name.to_string(),
            span: 0..1,
        };
        let kept = [
            Kept {
                file: 0,
                id: id("A"),
                formal: formal.clone(),
            },
            Kept {
                file: 1,
                id: id("B"),
                formal,
            },
        ];
        let found = Found {
            state: "T is On".to_string(),
            settings: Vec::from(["with `T.market` = EU".to_string()]),
            frames: Vec::from(["kept".to_string()]),
            undecided: Vec::from([1]),
            products: Vec::from([Some("a".to_string())]),
        };
        let finding = conflict(&kept, &[0, 1], Some("E"), &found);
        assert_eq!(
            finding.notes,
            [
                "from the state where T is On",
                "in product `a`",
                "with `T.market` = EU",
                "kept",
                "the solver could not decide whether `B` is needed",
            ]
        );
        assert_eq!((finding.file, finding.diagnostic.related[0].source), (0, 1));
        assert_eq!(listed(&[]), "");
    }
}
