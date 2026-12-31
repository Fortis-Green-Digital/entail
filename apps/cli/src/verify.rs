//! `entail verify`: the checks across requirements that need a solver.
//!
//! It runs on a project that `entail check` passes. For each product
//! `[products]` lists, or for one product with every component when it lists
//! none, it asks whether some state meets every invariant, whether the
//! system can answer each event from every such state, and whether each
//! requirement can ever apply. The first two together prove the product's
//! requirements can be met in runs of any length. A kind's instances sit
//! in a fixed number of slots, so for a project with lists that proof
//! covers every tree up to that many instances of each kind. What it finds
//! comes back as [`Finding`]s at requirement IDs, which the caller prints.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Display;

use entail_check::Role;
use entail_dsl::{Definition, Diagnostic, Related, Requirement, Text};
use entail_verify::{
    Conflict, Contradiction, Fact, Formal, Group, Slots, Solver, Trace, Trigger, Vacuity,
};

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
    /// Each kind it can hold, sorted, with the most instances of it its
    /// checks cover.
    pub slots: Vec<(String, usize)>,
}

/// Everything verification found.
#[derive(Debug, Clone)]
pub struct Verified {
    /// Each kind, sorted, with the most instances of it each check covers.
    pub slots: Vec<(String, usize)>,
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
    /// Notes on the instances the step has and where they sit, and on the
    /// one that receives the event; or, for invariants that only an empty
    /// tree meets, on the kinds an instance of each rules them out.
    tree: Vec<String>,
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
/// its settings, asking `solver`, with up to `bound` instances of each
/// kind. Fails with a message when it fails or gives an answer that the
/// evaluator rejects, or when two kinds hold each other through lists,
/// which the slots cannot number yet.
pub fn verify<S: Solver>(
    files: &[File],
    project: &Project,
    bound: usize,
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
    let optional = entail_verify::optional(&definitions);
    let kinds = entail_verify::kinds(&definitions, &refinements);
    // Each product lays out its own slots; with every component, the
    // layout has every kind, and finds a cycle of kinds if there is one.
    let layout = |components: &BTreeSet<String>| {
        entail_verify::slots(&kinds, &optional, components, bound).map_err(|(a, b)| {
            format!(
                "cannot verify `{a}` and `{b}` yet: each holds the other through a cycle of \
                 lists, and `verify` numbers the slots of a kind that holds itself only"
            )
        })
    };
    let every = layout(&optional.components())?;
    let mut kept = Vec::new();
    for (file, subject, requirement) in &requirements {
        if let Some(formal) = read(requirement, subject.as_deref(), &kinds, &optional) {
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
    // conflict kept from being asked. Products share one check when they
    // have the same requirements, rule out the same facts by their pins,
    // and lay out the same slots, since components that none of these
    // depend on change nothing.
    type Shared = (Vec<usize>, BTreeSet<Fact>, Slots);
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
        let Scope {
            ruled_out,
            groups,
            members,
            formals: chosen,
        } = scope(&formals, &groups, &kinds, &components, &pins);
        let pins: BTreeMap<String, String> = pins
            .into_iter()
            .map(|(o, g, v)| (format!("{o}.{g}"), v))
            .collect();
        let slots = layout(&components)?;
        let shared = (members.clone(), ruled_out, slots.clone());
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
            let global =
                |local: &[usize]| -> Vec<usize> { local.iter().map(|&i| members[i]).collect() };
            let mut keys = Vec::new();
            // The checks the solver could not decide: `None` for whether the
            // invariants hold, or the event whose conflict check it was.
            let mut doubts: BTreeSet<Option<String>> = BTreeSet::new();
            let found = entail_verify::contradiction(&chosen, &groups, &components, &slots, solver)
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
                                &slots,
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
                                    populated,
                                } => {
                                    let key = (back(&requirements), None);
                                    let setting = format!(
                                        "with `{}.{}` = {value}",
                                        group.subject, group.name
                                    );
                                    let found = Found {
                                        state: String::new(),
                                        tree: empty_only(&populated),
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
                    populated,
                } => {
                    let key = (global(&requirements), None);
                    let found = Found {
                        state: String::new(),
                        tree: empty_only(&populated),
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
                let found =
                    entail_verify::conflict(&chosen, &groups, &components, &slots, &event, solver)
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
                            .filter(|(g, _)| !groups[*g].constant)
                            .map(|(g, holder)| kept_note(&groups[*g], holder, &witness, &event))
                            .collect();
                        let tree = tree(&witness, &slots, &kinds);
                        let key = (global(&requirements), Some(event));
                        let found = Found {
                            state: state(&witness, &groups),
                            tree,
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
            // The actions a requirement in a conflict here names, by actor.
            let named: BTreeSet<(&str, &str)> = conflicting
                .iter()
                .flat_map(|&j| acts(&formals[j].response))
                .collect();
            // Whether a conflict here may be why `formal` never applies: one
            // on its event, or one that a requirement doing its action is in.
            let stopped = |formal: &Formal| match &formal.trigger {
                Some(Trigger::Event(event)) => stuck.contains(event),
                Some(Trigger::Action(facts)) => acts(facts).any(|act| named.contains(&act)),
                None => false,
            };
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
                let found =
                    entail_verify::vacuity(&chosen, position, &groups, &components, &slots, solver)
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
                    Vacuity::Vacuous if stopped(&formals[i]) => blocked.push(i),
                    Vacuity::Vacuous => {
                        vacuous[i] = true;
                        // Only an undecided check of its own event, or of
                        // the invariants, could hide why it never applies;
                        // for an action trigger, that of any event.
                        let own = match &formals[i].trigger {
                            Some(Trigger::Action(_)) => !doubts.is_empty(),
                            Some(Trigger::Event(event)) => doubts.contains(&Some(event.clone())),
                            None => false,
                        };
                        sure[i] |= !doubts.contains(&None) && !own;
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
        // A kind the product cannot hold has no instances its proof covers.
        let held = slots.kinds().filter(|(kind, _)| slots.holdable(kind));
        checked.push(Checked {
            name,
            components,
            pins,
            outcome,
            slots: held.map(|(kind, n)| (kind.clone(), n)).collect(),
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
    let slots = every.kinds().map(|(kind, n)| (kind.clone(), n)).collect();
    Ok(Verified {
        slots,
        products: checked,
        findings,
    })
}

/// Each action among `facts`, as its actor and name.
fn acts(facts: &[Fact]) -> impl Iterator<Item = (&str, &str)> {
    facts.iter().filter_map(|fact| match fact {
        Fact::Action { system, action, .. } => Some((system.as_str(), action.as_str())),
        _ => None,
    })
}

/// `requirement`, in a file whose subject is `subject`, as `entail verify`
/// reads it: formalized, needing every optional component at or above its
/// `where` objects and its subject, which counts as a `where`. `None` for
/// a requirement `entail check` flags.
pub fn read(
    requirement: &Requirement,
    subject: Option<&str>,
    kinds: &entail_verify::Kinds,
    optional: &entail_verify::Optional,
) -> Option<Formal> {
    let mut formal = entail_verify::formalize(requirement, subject, kinds)?;
    let named = formal.components.iter().chain([&requirement.system.text]);
    let needs: BTreeSet<String> = named.flat_map(|o| optional.needs(o)).collect();
    formal.components = needs.into_iter().collect();
    Some(formal)
}

/// What one product checks, as [`scope`] gives it.
pub struct Scope {
    /// The facts its pins rule out, which hold at no tick.
    pub ruled_out: BTreeSet<Fact>,
    /// The groups, each keeping only the values the pins allow.
    pub groups: Vec<Group>,
    /// The indices of the requirements in it.
    pub members: Vec<usize>,
    /// Those requirements, in the same order, restricted to what the pins
    /// allow.
    pub formals: Vec<Formal>,
}

/// The product with `components` and `pins` of `formals`, read by
/// [`read`], and their `groups`. What its pins rule out holds at no tick,
/// so each requirement and group keeps only what the product allows; a
/// requirement whose `where` the pins never meet is not in it, and
/// neither is one that needs a component it lacks.
pub fn scope(
    formals: &[Formal],
    groups: &[Group],
    kinds: &entail_verify::Kinds,
    components: &BTreeSet<String>,
    pins: &Pins,
) -> Scope {
    let pinned: Vec<(&str, &str, &str)> = pins
        .iter()
        .map(|(o, g, v)| (o.as_str(), g.as_str(), v.as_str()))
        .collect();
    let ruled_out = entail_verify::ruled_out(groups, kinds, &pinned);
    let mut members = Vec::new();
    let mut kept = Vec::new();
    for (i, formal) in formals.iter().enumerate() {
        if !formal.components.iter().all(|c| components.contains(c)) {
            continue;
        }
        if let Some(restricted) = entail_verify::restrict(formal, &ruled_out) {
            members.push(i);
            kept.push(restricted);
        }
    }
    Scope {
        groups: entail_verify::restrict_groups(groups, &ruled_out),
        ruled_out,
        members,
        formals: kept,
    }
}

/// A product's pins, each as a `const` group's owner, name, and value.
pub type Pins = Vec<(String, String, String)>;

/// The products to check, each with its name, components, and pins: those
/// `[products]` lists, or one with every optional component and no pins,
/// given `optional`.
pub fn products(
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
/// as `T is Cold and T is Off`, for each present instance of a kind.
fn state(witness: &Trace, groups: &[Group]) -> String {
    let states: Vec<String> = values(witness, groups, false)
        .map(|(subject, value)| format!("{subject} is {value}"))
        .collect();
    listed(&states)
}

/// Each subject `group` is about in `witness`: each present instance of
/// its kind, or its single object.
fn subjects(group: &Group, witness: &Trace) -> Vec<String> {
    match witness.slots.get(&group.subject) {
        None => Vec::from([group.subject.clone()]),
        Some(slots) => (0..slots.len())
            .filter(|&i| slots[i].is_some())
            .map(|i| entail_verify::instance(&group.subject, i))
            .collect(),
    }
}

/// Notes on the instances `witness` has, as `slots` lays them out: where
/// each sits, which kinds have none, and the one that receives its event.
/// A list is named only where its owner has more than one. None for a
/// project with no kinds.
fn tree(witness: &Trace, slots: &Slots, kinds: &entail_verify::Kinds) -> Vec<String> {
    let mut placed = Vec::new();
    let mut none = Vec::new();
    for (kind, list) in &witness.slots {
        let mut any = false;
        for (i, slot) in list.iter().enumerate() {
            let Some(parent) = slot else {
                continue;
            };
            any = true;
            let owner = slots
                .slot(&parent.owner)
                .map_or(parent.owner.as_str(), |(k, _)| k);
            let lists = kinds.lists().iter().filter(|(o, _, _)| o == owner).count();
            let name = entail_verify::instance(kind, i);
            let at = &parent.owner;
            placed.push(if lists > 1 {
                format!("`{name}` in `{}` of `{at}`", parent.list)
            } else {
                format!("`{name}` in `{at}`")
            });
        }
        // A kind the product cannot hold has no instances to mention.
        if !any && slots.holdable(kind) {
            none.push(format!("`{kind}`"));
        }
    }
    let mut notes = Vec::new();
    if !placed.is_empty() {
        notes.push(format!("with {}", listed(&placed)));
    }
    if !none.is_empty() {
        let none = none.join(" or ");
        notes.push(format!("with no {none}"));
    }
    let receiver = witness.ticks[1].iter().find_map(|fact| match fact {
        Fact::Receives(instance) => Some(instance),
        _ => None,
    });
    if let Some(receiver) = receiver {
        notes.push(format!("`{receiver}` receives the event"));
    }
    notes
}

/// The note for invariants that only an empty tree meets, with no
/// instance of the kinds `populated`; none when they lists none.
fn empty_only(populated: &[String]) -> Vec<String> {
    if populated.is_empty() {
        return Vec::new();
    }
    let kinds: Vec<String> = populated.iter().map(|k| format!("`{k}`")).collect();
    let kinds = kinds.join(" and ");
    Vec::from([format!(
        "only a state with no instances meets them: none with some {kinds} does"
    )])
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
    // Only a single object has a `const` group.
    let constant = groups.iter().filter(|g| g.constant);
    let notes = constant.filter_map(|group| {
        let value = value_of(group, &group.subject, witness)?;
        Some(format!("with `{}.{}` = {value}", group.subject, group.name))
    });
    notes.collect()
}

/// Each subject of each of `groups` that is `const` exactly when
/// `constant` is, with its value in `witness`'s pre-state.
fn values<'a>(
    witness: &'a Trace,
    groups: &'a [Group],
    constant: bool,
) -> impl Iterator<Item = (String, &'a String)> {
    let chosen = groups.iter().filter(move |g| g.constant == constant);
    chosen.flat_map(move |group| {
        let each = subjects(group, witness).into_iter();
        each.filter_map(move |subject| {
            let value = value_of(group, &subject, witness)?;
            Some((subject, value))
        })
    })
}

/// The value of `group` that `subject` has in `witness`'s pre-state.
fn value_of<'a>(group: &'a Group, subject: &str, witness: &Trace) -> Option<&'a String> {
    group.values.iter().find(|value| {
        witness.ticks[0].contains(&Fact::State {
            subject: subject.to_string(),
            value: (*value).clone(),
        })
    })
}

/// The note for `group` of `subject`, which keeps its value in `witness`
/// through a step that `event` starts, because no requirement that applies
/// there sets it.
fn kept_note(group: &Group, subject: &str, witness: &Trace, event: &str) -> String {
    // `conflict` checks the witness holds one value of each group.
    let value = value_of(group, subject, witness).map_or("", String::as_str);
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
    notes.extend(found.tree.iter().cloned());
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
        verify(&files(reqs), &project(products), 3, &mut Z3::on_path()).unwrap()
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

    /// A drive's files: an ontology of folders that nest, and a spec of
    /// `reqs` about `Folder`.
    fn drive(reqs: &str) -> Vec<File> {
        let mut found = files("");
        found[0].text = "enum Access = Writable | ReadOnly\n\
                         object Drive { has items: Folder[] }\n\
                         object Folder { access: Access\n has items: Folder[]\n on lock() }\n"
            .to_string();
        found[1].text = format!("import t\nsubject Folder\n{reqs}");
        found
    }

    /// A door with reference lists of users, and `reqs` in its spec.
    fn access(reqs: &str) -> Vec<File> {
        let mut found = files("");
        found[0].text = "object Site { has users: User[]\n has door: Door }\n\
                         object Door { allowed: User[]\n denied: User[]\n open() }\n\
                         object User { on grant()\n on ban() }\n"
            .to_string();
        found[1].text = format!("import t\nsubject Door\nobject User\n{reqs}");
        found
    }

    #[test]
    fn a_membership_keeps_its_value_unless_a_requirement_names_it() {
        let guard = "invariant C { while the User is in denied of the Door \
                     the Door shall remove the User from allowed }\n\
                     requirement B { when User.ban the Door shall add the User to denied }";
        // Banning an allowed user leaves them in `allowed`.
        let verified = verify(&access(guard), &project(&[]), 2, &mut Z3::on_path()).unwrap();
        let shown = shown(&verified);
        assert_eq!(shown.len(), 1, "{shown:?}");
        let (_, message, notes) = &shown[0];
        assert_eq!(message, "`C` and `B` conflict on `User.ban`");
        let kept = notes.iter().find(|n| n.contains(" keeps ")).unwrap();
        assert!(
            kept.ends_with(
                "keeps `in allowed of Door`, because no requirement that applies from \
                            this state sets it on `User.ban`"
            ),
            "{kept}"
        );
        assert!(
            notes[0].starts_with("from the state where User "),
            "{notes:?}"
        );
        // Removing them as well answers it.
        let fixed = format!(
            "{guard}\nrequirement D {{ when User.ban the Door shall remove the User from allowed }}"
        );
        let verified = verify(&access(&fixed), &project(&[]), 2, &mut Z3::on_path()).unwrap();
        assert_eq!(outcomes(&verified), [(None, Outcome::Clear)]);
    }

    #[test]
    fn a_conflict_over_an_action_keeps_what_it_triggers_unasked() {
        // `A` and `B` conflict on `e`, and `A` does `x`, so the conflict may
        // be why `C`, which `x` triggers, never applies. Nothing in a
        // conflict does `y`, so `F` never applies because `G` forbids it.
        let reqs = "requirement A { when e the T shall x }\n\
                    requirement B { the T shall not x }\n\
                    requirement C { when x the T shall be Hot }\n\
                    requirement F { when y the T shall be Cold }\n\
                    requirement G { the T shall not y }";
        let verified = run(reqs, &[]);
        let brief: Vec<(Severity, String)> = shown(&verified)
            .into_iter()
            .map(|(severity, message, _)| (severity, message))
            .collect();
        assert_eq!(
            brief,
            [
                (Severity::Error, "`A` and `B` conflict on `T.e`".to_string()),
                (
                    Severity::Warning,
                    "`C` was not checked for whether it can apply".to_string()
                ),
                (Severity::Error, "`F` can never apply".to_string()),
            ]
        );
        // The system may do an action in a step any event starts, so an
        // undecided check of any event could hide why `F` never applies.
        let reqs = "requirement F { when y the T shall be Cold }\n\
                    requirement G { the T shall not y }\n\
                    requirement H { when e the T shall x }";
        let mut z3 = counted();
        let mut undecided = Undecided(&mut z3, None, 0);
        let verified = verify(&files(reqs), &project(&[]), 3, &mut undecided).unwrap();
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`F` can never apply",
                &[
                    "wherever it was asked, the solver could not decide a conflict check \
                   whose conflict would also keep it from applying"
                ]
            )]
        );
    }

    #[test]
    fn verifies_every_tree_up_to_the_bound() {
        // Locking sets only the folder, so a child keeps Writable inside a
        // ReadOnly folder, which only a tree two deep shows.
        let reqs = "requirement A { when lock the Folder shall be ReadOnly }\n\
                    invariant B { while Folder is ReadOnly each child Folder of the Folder shall be ReadOnly }";
        let verified = verify(&drive(reqs), &project(&[]), 2, &mut Z3::on_path()).unwrap();
        assert_eq!(verified.slots, [("Folder".to_string(), 2)]);
        let shown = shown(&verified);
        assert_eq!(shown.len(), 1, "{shown:?}");
        let (severity, message, notes) = &shown[0];
        assert_eq!(*severity, Severity::Error);
        assert_eq!(message, "`A` and `B` conflict on `Folder.lock`");
        assert!(
            notes.contains(&"with `Folder 1` in `Drive` and `Folder 2` in `Folder 1`".to_string()),
            "{notes:?}"
        );
        assert!(
            notes.contains(&"`Folder 1` receives the event".to_string()),
            "{notes:?}"
        );
        assert!(
            notes
                .iter()
                .any(|n| n.starts_with("`Folder 2` keeps `Writable`")),
            "{notes:?}"
        );
        // With one slot no folder sits in another, so nothing conflicts.
        let verified = verify(&drive(reqs), &project(&[]), 1, &mut Z3::on_path()).unwrap();
        assert_eq!(outcomes(&verified), [(None, Outcome::Clear)]);
        // Setting each descendant answers the lock at every depth.
        let fixed = "requirement A { when lock each descendant Folder of the Folder shall be ReadOnly }\n\
                     requirement C { when lock the Folder shall be ReadOnly }\n\
                     invariant B { while Folder is ReadOnly each child Folder of the Folder shall be ReadOnly }";
        let verified = verify(&drive(fixed), &project(&[]), 3, &mut Z3::on_path()).unwrap();
        assert_eq!(outcomes(&verified), [(None, Outcome::Clear)]);
    }

    #[test]
    fn finds_invariants_only_an_empty_tree_meets() {
        let reqs = "invariant A { each Folder shall be ReadOnly }\n\
                    invariant B { each Folder shall be Writable }";
        let verified = verify(&drive(reqs), &project(&[]), 2, &mut Z3::on_path()).unwrap();
        let shown = shown(&verified);
        assert_eq!(shown[0].1, "`A` and `B` contradict", "{shown:?}");
        assert!(
            shown[0].2.contains(
                &"only a state with no instances meets them: none with some `Folder` does"
                    .to_string()
            ),
            "{shown:?}"
        );
    }

    /// An ontology `onto`, as module `t`, and one spec file for each of
    /// `specs`, which import it.
    fn spec_files(onto: &str, specs: &[&str]) -> Vec<File> {
        let mut found = files("");
        found[0].text = onto.to_string();
        found.truncate(1);
        for (i, spec) in specs.iter().enumerate() {
            let mut file = files("").remove(1);
            file.path = format!("{i}.spec.entail");
            file.real = std::path::PathBuf::from(&file.path);
            file.text = format!("import t\n{spec}");
            found.push(file);
        }
        found
    }

    #[test]
    fn instances_sit_only_where_the_product_has_their_owner() {
        // `Item`s may sit in the optional `Box` or in the `Shelf`. In a
        // product without the box, every item is on the shelf, which `R2`
        // makes `A` on `go`, so `I1` holds.
        let onto = "enum Tint = A | B\nenum Power = On | Off\n\
                    object T { power: Power\n has box?: Box\n has shelf: Shelf\n on go() }\n\
                    object Box { has items: Item[] }\nobject Shelf { has items: Item[] }\n\
                    object Item { tint: Tint }\n";
        let specs = [
            "subject Item\nobject T\nobject Shelf\n\
             requirement R2 { when T.go each child Item of the Shelf shall be A }\n\
             invariant I1 { while T is On each Item shall be A }",
            "subject T\nrequirement R1 { when go the T shall be On }",
        ];
        let files = spec_files(onto, &specs);
        let products = [("plain", &[][..]), ("boxed", &["Box"][..])];
        let verified = verify(&files, &project(&products), 1, &mut Z3::on_path()).unwrap();
        assert_eq!(
            outcomes(&verified),
            [
                (Some("plain"), Outcome::Clear),
                (Some("boxed"), Outcome::Conflict)
            ]
        );
        let shown = shown(&verified);
        assert_eq!(shown[0].1, "`I1` and `R1` conflict on `T.go`", "{shown:?}");
        assert!(
            shown[0].2.contains(&"with `Item 1` in `Box`".to_string()),
            "{shown:?}"
        );
        assert!(
            shown[0].2.contains(&"in product `boxed`".to_string()),
            "{shown:?}"
        );
    }

    #[test]
    fn a_product_covers_only_the_kinds_it_can_hold() {
        // Gems sit on the shelf in every product, and buttons only on the
        // optional panel.
        let onto = "enum Tint = A | B\n\
                    object T { has panel?: Panel\n has shelf: Shelf }\n\
                    object Panel { has buttons: Button[] }\n\
                    object Shelf { has gems: Gem[] }\n\
                    object Button { tint: Tint\n on press() }\n\
                    object Gem { tint: Tint\n on polish() }\n";
        let specs = [
            "subject Gem\nrequirement R1 { when polish the Gem shall be A }",
            "subject Button\nrequirement R2 { when press the Button shall be B }",
        ];
        let files = spec_files(onto, &specs);
        let products = [("plain", &[][..]), ("panelled", &["Panel"][..])];
        let verified = verify(&files, &project(&products), 2, &mut Z3::on_path()).unwrap();
        let gem = ("Gem".to_string(), 2);
        let button = ("Button".to_string(), 2);
        let [plain, panelled] = &verified.products[..] else {
            panic!("{:?}", verified.products);
        };
        assert_eq!(plain.slots, std::slice::from_ref(&gem));
        assert_eq!(panelled.slots, [button.clone(), gem.clone()]);
        assert_eq!(verified.slots, [button, gem]);
    }

    #[test]
    fn a_kind_no_instance_of_which_can_sit_anywhere_is_never_asked_for() {
        // A folder sits only in another folder, so none exists.
        let onto = "enum Access = W | R\n\
                    object Folder { access: Access\n has items: Folder[]\n on lock() }\n";
        let specs = ["subject Folder\nrequirement A { when lock the Folder shall be R }"];
        let files = spec_files(onto, &specs);
        let verified = verify(&files, &project(&[]), 2, &mut Z3::on_path()).unwrap();
        assert_eq!(outcomes(&verified), [(None, Outcome::Clear)]);
        // So its proof covers no folders, though the project has slots.
        assert_eq!(verified.slots, [("Folder".to_string(), 2)]);
        assert_eq!(verified.products[0].slots, []);
        assert_eq!(
            shown(&verified),
            [line(Severity::Error, "`A` can never apply", &[])]
        );
    }

    #[test]
    fn notes_where_each_instance_sits() {
        let onto = "object Drive { has items: Folder[]\n has notes: Note[] }\n\
                    object Folder { has items: Folder[]\n on lock() }\n\
                    object Note { }\nobject Lone { has items: Lone[] }\n";
        let (spec, _) = entail_dsl::parse(onto);
        let kinds = entail_verify::kinds(&spec.definitions, &spec.refinements);
        let optional = entail_verify::optional(&spec.definitions);
        let slots = entail_verify::slots(&kinds, &optional, &BTreeSet::new(), 2).unwrap();
        let at = |owner: &str, list: &str| {
            Some(entail_verify::Parent {
                owner: owner.to_string(),
                list: list.to_string(),
            })
        };
        let witness = Trace {
            components: BTreeSet::new(),
            slots: BTreeMap::from([
                (
                    "Folder".to_string(),
                    vec![at("Drive", "items"), at("Folder 1", "items")],
                ),
                ("Note".to_string(), vec![None, None]),
                ("Lone".to_string(), vec![None, None]),
            ]),
            ticks: vec![
                BTreeSet::new(),
                BTreeSet::from([Fact::Receives("Folder 2".to_string())]),
            ],
        };
        // The Drive has two lists, so its is named; a Folder has one. A
        // `Lone` can never exist, so its absence says nothing.
        assert_eq!(
            tree(&witness, &slots, &kinds),
            [
                "with `Folder 1` in `items` of `Drive` and `Folder 2` in `Folder 1`",
                "with no `Note`",
                "`Folder 2` receives the event",
            ]
        );
        let bare = Trace {
            components: BTreeSet::new(),
            slots: BTreeMap::new(),
            ticks: vec![BTreeSet::new(); 2],
        };
        assert_eq!(tree(&bare, &slots, &kinds), Vec::<String>::new());
    }

    #[test]
    fn refuses_kinds_that_hold_each_other() {
        let mut files = files("");
        files[0].text =
            "object D {\n  has aa: A[]\n}\nobject A { has b: B[] }\nobject B { has aa: A[] }\n"
                .to_string();
        let found = verify(&files, &project(&[]), 3, &mut Z3::on_path());
        assert_eq!(
            found.err().as_deref(),
            Some(
                "cannot verify `A` and `B` yet: each holds the other through a cycle of \
                 lists, and `verify` numbers the slots of a kind that holds itself only"
            )
        );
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
        let verified = verify(&files, &project(products), 3, &mut Z3::on_path()).unwrap();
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
        let verified = verify(&files, &project(&[]), 3, &mut Z3::on_path()).unwrap();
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
        let verified = verify(&files(reqs), &project(&[]), 3, &mut undecided).unwrap();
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
            let verified = verify(&files(reqs), &project(&[]), 3, &mut undecided).unwrap();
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
        let verified = verify(&files(reqs), &project(&[("basic", &[])]), 3, &mut z3).unwrap();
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
            verify(&files(reqs), &project(products), 3, &mut z3).unwrap();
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
        let verified = verify(&spec, &project, 3, &mut Fixed(Ok(Answer::Unknown))).unwrap();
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
        let verified = verify(&spec, &project, 3, &mut z3).unwrap();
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
        let failed = verify(&spec, &project, 3, &mut Fixed(Err("no z3"))).unwrap_err();
        assert_eq!(failed, "cannot verify: no z3");
        // A model that breaks what it should meet, from each check: no
        // state of `T` for whether the invariants hold, no event for the
        // conflict check, and none for whether `A` can apply.
        let wrong = "the solver's answer and entail's evaluator disagree on a step, which is a \
                     bug in entail or the solver";
        let empty = || Answer::Sat(Vec::new());
        let on = files("invariant A { the T shall be On }");
        let found = verify(&on, &project, 3, &mut Fixed(Ok(empty())));
        assert_eq!(found.unwrap_err(), wrong);
        for asked in [1, 2] {
            let mut z3 = Counted(Z3::on_path(), 0, asked, empty());
            let found = verify(&spec, &project, 3, &mut z3);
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
            tree: Vec::new(),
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
