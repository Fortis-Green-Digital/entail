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

use alloc::collections::btree_map::Entry;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Display;

use entail_dsl::{Definition, Diagnostic, Related, Requirement, Text};

use crate::{
    Conflict, Contradiction, Fact, Formal, Group, Kinds, Optional, Slots, Solver, Trace, Trigger,
    Vacuity,
};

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

impl Checked {
    /// What its checks found, as one line `entail verify` prints, such as
    /// "product `eu`: no conflict, for runs of any length".
    pub fn summary(&self) -> String {
        let name = match &self.name {
            Some(name) => format!("product `{name}`"),
            None => "the product with every component".to_string(),
        };
        // What its proof covers: every tree up to the bound, of the kinds
        // it can hold.
        let kinds: Vec<String> = self
            .slots
            .iter()
            .map(|(kind, n)| format!("{n} `{kind}`"))
            .collect();
        let bound = if kinds.is_empty() {
            String::new()
        } else {
            let kinds = kinds.join(" and ");
            format!(" with up to {kinds} instances")
        };
        let found = match self.outcome {
            Outcome::Clear => format!("no conflict, for runs of any length{bound}"),
            Outcome::Conflict => "a conflict".to_string(),
            Outcome::Unknown => "no conflict found, but none proven".to_string(),
            Outcome::Empty => "no requirement to check".to_string(),
        };
        format!("{name}: {found}")
    }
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

/// Verifies `texts`, the files of a project that `entail check` passes,
/// with the products `listed` in its `entail.toml`, asking `solver`, with
/// up to `bound` instances of each kind. A finding's file is an index into
/// `texts`. Since the project passes the check, only ontology files define
/// terms, and only spec files hold requirements and name a subject. Fails
/// with a message when the solver fails or gives an answer that the
/// evaluator rejects, or when two kinds hold each other through lists,
/// which the slots cannot number yet.
pub fn verify<S: Solver>(
    texts: &[&str],
    listed: &[Product],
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
    for (i, text) in texts.iter().enumerate() {
        let (spec, _) = entail_dsl::parse(text);
        definitions.extend(spec.definitions);
        refinements.extend(spec.refinements);
        let subject = spec.subjects.first().map(|s| s.text.clone());
        let found = spec.requirements.into_iter();
        requirements.extend(found.map(|r| (i, subject.clone(), r)));
    }
    let optional = crate::optional(&definitions);
    let kinds = crate::kinds(&definitions, &refinements);
    // Each product lays out its own slots; with every component, the
    // layout has every kind, and finds a cycle of kinds if there is one.
    let layout = |components: &BTreeSet<String>| {
        crate::slots(&kinds, &optional, components, bound).map_err(|(a, b)| {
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
    let groups = crate::groups(&definitions, &kinds, &formals);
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
    for (name, components, pins) in products(listed, &optional) {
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
            let found = crate::contradiction(&chosen, &groups, &components, &slots, solver)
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
                                .filter_map(|(i, f)| crate::restrict(f, &facts).map(|f| (i, f)))
                                .unzip();
                            let narrowed = crate::restrict_groups(&groups, &facts);
                            let found = crate::contradiction(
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
                crate::events(&chosen)
            };
            for event in events {
                let found = crate::conflict(&chosen, &groups, &components, &slots, &event, solver)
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
                let found = crate::vacuity(&chosen, position, &groups, &components, &slots, solver)
                    .map_err(fail)?;
                match found {
                    // The step meets every requirement here, so each that
                    // applies on it can apply beside the others.
                    Vacuity::Applies { trace } => {
                        for (j, formal) in members.iter().zip(&chosen) {
                            if crate::applies(formal, &trace) {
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
    kinds: &Kinds,
    optional: &Optional,
) -> Option<Formal> {
    let mut formal = crate::formalize(requirement, subject, kinds)?;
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
    kinds: &Kinds,
    components: &BTreeSet<String>,
    pins: &Pins,
) -> Scope {
    let pinned: Vec<(&str, &str, &str)> = pins
        .iter()
        .map(|(o, g, v)| (o.as_str(), g.as_str(), v.as_str()))
        .collect();
    let ruled_out = crate::ruled_out(groups, kinds, &pinned);
    let mut members = Vec::new();
    let mut kept = Vec::new();
    for (i, formal) in formals.iter().enumerate() {
        if !formal.components.iter().all(|c| components.contains(c)) {
            continue;
        }
        if let Some(restricted) = crate::restrict(formal, &ruled_out) {
            members.push(i);
            kept.push(restricted);
        }
    }
    Scope {
        groups: crate::restrict_groups(groups, &ruled_out),
        ruled_out,
        members,
        formals: kept,
    }
}

/// A product's pins, each as a `const` group's owner, name, and value.
pub type Pins = Vec<(String, String, String)>;

/// One product `[products]` lists in `entail.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Product {
    /// Its key in `[products]`.
    pub name: String,
    /// The optional components it ships.
    pub components: BTreeSet<String>,
    /// The `const` groups it pins.
    pub pins: Pins,
}

/// The products to check, each with its name, components, and pins: those
/// `listed`, or with none listed, one with every optional component and
/// no pins, given `optional`.
pub fn products(
    listed: &[Product],
    optional: &Optional,
) -> Vec<(Option<String>, BTreeSet<String>, Pins)> {
    if listed.is_empty() {
        return Vec::from([(None, optional.components(), Vec::new())]);
    }
    let each = listed.iter().map(|p| {
        let name = Some(p.name.clone());
        (name, p.components.clone(), p.pins.clone())
    });
    each.collect()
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
            .map(|i| crate::instance(&group.subject, i))
            .collect(),
    }
}

/// Notes on the instances `witness` has, as `slots` lays them out: where
/// each sits, which kinds have none, and the one that receives its event.
/// A list is named only where its owner has more than one. None for a
/// project with no kinds.
fn tree(witness: &Trace, slots: &Slots, kinds: &Kinds) -> Vec<String> {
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
            let name = crate::instance(kind, i);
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
    use crate::Answer;
    use crate::solve::tests::{Brute, Fixed};

    /// Small enough that [`Brute`] can try every assignment.
    const ONTOLOGY: &str = "object T {\n  mode = On | Off\n  heat = Hot | Cold\n  \
                            const market = EU | US\n  on e()\n  on f()\n  x()\n  \
                            has d?: D\n}\nobject D {}\n";

    /// Verifies a spec of `T` holding `reqs`, with the products `listed`.
    fn run(reqs: &str, listed: &[Product], solver: &mut Plain) -> Verified {
        let spec = format!("subject T\n{reqs}");
        verify(&[ONTOLOGY, &spec], listed, 2, solver).unwrap()
    }

    /// [`Brute`], with an error `verify` can word, though it never fails.
    struct Plain(Brute);

    impl Solver for Plain {
        type Error = &'static str;

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, &'static str> {
            self.0.check(script, constants).map_err(|()| "brute")
        }
    }

    fn brute() -> Plain {
        Plain(Brute { downward: false })
    }

    /// A product named `name` with `components` and `pins` of `T`'s groups.
    fn product(name: &str, components: &[&str], pins: &[(&str, &str)]) -> Product {
        Product {
            name: name.to_string(),
            components: components.iter().map(|c| c.to_string()).collect(),
            pins: pins
                .iter()
                .map(|(g, v)| ("T".to_string(), g.to_string(), v.to_string()))
                .collect(),
        }
    }

    /// Each finding as its severity, message, label, and notes.
    fn shown(verified: &Verified) -> Vec<(Severity, String, String, Vec<String>)> {
        let each = verified.findings.iter().map(|f| {
            let d = &f.diagnostic;
            (
                f.severity,
                d.message.clone(),
                d.label.clone(),
                f.notes.clone(),
            )
        });
        each.collect()
    }

    fn line(
        severity: Severity,
        message: &str,
        label: &str,
        notes: &[&str],
    ) -> (Severity, String, String, Vec<String>) {
        let notes = notes.iter().map(|n| n.to_string()).collect();
        (severity, message.to_string(), label.to_string(), notes)
    }

    fn summaries(verified: &Verified) -> Vec<String> {
        verified.products.iter().map(Checked::summary).collect()
    }

    const UNCHECKED: &str = "because of the conflict there; resolve it and verify again";
    const CONTRADICT: &str = "change one of these, so that some state meets them all";

    #[test]
    fn a_clean_project_passes() {
        let verified = run(
            "requirement A { when e the T shall be On }",
            &[],
            &mut brute(),
        );
        assert_eq!(shown(&verified), []);
        assert!(!verified.failed());
        let [checked] = &verified.products[..] else {
            panic!("{:?}", verified.products)
        };
        assert_eq!(checked.name, None);
        assert_eq!(checked.components, BTreeSet::from(["D".to_string()]));
        assert_eq!((checked.outcome, checked.pins.len()), (Outcome::Clear, 0));
        assert_eq!(
            summaries(&verified),
            ["the product with every component: no conflict, for runs of any length"]
        );
    }

    #[test]
    fn invariants_no_state_meets_leave_the_rest_unasked() {
        let reqs = "invariant A { the T shall be On }\n\
                    invariant B { the T shall be Off }\n\
                    requirement C { when e the T shall x }";
        let verified = run(reqs, &[], &mut brute());
        assert!(verified.failed());
        let unchecked =
            format!("it could not be checked in the product with every component, {UNCHECKED}");
        assert_eq!(
            shown(&verified),
            [
                line(
                    Severity::Error,
                    "`A` and `B` contradict",
                    CONTRADICT,
                    &["in every product"]
                ),
                line(
                    Severity::Warning,
                    "`C` was not checked for whether it can apply",
                    &unchecked,
                    &[]
                ),
            ]
        );
        let related = &verified.findings[0].diagnostic.related;
        assert_eq!(related.len(), 1);
        assert_eq!(
            (related[0].source, &*related[0].label),
            (1, "contradicts it")
        );
        assert_eq!(verified.products[0].outcome, Outcome::Conflict);
        assert_eq!(
            summaries(&verified),
            ["the product with every component: a conflict"]
        );
        // Products that check the same requirements share one check, and
        // each is named.
        let listed = [product("a", &[], &[]), product("b", &["D"], &[])];
        let verified = run(reqs, &listed, &mut brute());
        let unchecked = format!("it could not be checked in `a`, `b`, {UNCHECKED}");
        assert_eq!(
            shown(&verified),
            [
                line(
                    Severity::Error,
                    "`A` and `B` contradict",
                    CONTRADICT,
                    &["in products `a`, `b`"]
                ),
                line(
                    Severity::Warning,
                    "`C` was not checked for whether it can apply",
                    &unchecked,
                    &[]
                ),
            ]
        );
        assert_eq!(
            summaries(&verified),
            ["product `a`: a conflict", "product `b`: a conflict"]
        );
    }

    #[test]
    fn invariants_contradict_with_one_value_of_a_const_group() {
        let reqs = "invariant A { where T is EU the T shall be On }\n\
                    invariant B { where T is EU the T shall be Off }";
        let verified = run(reqs, &[], &mut brute());
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`A` and `B` contradict",
                CONTRADICT,
                &["in every product", "with `T.market` = EU"]
            )]
        );
        // Pinned, the product has that one value, so it needs no note; the
        // other product has neither invariant.
        let listed = [
            product("eu", &[], &[("market", "EU")]),
            product("us", &[], &[("market", "US")]),
        ];
        let verified = run(reqs, &listed, &mut brute());
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`A` and `B` contradict",
                CONTRADICT,
                &["in product `eu`"]
            )]
        );
        let pins = &verified.products[0].pins;
        assert_eq!(pins.get("T.market").map(String::as_str), Some("EU"));
        assert_eq!(
            summaries(&verified),
            [
                "product `eu`: a conflict",
                "product `us`: no requirement to check"
            ]
        );
    }

    #[test]
    fn names_the_state_and_the_frame_a_conflict_starts_from() {
        let listed = [product("us", &[], &[("market", "US")])];
        let reqs = "invariant I { the T shall be Cold }\n\
                    requirement A { while T is Off when e the T shall be On }\n\
                    requirement B { where T is US while T is Off when e the T shall be Off }";
        let verified = run(reqs, &listed, &mut brute());
        let answer = "change one of these, or add an invariant that rules out this state, so \
                      that the system can answer `T.e`";
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`A` and `B` conflict on `T.e`",
                answer,
                &[
                    "from the state where T is Off and T is Cold",
                    "in product `us`",
                    "with `T.market` = US"
                ]
            )]
        );
        let related = &verified.findings[0].diagnostic.related;
        assert_eq!(&*related[0].label, "conflicts with it");
        // Being `On` needs `Hot` here, but nothing on `e` sets `heat`.
        let reqs = "invariant I { while T is On, the T shall be Hot }\n\
                    requirement A { while T is Off when e the T shall be On }";
        let verified = run(reqs, &listed, &mut brute());
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`I` and `A` conflict on `T.e`",
                answer,
                &[
                    "from the state where T is Off and T is Cold",
                    "in product `us`",
                    "`T` keeps `Cold`, because no requirement that applies from this state \
                     sets it on `T.e`"
                ]
            )]
        );
    }

    #[test]
    fn flags_a_requirement_that_never_applies_or_is_in_no_product() {
        let reqs = "invariant I { the T shall be On }\n\
                    requirement A { while T is Off when e the T shall x }";
        let verified = run(reqs, &[], &mut brute());
        let never = "it should apply in some step that meets the others, from a state that \
                     meets every invariant; check its `while` states, trigger, and `where` \
                     components";
        assert_eq!(
            shown(&verified),
            [line(Severity::Error, "`A` can never apply", never, &[])]
        );
        assert!(verified.failed());
        assert_eq!(verified.products[0].outcome, Outcome::Clear);
        // A product with no entries is still a product.
        let reqs = "requirement A { where D when e the T shall x }";
        let verified = run(reqs, &[product("basic", &[], &[])], &mut brute());
        let label = "list a product with all of its `where` components, and pins that meet \
                     its `where` states, in `[products]`";
        assert_eq!(
            shown(&verified),
            [line(Severity::Warning, "`A` is in no product", label, &[])]
        );
        assert!(!verified.failed());
        assert_eq!(
            summaries(&verified),
            ["product `basic`: no requirement to check"]
        );
    }

    #[test]
    fn passes_on_what_the_solver_cannot_decide_or_answer() {
        let reqs = "requirement A { when e the T shall x }";
        let spec = format!("subject T\n{reqs}");
        let texts = [ONTOLOGY, spec.as_str()];
        let mut unknown = Fixed(Ok(Answer::Unknown));
        let verified = verify(&texts, &[], 2, &mut unknown).unwrap();
        let label = "the solver could not decide whether it can ever apply; a longer \
                     `--timeout` may let it";
        assert_eq!(
            shown(&verified),
            [line(Severity::Warning, "`A` may never apply", label, &[])]
        );
        assert!(!verified.failed());
        assert_eq!(
            summaries(&verified),
            ["the product with every component: no conflict found, but none proven"]
        );
        let mut down = Fixed(Err("z3 is not there"));
        let found = verify(&texts, &[], 2, &mut down);
        assert_eq!(found.unwrap_err(), "cannot verify: z3 is not there");
        let mut wrong = Fixed(Ok(Answer::Sat(Vec::new())));
        let found = verify(&texts, &[], 2, &mut wrong);
        assert_eq!(
            found.unwrap_err(),
            "the solver's answer and entail's evaluator disagree on a step, which is a bug in \
             entail or the solver"
        );
    }

    /// [`Brute`], counting the scripts it is given, and with `doubt`, not
    /// deciding any with a `forall`: the conflict checks.
    struct Counted {
        brute: Plain,
        asked: usize,
        doubt: bool,
    }

    impl Solver for Counted {
        type Error = &'static str;

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, &'static str> {
            self.asked += 1;
            if self.doubt && script.contains("(forall ") {
                return Ok(Answer::Unknown);
            }
            self.brute.check(script, constants)
        }
    }

    fn counted(doubt: bool) -> Counted {
        Counted {
            brute: brute(),
            asked: 0,
            doubt,
        }
    }

    #[test]
    fn asks_whether_a_requirement_applies_only_while_it_matters() {
        let count = |reqs: &str, listed: &[Product]| {
            let spec = format!("subject T\n{reqs}");
            let mut solver = counted(false);
            verify(&[ONTOLOGY, &spec], listed, 2, &mut solver).unwrap();
            solver.asked
        };
        // Whether the invariants hold, whether `T.e` can be answered, and
        // whether `A` can apply.
        let one = "requirement A { when e the T shall x }";
        assert_eq!(count(one, &[product("basic", &[], &[])]), 3);
        // Products with the same requirements share their checks.
        let two = [product("basic", &[], &[]), product("with-d", &["D"], &[])];
        assert_eq!(count(one, &two), 3);
        // The step where `A` applies meets `B` and `C`, and both of them
        // apply there, so one query answers for all three; `T.f` needs its
        // own two.
        let three = "requirement A { when e the T shall x }\n\
                     requirement B { when e the T shall x }\n\
                     requirement C { when e the T shall be Hot }";
        assert_eq!(count(three, &[]), 3);
        let four = format!("{three}\nrequirement G {{ when f the T shall be Cold }}");
        assert_eq!(count(&four, &[]), 5);
    }

    #[test]
    fn leaves_unasked_what_a_conflict_may_keep_from_applying() {
        // `A` and `B` leave no answer to `e`, so `D`, on `e`, and `C`, on the
        // action `A` does, can apply nowhere here, perhaps only because of it.
        let reqs = "requirement A { when e the T shall x }\n\
                    requirement B { the T shall not x }\n\
                    requirement C { when x the T shall be Hot }\n\
                    requirement D { when e the T shall be On }";
        let verified = run(reqs, &[], &mut brute());
        let unchecked =
            format!("it could not be checked in the product with every component, {UNCHECKED}");
        let answer = "change one of these, or add an invariant that rules out this state, so \
                      that the system can answer `T.e`";
        let messages: Vec<(Severity, String, String)> = shown(&verified)
            .into_iter()
            .map(|(severity, message, label, _)| (severity, message, label))
            .collect();
        let not_checked = |id: &str| {
            let message = format!("`{id}` was not checked for whether it can apply");
            (Severity::Warning, message, unchecked.clone())
        };
        assert_eq!(
            messages,
            [
                (
                    Severity::Error,
                    "`A` and `B` conflict on `T.e`".to_string(),
                    answer.to_string()
                ),
                not_checked("C"),
                not_checked("D"),
            ]
        );
    }

    #[test]
    fn says_when_an_undecided_conflict_may_be_why_one_never_applies() {
        // `B` forbids the action that triggers `C`, and the solver cannot
        // decide whether `T.e`, the only event, has a conflict, which would
        // also keep `C`'s action from happening.
        let reqs = "requirement A { when e the T shall be On }\n\
                    requirement B { the T shall not x }\n\
                    requirement C { when x the T shall be Hot }";
        let spec = format!("subject T\n{reqs}");
        let verified = verify(&[ONTOLOGY, &spec], &[], 2, &mut counted(true)).unwrap();
        let never = "it should apply in some step that meets the others, from a state that \
                     meets every invariant; check its `while` states, trigger, and `where` \
                     components";
        let doubt = "wherever it was asked, the solver could not decide a conflict check whose \
                     conflict would also keep it from applying";
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`C` can never apply",
                never,
                &[doubt]
            )]
        );
        assert_eq!(verified.products[0].outcome, Outcome::Unknown);
    }

    #[test]
    fn names_a_const_value_only_when_every_product_starts_there() {
        // `R` reads `market`, so each product's conflict starts from its own
        // value of it, and the finding names neither.
        let reqs = "invariant I { the T shall be Cold }\n\
                    requirement A { while T is Off when e the T shall be On }\n\
                    requirement B { while T is Off when e the T shall be Off }\n\
                    requirement R { where T is EU when f the T shall x }";
        let listed = [
            product("eu", &[], &[("market", "EU")]),
            product("us", &[], &[("market", "US")]),
        ];
        let verified = run(reqs, &listed, &mut brute());
        assert_eq!(
            verified.findings[0].notes,
            [
                "from the state where T is Off and T is Cold",
                "in products `eu`, `us`"
            ]
        );
        // In one product, it starts from that product's value.
        let verified = run(reqs, &listed[..1], &mut brute());
        assert_eq!(
            verified.findings[0].notes,
            [
                "from the state where T is Off and T is Cold",
                "in product `eu`",
                "with `T.market` = EU"
            ]
        );
    }

    #[test]
    fn says_when_only_a_state_with_no_instances_meets_the_invariants() {
        let onto = "object Box { has items: Item[] }\nobject Item {\n  shade = Light | Dark\n}\n";
        let spec = "subject Item\n\
                    invariant X { the Item shall be Light }\n\
                    invariant Y { the Item shall be Dark }";
        let verified = verify(&[onto, spec], &[], 1, &mut brute()).unwrap();
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`X` and `Y` contradict",
                CONTRADICT,
                &[
                    "only a state with no instances meets them: none with some `Item` does",
                    "in every product"
                ]
            )]
        );
    }

    #[test]
    fn covers_the_instances_of_each_kind_up_to_the_bound() {
        let onto = "object Box { has items: Item[] }\nobject Item {\n  on poke()\n  x()\n}\n";
        let spec = "subject Item\nrequirement A { when poke the Item shall x }";
        let verified = verify(&[onto, spec], &[], 1, &mut brute()).unwrap();
        assert_eq!(shown(&verified), []);
        let one = [("Item".to_string(), 1)];
        assert_eq!(
            (&verified.slots[..], &verified.products[0].slots[..]),
            (&one[..], &one[..])
        );
        assert_eq!(
            summaries(&verified),
            [
                "the product with every component: no conflict, for runs of any length with \
                 up to 1 `Item` instances"
            ]
        );
    }

    #[test]
    fn notes_where_each_instance_sits() {
        let onto = "object Drive { has items: Folder[]\n has notes: Note[] }\n\
                    object Folder { has items: Folder[]\n on lock() }\n\
                    object Note { }\nobject Lone { has items: Lone[] }\n";
        let (spec, _) = entail_dsl::parse(onto);
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        let optional = crate::optional(&spec.definitions);
        let slots = crate::slots(&kinds, &optional, &BTreeSet::new(), 2).unwrap();
        let at = |owner: &str, list: &str| {
            Some(crate::Parent {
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
    fn shows_a_conflict_s_doubts() {
        let formal = crate::formalize(
            &entail_dsl::parse("requirement A { when e the T shall x }")
                .0
                .requirements[0],
            None,
            &crate::Kinds::default(),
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
