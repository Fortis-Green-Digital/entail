//! `entail verify`: the checks across requirements that need a solver.
//!
//! It runs on a project that `entail check` passes. It derives the tick,
//! leaves out requirements that need more ticks than `[verify] max_ticks`,
//! and then, for each product `[products]` lists, or for one product with
//! every feature when it lists none, looks for a conflict and for
//! requirements that can never apply. It then asks a realizability checker
//! whether a system that sees only the past can meet every requirement of
//! the product, those left out by the cap included. What it finds comes
//! back as [`Finding`]s at requirement IDs, which the caller prints.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Display;
use std::num::NonZeroU64;

use entail_check::Role;
use entail_dsl::{Definition, Diagnostic, Related, Requirement, Text};
use entail_verify::{
    Conflict, Fact, Formal, Group, Realizability, Realizer, Solver, Timing, Trace, Vacuity, Verdict,
};

use crate::config::Project;
use crate::load::File;

/// How bad a finding is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    /// A conflict, requirements no reactive system can meet, or a
    /// requirement that can never apply.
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
    /// More to say, such as a conflict's events.
    pub notes: Vec<String>,
}

/// What the conflict check found for one product.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// No conflict within the bound.
    Clear,
    /// A conflict, which a finding describes.
    Conflict,
    /// The solver found no conflict, and could not prove there is none.
    Unknown,
    /// It has no requirement to check, so nothing was asked.
    Empty,
}

/// What the realizability check found for one product.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reactive {
    /// A system that sees only the past can meet every requirement.
    Realizable,
    /// None can, as a finding describes, or as a conflict shows.
    Unrealizable,
    /// The checker could not decide.
    Unknown,
    /// It has no requirement to check, so nothing was asked.
    Empty,
}

/// One product checked.
#[derive(Debug, Clone)]
pub struct Checked {
    /// Its name in `[products]`, or `None` for the one with every feature.
    pub name: Option<String>,
    /// The features it ships.
    pub features: BTreeSet<String>,
    /// What its conflict check found.
    pub outcome: Outcome,
    /// What its realizability check found.
    pub reactive: Reactive,
}

/// Everything verification found.
#[derive(Debug, Clone)]
pub struct Verified {
    /// The tick in nanoseconds, or `None` when nothing sets one, because
    /// the project has no durations and no `event_gap`.
    pub tick: Option<u64>,
    /// How many ticks each check ran over.
    pub ticks: usize,
    /// The shortest time between two occurrences of one event that the
    /// checks assume, in nanoseconds: `event_gap`, or else two ticks.
    pub spacing: Option<u64>,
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

/// One requirement kept for verification.
struct Kept {
    /// The file it is in.
    file: usize,
    /// Its ID, where findings point.
    id: Text,
    /// It in FRET's form.
    formal: Formal,
    /// Whether it fits `[verify] max_ticks`, so the bounded checks have it.
    bounded: bool,
}

/// A conflict found: its witness, the requirements whose check could not
/// decide, and each product it is in.
type Found = (Trace, Vec<usize>, Vec<Option<String>>);

/// Verifies `files`, a project that `entail check` passes, with `project`
/// its settings, asking `solver` and `realizer`. Fails with a message when
/// either fails or gives an answer that the evaluator rejects.
pub fn verify<S: Solver, R: Realizer>(
    files: &[File],
    project: &Project,
    solver: &mut S,
    realizer: &mut R,
) -> Result<Verified, String>
where
    S::Error: Display,
    R::Error: Display,
{
    let mut definitions: Vec<Definition> = Vec::new();
    let mut requirements: Vec<(usize, Requirement)> = Vec::new();
    for (i, file) in files.iter().enumerate() {
        let (spec, _) = entail_dsl::parse(&file.text);
        match file.role {
            Some(Role::Ontology) => definitions.extend(spec.definitions),
            Some(Role::Spec) => requirements.extend(spec.requirements.into_iter().map(|r| (i, r))),
            None => {}
        }
    }
    let tick = entail_verify::tick(requirements.iter().map(|(_, r)| r), project.event_gap);
    // With no durations and no gap, every requirement means the same at
    // any tick, and needs only two.
    let length = tick.unwrap_or(NonZeroU64::MIN);
    let mut findings = Vec::new();
    let mut kept = Vec::new();
    for (file, requirement) in &requirements {
        // `entail check` flags every requirement this cannot formalize.
        let Some(formal) = entail_verify::formalize(requirement, length) else {
            continue;
        };
        let id = requirement.id.clone();
        let needs = formal.ticks();
        let bounded = needs <= project.max_ticks;
        kept.push(Kept {
            file: *file,
            id,
            formal,
            bounded,
        });
    }
    let bounded = kept.iter().filter(|k| k.bounded);
    let ticks = bounded.map(|k| k.formal.ticks()).max().unwrap_or(2);
    // Every kept requirement needs at most `max_ticks`, which fits.
    let ticks = usize::try_from(ticks).unwrap_or(usize::MAX);
    let formals: Vec<Formal> = kept.iter().map(|k| k.formal.clone()).collect();
    let groups = entail_verify::groups(&definitions, &formals);
    let products = products(project, &definitions);
    let fail = |error: S::Error| format!("cannot verify: {error}");
    let unrealized = |error: R::Error| format!("cannot check realizability: {error}");
    let disagree = |trace: &Trace| {
        let length = trace.ticks.len();
        format!(
            "the realizability checker's deadlock and entail's evaluator disagree on a run of \
             {length} ticks, which is a bug in entail or the checker"
        )
    };
    let mismatch = |trace: &Trace| {
        let length = trace.ticks.len();
        format!(
            "the solver's answer and entail's evaluator disagree on a run of {length} ticks, \
             which is a bug in entail or the solver"
        )
    };
    // Each conflicting set, by the indices of its requirements in `kept`,
    // with its witness, what stayed undecided, and the products it is in.
    let mut conflicts: BTreeMap<Vec<usize>, Found> = BTreeMap::new();
    // What each product's requirements, by their indices in `kept`, were
    // found to do, with the conflicting set when there is one. Products
    // with the same requirements share one check, because features that
    // no requirement names change nothing.
    let mut done: BTreeMap<Vec<usize>, (Outcome, Vec<usize>)> = BTreeMap::new();
    // Likewise for realizability, by every requirement a product has, with
    // each set no reactive system can meet, its deadlock, what stayed
    // undecided, and its products.
    let mut reacted: BTreeMap<Vec<usize>, (Reactive, Vec<usize>)> = BTreeMap::new();
    let mut stuck: BTreeMap<Vec<usize>, Found> = BTreeMap::new();
    // For each kept requirement, whether it applied in some product,
    // whether a product had it, whether a check could not decide, whether
    // a product found it can never apply there, whether one of those was
    // not proven free of conflict, and each product with a conflict that
    // had it, where whether it can apply is not asked.
    let mut applied = vec![false; kept.len()];
    let mut included = vec![false; kept.len()];
    let mut undecided = vec![false; kept.len()];
    let mut vacuous = vec![false; kept.len()];
    let mut doubtful = vec![false; kept.len()];
    let mut unasked: Vec<Vec<Option<String>>> = vec![Vec::new(); kept.len()];
    // For each kept requirement, whether Kind 2 decided a product's whole
    // set with it, whether it could not, and each product where it was
    // asked only to confirm a conflict without it.
    let mut realized = vec![false; kept.len()];
    let mut unsure = vec![false; kept.len()];
    let mut confirmed_only: Vec<Vec<Option<String>>> = vec![Vec::new(); kept.len()];
    // Each conflicting set Kind 2 was asked to confirm, once however many
    // products have it, with whether it decided.
    let mut confirmed: BTreeMap<Vec<usize>, bool> = BTreeMap::new();
    let mut checked = Vec::new();
    for (name, features) in products {
        let everyone: Vec<usize> = (0..kept.len())
            .filter(|&i| kept[i].formal.features.iter().all(|f| features.contains(f)))
            .collect();
        for &i in &everyone {
            included[i] = true;
        }
        let members: Vec<usize> = everyone
            .iter()
            .copied()
            .filter(|&i| kept[i].bounded)
            .collect();
        let (outcome, set) = 'bounded: {
            if members.is_empty() {
                break 'bounded (Outcome::Empty, Vec::new());
            }
            if let Some((outcome, set)) = done.get(&members) {
                if let Some(entry) = conflicts.get_mut(set) {
                    entry.2.push(name.clone());
                }
                break 'bounded (*outcome, set.clone());
            }
            let chosen: Vec<Formal> = members.iter().map(|&i| formals[i].clone()).collect();
            let found = entail_verify::conflict(&chosen, &groups, &features, ticks, solver)
                .map_err(fail)?;
            let (outcome, set) = match found {
                Conflict::None => (Outcome::Clear, Vec::new()),
                Conflict::Unknown => (Outcome::Unknown, Vec::new()),
                Conflict::Mismatch { trace } => return Err(mismatch(&trace)),
                Conflict::Found {
                    requirements,
                    undecided,
                    witness,
                } => {
                    let set: Vec<usize> = requirements.iter().map(|&i| members[i]).collect();
                    let undecided = undecided.iter().map(|&i| members[i]).collect();
                    let entry =
                        conflicts
                            .entry(set.clone())
                            .or_insert((witness, undecided, Vec::new()));
                    entry.2.push(name.clone());
                    (Outcome::Conflict, set)
                }
            };
            done.insert(members.clone(), (outcome, set.clone()));
            // A conflict can keep a requirement's trigger from ever firing
            // beside the others, so whether each can apply is asked only in a
            // product with none found.
            let asked = if outcome == Outcome::Conflict {
                for &i in &members {
                    unasked[i].push(name.clone());
                }
                &[]
            } else {
                members.as_slice()
            };
            for (position, &i) in asked.iter().enumerate() {
                // An `eventually` with no scope never applies, and has its own
                // warning below.
                if applied[i] || unscoped(&formals[i]) {
                    continue;
                }
                let others: Vec<Formal> = chosen
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != position)
                    .map(|(_, f)| f.clone())
                    .collect();
                let found =
                    entail_verify::vacuity(&formals[i], &others, &groups, &features, ticks, solver)
                        .map_err(fail)?;
                match found {
                    Vacuity::Applies { trace } => {
                        applied[i] = true;
                        // The trace meets every other requirement here, so
                        // when it meets this one too, each requirement that
                        // applies on it can apply beside the others.
                        if entail_verify::evaluate(&formals[i], &groups, &trace) == Verdict::Holds {
                            for &j in &members {
                                if entail_verify::applies(&formals[j], &trace) {
                                    applied[j] = true;
                                }
                            }
                        }
                    }
                    Vacuity::Vacuous => {
                        vacuous[i] = true;
                        doubtful[i] |= outcome == Outcome::Unknown;
                    }
                    Vacuity::Unknown => undecided[i] = true,
                    Vacuity::Mismatch { trace } => return Err(mismatch(&trace)),
                }
            }
            (outcome, set)
        };
        if outcome == Outcome::Conflict {
            for &i in everyone.iter().filter(|i| !set.contains(i)) {
                confirmed_only[i].push(name.clone());
            }
        }
        let reactive = if everyone.is_empty() {
            Reactive::Empty
        } else if let Some((reactive, set)) = reacted.get(&everyone) {
            if let Some(entry) = stuck.get_mut(set) {
                entry.2.push(name.clone());
            }
            *reactive
        } else if outcome == Outcome::Conflict {
            // A conflict for a system that sees every event in advance is
            // one for a system that reacts, so one question confirms it.
            let found = if confirmed.contains_key(&set) {
                None
            } else {
                let chosen: Vec<Formal> = set.iter().map(|&i| formals[i].clone()).collect();
                let found = entail_verify::confirm(&chosen, &groups, &features, realizer)
                    .map_err(unrealized)?;
                if let Realizability::Mismatch { trace } = &found {
                    return Err(disagree(trace));
                }
                confirmed.insert(set.clone(), found != Realizability::Unknown);
                Some(found)
            };
            if found == Some(Realizability::Realizable) {
                let ids: Vec<String> = set
                    .iter()
                    .map(|&i| format!("`{}`", kept[i].id.text))
                    .collect();
                return Err(format!(
                    "the realizability checker can meet {}, which conflict for a system \
                     that sees every event in advance, so entail or the checker has a bug",
                    ids.join(", ")
                ));
            }
            reacted.insert(everyone.clone(), (Reactive::Unrealizable, Vec::new()));
            Reactive::Unrealizable
        } else {
            let chosen: Vec<Formal> = everyone.iter().map(|&i| formals[i].clone()).collect();
            let found = entail_verify::realizable(&chosen, &groups, &features, realizer)
                .map_err(unrealized)?;
            let asked = &everyone;
            for &i in asked {
                let undecided = found == Realizability::Unknown;
                unsure[i] |= undecided;
                realized[i] |= !undecided;
            }
            let (reactive, stuck_set) = match found {
                Realizability::Mismatch { trace } => return Err(disagree(&trace)),
                Realizability::Realizable => (Reactive::Realizable, Vec::new()),
                Realizability::Unknown => (Reactive::Unknown, Vec::new()),
                Realizability::Unrealizable {
                    requirements,
                    undecided,
                    deadlock,
                } => {
                    let set: Vec<usize> = requirements.iter().map(|&i| asked[i]).collect();
                    let undecided = undecided.iter().map(|&i| asked[i]).collect();
                    let entry =
                        stuck
                            .entry(set.clone())
                            .or_insert((deadlock, undecided, Vec::new()));
                    entry.2.push(name.clone());
                    (Reactive::Unrealizable, set)
                }
            };
            reacted.insert(everyone.clone(), (reactive, stuck_set));
            reactive
        };
        checked.push(Checked {
            name,
            features,
            outcome,
            reactive,
        });
    }
    let length = tick.map(NonZeroU64::get);
    // A requirement in a conflict has its error already.
    let conflicting: BTreeSet<usize> = conflicts.keys().flatten().copied().collect();
    for (set, (witness, unsure, names)) in conflicts {
        let mut finding = conflict(&kept, &set, &witness, &unsure, &names, length);
        if confirmed.get(&set) == Some(&false) {
            finding.notes.push(
                "Kind 2 could not decide it within `--timeout`, so it was not cross-checked \
                 against a system that reacts to events as they come"
                    .to_string(),
            );
        }
        findings.push(finding);
    }
    // Sets a bounded check proved a system that sees every event in
    // advance can meet: each is in it, in a product where it found no
    // conflict.
    let foresight: BTreeSet<Vec<usize>> = reacted
        .iter()
        .filter(|(members, (_, set))| {
            let bounded: Vec<usize> = members
                .iter()
                .copied()
                .filter(|&i| kept[i].bounded)
                .collect();
            let clear = done
                .get(&bounded)
                .is_some_and(|(outcome, _)| *outcome == Outcome::Clear);
            clear && set.iter().all(|&i| kept[i].bounded)
        })
        .map(|(_, (_, set))| set.clone())
        .collect();
    for (set, (deadlock, unsure, names)) in stuck {
        let shown = Shown {
            groups: &groups,
            tick: length,
        };
        let mut finding = stuck_finding(&kept, &set, &deadlock, &unsure, &names, &shown);
        if foresight.contains(&set) {
            finding.notes.push(format!(
                "a system that knew every event in advance could meet them within {ticks} \
                 ticks, so they ask the system to act on what has not happened yet"
            ));
        }
        findings.push(finding);
    }
    for (i, k) in kept.iter().enumerate() {
        if !k.bounded {
            findings.push(left_out(
                k,
                tick,
                project.max_ticks,
                &Seen {
                    realized: realized[i],
                    unsure: unsure[i],
                    confirmed_only: &confirmed_only[i],
                },
            ));
            continue;
        }
        let finding = if unscoped(&k.formal) {
            let label = "an `eventually` with no `while` scope never falls due within a \
                         bounded run; give it a deadline, such as `within 1 s`";
            warning(
                k.file,
                &k.id,
                "cannot be checked within a bounded run",
                label.into(),
            )
        } else if !included[i] {
            let label = "list a product with all of its `where` features in `[products]`";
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
                "can never apply in a product without a conflict"
            } else {
                "was not checked for whether it can apply"
            };
            warning(k.file, &k.id, what, label)
        } else {
            let label = format!(
                "it should trigger in scope with time to respond in some run of {ticks} \
                 ticks that meets the others; check its `while` states, trigger, and \
                 `where` features"
            );
            let mut finding = warning(k.file, &k.id, "can never apply", label);
            finding.severity = Severity::Error;
            if doubtful[i] {
                finding.notes.push(
                    "no product with it was proven free of conflict, and a conflict among \
                     the others whenever it triggers would also keep it from applying"
                        .to_string(),
                );
            }
            finding
        };
        findings.push(finding);
    }
    findings.sort_by_key(|f| (f.file, f.diagnostic.span.start));
    let spacing = match project.event_gap {
        Some(gap) => Some(gap.get()),
        None => length.map(|t| t.saturating_mul(2)),
    };
    Ok(Verified {
        tick: length,
        ticks,
        spacing,
        products: checked,
        findings,
    })
}

/// What Kind 2 did with a requirement the bounded checks leave out.
struct Seen<'a> {
    /// It decided a product's whole set with it.
    realized: bool,
    /// It could not decide one.
    unsure: bool,
    /// The products where it only confirmed a conflict without it.
    confirmed_only: &'a [Option<String>],
}

/// The warning for `k`, a kept requirement that needs more ticks
/// than `max`, at `tick`: left out of the bounded checks when Kind 2 still
/// judged it, and otherwise left out of verification.
fn left_out(k: &Kept, tick: Option<NonZeroU64>, max: u64, seen: &Seen) -> Finding {
    let needs = k.formal.ticks();
    let at = tick.map_or(String::new(), |t| {
        let length = duration(t.get());
        format!(" at a {length} tick")
    });
    let mut finding = if seen.realized || seen.unsure {
        let label = format!(
            "it needs {needs} ticks{at}; raise `[verify] max_ticks` from {max} to include it"
        );
        warning(k.file, &k.id, "is left out of the bounded checks", label)
    } else {
        let label = format!(
            "it needs {needs} ticks{at}; raise `[verify] max_ticks` from {max} to check it"
        );
        warning(k.file, &k.id, "is left out of verification", label)
    };
    if seen.unsure {
        finding.notes.push(
            "Kind 2 could not decide whether a system that reacts to events as they come \
             can meet it beside the others in some product; a longer `--timeout` may let it"
                .to_string(),
        );
    }
    if !seen.confirmed_only.is_empty() {
        let names: Vec<String> = seen
            .confirmed_only
            .iter()
            .map(|name| match name {
                Some(name) => format!("`{name}`"),
                None => "the product with every feature".to_string(),
            })
            .collect();
        finding.notes.push(format!(
            "Kind 2 checked only the conflict in {}, which leaves it out; resolve it and \
             verify again",
            names.join(", ")
        ));
    }
    finding
}

/// The products to check, each with its name and features: those
/// `[products]` lists, or one with every feature the ontology defines.
fn products(
    project: &Project,
    definitions: &[Definition],
) -> Vec<(Option<String>, BTreeSet<String>)> {
    if project.products.is_empty() {
        let every = definitions.iter().filter_map(|d| match d {
            Definition::Feature(term) => Some(term.name.text.clone()),
            _ => None,
        });
        return Vec::from([(None, every.collect())]);
    }
    let listed = project.products.iter().map(|p| {
        let features = p.features.iter().map(|(f, _)| f.clone()).collect();
        (Some(p.name.clone()), features)
    });
    listed.collect()
}

/// The label for a requirement that `products` had but did not ask about,
/// because each had a conflict.
fn unchecked(products: &[Option<String>]) -> String {
    let names: Vec<String> = products
        .iter()
        .map(|name| match name {
            Some(name) => format!("`{name}`"),
            None => "the product with every feature".to_string(),
        })
        .collect();
    let names = names.join(", ");
    format!("it was not checked in {names}; resolve the conflict there and verify again")
}

/// Whether `formal` is an `eventually` with no scope, which never applies.
fn unscoped(formal: &Formal) -> bool {
    formal.timing == Timing::Eventually && formal.scope.is_empty()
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

/// The finding for the requirements at `set` in `kept`, which conflict
/// under `witness` in the products `names`, of which those at `unsure`
/// may not be needed. Times are shown as multiples of `tick`, if known.
fn conflict(
    kept: &[Kept],
    set: &[usize],
    witness: &Trace,
    unsure: &[usize],
    names: &[Option<String>],
    tick: Option<u64>,
) -> Finding {
    let ids: Vec<String> = set
        .iter()
        .map(|&i| format!("`{}`", kept[i].id.text))
        .collect();
    let first = &kept[set[0]];
    // `conflict` never names an empty set.
    let (rest, last) = ids.split_at(ids.len() - 1);
    let last = &last[0];
    let message = if rest.is_empty() {
        format!("{last} conflicts with itself")
    } else {
        let rest = rest.join(", ");
        format!("{rest} and {last} conflict")
    };
    let related = set[1..]
        .iter()
        .map(|&i| Related {
            source: kept[i].file,
            span: kept[i].id.span.clone(),
            label: "conflicts with it".to_string(),
        })
        .collect();
    let events = timeline(witness, tick, |fact| !matches!(fact, Fact::Action { .. }));
    let mut notes = Vec::from([format!("events: {events}")]);
    notes.push(where_found(kept, set, names));
    for &i in unsure {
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
            label: "change one of these, so that the system can meet them all whatever \
                    the events"
                .to_string(),
            span: first.id.span.clone(),
            related,
        },
        notes,
    }
}

/// Where the requirements at `set` in `kept` were found in the products
/// `names`: those products, or with none listed, the features it takes.
fn where_found(kept: &[Kept], set: &[usize], names: &[Option<String>]) -> String {
    let listed: Vec<String> = names.iter().flatten().map(|n| format!("`{n}`")).collect();
    if listed.is_empty() {
        let mut needed = BTreeSet::new();
        for &i in set {
            needed.extend(kept[i].formal.features.iter().cloned());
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

/// How to show the facts of a run: which groups are inputs, and the tick.
struct Shown<'a> {
    /// The groups, whose `input` ones the environment sets.
    groups: &'a [Group],
    /// The tick in nanoseconds, if known.
    tick: Option<u64>,
}

/// The finding for the requirements at `set` in `kept`, which no system
/// that sees only the past can meet in the products `names`: one can get
/// stuck as `deadlock` shows. Those at `unsure` may not be needed.
fn stuck_finding(
    kept: &[Kept],
    set: &[usize],
    deadlock: &Trace,
    unsure: &[usize],
    names: &[Option<String>],
    shown: &Shown,
) -> Finding {
    let ids: Vec<String> = set
        .iter()
        .map(|&i| format!("`{}`", kept[i].id.text))
        .collect();
    let first = &kept[set[0]];
    // `realizable` never names an empty set.
    let (rest, last) = ids.split_at(ids.len() - 1);
    let last = &last[0];
    let message = if rest.is_empty() {
        format!("{last} cannot be met by a system that reacts to events as they come")
    } else {
        let rest = rest.join(", ");
        format!(
            "{rest} and {last} cannot all be met by a system that reacts to events as they come"
        )
    };
    let related = set[1..]
        .iter()
        .map(|&i| Related {
            source: kept[i].file,
            span: kept[i].id.span.clone(),
            label: "conflicts with it".to_string(),
        })
        .collect();
    let input = |fact: &Fact| match fact {
        Fact::Event(_) => true,
        Fact::Action { .. } => false,
        Fact::State { subject, value } => shown
            .groups
            .iter()
            .any(|g| g.input && &g.subject == subject && g.values.contains(value)),
    };
    let events = timeline(deadlock, shown.tick, input);
    let mut before = deadlock.clone();
    before.ticks.pop();
    let chose = timeline(&before, shown.tick, |fact| !input(fact));
    let end = deadlock.ticks.len().saturating_sub(1);
    let end = at(end, shown.tick);
    let mut notes = Vec::from([
        format!("events: {events}"),
        if chose == "none" {
            format!("a system gets stuck at {end}")
        } else {
            format!("a system gets stuck at {end} after choosing {chose}")
        },
    ]);
    notes.push(where_found(kept, set, names));
    for &i in unsure {
        let id = &kept[i].id.text;
        notes.push(format!(
            "the realizability checker could not decide whether `{id}` is needed"
        ));
    }
    Finding {
        severity: Severity::Error,
        file: first.file,
        diagnostic: Diagnostic {
            message,
            label: "change one of these, so that a system can meet them all by reacting to \
                    each event when it comes"
                .to_string(),
            span: first.id.span.clone(),
            related,
        },
        notes,
    }
}

/// Tick `t` as a time when `tick` is known, else as `tick 3`.
fn at(t: usize, tick: Option<u64>) -> String {
    match tick {
        Some(tick) => duration((t as u64).saturating_mul(tick)),
        None => format!("tick {t}"),
    }
}

/// The facts of `trace` that `show` keeps, tick by tick, as `at 8 s:
/// ReadingArrives, Thermostat is Heating, Thermostat: log Reading`, with
/// ticks shown as times when `tick` is known.
fn timeline(trace: &Trace, tick: Option<u64>, show: impl Fn(&Fact) -> bool) -> String {
    let mut moments = Vec::new();
    for (t, facts) in trace.ticks.iter().enumerate() {
        let names: Vec<String> = facts
            .iter()
            .filter(|fact| show(fact))
            .map(|fact| match fact {
                Fact::Event(name) => name.clone(),
                Fact::State { subject, value } => format!("{subject} is {value}"),
                Fact::Action {
                    system,
                    action,
                    object,
                } => match object {
                    Some(object) => format!("{system}: {action} {object}"),
                    None => format!("{system}: {action}"),
                },
            })
            .collect();
        if names.is_empty() {
            continue;
        }
        let at = at(t, tick);
        let names = names.join(", ");
        moments.push(format!("at {at}: {names}"));
    }
    if moments.is_empty() {
        return "none".to_string();
    }
    moments.join("; ")
}

/// `nanos` as an author would write it, in the largest unit it is a whole
/// number of, down to nanoseconds, which a tick can be.
pub fn duration(nanos: u64) -> String {
    let units = [
        ("h", 3_600_000_000_000),
        ("min", 60_000_000_000),
        ("s", 1_000_000_000),
        ("ms", 1_000_000),
        ("µs", 1_000),
    ];
    let (unit, per) = units
        .into_iter()
        .find(|&(_, per)| nanos.is_multiple_of(per))
        .unwrap_or(("ns", 1));
    if nanos == 0 {
        return "0 s".to_string();
    }
    // Computed outside `format!`, so cargo-mutants can mutate it.
    let count = nanos / per;
    format!("{count} {unit}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Product;
    use entail_kind2::Kind2;
    use entail_verify::{Answer, Fact, Realization};
    use entail_z3::Z3;

    const ONTOLOGY: &str = "class T\nevent E\nevent F\naction x\naction y\n\
                            state Mode of T = On | Off\nfeature D\n\
                            input state Door of T = Open | Closed\n";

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
            file("a.spec.entail", format!("import t\n{reqs}"), Role::Spec),
        ])
    }

    /// Settings with `max_ticks`, `event_gap` in ms, and `products`.
    fn project(max_ticks: u64, gap_ms: Option<u64>, products: &[(&str, &[&str])]) -> Project {
        Project {
            specs: Vec::new(),
            ontology: Vec::new(),
            event_gap: gap_ms.and_then(|ms| NonZeroU64::new(ms * 1_000_000)),
            max_ticks,
            products: products
                .iter()
                .map(|(name, features)| Product {
                    name: name.to_string(),
                    features: features.iter().map(|f| (f.to_string(), 0..0)).collect(),
                })
                .collect(),
        }
    }

    fn run(reqs: &str, project: &Project) -> Verified {
        verify(
            &files(reqs),
            project,
            &mut Z3::on_path(),
            &mut Kind2::on_path(),
        )
        .unwrap()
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

    #[test]
    fn reports_each_kind_of_finding_per_product() {
        let reqs = "req A { where D when E the T shall x within 1 s }\n\
                    req B { the T shall not x }\n\
                    req C { while T is On the T shall y within 1 s }\n\
                    req F { the T shall be Off }\n\
                    req G { when E the T shall y }\n\
                    req H { when E the T shall y within 5 s }";
        let products: &[(&str, &[&str])] = &[("basic", &[]), ("with-d", &["D"])];
        let verified = run(reqs, &project(10, None, products));
        use Severity::{Error, Warning};
        assert_eq!(
            shown(&verified),
            [
                line(
                    Error,
                    "`A` and `B` conflict",
                    &["events: at 1 s: E", "in product `with-d`"]
                ),
                // `C` can never apply in `basic`, and `with-d` has it with
                // a conflict, where it was not asked.
                line(
                    Warning,
                    "`C` can never apply in a product without a conflict",
                    &[]
                ),
                line(Warning, "`G` cannot be checked within a bounded run", &[]),
                // Kind 2 judged `H` in `basic`, but only confirmed the
                // conflict in `with-d`.
                line(
                    Warning,
                    "`H` is left out of the bounded checks",
                    &[
                        "Kind 2 checked only the conflict in `with-d`, which leaves it out; \
                       resolve it and verify again"
                    ]
                ),
            ]
        );
        let labels: Vec<&str> = verified
            .findings
            .iter()
            .map(|f| f.diagnostic.label.as_str())
            .collect();
        assert_eq!(
            labels[1],
            "it was not checked in `with-d`; resolve the conflict there and verify again"
        );
        assert_eq!(
            labels[3],
            "it needs 12 ticks at a 1 s tick; raise `[verify] max_ticks` from 10 to include it"
        );
        // Each finding is at its requirement's ID, and a conflict points
        // at the others.
        let text = &files(reqs)[1].text;
        let at: Vec<&str> = verified
            .findings
            .iter()
            .map(|f| &text[f.diagnostic.span.clone()])
            .collect();
        assert_eq!(at, ["A", "C", "G", "H"]);
        let related = &verified.findings[0].diagnostic.related;
        assert_eq!((related.len(), &text[related[0].span.clone()]), (1, "B"));
        assert_eq!(related[0].source, 1);
        let outcomes: Vec<(Option<&str>, Outcome)> = verified
            .products
            .iter()
            .map(|p| (p.name.as_deref(), p.outcome))
            .collect();
        assert_eq!(
            outcomes,
            [
                (Some("basic"), Outcome::Clear),
                (Some("with-d"), Outcome::Conflict)
            ]
        );
        assert_eq!(
            verified.products[1].features,
            BTreeSet::from(["D".to_string()])
        );
        // 1 s is the tick, and the checks run over `within 1 s`'s 4 ticks.
        assert_eq!(
            (verified.tick, verified.ticks, verified.spacing),
            (Some(1_000_000_000), 4, Some(2_000_000_000))
        );
        assert!(verified.failed());
    }

    #[test]
    fn a_conflict_leaves_the_others_in_its_product_unjudged() {
        // `C` shares `A`'s event, which `A` and `B` together forbid, so
        // under them it could never apply. `Z` comes first and is in no
        // product, so the conflict's indices must be mapped past it.
        let reqs = "req Z { where D when E the T shall y within 1 s }\n\
                    req A { when E the T shall x within 1 s }\n\
                    req B { the T shall not x }\n\
                    req C { when E the T shall y within 1 s }";
        let verified = run(reqs, &project(256, None, &[("basic", &[])]));
        use Severity::{Error, Warning};
        assert_eq!(
            shown(&verified),
            [
                line(Warning, "`Z` is in no product", &[]),
                line(
                    Error,
                    "`A` and `B` conflict",
                    &["events: at 1 s: E", "in product `basic`"]
                ),
                line(Warning, "`C` was not checked for whether it can apply", &[]),
            ]
        );
        assert_eq!(
            verified.findings[2].diagnostic.label,
            "it was not checked in `basic`; resolve the conflict there and verify again"
        );
        let text = &files(reqs)[1].text;
        let conflict = &verified.findings[1].diagnostic;
        let related = &text[conflict.related[0].span.clone()];
        assert_eq!((&text[conflict.span.clone()], related), ("A", "B"));
        assert_eq!(
            conflict.label,
            "change one of these, so that the system can meet them all whatever the events"
        );
    }

    #[test]
    fn with_no_products_listed_names_the_features_a_conflict_needs() {
        let reqs = "req A { where D when E the T shall x within 1 s }\nreq B { the T shall not x }";
        let verified = run(reqs, &project(256, Some(5_000), &[]));
        let notes = &verified.findings[0].notes;
        assert_eq!(notes[1], "only in a product with `D`");
        let product = &verified.products[0];
        assert_eq!(
            (product.name.clone(), product.features.clone()),
            (None, BTreeSet::from(["D".to_string()]))
        );
        // The gap is what the checks assume.
        assert_eq!(verified.spacing, Some(5_000_000_000));
        // A conflict in every product says so, once for all of them.
        let reqs = "req A { when E the T shall x within 1 s }\nreq B { the T shall not x }";
        let verified = run(reqs, &project(256, None, &[]));
        assert_eq!(verified.findings[0].notes[1], "in every product");
        let products: &[(&str, &[&str])] = &[("basic", &[]), ("with-d", &["D"])];
        let verified = run(reqs, &project(256, None, products));
        assert_eq!(verified.findings.len(), 1);
        assert_eq!(
            verified.findings[0].notes[1],
            "in products `basic`, `with-d`"
        );
    }

    #[test]
    fn names_a_conflict_of_one_or_of_three() {
        // A reading may come every second, so each forbids answering the
        // one before in the only window left for it.
        let alone = "req A { when E the T shall x between 1 s and 2 s }";
        let verified = run(alone, &project(256, Some(1_000), &[]));
        assert_eq!(
            verified.findings[0].diagnostic.message,
            "`A` conflicts with itself"
        );
        assert!(verified.findings[0].diagnostic.related.is_empty());
        let three = "req A { the T shall be On }\n\
                     req B { while T is On the T shall x immediately }\n\
                     req C { the T shall not x }";
        let verified = run(three, &project(256, None, &[]));
        let messages: Vec<&str> = verified
            .findings
            .iter()
            .map(|f| f.diagnostic.message.as_str())
            .collect();
        assert_eq!(messages, ["`A`, `B` and `C` conflict"]);
        assert_eq!(verified.findings[0].diagnostic.related.len(), 2);
    }

    #[test]
    fn a_clean_project_passes_and_a_tick_needs_a_length() {
        // No durations and no gap: any tick, two ticks, no spacing.
        let verified = run(
            "req A { when E the T shall x immediately }",
            &project(256, None, &[]),
        );
        assert_eq!(
            (verified.tick, verified.ticks, verified.spacing),
            (None, 2, None)
        );
        assert!(verified.findings.is_empty());
        assert_eq!(verified.products[0].outcome, Outcome::Clear);
        assert!(!verified.failed());
        // One that needs exactly the cap is kept.
        let verified = run(
            "req A { when E the T shall x within 1 s }",
            &project(4, None, &[]),
        );
        assert!(verified.findings.is_empty());
        assert_eq!(verified.ticks, 4);
        // One that can never trigger beside the others is an error.
        let reqs = "req C { while T is On the T shall y within 1 s }\nreq F { the T shall be Off }";
        let verified = run(reqs, &project(256, None, &[]));
        assert_eq!(
            shown(&verified),
            [line(Severity::Error, "`C` can never apply", &[])]
        );
        assert_eq!(
            verified.findings[0].diagnostic.label,
            "it should trigger in scope with time to respond in some run of 4 ticks that \
             meets the others; check its `while` states, trigger, and `where` features"
        );
        assert!(verified.failed());
        assert!(verified.findings[0].notes.is_empty());
        // When the conflict check cannot decide, it is still asked, and a
        // conflict the solver missed could be why it never applies.
        let mut z3 = Counted(Z3::on_path(), 0, usize::MAX);
        let verified = verify(
            &files(reqs),
            &project(256, None, &[]),
            &mut Undecided(&mut z3),
            &mut Kind2::on_path(),
        )
        .unwrap();
        assert_eq!(verified.products[0].outcome, Outcome::Unknown);
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Error,
                "`C` can never apply",
                &[
                    "no product with it was proven free of conflict, and a conflict among the \
                   others whenever it triggers would also keep it from applying"
                ]
            )]
        );
        // With every requirement left out by the cap, nothing is asked.
        let mut z3 = counted();
        let reqs = "req A { when E the T shall x within 1 s }";
        let verified = verify(
            &files(reqs),
            &project(3, None, &[]),
            &mut z3,
            &mut Kind2::on_path(),
        )
        .unwrap();
        assert_eq!(
            shown(&verified),
            [line(
                Severity::Warning,
                "`A` is left out of the bounded checks",
                &[]
            )]
        );
        assert_eq!((verified.products[0].outcome, z3.1), (Outcome::Empty, 0));
        assert!(!verified.failed());
        // A requirement no listed product ships is only a warning.
        let reqs = "req A { where D when E the T shall x within 1 s }";
        let verified = run(reqs, &project(256, None, &[("basic", &[])]));
        assert_eq!(
            shown(&verified),
            [line(Severity::Warning, "`A` is in no product", &[])]
        );
        assert!(!verified.failed());
    }

    #[test]
    fn reports_what_only_a_system_with_foresight_could_meet() {
        // After `E` the system must be `On` on one of two ticks and `Off`
        // on the other, and an `F` on the second decides which, by the
        // door: no conflict for a system that sees it coming, but one that
        // reacts must guess.
        let reqs = "req R1 { when E the T shall be On within 1 s }\n\
                    req R2 { when E the T shall be Off within 1 s }\n\
                    req R3 { while T is Open when F the T shall be On immediately }\n\
                    req R4 { while T is Closed when F the T shall be Off immediately }";
        let products: &[(&str, &[&str])] = &[("a", &[]), ("b", &["D"])];
        let verified = run(reqs, &project(256, Some(2_000), products));
        let message = "`R1`, `R2`, `R3` and `R4` cannot all be met by a system that reacts to \
                       events as they come";
        assert_eq!(verified.findings.len(), 1);
        let (severity, shown_message, notes) = &shown(&verified)[0];
        assert_eq!(
            (*severity, shown_message.as_str()),
            (Severity::Error, message)
        );
        // The events are the environment's, the door included, and the
        // choices before the stuck tick the system's. Kind 2 may stop at any
        // of four deadlocks: the door at 0 s plays no part, and the door at
        // 1 s demands again the state the system chose at 0 s, so the other
        // one never comes.
        let mut stuck = Vec::new();
        for first in ["Open", "Closed"] {
            for (then, demanded) in [("Open", "On"), ("Closed", "Off")] {
                stuck.push([
                    format!("events: at 0 s: E, T is {first}; at 1 s: F, T is {then}"),
                    format!("a system gets stuck at 1 s after choosing at 0 s: T is {demanded}"),
                ]);
            }
        }
        assert!(stuck.iter().any(|pair| notes[..2] == pair[..]), "{notes:?}");
        assert_eq!(
            notes[2..],
            [
                "in products `a`, `b`",
                "a system that knew every event in advance could meet them within 4 ticks, so \
                 they ask the system to act on what has not happened yet"
            ]
        );
        let finding = &verified.findings[0].diagnostic;
        assert_eq!(finding.related.len(), 3);
        let text = &files(reqs)[1].text;
        assert_eq!(&text[finding.span.clone()], "R1");
        let outcomes: Vec<(Outcome, Reactive)> = verified
            .products
            .iter()
            .map(|p| (p.outcome, p.reactive))
            .collect();
        let stuck = (Outcome::Clear, Reactive::Unrealizable);
        assert_eq!(outcomes, [stuck, stuck]);
        assert!(verified.failed());
    }

    #[test]
    fn checks_realizability_of_what_the_cap_leaves_out() {
        // `A` needs 4 ticks, so the bounded checks see only `B`.
        let reqs = "req A { when E the T shall x within 1 s }\nreq B { the T shall not x }";
        let verified = run(reqs, &project(3, None, &[]));
        use Severity::{Error, Warning};
        let message =
            "`A` and `B` cannot all be met by a system that reacts to events as they come";
        let shown = shown(&verified);
        assert_eq!(
            shown
                .iter()
                .map(|(s, m, _)| (*s, m.as_str()))
                .collect::<Vec<_>>(),
            [
                (Error, message),
                (Warning, "`A` is left out of the bounded checks")
            ]
        );
        // The bounded check never saw `A`, so it proved nothing about
        // foresight.
        let notes = &shown[0].2;
        assert_eq!(notes.len(), 3, "{notes:?}");
        assert_eq!(notes[2], "in every product");
        let product = &verified.products[0];
        assert_eq!(
            (product.outcome, product.reactive),
            (Outcome::Clear, Reactive::Unrealizable)
        );
    }

    #[test]
    fn every_conflict_found_is_one_kind2_confirms() {
        // `verify` fails when Kind 2 can meet requirements that conflict
        // for a system with foresight, so random specs must all pass.
        let pool = [
            "when E the T shall x within 1 s",
            "the T shall not x",
            "when F the T shall x immediately",
            "while T is On the T shall x every 1 s",
            "when E the T shall be On for 1 s",
            "when F the T shall be Off immediately",
            "when E the T shall x between 1 s and 2 s",
            "while T is Open when F the T shall be On immediately",
            "when E the T shall x before F",
            "when E the T shall be On until F",
            "when F the T shall x after 1 s",
            "while T is Closed the T shall be Off",
        ];
        let mut seed: u64 = 3;
        let mut next = |n: usize| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) as usize % n
        };
        let mut conflicts = 0;
        for _ in 0..5 {
            let reqs: Vec<String> = (0..3)
                .map(|i| format!("req R{i} {{ {} }}", pool[next(pool.len())]))
                .collect();
            let reqs = reqs.join("\n");
            let verified = verify(
                &files(&reqs),
                &project(256, Some(1_000), &[]),
                &mut Z3::on_path(),
                &mut Kind2::on_path(),
            );
            let verified = verified.unwrap_or_else(|e| panic!("{reqs}: {e}"));
            conflicts += usize::from(verified.products[0].outcome == Outcome::Conflict);
        }
        // Enough of them conflict for the cross-check to mean something.
        assert!(conflicts >= 3, "{conflicts}");
    }

    #[test]
    fn says_what_kind2_did_with_what_the_cap_leaves_out() {
        // `C` needs 12 ticks. Kind 2 only confirms the conflict of `A` and
        // `B`, once, so nothing checks `C`.
        let reqs = "req A { when E the T shall x within 1 s }\nreq B { the T shall not x }\n\
                    req C { when E the T shall y within 5 s }";
        let products: &[(&str, &[&str])] = &[("a", &[]), ("b", &["D"])];
        let mut kind2 = Calls(Kind2::on_path(), 0);
        let verified = verify(
            &files(reqs),
            &project(4, None, products),
            &mut Z3::on_path(),
            &mut kind2,
        )
        .unwrap();
        assert_eq!(kind2.1, 1);
        let c = &verified.findings[1];
        assert_eq!(c.diagnostic.message, "`C` is left out of verification");
        assert_eq!(
            c.diagnostic.label,
            "it needs 12 ticks at a 1 s tick; raise `[verify] max_ticks` from 4 to check it"
        );
        assert_eq!(
            c.notes,
            [
                "Kind 2 checked only the conflict in `a`, `b`, which leaves it out; resolve it \
              and verify again"
            ]
        );
        // When Kind 2 cannot decide, the warning says so.
        let reqs = "req C { when E the T shall y within 5 s }";
        let mut unknown = Answers(Ok(Realization::Unknown));
        let verified = verify(
            &files(reqs),
            &project(4, Some(1_000), &[]),
            &mut Z3::on_path(),
            &mut unknown,
        )
        .unwrap();
        let c = &verified.findings[0];
        assert_eq!(
            c.diagnostic.message,
            "`C` is left out of the bounded checks"
        );
        assert_eq!(
            c.notes,
            [
                "Kind 2 could not decide whether a system that reacts to events as they come \
                 can meet it beside the others in some product; a longer `--timeout` may let it"
            ]
        );
        // And a requirement in no product says nothing of Kind 2.
        let reqs = "req C { where D when E the T shall y within 5 s }";
        let verified = verify(
            &files(reqs),
            &project(4, Some(1_000), &[("a", &[])]),
            &mut Z3::on_path(),
            &mut unknown,
        )
        .unwrap();
        let c = &verified.findings[0];
        assert_eq!(
            (c.diagnostic.message.as_str(), c.notes.len()),
            ("`C` is left out of verification", 0)
        );
    }

    #[test]
    fn notes_every_product_that_left_a_capped_requirement_unchecked() {
        // Kind 2 judges `C` in `a`, but in `b` it only confirms the
        // conflict of `A` and `B`, which leaves `C` out.
        let reqs = "req A { when E the T shall x within 1 s }\n\
                    req B { where D the T shall not x }\n\
                    req C { when E the T shall y within 5 s }";
        let products: &[(&str, &[&str])] = &[("a", &[]), ("b", &["D"])];
        let verified = run(reqs, &project(4, Some(2_000), products));
        let c = verified
            .findings
            .iter()
            .find(|f| f.diagnostic.message.starts_with("`C`"))
            .unwrap();
        assert_eq!(
            c.diagnostic.message,
            "`C` is left out of the bounded checks"
        );
        assert_eq!(
            c.notes,
            [
                "Kind 2 checked only the conflict in `b`, which leaves it out; resolve it and \
              verify again"
            ]
        );
    }

    #[test]
    fn confirms_a_conflict_once_whatever_the_products() {
        // `a` and `b` differ by `C`, but conflict through the same `A` and
        // `B`, so Kind 2 is asked about that set once.
        let reqs = "req A { when E the T shall x within 1 s }\n\
                    req B { the T shall not x }\n\
                    req C { where D when E the T shall y within 1 s }";
        let products: &[(&str, &[&str])] = &[("a", &[]), ("b", &["D"])];
        let mut kind2 = Calls(Kind2::on_path(), 0);
        let verified = verify(
            &files(reqs),
            &project(256, None, products),
            &mut Z3::on_path(),
            &mut kind2,
        )
        .unwrap();
        assert_eq!(kind2.1, 1);
        let reactive: Vec<Reactive> = verified.products.iter().map(|p| p.reactive).collect();
        assert_eq!(reactive, [Reactive::Unrealizable, Reactive::Unrealizable]);
        assert_eq!(verified.findings[0].notes[1], "in products `a`, `b`");
    }

    #[test]
    fn checks_kind2_s_answer_on_a_conflict_too() {
        let reqs = files("req A { when E the T shall x within 1 s }\nreq B { the T shall not x }");
        let project = project(256, None, &[]);
        let mut z3 = Z3::on_path();
        // Undecided: still not realizable, as the bounded conflict proves,
        // but the conflict says it was not cross-checked.
        let mut unknown = Answers(Ok(Realization::Unknown));
        let verified = verify(&reqs, &project, &mut z3, &mut unknown).unwrap();
        assert_eq!(verified.products[0].reactive, Reactive::Unrealizable);
        assert_eq!(
            verified.findings[0].notes.last().unwrap(),
            "Kind 2 could not decide it within `--timeout`, so it was not cross-checked against \
             a system that reacts to events as they come"
        );
        // Kind 2's own answer has no such note.
        let verified = run(
            "req A { when E the T shall x within 1 s }\nreq B { the T shall not x }",
            &project,
        );
        assert_eq!(verified.findings[0].notes.len(), 2);
        // A deadlock that breaks `B` before the stuck tick is a bug.
        let broken = Vec::from([
            ("e_E".to_string(), Vec::from([false, false])),
            ("a_T_x".to_string(), Vec::from([true, false])),
        ]);
        let mut wrong = Answers(Ok(Realization::Unrealizable { deadlock: broken }));
        let failed = verify(&reqs, &project, &mut z3, &mut wrong).unwrap_err();
        assert!(
            failed.starts_with("the realizability checker's deadlock and entail's evaluator"),
            "{failed}"
        );
    }

    /// Kind 2, counting the contracts it is given.
    struct Calls(Kind2, usize);

    impl Realizer for Calls {
        type Error = entail_kind2::Error;

        fn realize(&mut self, lustre: &str, node: &str) -> Result<Realization, Self::Error> {
            self.1 += 1;
            self.0.realize(lustre, node)
        }
    }

    /// A realizer that gives the same answer to every contract.
    struct Answers(Result<Realization, &'static str>);

    impl Realizer for Answers {
        type Error = &'static str;

        fn realize(&mut self, _: &str, _: &str) -> Result<Realization, &'static str> {
            self.0.clone()
        }
    }

    #[test]
    fn passes_on_what_the_realizer_cannot_do() {
        let clean = files("req A { when E the T shall x within 1 s }");
        let project = project(256, None, &[]);
        let mut z3 = Z3::on_path();
        let mut unknown = Answers(Ok(Realization::Unknown));
        let verified = verify(&clean, &project, &mut z3, &mut unknown).unwrap();
        assert_eq!(verified.products[0].reactive, Reactive::Unknown);
        assert!(verified.findings.is_empty() && !verified.failed());
        // Stuck at the first tick, with no choice made before it.
        let at_once = Vec::from([("e_E".to_string(), Vec::from([true]))]);
        let mut stuck = Answers(Ok(Realization::Unrealizable { deadlock: at_once }));
        let verified = verify(&clean, &project, &mut z3, &mut stuck).unwrap();
        assert_eq!(
            verified.findings[0].notes[..2],
            ["events: at 0 s: E", "a system gets stuck at 0 s"]
        );
        let failed = verify(&clean, &project, &mut z3, &mut Answers(Err("no kind2"))).unwrap_err();
        assert_eq!(failed, "cannot check realizability: no kind2");
        // A deadlock where `E` came and `x` never did breaks `A` before
        // the stuck tick.
        let broken = Vec::from([
            ("e_E".to_string(), Vec::from([true, false, false])),
            ("a_T_x".to_string(), Vec::from([false, false, false])),
        ]);
        let mut wrong = Answers(Ok(Realization::Unrealizable { deadlock: broken }));
        let failed = verify(&clean, &project, &mut z3, &mut wrong).unwrap_err();
        assert!(
            failed.starts_with("the realizability checker's deadlock and entail's evaluator"),
            "{failed}"
        );
        // A conflict for a system with foresight is one for any system.
        let conflict =
            files("req A { when E the T shall x within 1 s }\nreq B { the T shall not x }");
        let mut yes = Answers(Ok(Realization::Realizable));
        let failed = verify(&conflict, &project, &mut z3, &mut yes).unwrap_err();
        assert_eq!(
            failed,
            "the realizability checker can meet `A`, `B`, which conflict for a system that \
             sees every event in advance, so entail or the checker has a bug"
        );
    }

    /// A solver that gives the same answer to every script.
    struct Fixed(Result<Answer, &'static str>);

    impl Solver for Fixed {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            self.0.clone()
        }
    }

    /// z3, counting the scripts it is given, which answers `Unknown`
    /// once it has been given as many as the limit.
    struct Counted(Z3, usize, usize);

    impl Solver for Counted {
        type Error = entail_z3::Error;

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, Self::Error> {
            self.1 += 1;
            if self.1 > self.2 {
                return Ok(Answer::Unknown);
            }
            self.0.check(script, constants)
        }
    }

    /// A solver that cannot decide any query with a `forall`, the conflict
    /// checks, and passes every other to the one it wraps.
    struct Undecided<'a>(&'a mut Counted);

    impl Solver for Undecided<'_> {
        type Error = entail_z3::Error;

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, Self::Error> {
            if script.contains("(forall ") {
                return Ok(Answer::Unknown);
            }
            self.0.check(script, constants)
        }
    }

    /// z3 with no limit, counting the scripts it is given.
    fn counted() -> Counted {
        Counted(Z3::on_path(), 0, usize::MAX)
    }

    #[test]
    fn asks_whether_a_requirement_applies_only_while_it_matters() {
        let count = |reqs: &str, products: &[(&str, &[&str])]| {
            let mut z3 = counted();
            verify(
                &files(reqs),
                &project(256, None, products),
                &mut z3,
                &mut Kind2::on_path(),
            )
            .unwrap();
            z3.1
        };
        // An `eventually` with no scope is never asked about.
        let unscoped = "req G { when E the T shall y }";
        assert_eq!(count(unscoped, &[]), conflict_queries(unscoped, &["D"]));
        // The conflict check, and one query whether `A` can apply.
        let within = "req A { when E the T shall x within 1 s }";
        let alone = conflict_queries(within, &[]);
        assert_eq!(count(within, &[("basic", &[])]), alone + 1);
        // Products with the same requirements share their checks.
        assert_eq!(
            count(within, &[("basic", &[]), ("with-d", &["D"])]),
            alone + 1
        );
        // The run where `A` applies meets `B` and `C`, and `A` too, since
        // it says what `B` does, and both of them apply there, so one
        // query answers for all three.
        let three = "req A { when E the T shall x within 1 s }\n\
                     req B { when E the T shall x within 1 s }\n\
                     req C { when E the T shall y within 1 s }";
        assert_eq!(count(three, &[]), conflict_queries(three, &["D"]) + 1);
    }

    /// How many queries the conflict check alone asks of z3 for `reqs`, in
    /// a product with `features`.
    fn conflict_queries(reqs: &str, features: &[&str]) -> usize {
        let definitions = entail_dsl::parse(ONTOLOGY).0.definitions;
        let requirements = entail_dsl::parse(reqs).0.requirements;
        let tick = entail_verify::tick(&requirements, None).unwrap_or(NonZeroU64::MIN);
        let formals: Vec<Formal> = requirements
            .iter()
            .filter_map(|r| entail_verify::formalize(r, tick))
            .collect();
        let ticks = formals.iter().map(Formal::ticks).max().unwrap_or(2);
        let groups = entail_verify::groups(&definitions, &formals);
        let features = features.iter().map(|f| f.to_string()).collect();
        let mut z3 = counted();
        let ticks = usize::try_from(ticks).unwrap();
        entail_verify::conflict(&formals, &groups, &features, ticks, &mut z3).unwrap();
        z3.1
    }

    #[test]
    fn passes_on_what_the_solver_cannot_do() {
        let reqs = "req A { when E the T shall x within 1 s }";
        let files = files(reqs);
        let project = project(256, None, &[]);
        let verified = verify(
            &files,
            &project,
            &mut Fixed(Ok(Answer::Unknown)),
            &mut Kind2::on_path(),
        )
        .unwrap();
        // No conflict found is not a failure, and the requirement is still
        // asked about.
        assert_eq!(verified.products[0].outcome, Outcome::Unknown);
        assert_eq!(
            shown(&verified),
            [line(Severity::Warning, "`A` may never apply", &[])]
        );
        assert!(!verified.failed());
        // The conflict check takes its queries, and the next, whether `A`
        // can apply, is not decided: a warning, which does not fail.
        let limit = conflict_queries(reqs, &["D"]);
        let mut z3 = Counted(Z3::on_path(), 0, limit);
        let verified = verify(&files, &project, &mut z3, &mut Kind2::on_path()).unwrap();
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
        let failed = verify(
            &files,
            &project,
            &mut Fixed(Err("no z3")),
            &mut Kind2::on_path(),
        )
        .unwrap_err();
        assert_eq!(failed, "cannot verify: no z3");
        // A model that breaks the requirement it should meet.
        let wrong = verify(
            &files,
            &project,
            &mut Fixed(Ok(Answer::Sat(Vec::new()))),
            &mut Kind2::on_path(),
        )
        .unwrap_err();
        assert!(
            wrong.starts_with("the solver's answer and entail's evaluator disagree"),
            "{wrong}"
        );
    }

    #[test]
    fn shows_a_conflict_s_events_and_doubts() {
        let mut formal = entail_verify::formalize(
            &entail_dsl::parse("req A { when E the T shall x within 1 s }")
                .0
                .requirements[0],
            NonZeroU64::MIN,
        )
        .unwrap();
        formal.features.clear();
        let id = |name: &str| Text {
            text: name.to_string(),
            span: 0..1,
        };
        let kept = [
            Kept {
                file: 0,
                id: id("A"),
                formal: formal.clone(),
                bounded: true,
            },
            Kept {
                file: 1,
                id: id("B"),
                formal,
                bounded: true,
            },
        ];
        let mut witness = Trace {
            ticks: vec![BTreeSet::new(); 4],
            ..Trace::default()
        };
        witness.ticks[1].insert(Fact::Event("E".to_string()));
        witness.ticks[3].insert(Fact::State {
            subject: "T".to_string(),
            value: "On".to_string(),
        });
        witness.ticks[3].insert(Fact::Event("F".to_string()));
        witness.ticks[2].insert(Fact::Action {
            system: "T".to_string(),
            action: "x".to_string(),
            object: None,
        });
        let names = [Some("a".to_string())];
        let found = conflict(&kept, &[0, 1], &witness, &[1], &names, Some(500_000_000));
        assert_eq!(
            found.notes,
            [
                "events: at 500 ms: E; at 1500 ms: F, T is On",
                "in product `a`",
                "the solver could not decide whether `B` is needed",
            ]
        );
        assert_eq!((found.file, found.diagnostic.related[0].source), (0, 1));
        assert_eq!(
            timeline(&witness, None, |_| true),
            "at tick 1: E; at tick 2: T: x; at tick 3: F, T is On"
        );
        assert_eq!(timeline(&Trace::default(), None, |_| true), "none");
    }

    #[test]
    fn shows_a_duration_in_the_largest_unit_it_fills() {
        for (nanos, text) in [
            (7_200_000_000_000, "2 h"),
            (5_400_000_000_000, "90 min"),
            (61_000_000_000, "61 s"),
            (1_500_000_000, "1500 ms"),
            (2_000_000, "2 ms"),
            (500_000, "500 µs"),
            (1_001, "1001 ns"),
            (0, "0 s"),
        ] {
            assert_eq!(duration(nanos), text, "{nanos}");
        }
    }
}
