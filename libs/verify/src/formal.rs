//! A requirement in the form the verifier reads, over one step.
//!
//! A step has a pre-state at tick 0, and at tick 1 the one event that
//! starts it, the system's actions, and the post-state. A requirement with
//! a trigger reads its `while` states in the pre-state and its response
//! after the event: a state in the post-state, an action during the step.
//! An `invariant` has no trigger and a state response, and holds in every
//! state, pre and post. A `requirement` without a trigger must be a
//! `shall not` action, which reads its `while` states in the pre-state.
//!
//! Only leaf values happen, so [`formalize`] reads each value as the
//! leaves below it, which [`Kinds`] gives: `while T is Faulted` holds when
//! one of them does, and a response's quantifier says how many of its
//! leaves it needs.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::{Quantifier, Requirement, Response};

use crate::kinds::Kinds;

/// The tick of a step's pre-state.
pub(crate) const PRE: usize = 0;
/// The tick of a step's event, actions, and post-state.
pub(crate) const POST: usize = 1;

/// Something that is true at one tick of a step.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fact {
    /// The event that starts the step, at [`POST`], as `Owner.name`.
    Event(String),
    /// The system does the action during the step, at [`POST`], to the
    /// object if the action takes one.
    Action {
        system: String,
        action: String,
        object: Option<String>,
    },
    /// The subject is in this state at the tick.
    State { subject: String, value: String },
    /// The instance that receives the step's event, at [`POST`], when the
    /// event's object is a kind.
    Receives(String),
}

/// A requirement as the verifier reads it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Formal {
    /// The optional components it needs, which [`formalize`] takes from
    /// its `where` clause. It applies only to a product that has all of
    /// them; the CLI adds those its objects sit below, from [`optional`].
    ///
    /// [`optional`]: crate::optional
    pub components: Vec<String>,
    /// The `const` states of its `where` clause, then the states of its
    /// `while` clause, which must all hold, each as the [`Fact::State`]s
    /// of the leaves of the value it names: it holds when one of them does.
    pub scope: Vec<Vec<Fact>>,
    /// The event of its `when` or `if` clause, as `Owner.name`: a short
    /// trigger names an event of the system, which `entail check` holds
    /// to be the file's subject.
    pub trigger: Option<String>,
    /// Whether it says `shall not`: none of `response` happens or holds.
    pub negated: bool,
    /// The leaves of the value its response names, as facts of one kind:
    /// one action done with each leaf, or the subject in each state.
    pub response: Vec<Fact>,
    /// How many of `response` a response that is not a `shall not` needs:
    /// `some` at least one, `each` every one, `one` exactly one. A leaf
    /// with no quantifier counts as `some`.
    pub quantifier: Quantifier,
    /// How it reaches instances of kinds, which its facts name by kind.
    pub reach: Reaches,
}

/// How a requirement reaches the instances of kinds. A fact that names a
/// kind with no [`Reach`] names the instance the requirement binds, and
/// one that names a single object names that object.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Reaches {
    /// The kinds of the instance it binds, or none: one kind, or a
    /// union's. The trigger's receiver when it is of one of them, and
    /// otherwise each present instance in turn.
    pub bound: Vec<String>,
    /// For each entry of [`Formal::scope`], the instances it reads, or
    /// `None` for the bound instance or a single object. Missing entries
    /// are `None`.
    pub scope: Vec<Option<Reach>>,
    /// The instances the response is about, or `None`, as for the scope.
    pub response: Option<Reach>,
}

/// Instances of some kinds that a clause reads or a response sets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reach {
    /// The kinds it reaches: one, or a union's.
    pub kinds: Vec<String>,
    /// `each`, `some`, or `one`, or `None` for `the parent`, which names
    /// at most one.
    pub quantifier: Option<Quantifier>,
    /// Where they are, from one instance; `None` for every present one.
    pub scope: Option<Scope>,
}

/// Where a [`Reach`]'s instances are, from the instance it starts from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scope {
    pub relation: Relation,
    pub of: Of,
}

/// The instance a [`Scope`] starts from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Of {
    /// The instance the requirement binds.
    Bound,
    /// A single object, by name.
    Object(String),
}

/// How a [`Scope`]'s instances sit relative to the one it starts from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Relation {
    /// In one of its lists, or in the one named.
    Child(Option<String>),
    /// In its lists, their lists, and so on.
    Descendant,
    /// Holding it in a list.
    Parent,
    /// Its parent, that one's parent, and so on.
    Ancestor,
}

impl Formal {
    /// Whether it holds in every state: it was written `invariant`, which
    /// [`formalize`] keeps only with no trigger and a state response.
    pub fn invariant(&self) -> bool {
        self.trigger.is_none() && matches!(self.response.first(), Some(Fact::State { .. }))
    }
}

/// `requirement` as the verifier reads it, with each value as its leaves
/// in `kinds`, or `None` when `entail check` would flag its shape: an
/// invariant with a trigger or an action, or a requirement with no trigger
/// whose response is a state or an action that is not a `shall not`.
/// `subject` is its file's subject, which a short trigger names an event
/// of; with none, the requirement's own.
pub fn formalize(
    requirement: &Requirement,
    subject: Option<&str>,
    kinds: &Kinds,
) -> Option<Formal> {
    // A union stands for each of its objects, each with its own leaves.
    let states = |subject: &str, value: &str| -> Vec<Fact> {
        let mut facts = Vec::new();
        for object in kinds.objects(subject) {
            for value in kinds.state(&object, value) {
                facts.push(Fact::State {
                    subject: object.clone(),
                    value,
                });
            }
        }
        facts
    };
    // A `const` state of the `where` clause is read like a `while` state:
    // no requirement sets it, so it holds at both ticks alike.
    let conditions = requirement.configured.iter().chain(&requirement.states);
    let scope = conditions
        .clone()
        .map(|state| states(&state.subject.text, &state.value.text));
    let system = requirement.system.text.clone();
    let owner = requirement.trigger.as_ref().map(|trigger| {
        let event = trigger.event();
        match &event.owner {
            Some(owner) => owner.text.clone(),
            None => kinds.receiver(subject.unwrap_or(&system), &event.name.text),
        }
    });
    let trigger = requirement.trigger.as_ref().zip(owner.as_ref());
    let trigger = trigger.map(|(t, owner)| alloc::format!("{owner}.{}", t.event().name.text));
    // The instance it binds, as `entail check` reads it: its trigger's
    // receiver if that is a kind; or else the first bare kind or kind a
    // scope starts from, narrowed from a union to an object of it that a
    // later one names.
    let mut bound = Vec::new();
    let by_trigger = owner.filter(|owner| kinds.held(owner));
    if let Some(owner) = &by_trigger {
        bound = Vec::from([owner.clone()]);
    }
    let reaches = conditions
        .map(|c| (&c.subject.text, &c.reach))
        .chain([(&system, &requirement.reach)]);
    for (name, reach) in reaches.clone() {
        let of = reach.scope.as_ref().map(|scope| &scope.of.text);
        let bare = (reach.quantifier.is_none() && reach.scope.is_none()).then_some(name);
        let Some(name) = bare.or(of).filter(|name| kinds.held(name)) else {
            continue;
        };
        let objects = kinds.objects(name);
        let within = |inner: &[String], outer: &[String]| inner.iter().all(|o| outer.contains(o));
        let narrows = by_trigger.is_none() && within(&objects, &bound);
        if bound.is_empty() || narrows {
            bound = objects;
        }
    }
    let reach_of = |reach: &entail_dsl::Reach, name: &str| -> Option<Reach> {
        if reach.quantifier.is_none() && reach.scope.is_none() {
            return None;
        }
        let scope = reach.scope.as_ref().map(|scope| Scope {
            relation: match &scope.relation {
                entail_dsl::Relation::Child => Relation::Child(None),
                entail_dsl::Relation::List(list) => Relation::Child(Some(list.text.clone())),
                entail_dsl::Relation::Descendant => Relation::Descendant,
                entail_dsl::Relation::Parent => Relation::Parent,
                entail_dsl::Relation::Ancestor => Relation::Ancestor,
            },
            of: if kinds.held(&scope.of.text) {
                Of::Bound
            } else {
                Of::Object(scope.of.text.clone())
            },
        });
        Some(Reach {
            kinds: kinds.objects(name),
            quantifier: reach.quantifier.as_ref().map(|&(q, _)| q),
            scope,
        })
    };
    let mut reach = Reaches {
        bound,
        scope: Vec::new(),
        response: reach_of(&requirement.reach, &system),
    };
    for (name, written) in reaches {
        reach.scope.push(reach_of(written, name));
    }
    reach.scope.pop();
    let state = matches!(requirement.response, Response::State(_));
    let fits = if requirement.invariant {
        trigger.is_none() && state
    } else {
        trigger.is_some() || (!state && requirement.negated)
    };
    if !fits {
        return None;
    }
    let (response, value) = match &requirement.response {
        Response::Action { action, object } => {
            let mut facts = Vec::new();
            for actor in kinds.objects(&system) {
                let fact = |object| Fact::Action {
                    system: actor.clone(),
                    action: action.text.clone(),
                    object,
                };
                match object {
                    None => facts.push(fact(None)),
                    Some(value) => {
                        let leaves = kinds.argument(&actor, &action.text, &value.name.text);
                        facts.extend(leaves.into_iter().map(|leaf| fact(Some(leaf))));
                    }
                }
            }
            (facts, object.as_ref())
        }
        Response::State(value) => (states(&system, &value.name.text), Some(value)),
    };
    let quantifier = value.and_then(|v| v.quantifier.as_ref());
    Some(Formal {
        components: requirement
            .components
            .iter()
            .map(|f| f.text.clone())
            .collect(),
        scope: scope.collect(),
        trigger,
        negated: requirement.negated,
        response,
        quantifier: quantifier.map_or(Quantifier::Some, |&(q, _)| q),
        reach,
    })
}

/// The events that trigger any of `formals`, sorted, each once.
pub fn events(formals: &[Formal]) -> Vec<String> {
    let triggers = formals.iter().filter_map(|f| f.trigger.clone());
    let sorted: BTreeSet<String> = triggers.collect();
    sorted.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    /// `src`'s first requirement as the verifier reads it, with the kinds
    /// its definitions give, or `None`.
    fn formal(src: &str) -> Option<Formal> {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        let kinds = crate::kinds(&spec.definitions, &spec.refinements);
        formalize(
            &spec.requirements[0],
            spec.subjects.first().map(|s| s.text.as_str()),
            &kinds,
        )
    }

    fn s(text: &str) -> String {
        text.to_string()
    }

    fn state(subject: &str, value: &str) -> Fact {
        Fact::State {
            subject: s(subject),
            value: s(value),
        }
    }

    #[test]
    fn keeps_every_part() {
        assert_eq!(
            formal(
                "requirement A { where Display and T is EU while T is On \
                 when E the T shall log Reading }"
            )
            .map(|f| f.scope),
            Some(Vec::from([
                Vec::from([state("T", "EU")]),
                Vec::from([state("T", "On")])
            ]))
        );
        let f = formal(
            "requirement A { where Display and Remote while T is On and D is Shut \
             when E the T shall log Reading }",
        );
        assert_eq!(
            f,
            Some(Formal {
                components: [s("Display"), s("Remote")].into(),
                scope: [[state("T", "On")].into(), [state("D", "Shut")].into()].into(),
                trigger: Some(s("T.E")),
                negated: false,
                response: [Fact::Action {
                    system: s("T"),
                    action: s("log"),
                    object: Some(s("Reading")),
                }]
                .into(),
                quantifier: Quantifier::Some,
                reach: Reaches {
                    scope: Vec::from([None, None]),
                    ..Reaches::default()
                },
            })
        );
        // A dotted trigger names its own object; a short one the system's.
        let f = formal("requirement A { if D.E then the T shall not be Off }").unwrap();
        assert_eq!(
            (f.trigger, f.negated, f.response),
            (Some(s("D.E")), true, Vec::from([state("T", "Off")]))
        );
        let f = formal("requirement A { the T shall not x }").unwrap();
        assert_eq!((f.trigger, f.negated), (None, true));
        // `entail check` flags an action that nothing triggers.
        assert_eq!(formal("requirement A { the T shall x }"), None);
    }

    #[test]
    fn reads_each_value_as_the_leaves_below_it() {
        let ontology = "enum Health = Healthy | Faulted\n\
                        enum Health.Faulted = SensorFailed | PowerLost\n\
                        enum Message = Reading | Error\nenum Message.Error = Fault | Lost\n\
                        object T { health: Health\n mode = On | Off\n log(Message) }\n";
        let f = formal(&alloc::format!(
            "{ontology}requirement A {{ while T is Faulted and T is On \
             when e the T shall log each Error }}"
        ))
        .unwrap();
        let log = |value: &str| Fact::Action {
            system: s("T"),
            action: s("log"),
            object: Some(s(value)),
        };
        assert_eq!(
            f.scope,
            [
                Vec::from([state("T", "SensorFailed"), state("T", "PowerLost")]),
                Vec::from([state("T", "On")]),
            ]
        );
        assert_eq!(
            (f.response, f.quantifier),
            (Vec::from([log("Fault"), log("Lost")]), Quantifier::Each)
        );
        let f = formal(&alloc::format!(
            "{ontology}requirement A {{ when e the T shall be one Faulted }}"
        ))
        .unwrap();
        assert_eq!(
            (f.response, f.quantifier),
            (
                Vec::from([state("T", "SensorFailed"), state("T", "PowerLost")]),
                Quantifier::One
            )
        );
        // A bare value, as `shall not` takes it, counts as `some`.
        let f = formal(&alloc::format!(
            "{ontology}requirement A {{ when e the T shall not log Error }}"
        ))
        .unwrap();
        assert_eq!(
            (f.response, f.quantifier),
            (Vec::from([log("Fault"), log("Lost")]), Quantifier::Some)
        );
    }

    #[test]
    fn reads_the_keyword_and_skips_a_shape_check_flags() {
        let invariant = |src: &str| formal(src).map(|f| f.invariant());
        assert_eq!(
            invariant("invariant A { while T is On the T shall be Hot }"),
            Some(true)
        );
        assert_eq!(
            invariant("invariant A { the T shall not be Hot }"),
            Some(true)
        );
        assert_eq!(
            invariant("requirement A { when E the T shall be Hot }"),
            Some(false)
        );
        assert_eq!(
            invariant("requirement A { the T shall not x }"),
            Some(false)
        );
        // `entail check` flags each of these.
        assert_eq!(invariant("requirement A { the T shall not be Hot }"), None);
        assert_eq!(invariant("invariant A { when E the T shall be Hot }"), None);
        assert_eq!(invariant("invariant A { the T shall not x }"), None);
        assert_eq!(invariant("requirement A { the T shall x }"), None);
    }

    #[test]
    fn lists_each_trigger_once() {
        let mut formals: Vec<Formal> = ["when F", "when E", "if T.F then", ""]
            .iter()
            .map(|when| {
                formal(&alloc::format!(
                    "requirement A {{ {when} the T shall not x }}"
                ))
                .unwrap()
            })
            .collect();
        assert_eq!(events(&formals), [s("T.E"), s("T.F")]);
        formals.clear();
        assert_eq!(events(&formals), Vec::<String>::new());
    }

    #[test]
    fn reaches_instances_from_the_one_it_binds() {
        let ontology = "enum Access = W | R\nunion Item = Folder | File\n\
             object Drive { has items: Item[]\n access: Access\n on sync() }\n\
             object Folder { has items: Item[]\n access: Access\n on lock()\n x() }\n\
             object File { access: Access\n on edit()\n x() }\n";
        let reach = |src: &str| {
            let f = formal(&alloc::format!("{ontology}{src}")).unwrap();
            (f.trigger.unwrap_or_default(), f.reach)
        };
        let each = Some(Quantifier::Each);
        let within = |kinds: &[&str], quantifier, relation, of| {
            Some(Reach {
                kinds: kinds.iter().map(|k| s(k)).collect(),
                quantifier,
                scope: Some(Scope { relation, of }),
            })
        };
        // A kind's event binds its receiver, and a scope of the bound kind
        // starts from it.
        assert_eq!(
            reach(
                "requirement A { while some child Item of the Folder is W \
                 when Folder.lock each items File of the Folder shall be R }"
            ),
            (
                s("Folder.lock"),
                Reaches {
                    bound: Vec::from([s("Folder")]),
                    scope: Vec::from([within(
                        &["Folder", "File"],
                        Some(Quantifier::Some),
                        Relation::Child(None),
                        Of::Bound,
                    )]),
                    response: within(
                        &["File"],
                        each,
                        Relation::Child(Some(s("items"))),
                        Of::Bound
                    ),
                },
            )
        );
        // A single object's event binds the first kind a bare name or a
        // scope's `of` gives, and a scope from a single object starts there.
        assert_eq!(
            reach(
                "requirement A { while Drive is W and the parent Folder of File is R \
                 and each descendant File of Drive is W when Drive.sync the File shall x }"
            ),
            (
                s("Drive.sync"),
                Reaches {
                    bound: Vec::from([s("File")]),
                    scope: Vec::from([
                        None,
                        within(&["Folder"], None, Relation::Parent, Of::Bound),
                        within(
                            &["File"],
                            each,
                            Relation::Descendant,
                            Of::Object(s("Drive"))
                        ),
                    ]),
                    response: None,
                },
            )
        );
        // With no bare kind, the kind a scope starts from is bound.
        let (trigger, found) = reach("invariant A { each ancestor Folder of the File shall be W }");
        assert_eq!(
            (trigger.as_str(), found.bound),
            ("", Vec::from([s("File")]))
        );
        // A union stands for its objects, and a short trigger names an
        // event of the file's subject, the first of its objects that
        // receives it, whatever the requirement is about.
        let (trigger, found) = reach("requirement A { when edit the Item shall be R }");
        assert_eq!(
            (trigger.as_str(), found.bound),
            ("File.edit", Vec::from([s("File")]))
        );
        let (trigger, found) =
            reach("subject Item\nrequirement A { when edit each Folder shall be R }");
        assert_eq!(
            (trigger.as_str(), found.bound),
            ("File.edit", Vec::from([s("File")]))
        );
        // A union bound first narrows to an object of it named later,
        // unless the trigger bound it; a union named after an object
        // keeps the object.
        let (_, found) = reach("invariant A { while Item is W the Folder shall be R }");
        assert_eq!(found.bound, Vec::from([s("Folder")]));
        let (_, found) = reach("invariant A { while Folder is W the Item shall be R }");
        assert_eq!(found.bound, Vec::from([s("Folder")]));
        let (_, found) = reach("requirement A { when File.edit the Item shall be R }");
        assert_eq!(found.bound, Vec::from([s("File")]));
        let (_, found) = reach("invariant A { the Item shall be R }");
        assert_eq!(found.bound, Vec::from([s("Folder"), s("File")]));
        let (_, found) =
            reach("invariant A { while each child File of the Drive is W the Drive shall be R }");
        assert_eq!(found.bound, Vec::<String>::new());
        let f = formal(&alloc::format!(
            "{ontology}invariant A {{ the Item shall be R }}"
        ))
        .unwrap();
        assert_eq!(
            f.response,
            Vec::from([state("Folder", "R"), state("File", "R")])
        );
    }
}
