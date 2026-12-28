//! A requirement in the form the verifier reads, over one step.
//!
//! A step has a pre-state at tick 0, and at tick 1 the one event that
//! starts it, the system's actions, and the post-state. A requirement with
//! a trigger reads its `while` states in the pre-state and its response
//! after the event: a state in the post-state, an action during the step.
//! An `invariant` has no trigger and a state response, and holds in every
//! state, pre and post. A `requirement` without a trigger must be a
//! `shall not` action, which reads its `while` states in the pre-state.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::{Requirement, Response};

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
    /// The [`Fact::State`]s of its `while` clause, which must all hold.
    pub scope: Vec<Fact>,
    /// The event of its `when` or `if` clause, as `Owner.name`: a short
    /// trigger names an event of the system, which `entail check` holds
    /// to be the file's subject.
    pub trigger: Option<String>,
    /// Whether it says `shall not`.
    pub negated: bool,
    pub response: Fact,
}

impl Formal {
    /// Whether it holds in every state: it was written `invariant`, which
    /// [`formalize`] keeps only with no trigger and a state response.
    pub fn invariant(&self) -> bool {
        self.trigger.is_none() && matches!(self.response, Fact::State { .. })
    }
}

/// `requirement` as the verifier reads it, or `None` when `entail check`
/// would flag its shape: an invariant with a trigger or an action, or a
/// requirement with no trigger whose response is a state or an action that
/// is not a `shall not`.
pub fn formalize(requirement: &Requirement) -> Option<Formal> {
    let scope = requirement.states.iter().map(|state| Fact::State {
        subject: state.subject.text.clone(),
        value: state.value.text.clone(),
    });
    let system = requirement.system.text.clone();
    let trigger = requirement.trigger.as_ref().map(|trigger| {
        let event = trigger.event();
        let owner = event.owner.as_ref().map_or(&system, |o| &o.text);
        alloc::format!("{owner}.{}", event.name.text)
    });
    let state = matches!(requirement.response, Response::State(_));
    let fits = if requirement.invariant {
        trigger.is_none() && state
    } else {
        trigger.is_some() || (!state && requirement.negated)
    };
    if !fits {
        return None;
    }
    let response = match &requirement.response {
        Response::Action { action, object } => Fact::Action {
            system,
            action: action.text.clone(),
            object: object.as_ref().map(|o| o.text.clone()),
        },
        Response::State(value) => Fact::State {
            subject: system,
            value: value.text.clone(),
        },
    };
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

    /// `src`'s requirement as the verifier reads it, or `None`.
    fn formal(src: &str) -> Option<Formal> {
        let (spec, diagnostics) = entail_dsl::parse(src);
        assert_eq!(diagnostics, [], "{src}");
        formalize(&spec.requirements[0])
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
        let f = formal(
            "requirement A { where Display and Remote while T is On and D is Shut \
             when E the T shall log Reading }",
        );
        assert_eq!(
            f,
            Some(Formal {
                components: [s("Display"), s("Remote")].into(),
                scope: [state("T", "On"), state("D", "Shut")].into(),
                trigger: Some(s("T.E")),
                negated: false,
                response: Fact::Action {
                    system: s("T"),
                    action: s("log"),
                    object: Some(s("Reading")),
                },
            })
        );
        // A dotted trigger names its own object; a short one the system's.
        let f = formal("requirement A { if D.E then the T shall not be Off }").unwrap();
        assert_eq!(
            (f.trigger, f.negated, f.response),
            (Some(s("D.E")), true, state("T", "Off"))
        );
        let f = formal("requirement A { the T shall not x }").unwrap();
        assert_eq!((f.trigger, f.negated), (None, true));
        // `entail check` flags an action that nothing triggers.
        assert_eq!(formal("requirement A { the T shall x }"), None);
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
}
