//! A requirement in the form the verifier reads, over one step.
//!
//! A step has a pre-state at tick 0, and at tick 1 the one event that
//! starts it, the system's actions, and the post-state. A requirement with
//! a trigger reads its `while` states in the pre-state and its response
//! after the event: a state in the post-state, an action during the step.
//! One without a trigger and with a state response is an invariant, which
//! holds in every state, pre and post. One without a trigger and with an
//! action must be a `shall not`, which reads its `while` states in the
//! pre-state.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use entail_dsl::{Requirement, Response, Trigger};

/// The tick of a step's pre-state.
pub(crate) const PRE: usize = 0;
/// The tick of a step's event, actions, and post-state.
pub(crate) const POST: usize = 1;

/// Something that is true at one tick of a step.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fact {
    /// The event that starts the step, at [`POST`].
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
    /// The features of its `where` clause. It applies only to a product
    /// that has all of them.
    pub features: Vec<String>,
    /// The [`Fact::State`]s of its `while` clause, which must all hold.
    pub scope: Vec<Fact>,
    /// The event of its `when` or `if` clause.
    pub trigger: Option<String>,
    /// Whether it says `shall not`.
    pub negated: bool,
    pub response: Fact,
}

impl Formal {
    /// Whether it holds in every state: it has no trigger and a state
    /// response.
    pub fn invariant(&self) -> bool {
        self.trigger.is_none() && matches!(self.response, Fact::State { .. })
    }
}

/// `requirement` as the verifier reads it, or `None` when `entail check`
/// would flag it: an action with no trigger that is not a `shall not`.
pub fn formalize(requirement: &Requirement) -> Option<Formal> {
    let scope = requirement.states.iter().map(|state| Fact::State {
        subject: state.subject.text.clone(),
        value: state.value.text.clone(),
    });
    let trigger = requirement.trigger.as_ref().map(|trigger| match trigger {
        Trigger::When(event) | Trigger::If(event) => event.text.clone(),
    });
    let system = requirement.system.text.clone();
    let response = match &requirement.response {
        Response::Action { action, object } => {
            if trigger.is_none() && !requirement.negated {
                return None;
            }
            Fact::Action {
                system,
                action: action.text.clone(),
                object: object.as_ref().map(|o| o.text.clone()),
            }
        }
        Response::State(value) => Fact::State {
            subject: system,
            value: value.text.clone(),
        },
    };
    Some(Formal {
        features: requirement
            .features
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
            "req A { where Display and Remote while T is On and D is Shut \
             when E the T shall log Reading }",
        );
        assert_eq!(
            f,
            Some(Formal {
                features: [s("Display"), s("Remote")].into(),
                scope: [state("T", "On"), state("D", "Shut")].into(),
                trigger: Some(s("E")),
                negated: false,
                response: Fact::Action {
                    system: s("T"),
                    action: s("log"),
                    object: Some(s("Reading")),
                },
            })
        );
        let f = formal("req A { if E then the T shall not be Off }").unwrap();
        assert_eq!(
            (f.trigger, f.negated, f.response),
            (Some(s("E")), true, state("T", "Off"))
        );
        let f = formal("req A { the T shall not x }").unwrap();
        assert_eq!((f.trigger, f.negated), (None, true));
        // `entail check` flags an action that nothing triggers.
        assert_eq!(formal("req A { the T shall x }"), None);
    }

    #[test]
    fn an_untriggered_state_is_an_invariant() {
        let invariant = |src: &str| formal(src).unwrap().invariant();
        assert!(invariant("req A { while T is On the T shall be Hot }"));
        assert!(invariant("req A { the T shall not be Hot }"));
        assert!(!invariant("req A { when E the T shall be Hot }"));
        assert!(!invariant("req A { the T shall not x }"));
    }

    #[test]
    fn lists_each_trigger_once() {
        let mut formals: Vec<Formal> = ["when F", "when E", "if F then", ""]
            .iter()
            .map(|when| formal(&alloc::format!("req A {{ {when} the T shall not x }}")).unwrap())
            .collect();
        assert_eq!(events(&formals), [s("E"), s("F")]);
        formals.clear();
        assert_eq!(events(&formals), Vec::<String>::new());
    }
}
