//! Verification of requirements, one step at a time.
//!
//! [`formalize`] turns a checked requirement into what the verifier reads
//! over one step: a pre-state, the one event that starts the step, the
//! system's actions, and a post-state. A requirement with a trigger reads
//! its `while` states in the pre-state and its response after the event;
//! one with no trigger and a state response is an invariant, which holds
//! in every state. Only leaf values happen: [`formalize`] reads a value
//! with kinds below it, as [`kinds`] finds them, as any of its leaves, so
//! the rest of the verifier sees leaves alone. A state keeps its value through a step unless a
//! triggered requirement that applies sets its group, as Event-B's frame
//! rule has it. [`evaluate`] decides whether a [`Trace`] of one step
//! satisfies a requirement, and [`moved`] whether it keeps that frame;
//! they are the reference the SMT [`Encoding`] is tested against, so they
//! favour plain code that reads like the rules over speed.
//!
//! A step keeps four assumptions, and [`evaluate`] reports one that
//! breaks any instead of judging it: at most one event starts it
//! ([`Verdict::TwoEvents`]); each state group that [`groups`] lists holds
//! exactly one value at each tick, for every present instance
//! ([`Verdict::NotOneValue`]); a kind's present instances hang from a
//! single object through present parents ([`Verdict::NotATree`]); and a
//! kind's event has one present receiver ([`Verdict::NoReceiver`]).
//! [`contradiction`] asks a [`Solver`], the port an adapter implements,
//! whether some state meets every invariant of a product, and
//! [`conflict`], for one event at a time, whether some such state leaves
//! the system no way to answer it. Together they prove a product's
//! requirements can be met in runs of any length, since any state that
//! meets the invariants can start one. [`applies`] says whether a step
//! tests a requirement rather than meeting it vacuously, and [`vacuity`]
//! asks the solver whether one can apply and hold beside the others.
//!
//! [`project::verify`] asks all of these for every product of a whole
//! project, as `entail verify` does, and says what it found at requirement
//! IDs.
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

mod conflict;
mod eval;
mod formal;
mod groups;
mod kinds;
mod moves;
pub mod project;
mod slots;
mod smt;
mod solve;

pub use conflict::{Conflict, Contradiction, conflict, contradiction};
/// How many leaves a [`Formal`]'s response needs.
pub use entail_dsl::Quantifier;
pub use eval::{Parent, Trace, Verdict, applies, evaluate, instance, moved};
pub use formal::{Fact, Formal, Of, Reach, Reaches, Relation, Scope, Trigger, events, formalize};
pub use groups::{Group, Optional, groups, optional, restrict, restrict_groups, ruled_out};
pub use kinds::{Kinds, kinds};
pub use moves::{Move, can_move};
pub use slots::{Slots, slots};
pub use smt::{Encoding, Term};
pub use solve::{Answer, Solver, Vacuity, vacuity};
