//! Verification of requirements against FRET's semantics.
//!
//! [`formalize`] turns a checked requirement into FRET's tuple of scope,
//! condition, timing, and response, with durations counted in ticks.
//! [`evaluate`] decides whether a recorded [`Trace`] satisfies it, following
//! the denotational semantics that Conrad et al. proved in PVS ("A
//! Compositional Proof Framework for FRETish Requirements", CPP 2022,
//! Definitions 4.5 to 4.9). Two choices come from FRET's generated
//! formulas instead: a scope that never opens holds vacuously, as the
//! paper's proof also has it, although Definition 4.9 as printed needs the
//! scope to open; and `persisted`, which the paper's scopes lack, looks
//! back only to tick 0, although FRET's manual says it cannot hold that
//! early. A third is entail's own: `eventually` is never due in a scope
//! interval still open at the trace's last tick, since a bounded trace is
//! only the start of a run, where the paper ends the interval with the
//! trace. It is the reference that encodings are tested against, so it
//! favours plain loops that read like the definitions over speed.
//!
//! A run keeps two assumptions, and [`evaluate`] reports a trace that
//! breaks one instead of judging it: no trigger or stop event occurs on two
//! adjacent ticks ([`Verdict::Burst`]), and each state group that
//! [`groups`] lists holds exactly one value at every tick
//! ([`Verdict::NotOneValue`]). [`tick`] derives the length of a tick from
//! the durations. [`Encoding`] unrolls requirements over a bounded number
//! of ticks into Boolean formulas and prints them as SMT-LIB for a solver;
//! its tests compute each formula on random traces and compare it with
//! [`evaluate`]. [`search`] asks a [`Solver`], the port an adapter
//! implements, for a trace that keeps both assumptions and breaks a
//! requirement, and confirms any it gets with [`evaluate`]. [`applies`]
//! says whether a trace tests a requirement rather than meeting it
//! vacuously, and [`vacuity`] asks the solver whether one can apply in a
//! run that meets the others, in one product. [`conflict`] asks whether
//! some environment, the events and input states, leaves the system no
//! way to meet every requirement of a product, and names the smallest
//! set of requirements that conflict. That system sees the whole
//! environment in advance; [`realizable`] asks a [`Realizer`] instead
//! whether one that sees only the past can meet them, in runs of any
//! length, about the Lustre [`contract`] that each requirement's monitor
//! goes into, and confirms any deadlock with [`evaluate`].
//!
//! The FRET mapping: a `while` clause is FRET's `in` scope over the
//! conjunction of its states, and `while S is X for d` is FRET's
//! `persisted(d, S is X)`; `when E` and `if E then` are FRET's regular
//! condition; `shall not` is FRET's `never`; and `where` features, which
//! FRET lacks, are constant for the whole trace. `every d` and `between lo
//! and hi` are entail's own, and so is `after d`, which only forbids the
//! response before `d`: FRET's `for d - 1` on the negated response.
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
mod lustre;
mod monitor;
mod realize;
mod smt;
mod solve;
mod tick;

pub use conflict::{Conflict, conflict};
pub use eval::{Trace, Verdict, applies, evaluate};
pub use formal::{Fact, Formal, Mode, Timing, formalize};
pub use groups::{Group, groups};
pub use lustre::{Contract, NODE, contract};
pub use realize::{Realizability, Realization, Realizer, confirm, realizable};
pub use smt::{Encoding, Term};
pub use solve::{Answer, Search, Solver, Vacuity, search, vacuity};
pub use tick::tick;
