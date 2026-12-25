//! The entail DSL: lexer, parser, and spanned AST.
//!
//! A file starts with `import` lines, then holds ontology definitions and
//! requirements. A requirement follows the EARS patterns: optional
//! `where`, `while`, and `when` or `if … then` clauses, in that order,
//! before `the System shall action Object?`, or `shall be State`, and an
//! optional quoted note. entail does not check timings, so a timing such
//! as `within 1 s` is an error that offers to keep it in the note:
//!
//! ```text
//! import devices
//!
//! class Thermostat : Device "Wall-mounted controller"
//! class Error
//! state Mode of Thermostat = Idle | Heating
//! event SensorFault
//! feature Display
//! action show(Error)
//!
//! req THERM-006 {
//!   where Display
//!   while the Thermostat is Heating
//!   when SensorFault
//!   the Thermostat shall show Error "within 1 s, on the display"
//! }
//! ```
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

mod ast;
mod lexer;
mod parser;

pub use ast::{
    Action, Class, Definition, Diagnostic, Import, Related, Requirement, Response, Span, Spec,
    StateCondition, StateGroup, Term, Text, Trigger,
};
pub use parser::parse;
