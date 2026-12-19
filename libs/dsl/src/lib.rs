//! The entail DSL: lexer, parser, and spanned AST.
//!
//! A file starts with `import` lines, then holds ontology definitions and
//! requirements. A requirement follows the EARS patterns: optional
//! `where`, `while`, and `when` or `if … then` clauses, in that order,
//! before `the System shall action Object?` and an optional quoted note:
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
//!   the Thermostat shall show Error "within 1 s"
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
    Action, Class, Definition, Diagnostic, Import, Related, Requirement, Span, Spec,
    StateCondition, StateGroup, Term, Text, Trigger,
};
pub use parser::parse;
