//! The entail DSL: lexer, parser, and spanned AST.
//!
//! A file starts with `import` lines, then holds requirements. A requirement
//! follows the EARS patterns: optional `where`, `while`, and `when` or
//! `if … then` clauses, in that order, before `the System shall action
//! Object?` and an optional quoted note:
//!
//! ```text
//! import thermostat
//!
//! req THERM-006 {
//!   where Display
//!   while the Thermostat is Heating and Power is On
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
    Diagnostic, Import, Related, Requirement, Span, Spec, StateCondition, Text, Trigger,
};
pub use parser::parse;
