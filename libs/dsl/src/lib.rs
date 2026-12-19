//! The entail DSL: lexer, parser, and spanned AST.
//!
//! A file starts with `import` lines, then holds requirements. The grammar
//! currently has one requirement form, the ubiquitous EARS requirement:
//!
//! ```text
//! import devices
//!
//! req THERM-001 {
//!   the Thermostat shall "log every reading"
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

pub use ast::{Diagnostic, Import, Related, Requirement, Span, Spec, Text};
pub use parser::parse;
