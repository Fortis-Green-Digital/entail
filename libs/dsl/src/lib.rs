//! The entail DSL: lexer, parser, and spanned AST.
//!
//! A file starts with `import` lines. An ontology file then defines
//! objects, which list their properties in a block, and enums of values,
//! whose values `enum Enum.Value = …` may refine into kinds. A
//! spec file names its `subject`, the other objects it reads, and holds
//! requirements and invariants. Each follows the EARS patterns: optional
//! `where`, `while`, and `when` or `if … then` clauses, in that order,
//! before `the Subject shall action Value?`, or `shall be Value`, where a
//! value with kinds below it takes `some`, `each`, or `one`. An
//! invariant holds in every state, so it has no trigger and a state
//! response. Attributes such as `#[note = "…"]` above an item hold its
//! unchecked text. entail does not check timings, so a timing such as
//! `within 1 s` is an error that offers to keep it in the note:
//!
//! ```text
//! // thermostat.onto.entail
//! enum Message = Reading | Error
//! enum Message.Error = SensorError | PowerError
//!
//! #[description = "Wall-mounted controller"]
//! object Thermostat {
//!   mode = Idle | Heating
//!   show(Message)
//!   on sensorFault()
//!   has display?: Display
//! }
//!
//! // thermostat.spec.entail
//! import thermostat
//! subject Thermostat
//! object Display
//!
//! #[note = "within 1 s, on the display"]
//! requirement THERM-006 {
//!   where Display
//!   while the Thermostat is Heating
//!   when sensorFault
//!   the Thermostat shall show some Error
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
    Article, Definition, Diagnostic, Enum, EventName, Import, Membership, Object, Property,
    PropertyKind, Quantifier, Reach, Refinement, Related, Relation, Requirement, Response, Scope,
    Span, Spec, StateCondition, Text, Trigger, Union, Value,
};
pub use parser::parse;
