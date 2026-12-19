//! The spanned syntax tree and the diagnostics the parser and checks report.

use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use serde::Serialize;

/// A byte range in the source text.
pub type Span = Range<usize>;

/// One parsed file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spec {
    /// The file's `import` lines, in source order.
    pub imports: Vec<Import>,
    pub requirements: Vec<Requirement>,
}

/// An `import` line, which names an ontology module such as `hvac.sensors`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    /// The module name exactly as written.
    pub module: Text,
    pub span: Span,
}

/// A requirement: optional conditions, in the order `where`, `while`, then
/// `when` or `if … then`, before `the System shall action Object? "note"?`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Requirement {
    pub id: Text,
    /// The features of its `where` clause, joined with `and`.
    pub features: Vec<Text>,
    /// The states of its `while` clause, joined with `and`.
    pub states: Vec<StateCondition>,
    /// Its `when` or `if … then` clause.
    pub trigger: Option<Trigger>,
    pub system: Text,
    pub action: Text,
    pub object: Option<Text>,
    /// The unchecked note after the response, without its quotes.
    pub note: Option<Text>,
    pub span: Span,
}

/// `[the] Subject is Value` in a `while` clause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateCondition {
    pub subject: Text,
    pub value: Text,
}

/// The event a requirement responds to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Trigger {
    /// `when Event`: an event-driven requirement.
    When(Text),
    /// `if Event then`: an unwanted-behaviour requirement.
    If(Text),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Text {
    pub text: String,
    pub span: Span,
}

/// A problem found in a spec, at a span in its source.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Diagnostic {
    pub message: String,
    /// What to show at the span, such as "expected `shall`".
    pub label: String,
    /// Byte offsets into the UTF-8 source, not character or UTF-16 offsets.
    pub span: Span,
    /// Other places that explain the problem, such as an earlier definition.
    /// The JSON output does not show them yet; projects will decide how.
    #[serde(skip)]
    pub related: Vec<Related>,
}

/// A place a [`Diagnostic`] points to besides its own span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Related {
    /// Which source the span is in: its index among the sources checked
    /// together. A single file is source 0.
    pub source: usize,
    pub span: Span,
    /// What to show at the span, such as "first used here".
    pub label: String,
}
