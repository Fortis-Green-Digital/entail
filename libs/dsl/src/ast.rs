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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Requirement {
    pub id: Text,
    pub system: Text,
    /// The response, without its quotes.
    pub response: Text,
    pub span: Span,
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
