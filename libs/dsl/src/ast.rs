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
    /// The file's ontology definitions, in source order.
    pub definitions: Vec<Definition>,
    pub requirements: Vec<Requirement>,
}

/// An `import` line, which names an ontology module such as `hvac.sensors`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    /// The module name exactly as written.
    pub module: Text,
    pub span: Span,
}

/// A top-level ontology definition. Classes, actions, events, and features
/// share one namespace; state group names and values are scoped by owner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Definition {
    Class(Class),
    Action(Action),
    State(StateGroup),
    Event(Term),
    Feature(Term),
}

impl Definition {
    /// The name the definition adds to the namespace.
    pub fn name(&self) -> &Text {
        match self {
            Self::Class(class) => &class.name,
            Self::Action(action) => &action.name,
            Self::State(group) => &group.name,
            Self::Event(term) | Self::Feature(term) => &term.name,
        }
    }

    /// What the definition defines, as an author would say it.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Class(_) => "class",
            Self::Action(_) => "action",
            Self::State(_) => "state group",
            Self::Event(_) => "event",
            Self::Feature(_) => "feature",
        }
    }
}

/// `class A`, or `class A : B "doc"` with an optional superclass and note.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Class {
    pub name: Text,
    pub superclass: Option<Text>,
    /// The note, without its quotes.
    pub doc: Option<Text>,
    pub span: Span,
}

/// `action name`, or `action name(Object)` for an action that takes an
/// object of a class.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Action {
    pub name: Text,
    pub object: Option<Text>,
    pub span: Span,
}

/// `state Mode of Owner = A | B`: one dimension of the owner class, whose
/// values exclude each other. The system sets it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateGroup {
    pub name: Text,
    pub owner: Text,
    /// At least one value, in source order.
    pub values: Vec<Text>,
    pub span: Span,
}

/// A definition that is only a name: `event E` or `feature F`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Term {
    pub name: Text,
    pub span: Span,
}

/// A requirement or an invariant: optional conditions, in the order
/// `where`, `while`, then `when` or `if … then`, before `the System shall
/// not? response`, with attributes such as `#[note = "…"]` above it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Requirement {
    /// Whether it is written `invariant` rather than `requirement`.
    pub invariant: bool,
    pub id: Text,
    /// The features of its `where` clause, joined with `and`.
    pub features: Vec<Text>,
    /// The states of its `while` clause, joined with `and`.
    pub states: Vec<StateCondition>,
    /// Its `when` or `if … then` clause.
    pub trigger: Option<Trigger>,
    pub system: Text,
    /// Whether it says `shall not`: the response does not happen.
    pub negated: bool,
    pub response: Response,
    /// The unchecked note of its `#[note = "…"]` attribute, without its
    /// quotes, at the span of the quoted text.
    pub note: Option<Text>,
    /// Its `#[description = "…"]` attribute, like the note.
    pub description: Option<Text>,
    pub span: Span,
}

/// What the system shall do or be.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Response {
    /// `action Object?`: something that happens at a moment.
    Action { action: Text, object: Option<Text> },
    /// `be Value`: a state of the system that holds over time.
    State(Text),
}

/// `[the] Subject is Value`, in a `while` clause.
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
    /// The CLI shapes them in its JSON output, because they need a path.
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
