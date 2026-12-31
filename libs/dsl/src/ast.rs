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
    /// The file's `subject` lines, in source order. A spec file has one.
    pub subjects: Vec<Text>,
    /// The objects its `object Name` lines name, which have no block, in
    /// source order. Only a spec file names objects this way.
    pub named: Vec<Text>,
    /// The file's ontology definitions, in source order.
    pub definitions: Vec<Definition>,
    /// Its `enum Enum.Value = …` lines, in source order. They add values
    /// to an enum rather than names to the namespace.
    pub refinements: Vec<Refinement>,
    pub requirements: Vec<Requirement>,
}

/// An `import` line, which names an ontology module such as `hvac.sensors`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Import {
    /// The module name exactly as written.
    pub module: Text,
    pub span: Span,
}

/// A top-level ontology definition. Objects and enums share one namespace
/// across the project; properties are scoped by their object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Definition {
    Object(Object),
    Enum(Enum),
    Union(Union),
}

impl Definition {
    /// The name the definition adds to the namespace.
    pub fn name(&self) -> &Text {
        match self {
            Self::Object(object) => &object.name,
            Self::Enum(e) => &e.name,
            Self::Union(union) => &union.name,
        }
    }

    /// What the definition defines, as an author would say it.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Object(_) => "object",
            Self::Enum(_) => "enum",
            Self::Union(_) => "union",
        }
    }
}

/// `object Name { properties }`: one thing a spec talks about.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Object {
    pub name: Text,
    /// Its properties, in source order.
    pub properties: Vec<Property>,
    /// Its `#[description = "…"]` attribute, without the quotes.
    pub description: Option<Text>,
    pub span: Span,
}

/// `enum Name = A | B`: a named set of values that excludes each other.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Enum {
    pub name: Text,
    /// At least one value, in source order.
    pub values: Vec<Text>,
    pub description: Option<Text>,
    pub span: Span,
}

/// `union Name = A | B`: a choice between objects. Each instance of one
/// of them is an instance of the union, as a kind of a value is the value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Union {
    pub name: Text,
    /// At least one object, in source order.
    pub alternatives: Vec<Text>,
    pub description: Option<Text>,
    pub span: Span,
}

/// `enum Enum.Value = A | B`: kinds of one value of an enum. Each is a
/// value of the enum too, and the refined value stands for any of them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refinement {
    /// The enum, as written before the `.`.
    pub enumeration: Text,
    /// The value it refines.
    pub value: Text,
    /// At least one value, in source order.
    pub values: Vec<Text>,
    pub description: Option<Text>,
    pub span: Span,
}

/// One property in an object's block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Property {
    pub name: Text,
    pub kind: PropertyKind,
    /// Whether it is written `const`: a state group that a product, never
    /// a requirement, decides.
    pub constant: bool,
    pub description: Option<Text>,
    pub span: Span,
}

/// What a property is, which its shape and mark say.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PropertyKind {
    /// `name = A | B`: a state group with its own values.
    Values(Vec<Text>),
    /// `name: Enum`: a state group whose values are the enum's.
    Typed(Text),
    /// `has name: Object`, or `has name?: Object` when optional: a
    /// component the object has.
    Component { object: Text, optional: bool },
    /// `has name: Type[]`, a list that owns any number of instances of an
    /// object or a union's objects, which makes them kinds; or, without
    /// `has`, a reference list of instances owned elsewhere.
    List { element: Text, owning: bool },
    /// `name()` or `name(Enum)`: an action the object does, with a value
    /// of the enum when it takes one.
    Action(Option<Text>),
    /// `on name()`: an event the object receives.
    Event,
}

/// A requirement or an invariant: optional conditions, in the order
/// `where`, `while`, then `when` or `if … then`, before `the System shall
/// not? response`, with attributes such as `#[note = "…"]` above it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Requirement {
    /// Whether it is written `invariant` rather than `requirement`.
    pub invariant: bool,
    pub id: Text,
    /// The optional objects of its `where` clause, joined with `and`.
    pub components: Vec<Text>,
    /// The `const` states of its `where` clause, such as `Thermostat is
    /// EU`, joined with `and` among its components.
    pub configured: Vec<StateCondition>,
    /// The states of its `while` clause, joined with `and`.
    pub states: Vec<StateCondition>,
    /// Its `when` or `if … then` clause.
    pub trigger: Option<Trigger>,
    /// The object, union, or kind the response is about, as written.
    pub system: Text,
    /// How the response reaches instances of `system`, such as `each
    /// descendant … of the Folder`.
    pub reach: Reach,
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
    /// `action Value?`: something that happens at a moment.
    Action { action: Text, object: Option<Value> },
    /// `be Value`: a state of the system that holds over time.
    State(Value),
    /// `add Member to list` or `remove Member from list`: the member is in
    /// the system's reference list after the step, or is not.
    Member {
        add: bool,
        /// The `add` or `remove` keyword.
        verb: Span,
        member: Value,
        list: Text,
    },
}

/// A value a response names, such as `Reading` or `some Error`, or the
/// instance an action takes, such as `the Car`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Value {
    /// The quantifier before it, if any, with its span.
    pub quantifier: Option<(Quantifier, Span)>,
    /// The article before it, if any, with its span. `the` adds nothing,
    /// so only an instance takes it; `a` is also the quantifier, at the
    /// same span.
    pub article: Option<(Article, Span)>,
    pub name: Text,
}

impl Value {
    /// The quantifier's word as written: `a` or `an` when that stands for
    /// it.
    pub fn quantifier_word(&self) -> Option<&'static str> {
        written(&self.quantifier, &self.article)
    }
}

/// The word `quantifier` was written as, given the `article` beside it.
fn written(
    quantifier: &Option<(Quantifier, Span)>,
    article: &Option<(Article, Span)>,
) -> Option<&'static str> {
    match (quantifier, article) {
        (Some(_), Some((article @ (Article::A | Article::An), _))) => Some(article.word()),
        (quantifier, _) => quantifier.as_ref().map(|(q, _)| q.word()),
    }
}

/// A word before a name that reads as English.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Article {
    /// `the`, which means the same as the bare name.
    The,
    /// `a`, which the parser reads as the quantifier beside it: `some` in a
    /// `while` state and `shall be`, and `one` in a response's argument.
    A,
    /// `an`, the same as `a`.
    An,
}

impl Article {
    /// The word, as written.
    pub fn word(self) -> &'static str {
        match self {
            Self::The => "the",
            Self::A => "a",
            Self::An => "an",
        }
    }
}

/// How many of the kinds below a value a response needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Quantifier {
    /// `some`: at least one, which the system chooses.
    Some,
    /// `each`: every one.
    Each,
    /// `one`: exactly one.
    One,
}

impl Quantifier {
    /// The keyword, as written.
    pub fn word(self) -> &'static str {
        match self {
            Self::Some => "some",
            Self::Each => "each",
            Self::One => "one",
        }
    }
}

/// `[the] Subject is Value`, in a `while` clause, or `some File is
/// Dirty` with a reach before the subject; or, with `membership`, `the
/// User is in allowed of the Door`, whose value is the list's name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateCondition {
    pub subject: Text,
    /// How it reaches instances of `subject`.
    pub reach: Reach,
    pub value: Text,
    /// For `is in` or `is not in`, the object whose list it is.
    pub membership: Option<Membership>,
}

/// `is in list of Owner` or `is not in list of Owner`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Membership {
    /// Whether it says `is not in`.
    pub negated: bool,
    /// The object after `of`, whose reference list it is.
    pub of: Text,
}

/// How a reference reaches instances of the kind it names: with no
/// quantifier and no scope it names one object, or the bound instance of
/// a kind.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Reach {
    /// `each`, `some`, or `one`, with its span.
    pub quantifier: Option<(Quantifier, Span)>,
    /// A scope such as `child … of the Folder`.
    pub scope: Option<Scope>,
    /// The article before it, if any, with its span: `the`, or `a`, which
    /// in a `while` state is also the quantifier `some`, at the same span.
    pub article: Option<(Article, Span)>,
}

impl Reach {
    /// The quantifier's word as written, as [`Value::quantifier_word`].
    pub fn quantifier_word(&self) -> Option<&'static str> {
        written(&self.quantifier, &self.article)
    }

    /// The span of `a` or `an` when it stands for no quantifier, which
    /// only a response's subject allows it to parse as.
    pub fn bare_a(&self) -> Option<(Article, &Span)> {
        match (&self.quantifier, &self.article) {
            (None, Some((article @ (Article::A | Article::An), span))) => Some((*article, span)),
            _ => None,
        }
    }
}

/// `child … of the Folder` and the like: where the instances are, from
/// the instance or object after `of`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scope {
    pub relation: Relation,
    /// The span of the relation's word or list name.
    pub span: Span,
    /// The bound instance or the object it starts from.
    pub of: Text,
}

/// How a scope's instances sit relative to the one it starts from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Relation {
    /// `child`: in one of its lists.
    Child,
    /// `descendant`: in its lists, their lists, and so on.
    Descendant,
    /// `parent`: holding it in a list.
    Parent,
    /// `ancestor`: its parent, that one's parent, and so on.
    Ancestor,
    /// A list it has, by name, such as `archived`.
    List(Text),
}

impl Relation {
    /// The word as written, or the list's name.
    pub fn word(&self) -> &str {
        match self {
            Self::Child => "child",
            Self::Descendant => "descendant",
            Self::Parent => "parent",
            Self::Ancestor => "ancestor",
            Self::List(name) => &name.text,
        }
    }
}

/// The event a requirement responds to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Trigger {
    /// `when Event`: an event-driven requirement.
    When(EventName),
    /// `if Event then`: an unwanted-behaviour requirement.
    If(EventName),
}

impl Trigger {
    /// The event it names.
    pub fn event(&self) -> &EventName {
        match self {
            Self::When(event) | Self::If(event) => event,
        }
    }
}

/// `event`, the subject's own, or `Owner.event`, another object's; or an
/// action in the same step, as in `Dispatcher.send Car`, with its argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventName {
    pub owner: Option<Text>,
    pub name: Text,
    /// The argument after it: a kind, an object, or a value. Only an
    /// action that takes one has it.
    pub argument: Option<Text>,
    /// The article before the argument, if any, with its span.
    pub article: Option<(Article, Span)>,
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
