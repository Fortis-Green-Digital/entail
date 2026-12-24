//! A bounded SMT-LIB encoding of [`Formal`] requirements.
//!
//! An [`Encoding`] covers the first `ticks` ticks of a run. Each fact a
//! requirement names becomes one Boolean constant per tick, and each
//! feature one constant for the run. [`Encoding::holds`] builds the
//! formula that the run satisfies a requirement, as [`evaluate`] judges
//! it on traces where [`Encoding::quiet`] holds. [`Encoding::quiet`] is
//! the formula that the requirement's trigger and stop events keep the
//! quiet-tick assumption, which makes every occurrence an edge and keeps
//! the formulas small, and [`Encoding::exclusive`] the formula that each
//! state group holds exactly one value at every tick. Asserted together,
//! they make a solver search only the traces [`evaluate`] judges.
//! [`Encoding::smt_lib`] prints formulas
//! for a solver, and [`Encoding::value`] computes one on a trace, which is
//! how the tests compare the encoding with [`evaluate`].
//!
//! Formulas live in one arena of nodes, each referring only to nodes
//! before it, so they share subformulas and are evaluated and printed by
//! one loop each, with no recursion. Equal nodes are built once, and a
//! constant folds away as formulas are built: a fact fixed true or false
//! drops out of an `and` or `or`, or decides it, so pinning one side of a
//! run leaves only the formula over the other side. [`Encoding::smt_lib`]
//! prints only what its assertions reach. Before folding, their size
//! grows with the ticks times the longest duration, because `within`,
//! `for`, `after`, `every`, and a held `while` state each build a window
//! of `d` ticks at every tick: 1000 ticks of `for 600` inside
//! `while … for 600` take over a million nodes. [`Encoding::exclusive`]
//! adds a pair of nodes per two values of a group at every tick, which is
//! small for groups of a few values.
//!
//! [`evaluate`]: crate::evaluate

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write;

use crate::eval::Trace;
use crate::formal::{Fact, Formal, Timing};
use crate::groups::Group;

/// A formula in an [`Encoding`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Term(usize);

/// A Boolean constant of the encoding.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    /// The fact is true at the tick.
    At(Fact, usize),
    /// The product has the feature.
    Feature(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    Atom(Atom),
    Not(usize),
    /// True when it has no parts.
    And(Vec<usize>),
    /// False when it has no parts.
    Or(Vec<usize>),
}

/// The node every encoding starts with, which is always true.
const TRUE: usize = 0;
/// The node after it, which is always false.
const FALSE: usize = 1;

/// Formulas about the first `ticks` ticks of a run.
#[derive(Debug, Clone)]
pub struct Encoding {
    ticks: usize,
    nodes: Vec<Node>,
    /// Where each node is, so that an equal one is never built twice.
    shared: BTreeMap<Node, usize>,
    /// The features of the one product the run is of, if fixed: each
    /// feature is then a constant rather than the solver's choice.
    product: Option<BTreeSet<String>>,
    /// One side's facts, fixed to known values for the formulas built
    /// while it is set.
    pin: Option<Pin>,
    /// The side whose facts [`Encoding::smt_lib`] binds by `forall`
    /// rather than declares, if any.
    bound: Option<Bound>,
}

/// Who decides a fact: the environment raises events and sets input
/// states, and the system does actions and sets every other state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Side {
    Environment,
    System,
}

/// The side of `fact`, given each input state as `(subject, value)`.
pub(crate) fn side(fact: &Fact, inputs: &BTreeSet<(String, String)>) -> Side {
    match fact {
        Fact::Event(_) => Side::Environment,
        Fact::State { subject, value } if inputs.contains(&(subject.clone(), value.clone())) => {
            Side::Environment
        }
        _ => Side::System,
    }
}

/// One side of a run bound by `forall`: a script then says that values of
/// the other side's facts exist such that each assertion holds for every
/// value of this side's.
#[derive(Debug, Clone)]
pub(crate) struct Bound {
    pub side: Side,
    /// Each input state, as `(subject, value)`.
    pub inputs: BTreeSet<(String, String)>,
}

/// One side of a run fixed to known values: each of its facts is true at
/// the ticks `truths` lists and false at every other.
#[derive(Debug, Clone)]
pub(crate) struct Pin {
    pub side: Side,
    /// Each input state, as `(subject, value)`.
    pub inputs: BTreeSet<(String, String)>,
    pub truths: BTreeSet<(Fact, usize)>,
}

impl Encoding {
    /// An encoding of runs `ticks` ticks long.
    pub fn over(ticks: usize) -> Self {
        Encoding {
            ticks,
            nodes: Vec::from([Node::And(Vec::new()), Node::Or(Vec::new())]),
            shared: BTreeMap::new(),
            product: None,
            pin: None,
            bound: None,
        }
    }

    /// Makes every feature, in formulas built from now on, true exactly
    /// when `features` has it.
    pub(crate) fn fix_features(&mut self, features: &BTreeSet<String>) {
        self.product = Some(features.clone());
    }

    /// Fixes one side's facts, in formulas built from now on, or with
    /// `None` makes them the solver's choice again.
    pub(crate) fn pin(&mut self, pin: Option<Pin>) {
        self.pin = pin;
    }

    /// Binds one side's facts by `forall` in the scripts printed from now
    /// on, or with `None` declares every fact again.
    pub(crate) fn bind(&mut self, bound: Option<Bound>) {
        self.bound = bound;
    }

    /// Whether `atom` is a fact of the bound side.
    fn is_bound(&self, atom: &Atom) -> bool {
        match (&self.bound, atom) {
            (Some(bound), Atom::At(fact, _)) => side(fact, &bound.inputs) == bound.side,
            _ => false,
        }
    }

    /// The encoding's free constants, in order: every atom not bound.
    fn free(&self) -> impl Iterator<Item = &Atom> {
        let atoms = self.nodes.iter().filter_map(|node| match node {
            Node::Atom(atom) => Some(atom),
            _ => None,
        });
        atoms.filter(|atom| !self.is_bound(atom))
    }

    /// The conjunction of `terms`.
    pub(crate) fn all(&mut self, terms: &[Term]) -> Term {
        Term(self.and(terms.iter().map(|term| term.0).collect()))
    }

    /// The value `atom` is fixed to, if it is.
    fn fixed(&self, atom: &Atom) -> Option<bool> {
        match atom {
            Atom::Feature(name) => self.product.as_ref().map(|p| p.contains(name)),
            Atom::At(fact, t) => {
                let pin = self.pin.as_ref()?;
                let fixed = side(fact, &pin.inputs) == pin.side;
                fixed.then(|| pin.truths.contains(&(fact.clone(), *t)))
            }
        }
    }

    /// The node equal to `node`, built if there is none yet.
    fn share(&mut self, node: Node) -> usize {
        if let Some(&id) = self.shared.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.shared.insert(node, id);
        id
    }

    fn atom(&mut self, atom: Atom) -> usize {
        // A fixed fact is a constant, never a declared one, so the solver
        // cannot choose it.
        match self.fixed(&atom) {
            Some(true) => TRUE,
            Some(false) => FALSE,
            None => self.share(Node::Atom(atom)),
        }
    }

    fn at(&mut self, fact: &Fact, t: usize) -> usize {
        self.atom(Atom::At(fact.clone(), t))
    }

    /// The conjunction of `parts`: false if one is, and otherwise of the
    /// others than true, each once, or the one part left itself.
    fn and(&mut self, parts: Vec<usize>) -> usize {
        let mut parts: Vec<usize> = parts.into_iter().filter(|&p| p != TRUE).collect();
        parts.sort_unstable();
        parts.dedup();
        // Sorted, so `FALSE` comes first if it is there at all.
        if parts.first() == Some(&FALSE) {
            return FALSE;
        }
        match parts[..] {
            [] => TRUE,
            [part] => part,
            _ => self.share(Node::And(parts)),
        }
    }

    /// The disjunction of `parts`: true if one is, and otherwise of the
    /// others than false, each once, or the one part left itself.
    fn or(&mut self, parts: Vec<usize>) -> usize {
        let mut parts: Vec<usize> = parts.into_iter().filter(|&p| p != FALSE).collect();
        parts.sort_unstable();
        parts.dedup();
        if parts.first() == Some(&TRUE) {
            return TRUE;
        }
        match parts[..] {
            [] => FALSE,
            [part] => part,
            _ => self.share(Node::Or(parts)),
        }
    }

    /// The negation of `part`, with a constant or a negation undone.
    fn negate(&mut self, part: usize) -> usize {
        match (part, &self.nodes[part]) {
            (TRUE, _) => FALSE,
            (FALSE, _) => TRUE,
            (_, &Node::Not(inner)) => inner,
            _ => self.share(Node::Not(part)),
        }
    }

    /// `if → then`.
    fn implies(&mut self, condition: usize, then: usize) -> usize {
        let not = self.negate(condition);
        self.or(Vec::from([not, then]))
    }

    /// The negation of `term`.
    pub fn not(&mut self, term: Term) -> Term {
        Term(self.negate(term.0))
    }

    /// That `event` never occurs at two adjacent ticks.
    fn apart(&mut self, event: &str) -> usize {
        let fact = Fact::Event(String::from(event));
        let mut parts = Vec::new();
        for t in 1..self.ticks {
            let pair = Vec::from([self.at(&fact, t - 1), self.at(&fact, t)]);
            let both = self.and(pair);
            parts.push(self.negate(both));
        }
        self.and(parts)
    }

    /// That `formal`'s trigger and stop events never occur at two
    /// adjacent ticks: the traces [`crate::evaluate`] judges rather than
    /// calling a burst.
    pub fn quiet(&mut self, formal: &Formal) -> Term {
        let stop = match &formal.timing {
            Timing::Before(event) | Timing::Until(event) => Some(event),
            _ => None,
        };
        let parts = formal
            .trigger
            .iter()
            .chain(stop)
            .map(|event| self.apart(event))
            .collect();
        Term(self.and(parts))
    }

    /// That at every tick each of `groups` holds exactly one of its values
    /// for its subject: the traces [`crate::evaluate`] judges rather than
    /// calling [`crate::Verdict::NotOneValue`]. A value listed twice in one
    /// group makes this false on every run, so pass groups from
    /// [`crate::groups`], which lists each value once.
    pub fn exclusive(&mut self, groups: &[Group]) -> Term {
        let mut parts = Vec::new();
        for group in groups {
            for t in 0..self.ticks {
                let values: Vec<usize> = group
                    .values
                    .iter()
                    .map(|value| {
                        let fact = Fact::State {
                            subject: group.subject.clone(),
                            value: value.clone(),
                        };
                        self.at(&fact, t)
                    })
                    .collect();
                parts.push(self.or(values.clone()));
                for (i, &a) in values.iter().enumerate() {
                    for &b in &values[i + 1..] {
                        let both = self.and(Vec::from([a, b]));
                        parts.push(self.negate(both));
                    }
                }
            }
        }
        Term(self.and(parts))
    }

    /// That the run satisfies `formal`, as [`crate::evaluate`] judges a
    /// trace with no burst and one value of each state group. It means
    /// nothing on a trace with a burst, since it counts every occurrence of
    /// an event in the scope as an edge, so assert [`Encoding::quiet`] with
    /// it, and [`Encoding::exclusive`] so the solver cannot give a subject
    /// two values at once.
    pub fn holds(&mut self, formal: &Formal) -> Term {
        let body = Unrolled::encode(self, formal);
        let features = formal
            .features
            .iter()
            .map(|f| self.atom(Atom::Feature(f.clone())))
            .collect();
        let features = self.and(features);
        Term(self.implies(features, body))
    }

    /// That `formal` applies on the run, as [`crate::applies`] judges a
    /// trace that keeps [`Encoding::quiet`]: its features are on, and some
    /// trigger in its scope has its whole obligation inside the scope
    /// interval and the encoding.
    pub fn applies(&mut self, formal: &Formal) -> Term {
        let open = scope(self, formal);
        let mut r = Unrolled {
            encoding: self,
            formal,
            open,
        };
        let body = r.applied();
        let features = formal
            .features
            .iter()
            .map(|f| self.atom(Atom::Feature(f.clone())))
            .collect();
        let features = self.and(features);
        Term(self.and(Vec::from([features, body])))
    }

    /// The names of the encoding's free constants, as
    /// [`Encoding::smt_lib`] declares them, bars included.
    pub(crate) fn constants(&self) -> Vec<String> {
        self.free().map(symbol).collect()
    }

    /// The trace that gives each of [`Encoding::constants`], in order, its
    /// value in `values`. A constant without a value is false.
    pub(crate) fn trace(&self, values: &[bool]) -> Trace {
        let n = self.ticks;
        let mut trace = Trace {
            features: BTreeSet::new(),
            ticks: vec![BTreeSet::new(); n],
        };
        for (atom, _) in self.free().zip(values).filter(|&(_, &value)| value) {
            match atom {
                Atom::At(fact, t) => trace.ticks[*t].insert(fact.clone()),
                Atom::Feature(name) => trace.features.insert(name.clone()),
            };
        }
        trace
    }

    /// `term`'s value on `trace`, whose ticks after the encoding's last
    /// are ignored; a fact is false at a tick the trace lacks.
    pub fn value(&self, term: Term, trace: &Trace) -> bool {
        let mut values: Vec<bool> = Vec::with_capacity(term.0 + 1);
        for node in &self.nodes[..=term.0] {
            let value = match node {
                Node::Atom(Atom::At(fact, t)) => trace
                    .ticks
                    .get(*t)
                    .is_some_and(|facts| facts.contains(fact)),
                Node::Atom(Atom::Feature(name)) => trace.features.contains(name),
                Node::Not(part) => !values[*part],
                Node::And(parts) => parts.iter().all(|&p| values[p]),
                Node::Or(parts) => parts.iter().any(|&p| values[p]),
            };
            values.push(value);
        }
        values[term.0]
    }

    /// The encoding as an SMT-LIB script that asserts each of `asserts`
    /// and checks whether they can all hold. Facts are named for what they
    /// say, as `|E@3|` for event `E` at tick 3, `|T.x(Reading)@3|` for an
    /// action, `|T=On@3|` for a state, and `|feature Display|`; formulas
    /// are named `|#n|`. The lexer keeps `@`, `=`, `.`, `(`, `)`, `#`,
    /// `|`, and spaces out of entail names, so the names cannot clash.
    /// Nothing checks a [`Formal`] built by hand, and a name with one of
    /// those characters can print a clashing or invalid script.
    ///
    /// With a side bound, as [`Encoding::bind`] sets, its facts are not
    /// declared: each assertion that reaches one holds for every value of
    /// the bound facts it reaches, inside a `forall` whose body binds the
    /// formulas over them with `let`, one depth at a time. Such a script
    /// asks z3 to run `qe-light` first, which removes the bound facts the
    /// formulas fix or leave free; without it, z3 often cannot prove that
    /// no free values exist, even when one behaviour answers every one.
    pub fn smt_lib(&self, asserts: &[Term]) -> String {
        let n = self.nodes.len();
        let logic = if self.bound.is_some() { "UF" } else { "QF_UF" };
        let mut out = format!("(set-logic {logic})\n");
        // What the assertions reach, found from the last node back, since
        // each refers only to nodes before it.
        let mut live = vec![false; n];
        for term in asserts {
            live[term.0] = true;
        }
        for id in (0..n).rev() {
            if live[id] {
                for &part in self.parts(id) {
                    live[part] = true;
                }
            }
        }
        // For each node over a bound fact, how deep it is above the bound
        // facts, which are 0; `None` for every other node.
        let mut depth: Vec<Option<usize>> = Vec::with_capacity(n);
        for (id, node) in self.nodes.iter().enumerate() {
            let below = self.parts(id).iter().filter_map(|&p| depth[p]).max();
            depth.push(match node {
                Node::Atom(atom) if self.is_bound(atom) => Some(0),
                _ => below.map(|d| d + 1),
            });
        }
        let names: Vec<String> = (0..n)
            .map(|id| match &self.nodes[id] {
                Node::Atom(atom) => symbol(atom),
                _ if id == TRUE => String::from("true"),
                _ if id == FALSE => String::from("false"),
                _ => format!("|#{id}|"),
            })
            .collect();
        for (id, node) in self.nodes.iter().enumerate() {
            // Every free constant is declared, reached or not, because
            // [`Encoding::constants`] lists them all.
            match node {
                Node::Atom(atom) if !self.is_bound(atom) => {
                    let name = &names[id];
                    let _ = writeln!(out, "(declare-const {name} Bool)");
                }
                // `true`, `false`, and formulas over bound facts are not
                // defined at the top.
                _ if id <= FALSE || !live[id] || depth[id].is_some() => {}
                _ => {
                    let name = &names[id];
                    let body = self.body(id, &names);
                    let _ = writeln!(out, "(define-fun {name} () Bool {body})");
                }
            }
        }
        for term in asserts {
            let name = &names[term.0];
            let assertion = match depth[term.0] {
                None => name.clone(),
                Some(_) => self.forall(term.0, &depth, &names),
            };
            let _ = writeln!(out, "(assert {assertion})");
        }
        out.push_str(match self.bound {
            Some(_) => "(check-sat-using (then qe-light smt))\n",
            None => "(check-sat)\n",
        });
        out
    }

    /// The parts node `id` refers to.
    fn parts(&self, id: usize) -> &[usize] {
        match &self.nodes[id] {
            Node::Not(part) => core::slice::from_ref(part),
            Node::And(parts) | Node::Or(parts) => parts,
            Node::Atom(_) => &[],
        }
    }

    /// Node `id`'s formula over the `names` of its parts. Folding leaves
    /// each `and` and `or` at least two parts, which SMT-LIB needs.
    fn body(&self, id: usize, names: &[String]) -> String {
        let join = |op: &str, parts: &[usize]| {
            let args: Vec<&str> = parts.iter().map(|&p| names[p].as_str()).collect();
            let args = args.join(" ");
            format!("({op} {args})")
        };
        match &self.nodes[id] {
            Node::Not(part) => {
                let part = &names[*part];
                format!("(not {part})")
            }
            Node::And(parts) => join("and", parts),
            Node::Or(parts) => join("or", parts),
            Node::Atom(_) => names[id].clone(),
        }
    }

    /// Node `root`, which is over bound facts, as a `forall` over the
    /// bound facts it reaches, binding the formulas between with `let`.
    fn forall(&self, root: usize, depth: &[Option<usize>], names: &[String]) -> String {
        // What `root` reaches through formulas over bound facts.
        let mut reach = vec![false; self.nodes.len()];
        reach[root] = true;
        for id in (0..=root).rev() {
            if reach[id] {
                for &part in self.parts(id) {
                    reach[part] = depth[part].is_some();
                }
            }
        }
        let mut levels: Vec<Vec<usize>> = vec![Vec::new(); depth[root].unwrap_or(0) + 1];
        for id in (0..=root).filter(|&id| reach[id]) {
            if let Some(d) = depth[id] {
                levels[d].push(id);
            }
        }
        let vars: Vec<String> = levels[0]
            .iter()
            .map(|&id| {
                let name = &names[id];
                format!("({name} Bool)")
            })
            .collect();
        let vars = vars.join(" ");
        let mut text = format!("(forall ({vars}) ");
        for level in &levels[1..] {
            let binds: Vec<String> = level
                .iter()
                .map(|&id| {
                    let (name, body) = (&names[id], self.body(id, names));
                    format!("({name} {body})")
                })
                .collect();
            let binds = binds.join(" ");
            let _ = write!(text, "(let ({binds}) ");
        }
        text.push_str(&names[root]);
        for _ in 0..levels.len() {
            text.push(')');
        }
        text
    }
}

/// The SMT-LIB symbol for `atom`.
fn symbol(atom: &Atom) -> String {
    match atom {
        Atom::Feature(name) => format!("|feature {name}|"),
        Atom::At(fact, t) => match fact {
            Fact::Event(name) => format!("|{name}@{t}|"),
            Fact::Action {
                system,
                action,
                object: Some(object),
            } => format!("|{system}.{action}({object})@{t}|"),
            Fact::Action {
                system,
                action,
                object: None,
            } => format!("|{system}.{action}@{t}|"),
            Fact::State { subject, value } => format!("|{subject}={value}@{t}|"),
        },
    }
}

/// The per-tick formulas one requirement's encoding is built from. Each
/// mirrors a function of `eval.rs`, unrolled over the ticks.
struct Unrolled<'a> {
    encoding: &'a mut Encoding,
    formal: &'a Formal,
    /// Whether each tick is in the scope.
    open: Vec<usize>,
}

impl Unrolled<'_> {
    fn encode(encoding: &mut Encoding, formal: &Formal) -> usize {
        let open = scope(encoding, formal);
        let mut r = Unrolled {
            encoding,
            formal,
            open,
        };
        r.body()
    }

    fn n(&self) -> usize {
        self.encoding.ticks
    }

    fn res(&mut self, t: usize) -> usize {
        self.encoding.at(&self.formal.response, t)
    }

    /// Whether `t` is in the scope and `event` occurs at it: `eval.rs`'s
    /// `edges`, which also needs the event absent at `t - 1` inside an
    /// interval, as [`Encoding::quiet`] makes it. With no event, whether
    /// `t` starts an interval.
    fn edge(&mut self, event: Option<&String>, t: usize) -> usize {
        let mut parts = Vec::from([self.open[t]]);
        match (event, t.checked_sub(1)) {
            (Some(event), _) => {
                let fact = Fact::Event(event.clone());
                parts.push(self.encoding.at(&fact, t));
            }
            (None, Some(prev)) => parts.push(self.encoding.negate(self.open[prev])),
            // Tick 0 starts an interval.
            (None, None) => {}
        }
        self.encoding.and(parts)
    }

    /// Whether ticks `t..=t + k` are all in the scope, so in one interval.
    fn span(&mut self, t: usize, k: usize) -> usize {
        let parts = self.open[t..=t + k].to_vec();
        self.encoding.and(parts)
    }

    /// The last offset from `t` to check for a duration of `d` ticks: `d`,
    /// or less where the encoding ends first.
    fn reach(&self, t: usize, d: u64) -> usize {
        let d = usize::try_from(d).unwrap_or(usize::MAX);
        d.min(self.n() - 1 - t)
    }

    /// Whether `t + d` is in the encoding, as `eval.rs`'s `ahead`.
    fn ahead(&self, t: usize, d: u64) -> Option<usize> {
        let d = usize::try_from(d).ok()?;
        t.checked_add(d).filter(|&end| end < self.n()).map(|_| d)
    }

    /// Whether the response is `want` at each tick of `t..=t + k` that is
    /// in `t`'s interval, for a `t` in the scope: from the last tick back,
    /// each tick is out of the scope, which ends the interval, or has the
    /// response and keeps the duty of the ticks after it.
    fn held(&mut self, t: usize, k: usize, want: bool) -> usize {
        let mut acc = self.encoding.and(Vec::new());
        for j in (t..=t + k).rev() {
            let mut res = self.res(j);
            if !want {
                res = self.encoding.negate(res);
            }
            let here = self.encoding.and(Vec::from([res, acc]));
            let out = self.encoding.negate(self.open[j]);
            acc = self.encoding.or(Vec::from([out, here]));
        }
        acc
    }

    /// Whether the response is absent at each tick of `t..t + d` in `t`'s
    /// interval: `after d`'s ban on an early response.
    fn early(&mut self, t: usize, d: u64) -> usize {
        match d.checked_sub(1) {
            None => self.encoding.and(Vec::new()),
            Some(d) => {
                let k = self.reach(t, d);
                self.held(t, k, false)
            }
        }
    }

    /// Whether the response holds at some tick of `t..=t + k`.
    fn some(&mut self, t: usize, k: usize) -> usize {
        let parts = (t..=t + k).map(|j| self.res(j)).collect();
        self.encoding.or(parts)
    }

    /// For each tick, whether a trigger is at or before it in its
    /// interval.
    fn armed(&mut self, triggers: &[usize]) -> Vec<usize> {
        let mut armed: Vec<usize> = Vec::with_capacity(self.n());
        for (t, &trigger) in triggers.iter().enumerate() {
            let value = match armed.last() {
                None => trigger,
                Some(&before) => {
                    let carried = self.encoding.and(Vec::from([self.open[t], before]));
                    self.encoding.or(Vec::from([trigger, carried]))
                }
            };
            armed.push(value);
        }
        armed
    }

    /// Whether some trigger has its whole obligation in its interval:
    /// `eval.rs`'s `applied`, over every interval at once.
    fn applied(&mut self) -> usize {
        let n = self.n();
        let trigger = self.formal.trigger.clone();
        let timing = self.formal.timing.clone();
        // Built from the end back, for the two timings that need it: for
        // `before E`, whether from each tick the interval stays open up to
        // an `E`, which is an edge, given `quiet`; for `eventually`,
        // whether the interval closes at or after each tick, inside the
        // trace. A trigger is in scope, so the first tick after it that is
        // out of scope ends its interval.
        let mut reach = Vec::new();
        if matches!(timing, Timing::Before(_) | Timing::Eventually) {
            reach = vec![self.encoding.or(Vec::new()); n + 1];
            for j in (0..n).rev() {
                reach[j] = match &timing {
                    Timing::Before(event) => {
                        let stops = self.encoding.at(&Fact::Event(event.clone()), j);
                        let go = self.encoding.or(Vec::from([stops, reach[j + 1]]));
                        self.encoding.and(Vec::from([self.open[j], go]))
                    }
                    _ => {
                        let out = self.encoding.negate(self.open[j]);
                        self.encoding.or(Vec::from([out, reach[j + 1]]))
                    }
                };
            }
        }
        let mut parts = Vec::new();
        for t in 0..n {
            let window = match &timing {
                Timing::Within(d) | Timing::Between(_, d) => Some(*d),
                Timing::Every(d) => Some(d.saturating_sub(1)),
                _ => None,
            };
            let fit = match (&timing, window) {
                (_, Some(d)) => {
                    let Some(d) = self.ahead(t, d) else { continue };
                    self.span(t, d)
                }
                (Timing::Before(_) | Timing::Eventually, None) => reach[t + 1],
                _ => self.encoding.and(Vec::new()),
            };
            let edge = self.edge(trigger.as_ref(), t);
            parts.push(self.encoding.and(Vec::from([edge, fit])));
        }
        self.encoding.or(parts)
    }

    /// The requirement inside its features: every trigger's obligation.
    fn body(&mut self) -> usize {
        let n = self.n();
        let trigger = self.formal.trigger.clone();
        let triggers: Vec<usize> = (0..n).map(|t| self.edge(trigger.as_ref(), t)).collect();
        let mut parts = Vec::new();
        match self.formal.timing.clone() {
            Timing::Immediately => {
                for (t, &trig) in triggers.iter().enumerate() {
                    let res = self.res(t);
                    parts.push(self.encoding.implies(trig, res));
                }
            }
            Timing::Always | Timing::Never => {
                let want = self.formal.timing == Timing::Always;
                let armed = self.armed(&triggers);
                for (t, &on) in armed.iter().enumerate() {
                    let held = self.held(t, 0, want);
                    parts.push(self.encoding.implies(on, held));
                }
            }
            Timing::Eventually => {
                // Whether the response holds somewhere from each tick to
                // the end of its interval, or the interval is still open
                // at the last tick, built from the end back.
                let mut later = vec![0; n];
                for t in (0..n).rev() {
                    let res = self.res(t);
                    later[t] = match later.get(t + 1) {
                        Some(&next) => {
                            let on = self.encoding.and(Vec::from([self.open[t + 1], next]));
                            self.encoding.or(Vec::from([res, on]))
                        }
                        None => self.encoding.and(Vec::new()),
                    };
                }
                for (t, &trig) in triggers.iter().enumerate() {
                    parts.push(self.encoding.implies(trig, later[t]));
                }
            }
            Timing::Within(d) => {
                for (t, &trig) in triggers.iter().enumerate() {
                    let Some(d) = self.ahead(t, d) else { continue };
                    let span = self.span(t, d);
                    let due = self.encoding.and(Vec::from([trig, span]));
                    let some = self.some(t, d);
                    parts.push(self.encoding.implies(due, some));
                }
            }
            Timing::For(d) => {
                for (t, &trig) in triggers.iter().enumerate() {
                    let k = self.reach(t, d);
                    let held = self.held(t, k, true);
                    parts.push(self.encoding.implies(trig, held));
                }
            }
            Timing::After(d) => {
                for (t, &trig) in triggers.iter().enumerate() {
                    let early = self.early(t, d);
                    parts.push(self.encoding.implies(trig, early));
                }
            }
            Timing::Between(lo, hi) => {
                for (t, &trig) in triggers.iter().enumerate() {
                    let mut duty = Vec::from([self.early(t, lo)]);
                    if let Some(hi) = self.ahead(t, hi) {
                        let span = self.span(t, hi);
                        // Ticks `t + lo..=t + hi`, none when the window
                        // opens after it closes.
                        let lo = usize::try_from(lo).unwrap_or(usize::MAX);
                        let window = (lo..=hi).map(|k| self.res(t + k)).collect();
                        let some = self.encoding.or(window);
                        duty.push(self.encoding.implies(span, some));
                    }
                    let duty = self.encoding.and(duty);
                    parts.push(self.encoding.implies(trig, duty));
                }
            }
            Timing::Every(d) => {
                let width = d.saturating_sub(1);
                let armed = self.armed(&triggers);
                for (t, &on) in armed.iter().enumerate() {
                    let Some(w) = self.ahead(t, width) else {
                        continue;
                    };
                    let span = self.span(t, w);
                    let due = self.encoding.and(Vec::from([on, span]));
                    let some = self.some(t, w);
                    parts.push(self.encoding.implies(due, some));
                }
            }
            Timing::Until(event) => self.stopped(&triggers, &event, true, &mut parts),
            Timing::Before(event) => self.stopped(&triggers, &event, false, &mut parts),
        }
        self.encoding.and(parts)
    }

    /// Pushes onto `parts` each trigger's duty for `until stop`, or with
    /// `until` false for `before stop`. A stop is an edge of the event
    /// after the trigger; at the trigger's own tick it does not count, as
    /// in `eval.rs`'s `first_stop`.
    fn stopped(&mut self, triggers: &[usize], stop: &str, until: bool, parts: &mut Vec<usize>) {
        let n = self.n();
        let stop = Fact::Event(String::from(stop));
        // From the end back, whether the duty holds from each tick on, for
        // a trigger before it: for `until`, the response holds from it to
        // the first stop; for `before`, it comes before a stop does. Past
        // the interval nothing is due. Tick 0 is never after a trigger.
        let len = n + 1;
        let mut rest = vec![0; len];
        rest[n] = self.encoding.and(Vec::new());
        for j in (1..n).rev() {
            let out = self.encoding.negate(self.open[j]);
            // An edge, given `quiet`.
            let stops = self.encoding.at(&stop, j);
            let res = self.res(j);
            rest[j] = if until {
                let go = self.encoding.and(Vec::from([res, rest[j + 1]]));
                self.encoding.or(Vec::from([out, stops, go]))
            } else {
                let go = self.encoding.or(Vec::from([res, rest[j + 1]]));
                let free = self.encoding.negate(stops);
                let kept = self.encoding.and(Vec::from([free, go]));
                self.encoding.or(Vec::from([out, kept]))
            };
        }
        for (t, &trig) in triggers.iter().enumerate() {
            let pair = Vec::from([self.res(t), rest[t + 1]]);
            let duty = if until {
                self.encoding.and(pair)
            } else {
                self.encoding.or(pair)
            };
            parts.push(self.encoding.implies(trig, duty));
        }
    }
}

/// For each tick, whether every mode holds: `eval.rs`'s `scope`.
/// `persisted(held, p)` looks back only to tick 0, so it needs `p` at
/// ticks `t - held..=t`, or `0..=t` early in the run.
fn scope(encoding: &mut Encoding, formal: &Formal) -> Vec<usize> {
    let mut open = Vec::with_capacity(encoding.ticks);
    for t in 0..encoding.ticks {
        let mut parts = Vec::new();
        for mode in &formal.scope {
            let back = usize::try_from(mode.held).unwrap_or(usize::MAX);
            for j in t.saturating_sub(back)..=t {
                parts.push(encoding.at(&mode.fact, j));
            }
        }
        open.push(encoding.and(parts));
    }
    open
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::eval::{Verdict, evaluate};
    use crate::formal::Mode;
    use alloc::collections::BTreeSet;
    use alloc::string::ToString;

    fn event(name: &str) -> Fact {
        Fact::Event(name.to_string())
    }

    fn x() -> Fact {
        Fact::Action {
            system: "T".to_string(),
            action: "x".to_string(),
            object: None,
        }
    }

    fn on() -> Fact {
        Fact::State {
            subject: "T".to_string(),
            value: "On".to_string(),
        }
    }

    /// A deterministic pseudo-random number, as in `libs/check`'s tests.
    fn next(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *seed >> 33
    }

    /// Every timing, with short durations and ones too long to fall due.
    fn timings() -> Vec<Timing> {
        let mut timings = Vec::from([
            Timing::Immediately,
            Timing::Eventually,
            Timing::Always,
            Timing::Never,
            Timing::Before("S".to_string()),
            Timing::Until("S".to_string()),
            // The trigger as its own stop event.
            Timing::Before("E".to_string()),
            Timing::Until("E".to_string()),
            Timing::Within(u64::MAX),
            Timing::For(u64::MAX),
            Timing::After(u64::MAX),
            Timing::Every(u64::MAX),
            Timing::Between(u64::MAX, u64::MAX),
            Timing::Between(1, 3),
            Timing::Between(2, 2),
            Timing::Between(0, 1),
            Timing::Between(3, 15),
            // Opens after it closes, which the parser rejects.
            Timing::Between(3, 1),
        ]);
        // Short ones, and ones near the longest trace's length.
        for d in [0, 1, 2, 15, 16] {
            timings.extend([
                Timing::Within(d),
                Timing::For(d),
                Timing::After(d),
                Timing::Every(d + 1),
            ]);
        }
        timings.push(Timing::Every(0));
        timings
    }

    fn shut() -> Fact {
        Fact::State {
            subject: "D".to_string(),
            value: "Shut".to_string(),
        }
    }

    /// Scopes: none, plain, held for several lengths, and two modes.
    fn scopes() -> Vec<Vec<Mode>> {
        let mode = |fact: Fact, held| Mode { fact, held };
        Vec::from([
            Vec::new(),
            Vec::from([mode(on(), 0)]),
            Vec::from([mode(on(), 2)]),
            Vec::from([mode(on(), 4)]),
            Vec::from([mode(on(), 1), mode(shut(), 0)]),
        ])
    }

    /// Every timing with and without a trigger, each scope, with and
    /// without a feature, and with an action response or the scope's own
    /// state as the response.
    pub(crate) fn formals() -> Vec<Formal> {
        let mut formals = Vec::new();
        for timing in timings() {
            for trigger in [None, Some("E".to_string())] {
                for scope in scopes() {
                    for features in [Vec::new(), Vec::from(["D".to_string()])] {
                        for response in [x(), on()] {
                            formals.push(Formal {
                                features: features.clone(),
                                scope: scope.clone(),
                                trigger: trigger.clone(),
                                timing: timing.clone(),
                                response,
                            });
                        }
                    }
                }
            }
        }
        formals
    }

    /// A random trace `n` ticks long. Each fact has its own chance per
    /// tick, so some traces are dense in it and others sparse. Events are
    /// rarer than states, so long traces are not mostly bursts.
    pub(crate) fn random_trace(seed: &mut u64, n: usize) -> Trace {
        let facts = [
            (event("E"), 8),
            (event("S"), 8),
            (x(), 4),
            (on(), 4),
            (shut(), 4),
        ];
        let odds: Vec<u64> = facts.iter().map(|_| 1 + next(seed) % 3).collect();
        let mut ticks = vec![BTreeSet::new(); n];
        for facts_at in &mut ticks {
            for ((fact, out_of), &odds) in facts.iter().zip(&odds) {
                if next(seed) % out_of < odds {
                    facts_at.insert(fact.clone());
                }
            }
        }
        let mut features = BTreeSet::new();
        if !next(seed).is_multiple_of(4) {
            features.insert("D".to_string());
        }
        Trace { features, ticks }
    }

    #[test]
    fn the_encoding_agrees_with_the_evaluator() {
        let mut seed = 7;
        let mut seen = [0usize; 3];
        let mut applying = [0usize; 2];
        for formal in formals() {
            for n in (0..9).chain([12, 16, 17]) {
                let mut encoding = Encoding::over(n);
                let holds = encoding.holds(&formal);
                let quiet = encoding.quiet(&formal);
                let applies = encoding.applies(&formal);
                for _ in 0..6 {
                    let trace = random_trace(&mut seed, n);
                    let verdict = evaluate(&formal, &[], &trace);
                    let burst = matches!(verdict, Verdict::Burst { .. });
                    let context = || alloc::format!("{formal:?} on {trace:?}: {verdict:?}");
                    assert_eq!(encoding.value(quiet, &trace), !burst, "{}", context());
                    if !burst {
                        let expected = verdict == Verdict::Holds;
                        assert_eq!(encoding.value(holds, &trace), expected, "{}", context());
                        let applied = crate::eval::applies(&formal, &trace);
                        assert_eq!(encoding.value(applies, &trace), applied, "{}", context());
                        applying[usize::from(applied)] += 1;
                    }
                    let kind = match verdict {
                        Verdict::Holds => 0,
                        Verdict::Fails { .. } => 1,
                        Verdict::Burst { .. } => 2,
                        Verdict::NotOneValue { .. } => unreachable!("no groups"),
                    };
                    seen[kind] += 1;
                }
            }
        }
        // The traces exercise every verdict, not mostly one, and both
        // answers to whether the requirement applies.
        let total: usize = seen.iter().sum();
        assert!(seen.iter().all(|&count| count > total / 8), "{seen:?}");
        let total: usize = applying.iter().sum();
        assert!(
            applying.iter().all(|&count| count > total / 8),
            "{applying:?}"
        );
    }

    #[test]
    fn a_pinned_encoding_agrees_with_the_evaluator() {
        // With one side pinned to another trace's facts, the folded
        // formulas judge the run that merges the free side of `trace` with
        // the pinned facts. Half the encodings already hold the formulas
        // built unpinned, so nodes cached under one pin meet another.
        let mut seed = 3;
        let mut checked = 0;
        let inputs = BTreeSet::new();
        for formal in formals() {
            for n in [0, 1, 2, 3, 5, 8, 12] {
                let mut free = Encoding::over(n);
                let _ = free.holds(&formal);
                let _ = free.applies(&formal);
                for round in 0..4 {
                    let trace = random_trace(&mut seed, n);
                    let other = random_trace(&mut seed, n);
                    let pinned = if round % 2 == 0 {
                        Side::System
                    } else {
                        Side::Environment
                    };
                    let mut truths = BTreeSet::new();
                    let mut merged = trace.clone();
                    for t in 0..n {
                        merged.ticks[t].retain(|f| side(f, &inputs) != pinned);
                        for f in &other.ticks[t] {
                            if side(f, &inputs) == pinned {
                                truths.insert((f.clone(), t));
                                merged.ticks[t].insert(f.clone());
                            }
                        }
                    }
                    let mut encoding = if round % 4 < 2 {
                        free.clone()
                    } else {
                        Encoding::over(n)
                    };
                    encoding.pin(Some(Pin {
                        side: pinned,
                        inputs: inputs.clone(),
                        truths,
                    }));
                    let holds = encoding.holds(&formal);
                    let applies = encoding.applies(&formal);
                    let quiet = encoding.quiet(&formal);
                    // Built unpinned again, it judges `trace` itself.
                    encoding.pin(None);
                    let unpinned = encoding.holds(&formal);
                    let verdict = evaluate(&formal, &[], &merged);
                    let burst = matches!(verdict, Verdict::Burst { .. });
                    let context = || alloc::format!("{formal:?} on {merged:?}: {verdict:?}");
                    assert_eq!(encoding.value(quiet, &trace), !burst, "{}", context());
                    if !burst {
                        let expected = verdict == Verdict::Holds;
                        assert_eq!(encoding.value(holds, &trace), expected, "{}", context());
                        let applied = crate::eval::applies(&formal, &merged);
                        assert_eq!(encoding.value(applies, &trace), applied, "{}", context());
                        checked += 1;
                    }
                    let own = evaluate(&formal, &[], &trace);
                    if !matches!(own, Verdict::Burst { .. }) {
                        let expected = own == Verdict::Holds;
                        assert_eq!(encoding.value(unpinned, &trace), expected, "{formal:?}");
                    }
                }
            }
        }
        assert!(checked > 10_000, "{checked}");
    }

    #[test]
    fn exclusive_agrees_with_the_evaluator() {
        let st = |subject: &str, value: &str| Fact::State {
            subject: subject.to_string(),
            value: value.to_string(),
        };
        let group = |subject: &str, values: &[&str]| Group {
            subject: subject.to_string(),
            name: "G".to_string(),
            values: values.iter().map(|v| v.to_string()).collect(),
            input: false,
        };
        // Three values, so a check of neighbours only misses On with Idle,
        // and one, which must simply hold.
        let groups = [group("T", &["On", "Off", "Idle"]), group("D", &["Shut"])];
        let facts = [
            st("T", "On"),
            st("T", "Off"),
            st("T", "Idle"),
            st("D", "Shut"),
        ];
        let held = Formal {
            features: Vec::new(),
            scope: Vec::new(),
            trigger: None,
            timing: Timing::Always,
            response: st("T", "On"),
        };
        let mut seed = 11;
        let mut seen = [0usize; 3];
        for n in [0, 1, 2, 3, 5] {
            let mut encoding = Encoding::over(n);
            let exclusive = encoding.exclusive(&groups);
            let holds = encoding.holds(&held);
            for _ in 0..200 {
                let mut ticks = vec![BTreeSet::new(); n];
                for facts_at in &mut ticks {
                    // Mostly one value of `T`, sometimes none or two.
                    let pick = (next(&mut seed) % 3) as usize;
                    facts_at.insert(facts[pick].clone());
                    for fact in &facts {
                        if next(&mut seed).is_multiple_of(7) {
                            facts_at.insert(fact.clone());
                        }
                    }
                    if !next(&mut seed).is_multiple_of(9) {
                        facts_at.insert(facts[3].clone());
                    }
                    if next(&mut seed).is_multiple_of(11) {
                        facts_at.remove(&facts[pick]);
                    }
                }
                let trace = Trace {
                    features: BTreeSet::new(),
                    ticks,
                };
                let verdict = evaluate(&held, &groups, &trace);
                let mixed = matches!(verdict, Verdict::NotOneValue { .. });
                let context = || alloc::format!("{trace:?}: {verdict:?}");
                assert_eq!(encoding.value(exclusive, &trace), !mixed, "{}", context());
                if !mixed {
                    let expected = verdict == Verdict::Holds;
                    assert_eq!(encoding.value(holds, &trace), expected, "{}", context());
                }
                let kind = match verdict {
                    Verdict::Holds => 0,
                    Verdict::Fails { .. } => 1,
                    _ => 2,
                };
                seen[kind] += 1;
            }
        }
        assert!(seen.iter().all(|&count| count > 50), "{seen:?}");
        let mut none = Encoding::over(3);
        let all = none.exclusive(&[]);
        assert!(none.value(all, &Trace::default()));
    }

    #[test]
    fn the_cases_the_proposal_records_agree_too() {
        // The `before` stop at the trigger's own tick, a deadline past the
        // end, and a held state from tick 0, each the opposite way to
        // FRET's generated formulas or easy to get wrong.
        let row = |line: &str| -> Vec<bool> { line.bytes().map(|b| b == b'x').collect() };
        let cases = [
            (
                Timing::Before("S".to_string()),
                None,
                "..x....",
                "..x....",
                ".......",
            ),
            (Timing::Within(2), None, ".....x.", ".......", "......."),
            (Timing::Immediately, Some(2), "", "", "x......"),
        ];
        for (timing, held, e, s, res) in cases {
            let formal = Formal {
                features: Vec::new(),
                scope: held
                    .map(|held| Mode { fact: on(), held })
                    .into_iter()
                    .collect(),
                trigger: (!e.is_empty()).then(|| "E".to_string()),
                timing,
                response: x(),
            };
            let n = res.len();
            let mut ticks = vec![BTreeSet::new(); n];
            for (fact, line) in [
                (event("E"), e),
                (event("S"), s),
                (x(), res),
                (on(), "xxxxxxx"),
            ] {
                for (t, &mark) in row(line).iter().enumerate() {
                    if mark {
                        ticks[t].insert(fact.clone());
                    }
                }
            }
            let trace = Trace {
                features: BTreeSet::new(),
                ticks,
            };
            let mut encoding = Encoding::over(n);
            let holds = encoding.holds(&formal);
            assert_eq!(evaluate(&formal, &[], &trace), Verdict::Holds, "{formal:?}");
            assert!(encoding.value(holds, &trace), "{formal:?}");
        }
    }

    #[test]
    fn prints_an_smt_lib_script() {
        let formal = Formal {
            features: Vec::from(["D".to_string()]),
            scope: Vec::new(),
            trigger: Some("E".to_string()),
            timing: Timing::Within(0),
            response: Fact::Action {
                system: "T".to_string(),
                action: "log".to_string(),
                object: Some("Reading".to_string()),
            },
        };
        let mut encoding = Encoding::over(2);
        let holds = encoding.holds(&formal);
        let broken = encoding.not(holds);
        let quiet = encoding.quiet(&formal);
        let script = encoding.smt_lib(&[quiet, broken]);
        let expected = "\
(set-logic QF_UF)
(declare-const |E@0| Bool)
(declare-const |E@1| Bool)
(declare-const |T.log(Reading)@0| Bool)
(define-fun |#5| () Bool (not |E@0|))
(define-fun |#6| () Bool (or |T.log(Reading)@0| |#5|))
(declare-const |T.log(Reading)@1| Bool)
(define-fun |#8| () Bool (not |E@1|))
(define-fun |#9| () Bool (or |T.log(Reading)@1| |#8|))
(define-fun |#10| () Bool (and |#6| |#9|))
(declare-const |feature D| Bool)
(define-fun |#12| () Bool (not |feature D|))
(define-fun |#13| () Bool (or |#10| |#12|))
(define-fun |#14| () Bool (not |#13|))
(define-fun |#15| () Bool (and |E@0| |E@1|))
(define-fun |#16| () Bool (not |#15|))
(assert |#16|)
(assert |#14|)
(check-sat)
";
        assert_eq!(script, expected);
    }

    #[test]
    fn folds_constants_and_builds_each_node_once() {
        let mut encoding = Encoding::over(2);
        let (a, b) = (encoding.at(&event("E"), 0), encoding.at(&event("E"), 1));
        // A constant drops out, or decides the whole.
        assert_eq!(encoding.and(Vec::from([a, TRUE])), a);
        assert_eq!(encoding.and(Vec::from([b, FALSE, a])), FALSE);
        assert_eq!(encoding.or(Vec::from([a, FALSE])), a);
        assert_eq!(encoding.or(Vec::from([b, TRUE, a])), TRUE);
        assert_eq!(encoding.and(Vec::new()), TRUE);
        assert_eq!(encoding.or(Vec::new()), FALSE);
        assert_eq!(
            (encoding.negate(TRUE), encoding.negate(FALSE)),
            (FALSE, TRUE)
        );
        // Equal formulas are one node, whatever the order of their parts.
        let both = encoding.and(Vec::from([a, b]));
        assert_eq!(encoding.and(Vec::from([b, a, b])), both);
        assert_ne!(encoding.or(Vec::from([a, b])), both);
        let either = encoding.or(Vec::from([a, b]));
        assert_eq!(encoding.or(Vec::from([b, a, b])), either);
        let not = encoding.negate(a);
        assert_eq!((encoding.negate(a), encoding.negate(not)), (not, a));
        assert_eq!(encoding.at(&event("E"), 0), a);
        // With the system pinned to do nothing, `within 0` leaves only
        // that no `E` comes.
        let formal = Formal {
            features: Vec::new(),
            scope: Vec::new(),
            trigger: Some("E".to_string()),
            timing: Timing::Within(0),
            response: x(),
        };
        encoding.pin(Some(Pin {
            side: Side::System,
            inputs: BTreeSet::new(),
            truths: BTreeSet::new(),
        }));
        let holds = encoding.holds(&formal);
        let not_b = encoding.negate(b);
        assert_eq!(holds.0, encoding.and(Vec::from([not, not_b])));
        // A script prints only what its assertions reach, and declares
        // every constant all the same.
        let script = encoding.smt_lib(&[Term(not), Term(TRUE), Term(FALSE)]);
        let expected = "\
(set-logic QF_UF)
(declare-const |E@0| Bool)
(declare-const |E@1| Bool)
(define-fun |#6| () Bool (not |E@0|))
(assert |#6|)
(assert true)
(assert false)
(check-sat)
";
        assert_eq!(script, expected);
    }

    #[test]
    fn binds_one_side_by_forall() {
        let formal = Formal {
            features: Vec::new(),
            scope: Vec::new(),
            trigger: Some("E".to_string()),
            timing: Timing::Within(1),
            response: x(),
        };
        let mut encoding = Encoding::over(2);
        let quiet = encoding.quiet(&formal);
        let holds = encoding.holds(&formal);
        let broken = encoding.not(holds);
        encoding.bind(Some(Bound {
            side: Side::System,
            inputs: BTreeSet::new(),
        }));
        assert_eq!(encoding.constants(), ["|E@0|", "|E@1|"]);
        let mut values = encoding.trace(&[false, true]).ticks;
        assert_eq!(values.pop().unwrap(), BTreeSet::from([event("E")]));
        let script = encoding.smt_lib(&[quiet, broken]);
        let expected = "\
(set-logic UF)
(declare-const |E@0| Bool)
(declare-const |E@1| Bool)
(define-fun |#4| () Bool (and |E@0| |E@1|))
(define-fun |#5| () Bool (not |#4|))
(define-fun |#9| () Bool (not |E@0|))
(assert |#5|)
(assert (forall ((|T.x@0| Bool) (|T.x@1| Bool)) (let ((|#8| (or |T.x@0| |T.x@1|))) (let ((|#10| (or |#8| |#9|))) (let ((|#11| (not |#10|))) |#11|)))))
(check-sat-using (then qe-light smt))
";
        assert_eq!(script, expected);
    }

    #[test]
    fn names_each_kind_of_fact() {
        let state = Atom::At(on(), 3);
        let action = Atom::At(x(), 0);
        assert_eq!(symbol(&state), "|T=On@3|");
        assert_eq!(symbol(&action), "|T.x@0|");
        assert_eq!(symbol(&Atom::At(event("E"), 12)), "|E@12|");
        assert_eq!(symbol(&Atom::Feature("D".to_string())), "|feature D|");
    }
}
