//! A product's requirements as one Lustre contract, for a realizability
//! check such as Kind 2's.
//!
//! The environment's facts are the node's inputs: one Boolean per event,
//! and per value of an input group. The system's are its outputs: one per
//! action, and per value of every other group. The contract assumes that
//! no trigger or stop event occurs on two adjacent ticks and that each
//! input group holds one value, and guarantees that each other group does
//! and that each requirement's [monitor](crate::monitor) stays `ok`. A
//! contract is realizable when some system that sees only the past and the
//! current tick's inputs keeps every guarantee for as long as the
//! assumptions hold.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::formal::{Fact, Formal, Timing};
use crate::groups::Group;
use crate::monitor::{Bool, Def, Int, Monitor, monitor};

/// The node whose contract a [`Contract`] asks about.
pub const NODE: &str = "System";

/// A Lustre program with one imported node, [`NODE`], whose contract
/// holds the requirements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
    /// The program.
    pub lustre: String,
    /// Each input of [`NODE`], the environment's facts, by name, with the
    /// fact it is.
    pub inputs: Vec<(String, Fact)>,
    /// Each output, the system's facts, likewise.
    pub outputs: Vec<(String, Fact)>,
    /// The guarantee each requirement is, by name, in the order given.
    pub guarantees: Vec<String>,
}

/// The contract for `formals`, in which each of `groups` holds exactly
/// one value at every tick. Every fact the requirements name is a stream,
/// and so is every value of their groups.
pub fn contract(formals: &[&Formal], groups: &[Group]) -> Contract {
    let monitors: Vec<Monitor> = formals.iter().map(|f| monitor(f)).collect();
    let mut facts: BTreeSet<Fact> = BTreeSet::new();
    for m in &monitors {
        facts.extend(read(m));
    }
    for group in groups {
        facts.extend(group.values.iter().map(|value| Fact::State {
            subject: group.subject.clone(),
            value: value.clone(),
        }));
    }
    let input = |fact: &Fact| match fact {
        Fact::Event(_) => true,
        Fact::Action { .. } => false,
        Fact::State { subject, value } => groups
            .iter()
            .any(|g| g.input && &g.subject == subject && g.values.contains(value)),
    };
    let mut names = Names::default();
    let (inputs, outputs): (Vec<Fact>, Vec<Fact>) = facts.into_iter().partition(|f| input(f));
    let mut named = |facts: &[Fact]| -> Vec<(String, Fact)> {
        facts.iter().map(|f| (names.fact(f), f.clone())).collect()
    };
    let (named_inputs, named_outputs) = (named(&inputs), named(&outputs));
    let ident: BTreeMap<Fact, String> = named_inputs
        .iter()
        .chain(&named_outputs)
        .map(|(n, f)| (f.clone(), n.clone()))
        .collect();
    let mut out = String::new();
    let mut guarantees = Vec::new();
    let mut calls = Vec::new();
    for (i, m) in monitors.iter().enumerate() {
        let name = format!("r{i}");
        let args: Vec<&str> = read(m).iter().map(|f| ident[f].as_str()).collect();
        out.push_str(&node(&name, m, &ident));
        calls.push(format!(
            "  guarantee \"{name}\" {name}({});\n",
            args.join(", ")
        ));
        guarantees.push(name);
    }
    let list = |facts: &[Fact]| {
        let names: Vec<&str> = facts.iter().map(|f| ident[f].as_str()).collect();
        names.join(", ")
    };
    let (inputs, outputs) = (params(&list(&inputs)), params(&list(&outputs)));
    out.push_str(&format!(
        "node imported {NODE} ({inputs}) returns ({outputs});\n(*@contract\n"
    ));
    let mut quiet = BTreeSet::new();
    for formal in formals {
        let stop = match &formal.timing {
            Timing::Before(event) | Timing::Until(event) => Some(event),
            _ => None,
        };
        quiet.extend(formal.trigger.iter().chain(stop));
    }
    for event in quiet {
        let e = &ident[&Fact::Event(event.clone())];
        out.push_str(&format!(
            "  assume \"quiet {event}\" true -> not ({e} and pre {e});\n"
        ));
    }
    for group in groups {
        let kind = if group.input { "assume" } else { "guarantee" };
        let values: Vec<&str> = group
            .values
            .iter()
            .map(|value| {
                let fact = Fact::State {
                    subject: group.subject.clone(),
                    value: value.clone(),
                };
                ident[&fact].as_str()
            })
            .collect();
        let (subject, name) = (&group.subject, &group.name);
        let one = exactly_one(&values);
        out.push_str(&format!("  {kind} \"one {subject}.{name}\" {one};\n"));
    }
    out.extend(calls);
    out.push_str("*)\n");
    Contract {
        lustre: out,
        inputs: named_inputs,
        outputs: named_outputs,
        guarantees,
    }
}

/// That exactly one of `values` holds, in Boolean terms, which Kind 2
/// decides faster than a sum: `a <> b` for two.
fn exactly_one(values: &[&str]) -> String {
    if let [a, b] = values {
        return format!("{a} <> {b}");
    }
    let mut terms = Vec::from([format!("({})", values.join(" or "))]);
    for (i, a) in values.iter().enumerate() {
        for b in &values[i + 1..] {
            terms.push(format!("not ({a} and {b})"));
        }
    }
    terms.join(" and ")
}

/// `names`, a list of Boolean streams, as a node's parameters.
fn params(names: &str) -> String {
    if names.is_empty() {
        String::new()
    } else {
        format!("{names}: bool")
    }
}

/// The facts a monitor reads, each once, sorted. Only Boolean streams
/// read facts; counters read those streams.
fn read(monitor: &Monitor) -> BTreeSet<Fact> {
    let mut facts = BTreeSet::new();
    for stream in &monitor.streams {
        if let Def::Bool(b) = &stream.def {
            bool_facts(b, &mut facts);
        }
    }
    facts
}

fn bool_facts(b: &Bool, facts: &mut BTreeSet<Fact>) {
    match b {
        Bool::Fact(fact) => {
            facts.insert(fact.clone());
        }
        Bool::Not(a) => bool_facts(a, facts),
        Bool::And(a, b) | Bool::Or(a, b) => {
            bool_facts(a, facts);
            bool_facts(b, facts);
        }
        Bool::Const(_) | Bool::Var(_) | Bool::Pre(..) | Bool::Less(..) => {}
    }
}

/// Lustre identifiers, each given once.
#[derive(Default)]
struct Names {
    taken: BTreeSet<String>,
}

impl Names {
    /// `base` with every character Lustre does not allow in a name made
    /// `_`, and a number added if that name is taken.
    fn unique(&mut self, base: &str) -> String {
        let clean: String = base
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        // One of these is free, since fewer names are taken.
        let numbered = (2..=self.taken.len() + 1).map(|n| format!("{clean}_{n}"));
        let mut tries = core::iter::once(clean.clone()).chain(numbered);
        let name = tries
            .find(|name| !self.taken.contains(name))
            .unwrap_or(clean);
        self.taken.insert(name.clone());
        name
    }

    /// The name of a fact's stream: `e_` for an event, `a_` for an
    /// action, and `s_` for a state.
    fn fact(&mut self, fact: &Fact) -> String {
        let base = match fact {
            Fact::Event(name) => format!("e_{name}"),
            Fact::Action {
                system,
                action,
                object,
            } => match object {
                Some(object) => format!("a_{system}_{action}_{object}"),
                None => format!("a_{system}_{action}"),
            },
            Fact::State { subject, value } => format!("s_{subject}_{value}"),
        };
        self.unique(&base)
    }
}

/// The node `name` that computes `monitor`'s `ok` from the facts it reads,
/// named as `ident` names them.
fn node(name: &str, monitor: &Monitor, ident: &BTreeMap<Fact, String>) -> String {
    let mut names = Names::default();
    names.taken.extend(ident.values().cloned());
    let locals: Vec<String> = monitor
        .streams
        .iter()
        .map(|s| names.unique(s.name))
        .collect();
    let print = Print {
        ident,
        locals: &locals,
    };
    let inputs: Vec<&str> = read(monitor).iter().map(|f| ident[f].as_str()).collect();
    let inputs = params(&inputs.join(", "));
    // `ok` is the last stream, and the node's output.
    let (ok, vars) = locals
        .split_last()
        .map_or(("", &[][..]), |(ok, vars)| (ok.as_str(), vars));
    let mut out = format!("node {name} ({inputs}) returns ({ok}: bool);\n");
    if !vars.is_empty() {
        let typed: Vec<String> = vars
            .iter()
            .zip(&monitor.streams)
            .map(|(var, stream)| match stream.def {
                Def::Bool(_) => format!("{var}: bool"),
                Def::Int(_) => format!("{var}: int"),
            })
            .collect();
        out.push_str(&format!("var {};\n", typed.join("; ")));
    }
    out.push_str("let\n");
    for (local, stream) in locals.iter().zip(&monitor.streams) {
        let def = match &stream.def {
            Def::Bool(b) => print.bool(b),
            Def::Int(i) => print.int(i),
        };
        out.push_str(&format!("  {local} = {def};\n"));
    }
    out.push_str("tel\n\n");
    out
}

/// Prints a monitor's definitions as Lustre expressions.
struct Print<'a> {
    ident: &'a BTreeMap<Fact, String>,
    locals: &'a [String],
}

impl Print<'_> {
    fn bool(&self, b: &Bool) -> String {
        match b {
            Bool::Const(value) => format!("{value}"),
            Bool::Fact(fact) => self.ident[fact].clone(),
            Bool::Var(i) => self.locals[*i].clone(),
            Bool::Pre(i, init) => format!("({init} -> pre {})", self.locals[*i]),
            Bool::Not(a) => format!("(not {})", self.bool(a)),
            Bool::And(a, b) => format!("({} and {})", self.bool(a), self.bool(b)),
            Bool::Or(a, b) => format!("({} or {})", self.bool(a), self.bool(b)),
            Bool::Less(a, b) => format!("({} < {})", self.int(a), self.int(b)),
        }
    }

    fn int(&self, i: &Int) -> String {
        match i {
            Int::Const(value) => format!("{value}"),
            Int::Var(v) => self.locals[*v].clone(),
            Int::Pre(v, init) => format!("({init} -> pre {})", self.locals[*v]),
            Int::Ite(c, a, b) => {
                let (c, a, b) = (self.bool(c), self.int(a), self.int(b));
                format!("(if {c} then {a} else {b})")
            }
            Int::Inc(a, cap) => {
                let a = self.int(a);
                format!("(if {a} >= {cap} then {cap} else {a} + 1)")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;
    use core::num::NonZeroU64;

    /// The contract for the requirements in `spec`, over `ontology`, at a
    /// one-tick-per-second tick.
    fn printed(ontology: &str, spec: &str) -> Contract {
        let definitions = entail_dsl::parse(ontology).0.definitions;
        let (parsed, diagnostics) = entail_dsl::parse(spec);
        assert_eq!(diagnostics, [], "{spec}");
        let tick = NonZeroU64::new(1_000_000_000).unwrap();
        let formals: Vec<Formal> = parsed
            .requirements
            .iter()
            .map(|r| crate::formalize(r, tick).unwrap())
            .collect();
        let groups = crate::groups(&definitions, &formals);
        let refs: Vec<&Formal> = formals.iter().collect();
        contract(&refs, &groups)
    }

    #[test]
    fn prints_a_contract_kind2_reads() {
        let ontology = "class T\nstate Mode of T = A | B | C\ninput state Door of T = Open | Shut\n\
                        event E\nevent F\nevent S\naction x\naction shut-down\naction shut_down\n";
        let spec = "req R1 { when E the T shall be A within 1 s }\n\
                    req R2 { while T is Open for 2 s when F the T shall shut-down before S }\n\
                    req R3 { the T shall not shut_down }\n";
        let contract = printed(ontology, spec);
        let expected = "\
node r0 (e_E, s_T_A: bool) returns (ok: bool);
var trigger: bool; response: bool; age: int; owed: int;
let
  trigger = e_E;
  response = s_T_A;
  age = (if (not ((-1 -> pre owed) < 0)) then (if (-1 -> pre owed) >= 1 then 1 else (-1 -> pre owed) + 1) else (if trigger then 0 else -1));
  owed = (if response then -1 else age);
  ok = (not ((not (age < 1)) and (not response)));
tel

node r1 (e_F, e_S, a_T_shut_down, s_T_Open: bool) returns (ok: bool);
var state: bool; held: int; since_start: bool; scope: bool; trigger: bool; response: bool; stop: bool; owed: bool;
let
  state = s_T_Open;
  held = (if state then (if (0 -> pre held) >= 3 then 3 else (0 -> pre held) + 1) else 0);
  since_start = (state and (true -> pre since_start));
  scope = ((2 < held) or since_start);
  trigger = (scope and e_F);
  response = a_T_shut_down;
  stop = (scope and e_S);
  owed = (scope and ((trigger or ((false -> pre owed) and (not stop))) and (not response)));
  ok = (not (stop and (false -> pre owed)));
tel

node r2 (a_T_shut_down_2: bool) returns (ok: bool);
var response: bool;
let
  response = a_T_shut_down_2;
  ok = (not response);
tel

node imported System (e_E, e_F, e_S, s_T_Open, s_T_Shut: bool) returns (a_T_shut_down, a_T_shut_down_2, s_T_A, s_T_B, s_T_C: bool);
(*@contract
  assume \"quiet E\" true -> not (e_E and pre e_E);
  assume \"quiet F\" true -> not (e_F and pre e_F);
  assume \"quiet S\" true -> not (e_S and pre e_S);
  guarantee \"one T.Mode\" (s_T_A or s_T_B or s_T_C) and not (s_T_A and s_T_B) and not (s_T_A and s_T_C) and not (s_T_B and s_T_C);
  assume \"one T.Door\" s_T_Open <> s_T_Shut;
  guarantee \"r0\" r0(e_E, s_T_A);
  guarantee \"r1\" r1(e_F, e_S, a_T_shut_down, s_T_Open);
  guarantee \"r2\" r2(a_T_shut_down_2);
*)
";
        assert_eq!(contract.lustre, expected, "{}", contract.lustre);
        let names = |streams: &[(String, Fact)]| -> Vec<String> {
            streams.iter().map(|(n, _)| n.clone()).collect()
        };
        let inputs = ["e_E", "e_F", "e_S", "s_T_Open", "s_T_Shut"];
        assert_eq!(names(&contract.inputs), inputs);
        let outputs = [
            "a_T_shut_down",
            "a_T_shut_down_2",
            "s_T_A",
            "s_T_B",
            "s_T_C",
        ];
        assert_eq!(names(&contract.outputs), outputs);
        let shut = Fact::State {
            subject: "T".to_string(),
            value: "Shut".to_string(),
        };
        assert_eq!(contract.inputs[4].1, shut);
        assert_eq!(contract.guarantees, ["r0", "r1", "r2"]);
    }

    #[test]
    fn numbers_a_name_until_it_is_free() {
        let mut names = Names::default();
        let given: Vec<String> = ["x", "x_2", "x", "x-", "é"]
            .iter()
            .map(|base| names.unique(base))
            .collect();
        assert_eq!(given, ["x", "x_2", "x_3", "x_", "_"]);
    }
}
