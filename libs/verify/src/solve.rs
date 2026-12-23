//! The port to an SMT solver, and the bounded search that uses it.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::eval::{Trace, Verdict, applies, evaluate};
use crate::formal::Formal;
use crate::groups::Group;
use crate::smt::Encoding;

/// What a solver found for a script.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    /// The assertions can all hold, in a model that gives each constant
    /// the value at its position in [`Solver::check`]'s `constants`.
    Sat(Vec<bool>),
    /// The assertions cannot all hold.
    Unsat,
    /// The solver could not decide, such as when it ran out of time.
    Unknown,
}

/// An SMT solver, which an adapter implements with I/O.
pub trait Solver {
    /// Why the solver gave no answer, such as a missing binary.
    type Error;

    /// Checks `script`, an SMT-LIB script from [`Encoding::smt_lib`] that
    /// ends with `(check-sat)`. When its assertions can hold, it reports
    /// the value of each of `constants`, the script's Boolean constants,
    /// in a model, in the same order. Names are spelled as the script
    /// spells them, bars included, as `|E@3|`, so they can go straight
    /// into `(get-value (...))`. A constant without a value counts as
    /// false, which at worst turns a breaking trace into a
    /// [`Search::Mismatch`].
    ///
    /// z3 5.5.0, given the script and a `get-value` on its standard input,
    /// answers on its first line: `sat`, `unsat`, `unknown`, or, when `-T`
    /// stops it, `timeout`, which is [`Answer::Unknown`]. After `unsat` or
    /// `unknown` it also prints an error for the `get-value`, because there
    /// is no model, and exits with status 1, so judge by the first line
    /// rather than the status. `(get-value ())` is itself an error, so skip
    /// it when `constants` is empty. Another solver may need
    /// `(set-option :produce-models true)` before the script.
    fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, Self::Error>;
}

/// What a bounded search for a breaking trace found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Search {
    /// The solver found no trace of that many ticks that keeps the
    /// quiet-tick assumption and one value of each group, and breaks the
    /// requirement. A longer one still might. Unlike [`Search::Breaks`], this rests on the solver's
    /// word alone, since there is no trace to check, so report it as what
    /// the solver found, not as proof.
    Holds,
    /// The solver could not decide.
    Unknown,
    /// This trace breaks the requirement: the response failed for the
    /// trigger at tick `trigger`, as tick `at` shows, as [`Verdict::Fails`]
    /// says.
    Breaks {
        trace: Trace,
        trigger: usize,
        at: usize,
    },
    /// The solver's model is a trace that [`evaluate`] does not fail, as
    /// `verdict` shows, so the solver, its adapter, or the encoding has a
    /// bug.
    Mismatch { trace: Trace, verdict: Verdict },
}

/// Asks `solver` for a trace `ticks` ticks long that keeps the quiet-tick
/// assumption and exactly one value of each of `groups` at every tick,
/// and breaks `formal`, and checks any it finds with [`evaluate`]. With
/// `ticks` zero there is only the empty trace, which every requirement
/// holds on, so the answer is always [`Search::Holds`].
pub fn search<S: Solver>(
    formal: &Formal,
    groups: &[Group],
    ticks: usize,
    solver: &mut S,
) -> Result<Search, S::Error> {
    let mut encoding = Encoding::over(ticks);
    let holds = encoding.holds(formal);
    let broken = encoding.not(holds);
    let quiet = encoding.quiet(formal);
    let exclusive = encoding.exclusive(groups);
    let script = encoding.smt_lib(&[quiet, exclusive, broken]);
    let values = match solver.check(&script, &encoding.constants())? {
        Answer::Sat(values) => values,
        Answer::Unsat => return Ok(Search::Holds),
        Answer::Unknown => return Ok(Search::Unknown),
    };
    let trace = encoding.trace(&values);
    Ok(match evaluate(formal, groups, &trace) {
        Verdict::Fails { trigger, at } => Search::Breaks { trace, trigger, at },
        verdict => Search::Mismatch { trace, verdict },
    })
}

/// Whether a requirement can apply in a run that meets the others.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Vacuity {
    /// In this trace, every other requirement holds and the requirement
    /// applies, as [`applies`] says.
    Applies { trace: Trace },
    /// The solver found no trace of that many ticks, keeping the quiet-tick
    /// assumption and one value of each group, where the others hold and
    /// the requirement applies: within that bound it holds only
    /// vacuously, which usually means a wrong state or event, or that the
    /// product lacks one of the requirement's features. An
    /// `eventually` with no `while` scope is always vacuous, because no
    /// bounded trace can show that its response never comes. A longer
    /// trace still might let it apply, and this rests on the solver's word
    /// alone.
    Vacuous,
    /// The solver could not decide.
    Unknown,
    /// The solver's model is a trace where the requirement does not apply,
    /// or another requirement does not hold, or that [`evaluate`] does not
    /// judge, so the solver, its adapter, or the encoding has a bug.
    Mismatch { trace: Trace },
}

/// Asks `solver` whether `formal` can apply in a run `ticks` ticks long
/// that meets every one of `others`, keeps the quiet-tick assumption for
/// all of them, and holds exactly one value of each of `groups` at every
/// tick, in a product with `features`. The solver chooses everything else,
/// events and the system's choices alike, because the question is whether
/// the requirement can ever apply. It
/// checks any trace it gets with [`evaluate`] and [`applies`].
pub fn vacuity<S: Solver>(
    formal: &Formal,
    others: &[Formal],
    groups: &[Group],
    features: &BTreeSet<String>,
    ticks: usize,
    solver: &mut S,
) -> Result<Vacuity, S::Error> {
    let mut encoding = Encoding::over(ticks);
    encoding.fix_features(features);
    let mut asserts = Vec::from([encoding.applies(formal), encoding.quiet(formal)]);
    for other in others {
        asserts.push(encoding.holds(other));
        asserts.push(encoding.quiet(other));
    }
    asserts.push(encoding.exclusive(groups));
    let script = encoding.smt_lib(&asserts);
    let values = match solver.check(&script, &encoding.constants())? {
        Answer::Sat(values) => values,
        Answer::Unsat => return Ok(Vacuity::Vacuous),
        Answer::Unknown => return Ok(Vacuity::Unknown),
    };
    let mut trace = encoding.trace(&values);
    trace.features = features.clone();
    let judged = !matches!(
        evaluate(formal, groups, &trace),
        Verdict::Burst { .. } | Verdict::NotOneValue { .. }
    );
    let held = others
        .iter()
        .all(|other| evaluate(other, groups, &trace) == Verdict::Holds);
    Ok(if judged && held && applies(formal, &trace) {
        Vacuity::Applies { trace }
    } else {
        Vacuity::Mismatch { trace }
    })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::formal::{Fact, Mode, Timing};
    use alloc::collections::{BTreeMap, BTreeSet};
    use alloc::string::ToString;
    use alloc::vec;
    use alloc::vec::Vec;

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

    /// The tokens of one line of SMT-LIB: parentheses, `|quoted|`
    /// symbols with their bars, and bare words.
    fn tokens(line: &str) -> Vec<String> {
        let mut tokens = Vec::new();
        let mut chars = line.chars().peekable();
        while let Some(c) = chars.next() {
            let mut token = String::from(c);
            match c {
                '(' | ')' => {}
                ' ' => continue,
                '|' => {
                    for c in chars.by_ref() {
                        token.push(c);
                        if c == '|' {
                            break;
                        }
                    }
                }
                _ => {
                    while let Some(&c) = chars.peek().filter(|&&c| !" ()".contains(c)) {
                        token.push(c);
                        chars.next();
                    }
                }
            }
            tokens.push(token);
        }
        tokens
    }

    /// An SMT-LIB expression, for the `forall` assertions [`Brute`]
    /// evaluates.
    enum Sexp {
        Word(String),
        List(Vec<Sexp>),
    }

    impl Sexp {
        /// The expression that starts at `tokens[*at]`, moving `at` past it.
        fn read(tokens: &[String], at: &mut usize) -> Sexp {
            let token = &tokens[*at];
            *at += 1;
            if token != "(" {
                return Sexp::Word(token.clone());
            }
            let mut items = Vec::new();
            while tokens[*at] != ")" {
                items.push(Sexp::read(tokens, at));
            }
            *at += 1;
            Sexp::List(items)
        }

        fn list(&self) -> &[Sexp] {
            match self {
                Sexp::List(items) => items,
                Sexp::Word(word) => panic!("{word}"),
            }
        }

        fn word(&self) -> &str {
            match self {
                Sexp::Word(word) => word,
                Sexp::List(_) => panic!("a list"),
            }
        }

        /// Its value with each name in `env` bound, trying every value of
        /// the variables a `forall` binds.
        fn value(&self, env: &BTreeMap<String, bool>) -> bool {
            let items = match self {
                Sexp::Word(word) => {
                    return match word.as_str() {
                        "true" => true,
                        "false" => false,
                        name => env[name],
                    };
                }
                Sexp::List(items) => items,
            };
            let args = &items[1..];
            match items[0].word() {
                "not" => !args[0].value(env),
                "and" => args.iter().all(|a| a.value(env)),
                "or" => args.iter().any(|a| a.value(env)),
                "let" => {
                    let mut inner = env.clone();
                    for bind in args[0].list() {
                        let bind = bind.list();
                        inner.insert(bind[0].word().to_string(), bind[1].value(env));
                    }
                    args[1].value(&inner)
                }
                "forall" => {
                    let vars: Vec<&str> =
                        args[0].list().iter().map(|v| v.list()[0].word()).collect();
                    assert!(vars.len() < 16, "{} bound", vars.len());
                    (0u32..1 << vars.len()).all(|mask| {
                        let mut inner = env.clone();
                        for (i, var) in vars.iter().enumerate() {
                            inner.insert(var.to_string(), mask >> i & 1 == 1);
                        }
                        args[1].value(&inner)
                    })
                }
                other => panic!("{other}"),
            }
        }
    }

    /// A solver that reads the script itself, independently of the
    /// encoding's code, and tries every assignment of the constants in
    /// turn: from all false up, or with `downward` from all true down, so
    /// models differ in which facts they make true.
    pub(crate) struct Brute {
        pub(crate) downward: bool,
    }

    impl Solver for Brute {
        type Error = ();

        fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, ()> {
            let lines: Vec<Vec<String>> = script.lines().map(tokens).collect();
            assert!(lines.last().unwrap()[1].starts_with("check-sat"));
            let k = constants.len();
            assert!(k < 20, "{k} constants");
            let masks = 0u32..1 << k;
            let order: Vec<u32> = if self.downward {
                masks.rev().collect()
            } else {
                masks.collect()
            };
            'masks: for mask in order {
                let mut env: BTreeMap<&str, bool> = BTreeMap::new();
                for line in &lines {
                    let value = |word: &String| match word.as_str() {
                        "true" => true,
                        "false" => false,
                        name => env[name],
                    };
                    match line[1].as_str() {
                        "set-logic" | "check-sat" | "check-sat-using" => {}
                        "declare-const" => {
                            let position = constants.iter().position(|c| *c == line[2]);
                            let i = position.expect("a constant the solver was not told of");
                            env.insert(&line[2], mask >> i & 1 == 1);
                        }
                        "define-fun" => {
                            // `( define-fun name ( ) Bool body )`
                            let body = &line[6..line.len() - 1];
                            let result = match body {
                                [word] => value(word),
                                [open, op, args @ .., close] if open == "(" && close == ")" => {
                                    let mut values = args.iter().map(value);
                                    match op.as_str() {
                                        "not" => !values.next().unwrap(),
                                        "and" => values.all(|v| v),
                                        "or" => values.any(|v| v),
                                        other => panic!("{other}"),
                                    }
                                }
                                other => panic!("{other:?}"),
                            };
                            env.insert(&line[2], result);
                        }
                        "assert" if line[2] == "(" => {
                            let free: BTreeMap<String, bool> =
                                env.iter().map(|(k, &v)| (k.to_string(), v)).collect();
                            let mut at = 2;
                            let tree = Sexp::read(line, &mut at);
                            if !tree.value(&free) {
                                continue 'masks;
                            }
                        }
                        "assert" if !value(&line[2]) => continue 'masks,
                        "assert" => {}
                        other => panic!("{other}"),
                    }
                }
                let values = (0..k).map(|i| mask >> i & 1 == 1);
                return Ok(Answer::Sat(values.collect()));
            }
            Ok(Answer::Unsat)
        }
    }

    /// Every trace `n` ticks long over `E`, `S`, `x`, and `T` is `On`,
    /// with and without feature `D`.
    fn every_trace(n: usize) -> Vec<Trace> {
        let facts = [event("E"), event("S"), x(), on()];
        let bits = n * facts.len() + 1;
        (0u32..1 << bits)
            .map(|mask| {
                let mut ticks = vec![BTreeSet::new(); n];
                for (t, facts_at) in ticks.iter_mut().enumerate() {
                    for (f, fact) in facts.iter().enumerate() {
                        if mask >> (t * facts.len() + f) & 1 == 1 {
                            facts_at.insert(fact.clone());
                        }
                    }
                }
                let mut features = BTreeSet::new();
                if mask >> (bits - 1) & 1 == 1 {
                    features.insert("D".to_string());
                }
                Trace { features, ticks }
            })
            .collect()
    }

    fn formal(trigger: Option<&str>, timing: Timing) -> Formal {
        Formal {
            features: Vec::new(),
            scope: Vec::new(),
            trigger: trigger.map(str::to_string),
            timing,
            response: x(),
        }
    }

    #[test]
    fn finds_a_breaking_trace_exactly_when_one_exists() {
        let mut featured = formal(None, Timing::Always);
        featured.features.push("D".to_string());
        let mut eventually = formal(Some("E"), Timing::Eventually);
        eventually.scope.push(Mode {
            fact: on(),
            held: 0,
        });
        let mut scoped = formal(Some("E"), Timing::Within(1));
        scoped.scope.push(Mode {
            fact: on(),
            held: 1,
        });
        let formals = [
            formal(Some("E"), Timing::Immediately),
            formal(Some("E"), Timing::Within(1)),
            // Never due in 3 ticks, so nothing breaks it.
            formal(Some("E"), Timing::Within(5)),
            formal(Some("E"), Timing::Until("S".to_string())),
            formal(Some("E"), Timing::Before("E".to_string())),
            formal(None, Timing::Every(2)),
            featured,
            scoped,
            // Never due with no scope to close, and due once one does.
            formal(Some("E"), Timing::Eventually),
            eventually,
        ];
        let n = 3;
        let traces = every_trace(n);
        let mut held = 0;
        for formal in &formals {
            let breakable = traces
                .iter()
                .any(|trace| matches!(evaluate(formal, &[], trace), Verdict::Fails { .. }));
            held += usize::from(!breakable);
            for downward in [false, true] {
                let found = search(formal, &[], n, &mut Brute { downward }).unwrap();
                match &found {
                    Search::Breaks { trace, .. } => {
                        assert!(breakable, "{formal:?}");
                        assert_eq!(trace.ticks.len(), n);
                    }
                    Search::Holds => assert!(!breakable, "{formal:?}"),
                    other => panic!("{formal:?} with downward {downward}: {other:?}"),
                }
            }
        }
        assert_eq!(held, 2);
    }

    fn off() -> Fact {
        Fact::State {
            subject: "T".to_string(),
            value: "Off".to_string(),
        }
    }

    fn mode() -> Group {
        Group {
            subject: "T".to_string(),
            name: "Mode".to_string(),
            values: ["On".to_string(), "Off".to_string()].into(),
            input: false,
        }
    }

    #[test]
    fn a_requirement_whose_scope_the_others_rule_out_is_vacuous() {
        // `while T is On the T shall x immediately`, beside `the T shall be
        // Off`: with one value of `Mode` at a time, T is never On.
        let mut on_x = formal(None, Timing::Immediately);
        on_x.scope.push(Mode {
            fact: on(),
            held: 0,
        });
        let mut always_off = formal(None, Timing::Always);
        always_off.response = off();
        let others = [always_off];
        for downward in [false, true] {
            let mut brute = Brute { downward };
            let found = vacuity(&on_x, &others, &[mode()], &BTreeSet::new(), 3, &mut brute);
            assert_eq!(found, Ok(Vacuity::Vacuous));
            // Alone, or without the group, it can apply.
            for (others, groups) in [(&[][..], &[mode()][..]), (&others[..], &[][..])] {
                let found =
                    vacuity(&on_x, others, groups, &BTreeSet::new(), 3, &mut brute).unwrap();
                let Vacuity::Applies { trace } = found else {
                    panic!("{found:?}");
                };
                assert!(trace.ticks.iter().any(|t| t.contains(&on())));
                assert!(applies(&on_x, &trace));
            }
        }
    }

    #[test]
    fn a_deadline_past_the_trace_never_applies() {
        for downward in [false, true] {
            let mut brute = Brute { downward };
            let late = formal(Some("E"), Timing::Within(3));
            assert_eq!(
                vacuity(&late, &[], &[], &BTreeSet::new(), 3, &mut brute),
                Ok(Vacuity::Vacuous)
            );
            let due = formal(Some("E"), Timing::Within(2));
            let found = vacuity(&due, &[], &[], &BTreeSet::new(), 3, &mut brute).unwrap();
            assert!(matches!(found, Vacuity::Applies { .. }), "{found:?}");
            // An `eventually` with no scope to close is never due, so it
            // is vacuous within any bound; with a scope that can close, it
            // can apply.
            let eventually = formal(Some("E"), Timing::Eventually);
            assert_eq!(
                vacuity(&eventually, &[], &[], &BTreeSet::new(), 3, &mut brute),
                Ok(Vacuity::Vacuous)
            );
            let mut scoped = eventually.clone();
            scoped.scope.push(Mode {
                fact: on(),
                held: 0,
            });
            let found = vacuity(&scoped, &[], &[], &BTreeSet::new(), 3, &mut brute).unwrap();
            let Vacuity::Applies { trace } = found else {
                panic!("{found:?}");
            };
            assert!(applies(&scoped, &trace));
            assert!(trace.ticks.iter().any(|t| !t.contains(&on())));
        }
    }

    #[test]
    fn applies_only_in_a_product_with_its_features() {
        let mut featured = formal(Some("E"), Timing::Immediately);
        featured.features.push("D".to_string());
        let with =
            |names: &[&str]| -> BTreeSet<String> { names.iter().map(|n| n.to_string()).collect() };
        for downward in [false, true] {
            let mut brute = Brute { downward };
            let found = vacuity(&featured, &[], &[], &with(&[]), 2, &mut brute);
            assert_eq!(found, Ok(Vacuity::Vacuous));
            let found = vacuity(&featured, &[], &[], &with(&["D"]), 2, &mut brute).unwrap();
            let Vacuity::Applies { trace } = found else {
                panic!("{found:?}");
            };
            assert_eq!(trace.features, with(&["D"]));
            // `E` makes T On, and in a product with D, T is never On, so
            // `E` never occurs there. Were features the solver's choice,
            // it would turn D off and let `E` occur.
            let mut on_e = formal(Some("E"), Timing::Immediately);
            on_e.response = on();
            let mut never_on = formal(None, Timing::Never);
            never_on.response = on();
            never_on.features.push("D".to_string());
            let others = [on_e, never_on];
            let plain = formal(Some("E"), Timing::Immediately);
            let found = vacuity(&plain, &others, &[], &with(&["D"]), 2, &mut brute);
            assert_eq!(found, Ok(Vacuity::Vacuous));
            let found = vacuity(&plain, &others, &[], &with(&[]), 2, &mut brute).unwrap();
            assert!(matches!(found, Vacuity::Applies { .. }), "{found:?}");
        }
    }

    #[test]
    fn flags_a_model_that_does_not_show_it_applying() {
        let immediately = formal(Some("E"), Timing::Immediately);
        let never = [formal(None, Timing::Never)];
        let check = |others: &[Formal], named| {
            let found = vacuity(
                &immediately,
                others,
                &[],
                &BTreeSet::new(),
                2,
                &mut Named(named),
            )
            .unwrap();
            matches!(found, Vacuity::Mismatch { .. })
        };
        // No trigger, so it does not apply.
        assert!(check(&[], &[]));
        assert!(!check(&[], &["|E@0|"]));
        // Another requirement fails.
        assert!(check(&never, &["|E@0|", "|T.x@0|"]));
        assert!(!check(&never, &["|E@0|"]));
        // A burst of its trigger, or two values of a group.
        assert!(check(&[], &["|E@0|", "|E@1|"]));
        let mut held = immediately.clone();
        held.response = on();
        let found = vacuity(
            &held,
            &[],
            &[mode()],
            &BTreeSet::new(),
            1,
            &mut Named(&["|E@0|", "|T=On@0|", "|T=Off@0|"]),
        );
        assert!(matches!(found, Ok(Vacuity::Mismatch { .. })), "{found:?}");
        let found = vacuity(
            &held,
            &[],
            &[mode()],
            &BTreeSet::new(),
            1,
            &mut Named(&["|E@0|", "|T=On@0|"]),
        );
        assert!(matches!(found, Ok(Vacuity::Applies { .. })), "{found:?}");
        let mut unknown = Fixed(Ok(Answer::Unknown));
        assert_eq!(
            vacuity(&immediately, &[], &[], &BTreeSet::new(), 2, &mut unknown),
            Ok(Vacuity::Unknown)
        );
        let mut broken = Fixed(Err("no z3"));
        assert_eq!(
            vacuity(&immediately, &[], &[], &BTreeSet::new(), 2, &mut broken),
            Err("no z3")
        );
    }

    #[test]
    fn searches_only_traces_with_one_value_per_group() {
        // `while T is On the T shall not be Off` breaks only if T can be
        // both, which its group rules out.
        let off = Fact::State {
            subject: "T".to_string(),
            value: "Off".to_string(),
        };
        let mut formal = formal(None, Timing::Never);
        formal.response = off.clone();
        formal.scope.push(Mode {
            fact: on(),
            held: 0,
        });
        let mode = Group {
            subject: "T".to_string(),
            name: "Mode".to_string(),
            values: ["On".to_string(), "Off".to_string()].into(),
            input: false,
        };
        for downward in [false, true] {
            let free = search(&formal, &[], 2, &mut Brute { downward }).unwrap();
            let Search::Breaks { trace, .. } = free else {
                panic!("{free:?}");
            };
            assert!(
                trace
                    .ticks
                    .iter()
                    .any(|t| t.contains(&on()) && t.contains(&off))
            );
            let grouped = search(
                &formal,
                core::slice::from_ref(&mode),
                2,
                &mut Brute { downward },
            );
            assert_eq!(grouped, Ok(Search::Holds));
        }
        // A model that breaks the group is the solver's or encoding's bug.
        let found = search(&formal, &[mode], 2, &mut Named(&["|T=On@0|", "|T=Off@0|"])).unwrap();
        let Search::Mismatch { verdict, .. } = found else {
            panic!("{found:?}");
        };
        let expected = Verdict::NotOneValue {
            subject: "T".to_string(),
            group: "Mode".to_string(),
            tick: 0,
        };
        assert_eq!(verdict, expected);
    }

    #[test]
    fn reports_where_the_trace_breaks_it() {
        // Searching downward, the first model makes every constant true,
        // so `x` happens at both ticks, and `never` fails at the first.
        let never = formal(None, Timing::Never);
        let found = search(&never, &[], 2, &mut Brute { downward: true }).unwrap();
        let mut facts = BTreeSet::new();
        facts.insert(x());
        let trace = Trace {
            features: BTreeSet::new(),
            ticks: vec![facts.clone(), facts],
        };
        assert_eq!(
            found,
            Search::Breaks {
                trace,
                trigger: 0,
                at: 0
            }
        );
    }

    /// A solver that gives the same answer to every script.
    pub(crate) struct Fixed(pub(crate) Result<Answer, &'static str>);

    impl Solver for Fixed {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            self.0.clone()
        }
    }

    #[test]
    fn passes_on_what_the_solver_could_not_decide() {
        let within = formal(Some("E"), Timing::Within(1));
        let mut unknown = Fixed(Ok(Answer::Unknown));
        assert_eq!(search(&within, &[], 3, &mut unknown), Ok(Search::Unknown));
        let mut broken = Fixed(Err("no z3"));
        assert_eq!(search(&within, &[], 3, &mut broken), Err("no z3"));
    }

    /// A solver whose model makes the constants it names true.
    pub(crate) struct Named(pub(crate) &'static [&'static str]);

    impl Solver for Named {
        type Error = ();

        fn check(&mut self, _: &str, constants: &[String]) -> Result<Answer, ()> {
            let values = constants.iter().map(|c| self.0.contains(&c.as_str()));
            Ok(Answer::Sat(values.collect()))
        }
    }

    #[test]
    fn flags_a_model_the_evaluator_does_not_fail() {
        // Without `x`, `never` holds, and with no values every constant is
        // false.
        let never = formal(None, Timing::Never);
        let found = search(&never, &[], 2, &mut Fixed(Ok(Answer::Sat(Vec::new())))).unwrap();
        let trace = Trace {
            features: BTreeSet::new(),
            ticks: vec![BTreeSet::new(); 2],
        };
        let verdict = Verdict::Holds;
        assert_eq!(found, Search::Mismatch { trace, verdict });
        // A trigger on adjacent ticks breaks the quiet-tick assumption.
        let immediately = formal(Some("E"), Timing::Immediately);
        let found = search(&immediately, &[], 2, &mut Named(&["|E@0|", "|E@1|"])).unwrap();
        let Search::Mismatch { verdict, .. } = found else {
            panic!("{found:?}");
        };
        let tick = 1;
        let event = "E".to_string();
        assert_eq!(verdict, Verdict::Burst { event, tick });
    }
}
