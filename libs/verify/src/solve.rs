//! The port to an SMT solver, and the vacuity check that uses it.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::eval::{Trace, Verdict, applies, evaluate, moved};
use crate::formal::Formal;
use crate::groups::Group;
use crate::slots::Slots;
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
    /// ends with `(check-sat)` or `(check-sat-using ...)`. When its
    /// assertions can hold, it reports the value of each of `constants`,
    /// the script's Boolean constants, in a model, in the same order.
    /// Names are spelled as the script spells them, bars included, as
    /// `|E@1|`, so they can go straight
    /// into `(get-value (...))`. A constant without a value counts as
    /// false, which at worst turns a model into a mismatch.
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

/// Whether a requirement can apply and hold in a step beside the others.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Vacuity {
    /// In this step every requirement holds, the state keeps its frame,
    /// and the requirement applies, as [`applies`] says.
    Applies { trace: Trace },
    /// The solver found no step from a state that meets the invariants
    /// where every requirement holds and this one applies: it can never
    /// be tested, which usually means a wrong state or event, a state its
    /// own trigger can never leave, or that the product lacks one of its
    /// components. This rests on the solver's word alone.
    Vacuous,
    /// The solver could not decide.
    Unknown,
    /// The solver's model is a step where the requirement does not apply,
    /// or a requirement does not hold, or that [`evaluate`] or [`moved`]
    /// rejects, so the solver, its adapter, or the encoding has a bug.
    Mismatch { trace: Trace },
}

/// Asks `solver` whether the requirement at `index` in `formals` can apply
/// in a step that meets every one of `formals`, keeps their frame, starts
/// with at most one event, and holds exactly one value of each of `groups`
/// at each tick, in a product with `components` whose kinds' instances
/// sit in `slots`. The solver chooses
/// everything, the environment's facts and the system's alike, because the
/// question is whether the requirement can ever be tested. It checks any
/// step it gets with [`evaluate`], [`moved`], and [`applies`].
pub fn vacuity<S: Solver>(
    formals: &[Formal],
    index: usize,
    groups: &[Group],
    components: &BTreeSet<String>,
    slots: &Slots,
    solver: &mut S,
) -> Result<Vacuity, S::Error> {
    let mut encoding = Encoding::step(slots);
    encoding.fix_components(components);
    let mut asserts = Vec::from([
        encoding.applies(&formals[index]),
        encoding.exclusive(groups),
        encoding.single_event(formals),
        encoding.tree(&crate::formal::events(formals)),
        encoding.frame(formals, groups),
    ]);
    asserts.extend(formals.iter().map(|f| encoding.holds(f)));
    let script = encoding.smt_lib(&asserts);
    let values = match solver.check(&script, &encoding.constants())? {
        Answer::Sat(values) => values,
        Answer::Unsat => return Ok(Vacuity::Vacuous),
        Answer::Unknown => return Ok(Vacuity::Unknown),
    };
    let mut trace = encoding.trace(&values);
    trace.components = components.clone();
    let held = formals
        .iter()
        .all(|f| evaluate(f, groups, &trace) == Verdict::Holds);
    let kept = moved(formals, groups, &trace).is_none();
    Ok(if held && kept && applies(&formals[index], &trace) {
        Vacuity::Applies { trace }
    } else {
        Vacuity::Mismatch { trace }
    })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::formal::{Formal, Trigger};
    use crate::smt::tests::{event, groups, judged, pool, state, universe, x};
    use alloc::collections::{BTreeMap, BTreeSet};
    use alloc::string::ToString;
    use alloc::vec::Vec;
    use entail_dsl::Quantifier;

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
        /// the variables a `forall` binds. Names it binds are added to
        /// `env` while their body is read, and taken out after.
        fn value(&self, env: &mut BTreeMap<String, bool>) -> bool {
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
                    // Every binding reads the names outside the `let`.
                    let binds: Vec<(String, bool)> = args[0]
                        .list()
                        .iter()
                        .map(|bind| {
                            let bind = bind.list();
                            (bind[0].word().to_string(), bind[1].value(env))
                        })
                        .collect();
                    for (name, value) in &binds {
                        assert!(env.insert(name.clone(), *value).is_none(), "{name}");
                    }
                    let value = args[1].value(env);
                    for (name, _) in &binds {
                        env.remove(name);
                    }
                    value
                }
                "forall" => {
                    let vars: Vec<&str> =
                        args[0].list().iter().map(|v| v.list()[0].word()).collect();
                    assert!(vars.len() < 16, "{} bound", vars.len());
                    let all = (0u32..1 << vars.len()).all(|mask| {
                        for (i, var) in vars.iter().enumerate() {
                            env.insert(var.to_string(), mask >> i & 1 == 1);
                        }
                        args[1].value(env)
                    });
                    for var in &vars {
                        env.remove(*var);
                    }
                    all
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
            // Each `forall` assertion, read once, by its line.
            let trees: BTreeMap<usize, Sexp> = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| line[1] == "assert" && line[2] == "(")
                .map(|(n, line)| (n, Sexp::read(line, &mut 2)))
                .collect();
            let k = constants.len();
            assert!(k < 20, "{k} constants");
            let masks = 0u32..1 << k;
            let order: Vec<u32> = if self.downward {
                masks.rev().collect()
            } else {
                masks.collect()
            };
            'masks: for mask in order {
                let mut env: BTreeMap<String, bool> = BTreeMap::new();
                for (n, line) in lines.iter().enumerate() {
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
                            env.insert(line[2].clone(), mask >> i & 1 == 1);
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
                            env.insert(line[2].clone(), result);
                        }
                        "assert" if line[2] == "(" => {
                            if !trees[&n].value(&mut env) {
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

    /// Whether, by the evaluator alone, some step of `universe` in a
    /// product with `components` meets every one of `formals`, keeps their
    /// frame, and lets the one at `index` apply.
    fn can_apply(formals: &[Formal], index: usize, components: &BTreeSet<String>) -> bool {
        let groups = groups();
        universe().iter().any(|trace| {
            trace.components == *components
                && judged(&groups, trace)
                && formals
                    .iter()
                    .all(|f| evaluate(f, &groups, trace) == Verdict::Holds)
                && moved(formals, &groups, trace).is_none()
                && applies(&formals[index], trace)
        })
    }

    #[test]
    fn finds_a_step_where_it_applies_exactly_when_one_exists() {
        let pool = pool();
        let groups = groups();
        let mut vacuous = 0;
        for (i, a) in pool.iter().enumerate().step_by(7) {
            for b in pool[i..].iter().step_by(11) {
                let formals = [a.clone(), b.clone()];
                for components in [BTreeSet::new(), BTreeSet::from(["D".to_string()])] {
                    let mut brute = Brute {
                        downward: i % 2 == 0,
                    };
                    let found = vacuity(
                        &formals,
                        0,
                        &groups,
                        &components,
                        &Slots::default(),
                        &mut brute,
                    )
                    .unwrap();
                    let expected = can_apply(&formals, 0, &components);
                    match found {
                        Vacuity::Applies { trace } => {
                            assert!(expected, "{formals:?}");
                            assert!(applies(&formals[0], &trace));
                        }
                        Vacuity::Vacuous => {
                            assert!(!expected, "{formals:?} {components:?}");
                            vacuous += 1;
                        }
                        other => panic!("{other:?}"),
                    }
                }
            }
        }
        // Enough of both answers that each was tested.
        assert!(vacuous > 20, "{vacuous}");
    }

    #[test]
    fn a_state_change_its_own_conditions_rule_out_never_applies() {
        // While Off, on E, be On: fine. While Off, on E, be On, beside an
        // invariant that T is never On: it can apply, but never hold.
        let groups = groups();
        let change = Formal {
            components: Vec::new(),
            scope: Vec::from([Vec::from([state("Off")])]),
            trigger: Some(Trigger::Event("E".to_string())),
            negated: false,
            response: Vec::from([state("On")]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let never_on = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: None,
            negated: true,
            response: Vec::from([state("On")]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let none = BTreeSet::new();
        let mut brute = Brute { downward: false };
        let alone = vacuity(
            core::slice::from_ref(&change),
            0,
            &groups,
            &none,
            &Slots::default(),
            &mut brute,
        )
        .unwrap();
        let Vacuity::Applies { trace } = alone else {
            panic!("{alone:?}");
        };
        assert!(trace.ticks[0].contains(&state("Off")) && trace.ticks[1].contains(&state("On")));
        assert!(trace.ticks[1].contains(&event("E")));
        let both = [change, never_on];
        let found = vacuity(&both, 0, &groups, &none, &Slots::default(), &mut brute).unwrap();
        assert_eq!(found, Vacuity::Vacuous);
    }

    /// A solver that gives the same answer to every script.
    pub(crate) struct Fixed(pub(crate) Result<Answer, &'static str>);

    impl Solver for Fixed {
        type Error = &'static str;

        fn check(&mut self, _: &str, _: &[String]) -> Result<Answer, &'static str> {
            self.0.clone()
        }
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
    fn passes_on_what_the_solver_cannot_do_and_flags_a_wrong_model() {
        let groups = groups();
        let formal = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: Some(Trigger::Event("E".to_string())),
            negated: false,
            response: Vec::from([x()]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let formals = [formal];
        let none = BTreeSet::new();
        let mut unknown = Fixed(Ok(Answer::Unknown));
        assert_eq!(
            vacuity(&formals, 0, &groups, &none, &Slots::default(), &mut unknown),
            Ok(Vacuity::Unknown)
        );
        let mut broken = Fixed(Err("no z3"));
        assert_eq!(
            vacuity(&formals, 0, &groups, &none, &Slots::default(), &mut broken),
            Err("no z3")
        );
        // A model with no states, or where it does not apply, or where it
        // breaks, or where a state moves.
        for named in [
            &[][..],
            &["|T=On@0|", "|T=On@1|", "|T=Hot@0|", "|T=Hot@1|"],
            &["|E@1|", "|T=On@0|", "|T=On@1|", "|T=Hot@0|", "|T=Hot@1|"],
            &[
                "|E@1|",
                "|T.x@1|",
                "|T=On@0|",
                "|T=Off@1|",
                "|T=Hot@0|",
                "|T=Hot@1|",
            ],
        ] {
            let found = vacuity(
                &formals,
                0,
                &groups,
                &none,
                &Slots::default(),
                &mut Named(named),
            )
            .unwrap();
            assert!(matches!(found, Vacuity::Mismatch { .. }), "{named:?}");
        }
        let right = &[
            "|E@1|",
            "|T.x@1|",
            "|T=On@0|",
            "|T=On@1|",
            "|T=Hot@0|",
            "|T=Hot@1|",
        ];
        let found = vacuity(
            &formals,
            0,
            &groups,
            &none,
            &Slots::default(),
            &mut Named(right),
        )
        .unwrap();
        assert!(matches!(found, Vacuity::Applies { .. }), "{found:?}");
    }
}
