//! entail-verify's [`Solver`] port, implemented by running the z3 binary.
//!
//! Each [`Solver::check`] starts `z3 -in`, writes the script and a
//! `(get-value ...)` for its constants to z3's standard input, and reads
//! the answer from its first line of output, as the port's docs describe
//! for z3 5.5.0, the version `.agents/setup` installs. Before the script
//! it lifts z3's cap on rounds of model-based quantifier instantiation,
//! 1,000 by default, so a query with `forall` runs until it is decided or
//! the timeout stops it, rather than giving up as `unknown` early. z3 exits
//! with status
//! 1 after `unsat` or `unknown`, because the `get-value` then has no model,
//! so the status is ignored and the output decides.

use std::fmt;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::{Command, ExitStatus, Stdio};

use entail_verify::{Answer, Solver};

/// The z3 binary, and how long each check may run.
#[derive(Debug, Clone)]
pub struct Z3 {
    /// The program to run: a path, or a name found on `PATH`.
    pub program: PathBuf,
    /// The most whole seconds a check may take, passed as z3's `-T`; a
    /// check that runs out is [`Answer::Unknown`]. `None` waits for z3, and
    /// so does `Some(0)`, because z3 reads `-T:0` as no limit.
    pub timeout_secs: Option<u32>,
}

impl Z3 {
    /// The `z3` on `PATH`, with no time limit.
    pub fn on_path() -> Self {
        Z3 {
            program: PathBuf::from("z3"),
            timeout_secs: None,
        }
    }
}

/// Why z3 gave no answer.
#[derive(Debug)]
pub enum Error {
    /// The program could not be started or talked to, such as when it is
    /// missing.
    Run { program: PathBuf, error: io::Error },
    /// The program's output was not an answer: a script error, values that
    /// do not match the constants asked for, or nothing, as when z3
    /// crashes. entail writes the script, so this is a bug in entail or a
    /// z3 other than 5.5.0, never the spec author's mistake.
    Output { status: ExitStatus, output: String },
}

impl Error {
    /// The line of the output that says most: z3's first `(error ...)`,
    /// else its first line that is not blank.
    fn gist(output: &str) -> &str {
        let mut lines = output.lines().map(str::trim).filter(|l| !l.is_empty());
        let first = lines.clone().next();
        let error = lines.find(|l| l.starts_with("(error"));
        error.or(first).unwrap_or("no output")
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Run { program, error } => {
                let program = program.display();
                write!(f, "cannot run z3 as `{program}`: {error}")
            }
            Error::Output { status, output } => {
                let gist = Error::gist(output);
                write!(
                    f,
                    "z3 gave no answer ({status}): {gist}; entail wrote the script, \
                     so this is a bug in entail or a z3 other than 5.5.0"
                )
            }
        }
    }
}

impl std::error::Error for Error {}

impl Solver for Z3 {
    type Error = Error;

    fn check(&mut self, script: &str, constants: &[String]) -> Result<Answer, Error> {
        let mut command = Command::new(&self.program);
        command.arg("-in");
        // z3 reads `-T:0` as no limit, which leaving it out also means.
        if let Some(secs) = self.timeout_secs.filter(|&secs| secs > 0) {
            command.arg(format!("-T:{secs}"));
        }
        let run = |error| Error::Run {
            program: self.program.clone(),
            error,
        };
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(run)?;
        let input = input(script, constants);
        let mut stdin = child.stdin.take().expect("stdin is piped");
        // Written from another thread, so z3 can never block on a full
        // output pipe while this one is still writing. z3 stops reading
        // while it solves, so when `-T` stops it before it has read a long
        // `get-value`, the write fails although `timeout` is a good answer.
        // The output decides, so the write's result is dropped; without an
        // answer, the exit status and output say more than a closed pipe.
        let output = std::thread::scope(|scope| {
            scope.spawn(move || {
                let _ = stdin.write_all(input.as_bytes());
            });
            child.wait_with_output()
        })
        .map_err(run)?;
        let text = String::from_utf8_lossy(&output.stdout).into_owned();
        answer(&text, constants).ok_or(Error::Output {
            status: output.status,
            output: text,
        })
    }
}

/// What z3 5.5.0 reads to check `script` and give the values of
/// `constants`: the script after the option that lifts the cap on rounds of
/// quantifier instantiation, then a `get-value` when there are constants.
/// Any z3 that runs entail's scripts takes this, such as z3's WebAssembly
/// build in the playground.
pub fn input(script: &str, constants: &[String]) -> String {
    // The cap is a `u32`, and its largest value lifts it.
    let mut input = format!("(set-option :smt.mbqi.max_iterations {})\n", u32::MAX);
    input.push_str(script);
    // `(get-value ())` is itself an error.
    if !constants.is_empty() {
        let names = constants.join(" ");
        input.push_str(&format!("(get-value ({names}))\n"));
    }
    input
}

/// The answer z3's output `text` gives to [`input`], with a value for each
/// of `constants`, or `None` if it is not one.
pub fn answer(text: &str, constants: &[String]) -> Option<Answer> {
    let (first, rest) = text.split_once('\n').unwrap_or((text, ""));
    match first.trim() {
        "unsat" => Some(Answer::Unsat),
        // `timeout` is what `-T` prints when it stops z3.
        "unknown" | "timeout" => Some(Answer::Unknown),
        "sat" if constants.is_empty() => Some(Answer::Sat(Vec::new())),
        "sat" => values(rest, constants).map(Answer::Sat),
        _ => None,
    }
}

/// The value of each of `constants`, in order, from z3's reply to
/// `(get-value ...)`, such as `((|E@0| true) (|E@1| false))`. `None` unless
/// it gives exactly those constants, in that order, each true or false.
fn values(reply: &str, constants: &[String]) -> Option<Vec<bool>> {
    let tokens = tokens(reply);
    let inner = tokens.strip_prefix(&["("])?.strip_suffix(&[")"])?;
    let pairs = inner.chunks(4);
    if pairs.len() != constants.len() {
        return None;
    }
    let mut found = Vec::with_capacity(constants.len());
    for (pair, constant) in pairs.zip(constants) {
        let ["(", name, value, ")"] = pair else {
            return None;
        };
        if name != constant {
            return None;
        }
        found.push(match *value {
            "true" => true,
            "false" => false,
            _ => return None,
        });
    }
    Some(found)
}

/// The tokens of SMT-LIB text: parentheses, `|quoted|` symbols with their
/// bars, and other words. A quoted symbol may hold spaces and parentheses,
/// and an unclosed one runs to the end. One pass over the characters, each
/// adding at most one token, so even a broken version cannot loop.
fn tokens(text: &str) -> Vec<&str> {
    let mut tokens = Vec::new();
    // Where the word or quoted symbol being read starts.
    let mut start: Option<usize> = None;
    let mut quoted = false;
    for (i, c) in text.char_indices() {
        if quoted {
            if c == '|' {
                tokens.extend(start.take().map(|s| &text[s..=i]));
                quoted = false;
            }
            continue;
        }
        match c {
            '(' | ')' => {
                tokens.extend(start.take().map(|s| &text[s..i]));
                tokens.push(&text[i..=i]);
            }
            c if c.is_whitespace() => tokens.extend(start.take().map(|s| &text[s..i])),
            '|' if start.is_none() => {
                start = Some(i);
                quoted = true;
            }
            _ => {
                start.get_or_insert(i);
            }
        }
    }
    tokens.extend(start.map(|s| &text[s..]));
    tokens
}

#[cfg(test)]
mod tests {
    use super::*;
    use entail_verify::{
        Conflict, Contradiction, Fact, Formal, Group, Quantifier, Slots, Trigger, Vacuity, Verdict,
        applies, conflict, contradiction, evaluate, vacuity,
    };
    use std::collections::BTreeSet;

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|n| n.to_string()).collect()
    }

    #[test]
    fn splits_smt_lib_into_tokens() {
        assert_eq!(
            tokens(" ((|component D| true)\n (|T.x(R)@1| false)) a\tb"),
            [
                "(",
                "(",
                "|component D|",
                "true",
                ")",
                "(",
                "|T.x(R)@1|",
                "false",
                ")",
                ")",
                "a",
                "b"
            ]
        );
        assert_eq!(tokens("|open"), ["|open"]);
        assert_eq!(tokens("a|b c|d"), ["a|b", "c|d"]);
        assert_eq!(tokens("|a b|c ("), ["|a b|", "c", "("]);
        assert_eq!(tokens(""), Vec::<&str>::new());
    }

    #[test]
    fn reads_each_answer_from_the_first_line() {
        let two = names(&["|a@0|", "|b c|"]);
        let sat = "sat\n((|a@0| false)\n (|b c| true))\n";
        assert_eq!(
            answer(sat, &two),
            Some(Answer::Sat(Vec::from([false, true])))
        );
        let model_error = "(error \"line 2 column 14: model is not available\")\n";
        assert_eq!(
            answer(&format!("unsat\n{model_error}"), &two),
            Some(Answer::Unsat)
        );
        assert_eq!(answer("unknown\n", &two), Some(Answer::Unknown));
        assert_eq!(answer("timeout\n", &two), Some(Answer::Unknown));
        assert_eq!(answer("sat\n", &[]), Some(Answer::Sat(Vec::new())));
        // A script error comes before the answer.
        let broken = "(error \"line 1 column 13: unknown constant bad\")\nsat\n";
        assert_eq!(answer(broken, &[]), None);
        assert_eq!(answer("", &[]), None);
    }

    #[test]
    fn values_must_match_the_constants_asked_for() {
        let two = names(&["|a|", "|b|"]);
        let reply = |text: &str| values(text, &two);
        assert_eq!(
            reply("((|a| true) (|b| false))"),
            Some(Vec::from([true, false]))
        );
        // Wrong order, wrong name, missing, extra, or not a Boolean.
        assert_eq!(reply("((|b| false) (|a| true))"), None);
        assert_eq!(reply("((|a| true) (|c| false))"), None);
        assert_eq!(reply("((|a| true))"), None);
        assert_eq!(reply("((|a| true) (|b| false) (|c| true))"), None);
        assert_eq!(reply("((|a| true) (|b| 3))"), None);
        assert_eq!(reply("((|a| true) |b| false))"), None);
        assert_eq!(reply("(|a| true) (|b| false)"), None);
        assert_eq!(reply("((|a| true) (|b| false)"), None);
        assert_eq!(reply(""), None);
    }

    fn x() -> Fact {
        Fact::Action {
            system: "T".to_string(),
            action: "x".to_string(),
            object: None,
        }
    }

    fn state(value: &str) -> Fact {
        Fact::State {
            subject: "T".to_string(),
            value: value.to_string(),
        }
    }

    /// `T`'s one group, `Mode`, On or Off.
    fn mode() -> Group {
        Group {
            subject: "T".to_string(),
            name: "Mode".to_string(),
            values: Vec::from(["On".to_string(), "Off".to_string()]),
            constant: false,
        }
    }

    /// When `E`, `T` shall do `x`, in products with `Display`.
    fn formal() -> Formal {
        Formal {
            components: Vec::from(["Display".to_string()]),
            scope: Vec::new(),
            trigger: Some(Trigger::Event("E".to_string())),
            negated: false,
            response: Vec::from([x()]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        }
    }

    #[test]
    fn z3_finds_a_conflict_that_the_evaluator_confirms() {
        let mut z3 = Z3::on_path();
        let groups = [mode()];
        let none = BTreeSet::new();
        let mut on = formal();
        on.components.clear();
        on.response = Vec::from([state("On")]);
        let mut off = on.clone();
        off.response = Vec::from([state("Off")]);
        let never_x = Formal {
            negated: true,
            trigger: None,
            ..formal()
        };
        let formals = [on.clone(), never_x, off];
        let found = conflict(&formals, &groups, &none, &Slots::default(), "E", &mut z3).unwrap();
        let Conflict::Found {
            requirements,
            undecided,
            witness,
            ..
        } = found
        else {
            panic!("{found:?}");
        };
        assert_eq!((requirements, undecided), (vec![0, 2], vec![]));
        assert!(witness.ticks[1].contains(&Fact::Event("E".to_string())));
        // Alone, either can be met, and so can an event nobody reacts to.
        let alone = conflict(
            &formals[..1],
            &groups,
            &none,
            &Slots::default(),
            "E",
            &mut z3,
        )
        .unwrap();
        assert_eq!(alone, Conflict::None);
        let other = conflict(&formals, &groups, &none, &Slots::default(), "F", &mut z3).unwrap();
        assert_eq!(other, Conflict::None);
    }

    #[test]
    fn z3_finds_invariants_no_state_meets() {
        let mut z3 = Z3::on_path();
        let groups = [mode()];
        let none = BTreeSet::new();
        let always = |value: &str| Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: None,
            negated: false,
            response: Vec::from([state(value)]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let formals = [always("On"), formal(), always("Off")];
        let found = contradiction(&formals, &groups, &none, &Slots::default(), &mut z3).unwrap();
        assert_eq!(
            found,
            Contradiction::Found {
                requirements: vec![0, 2],
                undecided: vec![],
                populated: vec![],
            }
        );
        let found =
            contradiction(&formals[..2], &groups, &none, &Slots::default(), &mut z3).unwrap();
        let Contradiction::None { trace } = found else {
            panic!("{found:?}");
        };
        assert_eq!(evaluate(&formals[0], &groups, &trace), Verdict::Holds);
    }

    #[test]
    fn z3_tells_a_requirement_that_can_apply_from_a_vacuous_one() {
        let mut z3 = Z3::on_path();
        let mut on_x = formal();
        on_x.scope.push(Vec::from([state("On")]));
        let off = Formal {
            components: Vec::new(),
            scope: Vec::new(),
            trigger: None,
            negated: false,
            response: Vec::from([state("Off")]),
            quantifier: Quantifier::Some,
            reach: Default::default(),
        };
        let groups = [mode()];
        // `formal` needs the component `Display`, so it never applies in a
        // product without it.
        let display = BTreeSet::from(["Display".to_string()]);
        let none = BTreeSet::new();
        let alone = [on_x.clone()];
        let found = vacuity(&alone, 0, &groups, &none, &Slots::default(), &mut z3).unwrap();
        assert_eq!(found, Vacuity::Vacuous);
        let found = vacuity(&alone, 0, &groups, &display, &Slots::default(), &mut z3).unwrap();
        let Vacuity::Applies { trace } = found else {
            panic!("{found:?}");
        };
        assert!(applies(&on_x, &trace));
        let found = vacuity(
            &[on_x, off],
            0,
            &groups,
            &display,
            &Slots::default(),
            &mut z3,
        )
        .unwrap();
        assert_eq!(found, Vacuity::Vacuous);
    }

    /// A stand-in for z3: the script `name` in `fixtures/`. They are
    /// committed rather than written by the tests, because a test that
    /// forks while another writes a script makes running it fail.
    fn fake(name: &str) -> Z3 {
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        Z3 {
            program: dir.join("fixtures").join(name),
            timeout_secs: None,
        }
    }

    #[test]
    fn passes_its_flags_to_z3() {
        let mut z3 = fake("flags.sh");
        let flags = |z3: &mut Z3| match z3.check("", &[]) {
            Err(Error::Output { output, .. }) => output,
            other => panic!("{other:?}"),
        };
        assert_eq!(flags(&mut z3), "-in\n");
        // z3 reads `-T:0` as no limit, so it is left out.
        z3.timeout_secs = Some(0);
        assert_eq!(flags(&mut z3), "-in\n");
        z3.timeout_secs = Some(7);
        assert_eq!(z3.check("", &[]).unwrap(), Answer::Unsat);
        // It answers without reading its input, as z3 does when `-T` stops
        // it mid-solve, so writing a script larger than the pipe fails.
        // The answer still wins.
        let big = "x".repeat(1 << 20);
        assert_eq!(z3.check(&big, &names(&["|a|"])).unwrap(), Answer::Unsat);
    }

    #[test]
    fn writes_the_script_then_asks_for_each_value() {
        // Its output is its input, which is not an answer.
        let mut echo = fake("echo.sh");
        let sent =
            |z3: &mut Z3, constants: &[&str]| match z3.check("(check-sat)\n", &names(constants)) {
                Err(Error::Output { output, .. }) => output,
                other => panic!("{other:?}"),
            };
        // First it lifts the cap on quantifier rounds.
        let option = "(set-option :smt.mbqi.max_iterations 4294967295)\n";
        assert_eq!(
            sent(&mut echo, &["|a|", "|b c|"]),
            format!("{option}(check-sat)\n(get-value (|a| |b c|))\n")
        );
        assert_eq!(sent(&mut echo, &[]), format!("{option}(check-sat)\n"));
        // A large script and reply cannot deadlock the pipes.
        let big = "x".repeat(1 << 20);
        let Err(Error::Output { output, .. }) = echo.check(&big, &[]) else {
            panic!();
        };
        assert_eq!(output.len(), option.len() + big.len());
    }

    #[test]
    fn shows_the_line_of_the_output_that_says_most() {
        assert_eq!(
            Error::gist("\n  sat \n(error \"a\")\n(error \"b\")"),
            "(error \"a\")"
        );
        assert_eq!(Error::gist("\n -in \nx\n"), "-in");
        assert_eq!(Error::gist(" \n"), "no output");
    }

    #[test]
    fn reports_a_missing_binary_and_a_broken_script() {
        let mut missing = Z3 {
            program: PathBuf::from("/nonexistent/z3"),
            ..Z3::on_path()
        };
        let error = missing.check("(check-sat)\n", &[]).unwrap_err();
        assert!(matches!(error, Error::Run { .. }), "{error:?}");
        let shown = error.to_string();
        assert!(
            shown.starts_with("cannot run z3 as `/nonexistent/z3`: "),
            "{shown}"
        );
        // Only z3's error line is shown, though it answers after it.
        let broken = "(assert (or bad))(check-sat)\n";
        let error = Z3::on_path().check(broken, &[]).unwrap_err();
        let Error::Output { output, .. } = &error else {
            panic!("{error:?}");
        };
        assert!(output.ends_with("sat\n"), "{output}");
        assert_eq!(
            error.to_string(),
            "z3 gave no answer (exit status: 1): \
             (error \"line 2 column 12: unknown constant bad\"); entail wrote the script, \
             so this is a bug in entail or a z3 other than 5.5.0"
        );
        // A program that prints nothing, as a crashed z3 does.
        let mut silent = Z3 {
            program: PathBuf::from("false"),
            ..Z3::on_path()
        };
        let shown = silent.check("(check-sat)\n", &[]).unwrap_err().to_string();
        assert!(
            shown.starts_with("z3 gave no answer (exit status: 1): no output;"),
            "{shown}"
        );
    }
}
