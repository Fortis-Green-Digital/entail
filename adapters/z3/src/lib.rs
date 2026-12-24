//! entail-verify's [`Solver`] port, implemented by running the z3 binary.
//!
//! Each [`Solver::check`] starts `z3 -in`, writes the script and a
//! `(get-value ...)` for its constants to z3's standard input, and reads
//! the answer from its first line of output, as the port's docs describe
//! for z3 5.5.0, the version `.agents/setup` installs. z3 exits with status
//! 1 after `unsat` or `unknown`, because the `get-value` then has no model,
//! so the status is ignored and the output decides.

use std::env;
use std::ffi::OsStr;
use std::fmt;
use std::fs;
use std::io::{self, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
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
    /// The `z3` on `PATH`, with no time limit. It is looked up now, as an
    /// absolute path, so another program that runs z3, such as Kind 2, can
    /// be given the same binary. With no `z3` on `PATH` it stays `z3`, and
    /// running it reports that.
    pub fn on_path() -> Self {
        let cwd = env::current_dir().unwrap_or_default();
        let found = find(env::var_os("PATH").as_deref(), &cwd);
        Z3 {
            program: found.unwrap_or_else(|| PathBuf::from("z3")),
            timeout_secs: None,
        }
    }
}

/// The first executable file named `z3` in the folders of `path`, searched
/// in order as `execvp` does, with relative folders taken from `cwd`.
fn find(path: Option<&OsStr>, cwd: &Path) -> Option<PathBuf> {
    env::split_paths(path?)
        .map(|dir| cwd.join(dir).join("z3"))
        .find(|file| {
            fs::metadata(file)
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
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
        let mut input = String::from(script);
        // `(get-value ())` is itself an error.
        if !constants.is_empty() {
            let names = constants.join(" ");
            input.push_str(&format!("(get-value ({names}))\n"));
        }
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

/// The answer z3's output `text` gives, with a value for each of
/// `constants`, or `None` if it is not one.
fn answer(text: &str, constants: &[String]) -> Option<Answer> {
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
        Fact, Formal, Group, Mode, Search, Timing, Vacuity, applies, evaluate, search, vacuity,
    };
    use std::collections::BTreeSet;

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|n| n.to_string()).collect()
    }

    #[test]
    fn splits_smt_lib_into_tokens() {
        assert_eq!(
            tokens(" ((|feature D| true)\n (|T.x(R)@1| false)) a\tb"),
            [
                "(",
                "(",
                "|feature D|",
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

    fn formal(timing: Timing) -> Formal {
        Formal {
            features: Vec::from(["Display".to_string()]),
            scope: Vec::new(),
            trigger: Some("E".to_string()),
            timing,
            response: x(),
        }
    }

    #[test]
    fn z3_finds_a_breaking_trace_that_the_evaluator_confirms() {
        let mut z3 = Z3::on_path();
        let found = search(&formal(Timing::Within(1)), &[], 4, &mut z3).unwrap();
        let Search::Breaks { trace, trigger, at } = found else {
            panic!("{found:?}");
        };
        assert_eq!(trace.ticks.len(), 4);
        assert!(trace.features.contains("Display"));
        assert_eq!(at, trigger + 1);
        assert!(matches!(
            evaluate(&formal(Timing::Within(1)), &[], &trace),
            entail_verify::Verdict::Fails { .. }
        ));
        // Due past the end of 2 ticks only from tick 1, and tick 0's
        // deadline can be met, so a trigger at tick 0 is the only way.
        let found = search(&formal(Timing::Within(1)), &[], 2, &mut z3).unwrap();
        assert!(
            matches!(
                found,
                Search::Breaks {
                    trigger: 0,
                    at: 1,
                    ..
                }
            ),
            "{found:?}"
        );
    }

    #[test]
    fn z3_finds_nothing_to_break_when_nothing_falls_due() {
        let mut z3 = Z3::on_path();
        let never_due = formal(Timing::Within(5));
        assert_eq!(search(&never_due, &[], 3, &mut z3).unwrap(), Search::Holds);
        // With no ticks there are no constants, so no `get-value`.
        assert_eq!(
            search(&formal(Timing::Always), &[], 0, &mut z3).unwrap(),
            Search::Holds
        );
    }

    #[test]
    fn z3_tells_a_requirement_that_can_apply_from_a_vacuous_one() {
        let mut z3 = Z3::on_path();
        let state = |value: &str| Fact::State {
            subject: "T".to_string(),
            value: value.to_string(),
        };
        let mode = Group {
            subject: "T".to_string(),
            name: "Mode".to_string(),
            values: Vec::from(["On".to_string(), "Off".to_string()]),
            input: false,
        };
        let mut on_x = formal(Timing::Within(2));
        on_x.scope.push(Mode {
            fact: state("On"),
            held: 0,
        });
        let mut off = formal(Timing::Always);
        off.trigger = None;
        off.response = state("Off");
        let groups = [mode];
        // `formal` needs the feature `Display`, so it never applies in a
        // product without it.
        let display = BTreeSet::from(["Display".to_string()]);
        let none = BTreeSet::new();
        let found = vacuity(&on_x, &[], &groups, &none, 8, &mut z3).unwrap();
        assert_eq!(found, Vacuity::Vacuous);
        let found = vacuity(&on_x, &[], &groups, &display, 8, &mut z3).unwrap();
        let Vacuity::Applies { trace } = found else {
            panic!("{found:?}");
        };
        assert!(applies(&on_x, &trace));
        let found = vacuity(&on_x, &[off], &groups, &display, 8, &mut z3).unwrap();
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
    fn finds_the_first_executable_z3_on_the_path() {
        let root = env::temp_dir().join(format!("entail-z3-find-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        // A folder named z3, a z3 that cannot run, then two that can, the
        // first in a folder given relative to the working directory.
        fs::create_dir_all(root.join("folder/z3")).unwrap();
        for (dir, mode) in [("shut", 0o644), ("rel", 0o755), ("abs", 0o755)] {
            fs::create_dir_all(root.join(dir)).unwrap();
            let file = root.join(dir).join("z3");
            fs::write(&file, "").unwrap();
            fs::set_permissions(&file, fs::Permissions::from_mode(mode)).unwrap();
        }
        let path = env::join_paths([
            root.join("missing"),
            root.join("folder"),
            root.join("shut"),
            PathBuf::from("rel"),
            root.join("abs"),
        ])
        .unwrap();
        assert_eq!(find(Some(&path), &root), Some(root.join("rel/z3")));
        let rest = env::join_paths([root.join("shut"), root.join("abs")]).unwrap();
        assert_eq!(find(Some(&rest), Path::new("/")), Some(root.join("abs/z3")));
        let none = env::join_paths([root.join("folder"), root.join("shut")]).unwrap();
        assert_eq!(find(Some(&none), &root), None);
        assert_eq!(find(None, &root), None);
        fs::remove_dir_all(&root).unwrap();
        // The orb's z3, from .agents/setup, is found by its full path.
        let program = Z3::on_path().program;
        assert!(program.is_absolute(), "{program:?}");
        assert!(program.ends_with("z3"), "{program:?}");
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
        assert_eq!(
            sent(&mut echo, &["|a|", "|b c|"]),
            "(check-sat)\n(get-value (|a| |b c|))\n"
        );
        assert_eq!(sent(&mut echo, &[]), "(check-sat)\n");
        // A large script and reply cannot deadlock the pipes.
        let big = "x".repeat(1 << 20);
        let Err(Error::Output { output, .. }) = echo.check(&big, &[]) else {
            panic!();
        };
        assert_eq!(output.len(), big.len());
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
             (error \"line 1 column 13: unknown constant bad\"); entail wrote the script, \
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
