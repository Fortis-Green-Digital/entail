//! entail-verify's [`Realizer`] port, implemented by running Kind 2.
//!
//! Each [`Realizer::realize`] starts Kind 2 v4.0.0, the version
//! `.agents/setup` installs, writes the Lustre program to its standard
//! input, and reads its `-json` output. It checks only the contract of the
//! node it is given, skips Kind 2's check that the contract can be met at
//! all, which is slow and which the bounded checks cover, and asks for the
//! deadlocking trace of an unrealizable contract. Kind 2's exit status
//! differs between answers, so the output alone decides.

use std::fmt;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::{Command, ExitStatus, Stdio};

use entail_verify::{Realization, Realizer};
use serde_json::Value;

/// The Kind 2 binary, the z3 it runs, and how long each check may take.
#[derive(Debug, Clone)]
pub struct Kind2 {
    /// The program to run: a path, or a name found on `PATH`.
    pub program: PathBuf,
    /// The z3 that Kind 2 runs, passed as `--z3_bin`.
    pub z3: PathBuf,
    /// The most whole seconds a check may take, passed as `--timeout`; a
    /// check that runs out is [`Realization::Unknown`]. `None` waits for
    /// Kind 2, and so does `Some(0)`, because Kind 2 reads 0 as no limit.
    pub timeout_secs: Option<u32>,
}

impl Kind2 {
    /// The `kind2` and `z3` on `PATH`, with no time limit.
    pub fn on_path() -> Self {
        Kind2 {
            program: PathBuf::from("kind2"),
            z3: PathBuf::from("z3"),
            timeout_secs: None,
        }
    }
}

/// Why Kind 2 gave no answer.
#[derive(Debug)]
pub enum Error {
    /// The program could not be started or talked to, such as when it is
    /// missing.
    Run { program: PathBuf, error: io::Error },
    /// The output was not an answer: an error Kind 2 reports, such as a
    /// Lustre syntax error or a missing z3, or output that is not Kind 2's
    /// JSON. entail writes the program, so short of a missing z3 this is a
    /// bug in entail or a Kind 2 other than v4.0.0.
    Output { status: ExitStatus, gist: String },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Run { program, error } => {
                let program = program.display();
                write!(f, "cannot run Kind 2 as `{program}`: {error}")
            }
            Error::Output { status, gist } => write!(
                f,
                "Kind 2 gave no answer ({status}): {gist}; unless z3 is missing, this is a \
                 bug in entail or a Kind 2 other than v4.0.0"
            ),
        }
    }
}

impl std::error::Error for Error {}

impl Realizer for Kind2 {
    type Error = Error;

    fn realize(&mut self, lustre: &str, node: &str) -> Result<Realization, Error> {
        let mut command = Command::new(&self.program);
        command.args(["-json", "--enable", "CONTRACTCK", "--lus_main", node]);
        command.args([
            "--check_contract_is_sat",
            "false",
            "--print_deadlock",
            "true",
        ]);
        command.arg("--z3_bin").arg(&self.z3);
        if let Some(secs) = self.timeout_secs.filter(|&secs| secs > 0) {
            command.args(["--timeout", &secs.to_string()]);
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
        let mut stdin = child.stdin.take().expect("stdin is piped");
        let input = lustre.to_string();
        // Written from another thread, so Kind 2 can never block on a full
        // output pipe while this one is still writing.
        let output = std::thread::scope(|scope| {
            scope.spawn(move || {
                let _ = stdin.write_all(input.as_bytes());
            });
            child.wait_with_output()
        })
        .map_err(run)?;
        let text = String::from_utf8_lossy(&output.stdout);
        answer(&text, node).map_err(|gist| Error::Output {
            status: output.status,
            gist,
        })
    }
}

/// The answer in Kind 2's JSON output `text` for the contract of `node`,
/// or what went wrong. Kind 2 checks the contract, then the environment
/// its assumptions describe; only the contract's check counts.
fn answer(text: &str, node: &str) -> Result<Realization, String> {
    let objects: Vec<Value> = serde_json::from_str(text)
        .map_err(|_| format!("its output is not JSON: {}", first_line(text)))?;
    let mut in_contract = false;
    for object in &objects {
        let field = |name: &str| object.get(name).and_then(Value::as_str);
        match field("objectType") {
            Some("analysisStart") => {
                in_contract = field("context") == Some("contract") && field("top") == Some(node);
            }
            Some("realizabilityCheck") if in_contract => {
                return Ok(match field("result") {
                    Some("realizable") => Realization::Realizable,
                    Some("unrealizable") => Realization::Unrealizable {
                        deadlock: deadlock(object, node),
                    },
                    _ => Realization::Unknown,
                });
            }
            _ => {}
        }
    }
    let logs = objects.iter().filter(|o| o["objectType"] == "log");
    let mut serious = logs.filter(|o| o["level"] == "error" || o["level"] == "fatal");
    let gist = serious.find_map(|o| o["value"].as_str());
    match gist {
        // What `--timeout` prints when it stops Kind 2.
        Some("Wallclock timeout.") => Ok(Realization::Unknown),
        Some(gist) => Err(gist.to_string()),
        None => Err("its output has no answer".to_string()),
    }
}

/// Each stream of `node` in a check's deadlocking trace, with its value at
/// each tick, as `[[0, true], [1, false]]` gives them. A value that is not
/// a Boolean is false, and a tick past the trace's end is dropped.
fn deadlock(check: &Value, node: &str) -> Vec<(String, Vec<bool>)> {
    let blocks = check["deadlockingTrace"].as_array().into_iter().flatten();
    let block = blocks.into_iter().find(|b| b["name"] == node);
    let streams = block
        .and_then(|b| b["streams"].as_array())
        .into_iter()
        .flatten();
    let mut found = Vec::new();
    for stream in streams {
        let Some(name) = stream["name"].as_str() else {
            continue;
        };
        let instants = stream["instantValues"].as_array().into_iter().flatten();
        let instants: Vec<&Value> = instants.collect();
        let mut values = vec![false; instants.len()];
        for instant in instants {
            let tick = instant[0].as_u64().and_then(|t| usize::try_from(t).ok());
            if let Some(value) = tick.and_then(|t| values.get_mut(t)) {
                *value = instant[1].as_bool().unwrap_or(false);
            }
        }
        found.push((name.to_string(), values));
    }
    found
}

/// The first line of `text` that is not blank, or a note that there is
/// none.
fn first_line(text: &str) -> &str {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    lines.next().unwrap_or("no output")
}

#[cfg(test)]
mod tests {
    use super::*;
    use entail_verify::{Formal, Realizability, Trace, realizable};
    use std::collections::BTreeSet;
    use std::num::NonZeroU64;

    /// Kind 2's output with `checks`, each a context and a result, and a
    /// deadlock with `streams` on the unrealizable ones.
    fn output(checks: &[(&str, &str)], streams: &str) -> String {
        let mut objects = Vec::from([
            r#"{"objectType": "log", "level": "info", "source": "parse", "value": "kind2 v4.0.0"}"#
                .to_string(),
        ]);
        for (context, result) in checks {
            objects.push(format!(
                r#"{{"objectType": "analysisStart", "top": "System", "context": "{context}"}}"#
            ));
            let trace = format!(
                r#""deadlockingTrace": [{{"blockType": "node", "name": "Other", "streams": []}},
                {{"blockType": "node", "name": "System", "streams": [{streams}]}}]"#
            );
            let trace = if *result == "unrealizable" {
                trace
            } else {
                "\"x\": 0".to_string()
            };
            objects.push(format!(
                r#"{{"objectType": "realizabilityCheck", "result": "{result}", {trace}}}"#
            ));
            objects.push(r#"{"objectType": "analysisStop"}"#.to_string());
        }
        format!("[{}]", objects.join(",\n"))
    }

    #[test]
    fn reads_the_contract_s_answer_not_the_environment_s() {
        let read = |checks: &[(&str, &str)]| answer(&output(checks, ""), "System");
        let realizable = [("contract", "realizable"), ("environment", "unrealizable")];
        assert_eq!(read(&realizable), Ok(Realization::Realizable));
        let unknown = [("environment", "realizable"), ("contract", "unknown")];
        assert_eq!(read(&unknown), Ok(Realization::Unknown));
        let stuck = [("contract", "unrealizable")];
        let empty = Realization::Unrealizable {
            deadlock: Vec::new(),
        };
        assert_eq!(read(&stuck), Ok(empty));
        // Another node's contract, or only the environment, is no answer.
        let other = output(&[("contract", "realizable")], "").replace("System", "Other");
        assert!(answer(&other, "System").is_err());
        assert!(read(&[("environment", "realizable")]).is_err());
    }

    #[test]
    fn reads_the_deadlock_of_the_node_asked_about() {
        let streams = r#"
            {"name": "e_E", "class": "input", "instantValues": [[1, true], [0, false]]},
            {"name": "s_T_A", "class": "output", "instantValues": [[0, true], [1, 7]]},
            {"name": "late", "instantValues": [[0, true], [5, true]]},
            {"instantValues": [[0, true]]}"#;
        let text = output(&[("contract", "unrealizable")], streams);
        let deadlock = Vec::from([
            ("e_E".to_string(), Vec::from([false, true])),
            ("s_T_A".to_string(), Vec::from([true, false])),
            ("late".to_string(), Vec::from([true, false])),
        ]);
        assert_eq!(
            answer(&text, "System"),
            Ok(Realization::Unrealizable { deadlock })
        );
    }

    #[test]
    fn a_timeout_is_unknown_and_other_failures_are_errors() {
        let log = |level: &str, value: &str| {
            format!(
                r#"[{{"objectType": "analysisStart", "top": "System", "context": "contract"}},
                {{"objectType": "log", "level": "note", "value": "Incomplete analysis"}},
                {{"objectType": "log", "level": "{level}", "value": "{value}"}}]"#
            )
        };
        let timeout = log("fatal", "Wallclock timeout.");
        assert_eq!(answer(&timeout, "System"), Ok(Realization::Unknown));
        let syntax = log("error", "Syntax Error!");
        assert_eq!(answer(&syntax, "System"), Err("Syntax Error!".to_string()));
        let solver = log("fatal", "No SMT Solver found.");
        assert_eq!(
            answer(&solver, "System"),
            Err("No SMT Solver found.".to_string())
        );
        let quiet = log("warn", "nothing");
        assert_eq!(
            answer(&quiet, "System"),
            Err("its output has no answer".to_string())
        );
        assert_eq!(
            answer("\n  -json --enable\n", "System"),
            Err("its output is not JSON: -json --enable".to_string())
        );
        assert_eq!(
            answer("", "System"),
            Err("its output is not JSON: no output".to_string())
        );
    }

    #[test]
    fn passes_its_flags_to_kind2() {
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let mut kind2 = Kind2 {
            program: dir.join("fixtures").join("args.sh"),
            z3: PathBuf::from("/opt/z3"),
            timeout_secs: Some(7),
        };
        let flags = |kind2: &mut Kind2| match kind2.realize("", "Top") {
            Err(Error::Output { gist, .. }) => gist,
            other => panic!("{other:?}"),
        };
        let common = "-json --enable CONTRACTCK --lus_main Top --check_contract_is_sat false \
                      --print_deadlock true --z3_bin /opt/z3";
        assert_eq!(
            flags(&mut kind2),
            format!("its output is not JSON: {common} --timeout 7")
        );
        kind2.timeout_secs = Some(0);
        assert_eq!(
            flags(&mut kind2),
            format!("its output is not JSON: {common}")
        );
        kind2.program = dir.join("fixtures").join("missing.sh");
        let missing = kind2.realize("", "Top").unwrap_err();
        assert!(matches!(missing, Error::Run { .. }), "{missing:?}");
        assert!(missing.to_string().starts_with("cannot run Kind 2 as `"));
    }

    /// The requirements in `spec`, over `ontology`, at the tick they
    /// derive with an event gap of `gap_ms`, with their groups.
    fn parsed(ontology: &str, spec: &str, gap_ms: u64) -> (Vec<Formal>, Vec<entail_verify::Group>) {
        let definitions = entail_dsl::parse(ontology).0.definitions;
        let requirements = entail_dsl::parse(spec).0.requirements;
        let gap = NonZeroU64::new(gap_ms * 1_000_000);
        let tick = entail_verify::tick(&requirements, gap).unwrap();
        let formals: Vec<Formal> = requirements
            .iter()
            .map(|r| entail_verify::formalize(r, tick).unwrap())
            .collect();
        let groups = entail_verify::groups(&definitions, &formals);
        (formals, groups)
    }

    const DOOR: &str = "class T\nstate Mode of T = A | B\n\
                        input state Door of T = Open | Closed\nevent E\nevent F\n";

    /// After `E`, the system must be `A` on one of two ticks and `B` on the
    /// other, and an `F` on the second tick decides which, by the `Door`.
    /// A system that could see the next tick's `Door` always could; one
    /// that sees only the past cannot.
    const NEEDS_FORESIGHT: &str = "\
        req R1 { when E the T shall be A within 1 s }\n\
        req R2 { when E the T shall be B within 1 s }\n\
        req R3 { while T is Open when F the T shall be A immediately }\n\
        req R4 { while T is Closed when F the T shall be B immediately }\n";

    #[test]
    fn kind2_finds_a_conflict_only_foresight_avoids() {
        let (formals, groups) = parsed(DOOR, NEEDS_FORESIGHT, 2000);
        let mut kind2 = Kind2::on_path();
        let found = realizable(&formals, &groups, &BTreeSet::new(), &mut kind2).unwrap();
        let Realizability::Unrealizable {
            requirements,
            undecided,
            deadlock,
        } = found
        else {
            panic!("{found:?}");
        };
        // Every one is needed, and the evaluator confirmed the run.
        assert_eq!(
            (requirements, undecided),
            (Vec::from([0, 1, 2, 3]), Vec::new())
        );
        let event = |trace: &Trace, name: &str| {
            let fact = entail_verify::Fact::Event(name.to_string());
            trace.ticks.iter().any(|facts| facts.contains(&fact))
        };
        assert!(
            event(&deadlock, "E") && event(&deadlock, "F"),
            "{deadlock:?}"
        );
        // Without `R2` a reactive system can: `A` at once, unless the door
        // demands `B` then, and `A` on the next tick.
        let found = realizable(&formals[..1], &groups, &BTreeSet::new(), &mut kind2).unwrap();
        assert_eq!(found, Realizability::Realizable);
        let three: Vec<Formal> = [0, 2, 3].iter().map(|&i| formals[i].clone()).collect();
        let found = realizable(&three, &groups, &BTreeSet::new(), &mut kind2).unwrap();
        assert_eq!(found, Realizability::Realizable);
    }

    #[test]
    fn kind2_finds_the_example_s_between_conflict_at_its_own_tick() {
        let ontology = "class T\nclass Reading\nevent ReadingArrives\naction show(Reading)\n";
        let spec = "req R { when ReadingArrives the T shall show Reading between 1 s and 2 s }\n";
        let mut kind2 = Kind2::on_path();
        // At a 500 ms tick a later reading's ban covers an earlier one's
        // window; at the 1 s tick it derives alone, the next tick is free.
        let (formals, groups) = parsed(ontology, spec, 1000);
        let found = realizable(&formals, &groups, &BTreeSet::new(), &mut kind2).unwrap();
        assert!(
            matches!(found, Realizability::Unrealizable { .. }),
            "{found:?}"
        );
        let (formals, groups) = parsed(ontology, spec, 2000);
        let found = realizable(&formals, &groups, &BTreeSet::new(), &mut kind2).unwrap();
        assert_eq!(found, Realizability::Realizable);
    }
}
