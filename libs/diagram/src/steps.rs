//! How each subject's state groups can change, as a solver finds it.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use entail_verify::{Fact, Formal, Group, Move, applies, events};

use crate::quote;
use crate::states::{invariants, short};

/// A D2 diagram for each subject of `groups` with a group that is not
/// `const`, as `(subject, text)`, in the order of `groups`, drawn from
/// what `ask` answers. `requirements` are each requirement's ID with it
/// as `formalize` reads it, and `groups` what `groups` gives for them.
///
/// `ask(g, (from, to), event)` says whether some step started by `event`,
/// or by none, takes a subject of `groups[g]` from `from` to `to` while
/// every requirement holds, as [`entail_verify::can_move`] does; with
/// `from` equal to `to` and no event, whether some state that meets the
/// invariants holds the value. Each group is a box of its values: a value
/// no such state holds is faded and dashed, and no move leads to or from
/// it. Each move the answer allows is an arrow with a line for each event
/// that can make it, `no event` for a step that none starts, and the
/// requirements that set the group in the step the answer gives. A move
/// the solver could not decide is a line ending in `?`, and an arrow with
/// only such lines is dashed. Its first error stops it.
pub fn steps<E>(
    groups: &[Group],
    requirements: &[(String, Formal)],
    mut ask: impl FnMut(usize, (&str, &str), Option<&str>) -> Result<Move, E>,
) -> Result<Vec<(String, String)>, E> {
    let formals: Vec<Formal> = requirements.iter().map(|(_, f)| f.clone()).collect();
    let mut events: Vec<Option<String>> = events(&formals).into_iter().map(Some).collect();
    events.push(None);
    let mut diagrams: Vec<(String, String)> = Vec::new();
    for (g, group) in groups.iter().enumerate().filter(|(_, g)| !g.constant) {
        let subject = &group.subject;
        if diagrams.last().is_none_or(|(s, _)| s != subject) {
            diagrams.push((subject.clone(), String::from("direction: right\n")));
        }
        let Some((_, out)) = diagrams.last_mut() else {
            continue;
        };
        let _ = writeln!(out, "{}: {{", quote(&group.name));
        // Whether some state holds each value, or `None` if undecided.
        let mut held = Vec::new();
        for value in &group.values {
            let found = ask(g, (value, value), None)?;
            let (holds, style) = match found {
                Move::Possible { .. } => (Some(true), None),
                Move::Impossible => (Some(false), Some("no state that meets the invariants")),
                _ => (None, Some("the solver could not decide whether a state")),
            };
            match style {
                None => {
                    let _ = writeln!(out, "  {}", quote(value));
                }
                Some(why) => {
                    let tooltip = quote(&alloc::format!("{why} holds it"));
                    let _ = writeln!(
                        out,
                        "  {}: {{style.opacity: 0.4; style.stroke-dash: 3; tooltip: {tooltip}}}",
                        quote(value)
                    );
                }
            }
            held.push(holds);
        }
        let open = |i: usize| held[i] != Some(false);
        for (a, from) in group.values.iter().enumerate().filter(|&(a, _)| open(a)) {
            for (b, to) in group.values.iter().enumerate().filter(|&(b, _)| open(b)) {
                if a == b {
                    continue;
                }
                let mut lines = Vec::new();
                let mut decided = false;
                for event in &events {
                    let name = event.as_deref().map_or("no event", |e| short(e, subject));
                    match ask(g, (from, to), event.as_deref())? {
                        Move::Possible { trace } => {
                            let setting = requirements
                                .iter()
                                .filter(|(_, f)| sets(f, group) && applies(f, &trace));
                            let ids: Vec<&str> = setting.map(|(id, _)| id.as_str()).collect();
                            lines.push(alloc::format!("{name} ({})", ids.join(", ")));
                            decided = true;
                        }
                        Move::Impossible => {}
                        _ => lines.push(alloc::format!("{name}?")),
                    }
                }
                if lines.is_empty() {
                    continue;
                }
                let label = quote(&lines.join("\n"));
                let dashed = if decided {
                    ""
                } else {
                    " {style.stroke-dash: 4}"
                };
                let _ = writeln!(out, "  {} -> {}: {label}{dashed}", quote(from), quote(to));
            }
        }
        out.push_str("}\n");
    }
    for (subject, out) in &mut diagrams {
        invariants(out, subject, requirements);
    }
    Ok(diagrams)
}

/// Whether `formal` sets `group`: it has a trigger, since invariants only
/// constrain, and its response is a value of the group for its subject.
fn sets(formal: &Formal, group: &Group) -> bool {
    formal.trigger.is_some()
        && formal.response.iter().any(|fact| {
            matches!(fact, Fact::State { subject, value }
            if *subject == group.subject && group.values.contains(value))
        })
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;
    use alloc::vec;

    use entail_verify::Trace;

    use super::*;

    const ONTOLOGY: &str = "
        object Lamp {
          power = On | Off | Broken
          const market = EU | US
          on press()
          on drop()
        }
        object Plug {
          socket = In | Out
          on pull()
        }
    ";

    /// The ID and formal of each requirement of `spec`, about `Lamp`, and
    /// the groups they name.
    fn read(spec: &str) -> (Vec<Group>, Vec<(String, Formal)>) {
        let (onto, _) = entail_dsl::parse(ONTOLOGY);
        let (spec, diagnostics) = entail_dsl::parse(spec);
        assert_eq!(diagnostics, []);
        let kinds = entail_verify::kinds(&onto.definitions, &onto.refinements);
        let requirements: Vec<(String, Formal)> = spec
            .requirements
            .iter()
            .map(|r| {
                let formal = entail_verify::formalize(r, Some("Lamp"), &kinds).unwrap();
                (r.id.text.clone(), formal)
            })
            .collect();
        let formals: Vec<Formal> = requirements.iter().map(|(_, f)| f.clone()).collect();
        (
            entail_verify::groups(&onto.definitions, &kinds, &formals),
            requirements,
        )
    }

    /// A step from `from` to `to`, started by `event`.
    fn step(from: &str, to: &str, event: Option<&str>) -> Trace {
        let state = |value: &str| Fact::State {
            subject: String::from("Lamp"),
            value: String::from(value),
        };
        let mut after = BTreeSet::from([state(to), state("EU")]);
        after.extend(event.map(|e| Fact::Event(String::from(e))));
        Trace {
            components: BTreeSet::new(),
            slots: Default::default(),
            ticks: vec![BTreeSet::from([state(from), state("EU")]), after],
        }
    }

    #[test]
    fn draws_the_moves_the_answers_allow_and_fades_values_no_state_holds() {
        let (groups, requirements) = read(
            "
            requirement L-1 { while Lamp is Off when press the Lamp shall be On }
            requirement L-2 { while Lamp is On when press the Lamp shall be Off }
            requirement L-3 { while Lamp is Broken when drop the Lamp shall be Broken }
            invariant L-4 { the Lamp shall not be Broken }
            requirement L-5 { where Lamp is EU when drop the Lamp shall be Off }
            ",
        );
        let mut asked = Vec::new();
        let drawn = steps(&groups, &requirements, |g, (from, to), event| {
            asked.push(alloc::format!("{g} {from}>{to} {event:?}"));
            Ok::<_, ()>(match (from, to, event) {
                ("Broken", "Broken", None) => Move::Impossible,
                (a, b, None) if a == b => Move::Possible {
                    trace: step(a, b, None),
                },
                ("Off", "On", Some(e @ "Lamp.press")) => Move::Possible {
                    trace: step(from, to, Some(e)),
                },
                ("On", "Off", Some(e @ "Lamp.drop")) => Move::Possible {
                    trace: step(from, to, Some(e)),
                },
                ("On", "Off", None) => Move::Unknown,
                ("Off", "On", None) => Move::Unknown,
                _ => Move::Impossible,
            })
        })
        .unwrap();
        let expected = r#"direction: right
"power": {
  "On"
  "Off"
  "Broken": {style.opacity: 0.4; style.stroke-dash: 3; tooltip: "no state that meets the invariants holds it"}
  "On" -> "Off": "drop (L-5)\nno event?"
  "Off" -> "On": "press (L-1)\nno event?"
}
"(invariants)": "L-4: Lamp is not Broken" {
  shape: text
  near: bottom-center
}
"#;
        assert_eq!(drawn, [(String::from("Lamp"), String::from(expected))]);
        // Never a move to or from a value no state holds, nor of `market`.
        assert!(
            asked
                .iter()
                .all(|a| !a.contains("Broken>") || a.contains("Broken>Broken"))
        );
        assert!(
            asked
                .iter()
                .all(|a| !a.contains(">Broken") || a.contains("Broken>Broken"))
        );
        assert_eq!(
            asked.iter().filter(|a| a.starts_with("0 On>Off")).count(),
            3
        );
        assert!(asked.iter().all(|a| a.starts_with('0')), "{asked:?}");
    }

    #[test]
    fn an_arrow_the_solver_could_not_decide_is_dashed_and_an_error_stops_it() {
        let (groups, requirements) = read(
            "requirement L-1 { when press the Lamp shall be On }
            requirement P-1 { when Plug.pull the Plug shall be Out }",
        );
        let drawn = steps(&groups, &requirements, |_, (from, to), event| {
            Ok::<_, ()>(match (from == to, event) {
                (true, _) => Move::Possible {
                    trace: step(from, to, None),
                },
                (false, Some("Lamp.press")) if from == "Off" => Move::Mismatch {
                    trace: step(from, to, None),
                },
                _ => Move::Impossible,
            })
        })
        .unwrap();
        let subjects: Vec<&str> = drawn.iter().map(|(s, _)| s.as_str()).collect();
        assert_eq!(subjects, ["Lamp", "Plug"]);
        let text = &drawn[0].1;
        assert!(
            text.contains("  \"Off\" -> \"On\": \"press?\" {style.stroke-dash: 4}\n"),
            "{text}"
        );
        assert!(
            text.contains("  \"On\"\n  \"Off\"\n  \"Broken\"\n"),
            "{text}"
        );
        let failed = steps(&groups, &requirements, |_, _, _| Err::<Move, _>("no z3"));
        assert_eq!(failed, Err("no z3"));
    }
}
