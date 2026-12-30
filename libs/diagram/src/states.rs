//! How each subject's state groups change, as state diagrams.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use entail_verify::{Fact, Formal, Group, Of, Reach, Relation, Trigger};

use crate::quote;

/// A D2 diagram for each subject of `groups` with a group that is not
/// `const`, as `(subject, text)`, in the order of `groups`.
/// `requirements` are each requirement's ID with it as [`formalize`] reads
/// it, and `groups` what [`groups`] gives for them.
///
/// Each group is a box of its values, and each triggered requirement whose
/// response is a state draws a transition to each value it allows after
/// the step, from each value its `while` clause allows for the subject,
/// skipping a value to itself. Its other conditions are guards on the
/// edge, in brackets on the line after its trigger, and its ID is the
/// edge's last line. The requirements that draw the same transition share
/// one edge, a blank line between their labels. A response about other instances, as in `each descendant Item
/// of the Folder`, reads none of its conditions as the subject's, so they
/// are all guards, and the edge says whom it reaches. A group that no
/// requirement moves keeps its value through every step, by the frame
/// rule, so a value with no edge out never changes. Each invariant that
/// names the subject is a line of a note below the groups.
///
/// [`formalize`]: entail_verify::formalize
/// [`groups`]: entail_verify::groups
pub fn states(groups: &[Group], requirements: &[(String, Formal)]) -> Vec<(String, String)> {
    let mut diagrams: Vec<(String, String)> = Vec::new();
    for group in groups.iter().filter(|g| !g.constant) {
        let subject = &group.subject;
        if diagrams.last().is_none_or(|(s, _)| s != subject) {
            // Left to right, D2 stacks the labels of a pair of opposite
            // transitions apart; top to bottom, it lays them over each other.
            diagrams.push((subject.clone(), String::from("direction: right\n")));
        }
        if let Some((_, out)) = diagrams.last_mut() {
            draw_group(out, group, requirements);
        }
    }
    for (subject, out) in &mut diagrams {
        invariants(out, subject, requirements);
    }
    diagrams
}

/// Writes `group` to `out` as a box of its values, with a transition for
/// each value each of `requirements` moves it from and to.
fn draw_group(out: &mut String, group: &Group, requirements: &[(String, Formal)]) {
    let subject = group.subject.as_str();
    let _ = writeln!(out, "{}: {{", quote(&group.name));
    for value in &group.values {
        let _ = writeln!(out, "  {}", quote(value));
    }
    // Each transition once, with a label for each requirement that draws
    // it, since D2 lays the labels of parallel edges over each other.
    let mut edges: Vec<(&String, &String, Vec<String>)> = Vec::new();
    for (id, formal) in requirements {
        let Some(trigger) = &formal.trigger else {
            continue;
        };
        let set = values_of(&formal.response, subject, group);
        if set.is_empty() {
            continue;
        }
        let targets: Vec<&String> = if formal.negated {
            let others = group.values.iter().filter(|v| !set.contains(v.as_str()));
            others.collect()
        } else {
            group
                .values
                .iter()
                .filter(|v| set.contains(v.as_str()))
                .collect()
        };
        let mut sources: Vec<&String> = group.values.iter().collect();
        let mut guards = Vec::new();
        let reaches = &formal.reach;
        for (i, entry) in formal.scope.iter().enumerate() {
            let reach = reaches.scope.get(i).and_then(Option::as_ref);
            let own = values_of(entry, subject, group);
            // The subject's own state in this group narrows where the
            // transition starts, when it is the instance the response sets.
            // One condition names one value, so its leaves are in one group.
            if reaches.response.is_none() && reach.is_none() && !own.is_empty() {
                sources.retain(|v| own.contains(v.as_str()));
            } else {
                guards.push(condition(entry, reach, &reaches.bound));
            }
        }
        let mut label = when(trigger, subject);
        if !guards.is_empty() {
            let _ = write!(label, "\n[{}]", guards.join(" and "));
        }
        let _ = write!(label, "\n{id}");
        if let Some(reach) = &reaches.response {
            let whom = reached(reach, &reaches.bound, &reach.kinds.join("/"));
            let _ = write!(label, " ({whom})");
        }
        for source in &sources {
            for target in targets.iter().filter(|t| *t != source) {
                match edges
                    .iter_mut()
                    .find(|(s, t, _)| s == source && t == target)
                {
                    Some((_, _, labels)) => labels.push(label.clone()),
                    None => edges.push((source, target, Vec::from([label.clone()]))),
                }
            }
        }
    }
    for (source, target, labels) in edges {
        let (from, to) = (quote(source), quote(target));
        let _ = writeln!(out, "  {from} -> {to}: {}", quote(&labels.join("\n\n")));
    }
    out.push_str("}\n");
}

/// The values of `group` that `facts` give `subject`.
fn values_of<'a>(facts: &'a [Fact], subject: &str, group: &Group) -> BTreeSet<&'a str> {
    let mut values = BTreeSet::new();
    for fact in facts {
        if let Fact::State { subject: s, value } = fact
            && s == subject
            && group.values.contains(value)
        {
            values.insert(value.as_str());
        }
    }
    values
}

/// What starts a step that `trigger` names, for a diagram of `subject`:
/// the event, without its owner when that is the subject, or each action
/// it stands for.
fn when(trigger: &Trigger, subject: &str) -> String {
    match trigger {
        Trigger::Event(event) => String::from(short(event, subject)),
        Trigger::Action(facts) => {
            let mut actions: Vec<String> = Vec::new();
            for fact in facts {
                if let Fact::Action {
                    system,
                    action,
                    object,
                } = fact
                {
                    let argument = object.as_deref().unwrap_or("");
                    let text = alloc::format!("{system}.{action}({argument})");
                    if !actions.contains(&text) {
                        actions.push(text);
                    }
                }
            }
            actions.join(" or ")
        }
    }
}

/// `event`, as `Owner.name`, without its owner when that is `subject`.
pub(crate) fn short<'a>(event: &'a str, subject: &str) -> &'a str {
    let own = event
        .strip_prefix(subject)
        .and_then(|rest| rest.strip_prefix('.'));
    own.unwrap_or(event)
}

/// A condition of `facts`, the leaves of one value, as `Car is Busy or
/// Out`, with how `reach` reaches its instances from one of `bound`.
fn condition(facts: &[Fact], reach: Option<&Reach>, bound: &[String]) -> String {
    let mut subjects: Vec<&str> = Vec::new();
    let mut values: Vec<&str> = Vec::new();
    for fact in facts {
        if let Fact::State { subject, value } = fact {
            if !subjects.contains(&subject.as_str()) {
                subjects.push(subject);
            }
            if !values.contains(&value.as_str()) {
                values.push(value);
            }
        }
    }
    let subjects = subjects.join("/");
    let who = match reach {
        Some(reach) => reached(reach, bound, &subjects),
        None => subjects,
    };
    alloc::format!("{who} is {}", values.join(" or "))
}

/// `name`, which names the instances `reach` reaches, as written: `each
/// ancestor Folder of the Folder`, with `the` for the bound instance,
/// whose kinds are `bound`.
fn reached(reach: &Reach, bound: &[String], name: &str) -> String {
    let quantifier = reach.quantifier.map_or("the", |q| q.word());
    let Some(scope) = &reach.scope else {
        return alloc::format!("{quantifier} {name}");
    };
    let relation = match &scope.relation {
        Relation::Child(None) => "child",
        Relation::Child(Some(list)) | Relation::Member(list) => list,
        Relation::Descendant => "descendant",
        Relation::Parent => "parent",
        Relation::Ancestor => "ancestor",
    };
    let bound = bound.join("/");
    let of = match &scope.of {
        Of::Bound => &bound,
        Of::Object(object) => object,
    };
    alloc::format!("{quantifier} {relation} {name} of the {of}")
}

/// Writes a note of each invariant of `requirements` that names `subject`,
/// below the groups, to `out`.
pub(crate) fn invariants(out: &mut String, subject: &str, requirements: &[(String, Formal)]) {
    let mut lines = Vec::new();
    for (id, formal) in requirements.iter().filter(|(_, f)| f.invariant()) {
        let facts = formal.scope.iter().flatten().chain(&formal.response);
        let names = |f: &Fact| matches!(f, Fact::State { subject: s, .. } if s == subject);
        if !facts.clone().any(names) {
            continue;
        }
        let reaches = &formal.reach;
        let scope = formal.scope.iter().enumerate();
        let conditions: Vec<String> = scope
            .map(|(i, entry)| {
                let reach = reaches.scope.get(i).and_then(Option::as_ref);
                condition(entry, reach, &reaches.bound)
            })
            .collect();
        let reach = reaches.response.as_ref();
        let mut response = condition(&formal.response, reach, &reaches.bound);
        if formal.negated {
            response = response.replacen(" is ", " is not ", 1);
        }
        let line = if conditions.is_empty() {
            alloc::format!("{id}: {response}")
        } else {
            alloc::format!("{id}: while {}, {response}", conditions.join(" and "))
        };
        lines.push(line);
    }
    if !lines.is_empty() {
        // Parentheses are in no entail name, so this key is no group's.
        let note = quote(&lines.join("\n"));
        let _ = writeln!(out, "\"(invariants)\": {note} {{");
        out.push_str("  shape: text\n  near: bottom-center\n}\n");
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;

    /// The state diagrams of an ontology and the requirements of one spec
    /// file, whose subject is `subject`.
    fn drawn(ontology: &str, subject: &str, spec: &str) -> Vec<(String, String)> {
        let (onto, diagnostics) = entail_dsl::parse(ontology);
        assert_eq!(diagnostics, [], "{ontology}");
        let (spec, diagnostics) = entail_dsl::parse(spec);
        assert_eq!(diagnostics, [], "{spec:?}");
        let kinds = entail_verify::kinds(&onto.definitions, &onto.refinements);
        let requirements: Vec<(String, Formal)> = spec
            .requirements
            .iter()
            .map(|r| {
                let formal = entail_verify::formalize(r, Some(subject), &kinds);
                (r.id.text.clone(), formal.unwrap())
            })
            .collect();
        let formals: Vec<Formal> = requirements.iter().map(|(_, f)| f.clone()).collect();
        let groups = entail_verify::groups(&onto.definitions, &kinds, &formals);
        states(&groups, &requirements)
    }

    const THERMOSTAT: &str = "
        enum Health = Healthy | Faulted
        enum Health.Faulted = SensorFailed | PowerLost
        object Thermostat {
          health: Health
          mode = Idle | Heating | Cooling
          power = On | Off
          const market = EU | US
          on reading()
          on fault()
          on reset()
        }
        object Panel { on press() }
    ";

    #[test]
    fn draws_a_transition_from_each_value_its_while_allows() {
        let spec = "
            invariant T-1 { while Thermostat is Off the Thermostat shall be Idle }
            requirement T-2 {
              where Thermostat is EU
              while Thermostat is On and Thermostat is Idle
              when reading
              the Thermostat shall be Heating
            }
            requirement T-3 { when fault the Thermostat shall be some Faulted }
            requirement T-4 { if Panel.press then the Thermostat shall not be Heating }
            requirement T-5 { when reset the Thermostat shall be Healthy }
        ";
        let expected = r#"direction: right
"health": {
  "Healthy"
  "SensorFailed"
  "PowerLost"
  "Healthy" -> "SensorFailed": "fault\nT-3"
  "Healthy" -> "PowerLost": "fault\nT-3"
  "SensorFailed" -> "PowerLost": "fault\nT-3"
  "PowerLost" -> "SensorFailed": "fault\nT-3"
  "SensorFailed" -> "Healthy": "reset\nT-5"
  "PowerLost" -> "Healthy": "reset\nT-5"
}
"mode": {
  "Idle"
  "Heating"
  "Cooling"
  "Idle" -> "Heating": "reading\n[Thermostat is EU and Thermostat is On]\nT-2"
  "Idle" -> "Cooling": "Panel.press\nT-4"
  "Heating" -> "Idle": "Panel.press\nT-4"
  "Heating" -> "Cooling": "Panel.press\nT-4"
  "Cooling" -> "Idle": "Panel.press\nT-4"
}
"power": {
  "On"
  "Off"
}
"(invariants)": "T-1: while Thermostat is Off, Thermostat is Idle" {
  shape: text
  near: bottom-center
}
"#;
        let drawn = drawn(THERMOSTAT, "Thermostat", spec);
        assert_eq!(
            drawn,
            [(String::from("Thermostat"), String::from(expected))]
        );
    }

    #[test]
    fn an_invariant_names_each_subject_it_reads_or_sets() {
        let spec = "
            invariant T-1 { while Thermostat is Off the Thermostat shall not be Heating }
            invariant T-2 { the Thermostat shall be On }
        ";
        let drawn = drawn(THERMOSTAT, "Thermostat", spec);
        let note = "\"T-1: while Thermostat is Off, Thermostat is not Heating\\nT-2: Thermostat \
                    is On\"";
        assert!(drawn[0].1.contains(note), "{}", drawn[0].1);
    }

    const DRIVE: &str = "
        enum Access = Writable | ReadOnly
        union Item = Folder | File
        object Drive { has items: Item[] }
        object Folder {
          access: Access
          has items: Item[]
          on lock()
          on unlock()
        }
        object File {
          access: Access
          on drop()
        }
        object Dispatcher { has cars: Car[] send(Car) }
        object Car { status = Idle | Busy }
        object Floor { on call() }
    ";

    #[test]
    fn instances_another_requirement_reaches_are_guards_not_sources() {
        let spec = "
            requirement FS-1 {
              while each ancestor Folder of the Folder is Writable and Folder is ReadOnly
              when unlock
              each descendant Item of the Folder shall be Writable
            }
        ";
        let drawn = drawn(DRIVE, "Item", spec);
        let folder = r#"direction: right
"access": {
  "Writable"
  "ReadOnly"
  "ReadOnly" -> "Writable": "unlock\n[each ancestor Folder of the Folder is Writable and Folder is ReadOnly]\nFS-1 (each descendant Folder/File of the Folder)"
}
"#;
        let file = r#"direction: right
"access": {
  "Writable"
  "ReadOnly"
  "ReadOnly" -> "Writable": "Folder.unlock\n[each ancestor Folder of the Folder is Writable and Folder is ReadOnly]\nFS-1 (each descendant Folder/File of the Folder)"
}
"#;
        let expected = vec![
            (String::from("File"), String::from(file)),
            (String::from("Folder"), String::from(folder)),
        ];
        assert_eq!(drawn, expected);
    }

    #[test]
    fn an_action_trigger_and_a_quantified_condition_are_guards() {
        let spec = "
            requirement L-1 { when Dispatcher.send Car the Car shall be Busy }
            requirement L-2 { while some Car is Idle when Floor.call the Car shall be Busy }
        ";
        let drawn = drawn(DRIVE, "Car", spec);
        let car = r#"direction: right
"status": {
  "Idle"
  "Busy"
  "Idle" -> "Busy": "Dispatcher.send(Car)\nL-1\n\nFloor.call\n[some Car is Idle]\nL-2"
}
"#;
        assert_eq!(drawn, [(String::from("Car"), String::from(car))]);
    }
}
