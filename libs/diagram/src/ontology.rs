//! The ontology as a class diagram.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;

use entail_dsl::{Definition, Enum, Object, PropertyKind, Refinement, Text, Union};

use crate::quote;

/// The start of every ontology diagram: left to right, and a D2 class for
/// each kind of edge.
const HEADER: &str = "\
direction: right
classes: {
  component: {source-arrowhead.shape: diamond; source-arrowhead.style.filled: true}
  optional: {source-arrowhead.shape: diamond; source-arrowhead.style.filled: true; style.stroke-dash: 4}
  owns: {source-arrowhead.shape: diamond; source-arrowhead.style.filled: false}
  refers: {style.stroke-dash: 4}
  typed: {style.stroke-dash: 2}
  takes: {style.stroke-dash: 2}
  is-one-of: {style.stroke-dash: 3; target-arrowhead.shape: triangle; target-arrowhead.style.filled: false}
}
";

/// A D2 diagram of `definitions`, with each enum's values refined as
/// `refinements` say.
///
/// Each object is a class: its state groups, components, and lists are
/// fields, and its events, written `on name()`, and actions are methods.
/// An edge leads from it to each object, enum, or union a property names:
/// a diamond for a component or an owning list, dashed for an optional
/// component or a reference list, dotted for a state group's enum or an
/// action's argument. Each enum is a box of its values, with a refined
/// value a box of its kinds, and each union a hexagon with an edge to each
/// of its objects.
///
/// It expects definitions `entail check` passes; the first refinement of
/// a value counts.
pub fn ontology(definitions: &[Definition], refinements: &[Refinement]) -> String {
    let mut out = String::from(HEADER);
    let mut edges = String::new();
    for definition in definitions {
        match definition {
            Definition::Object(object) => draw_object(&mut out, &mut edges, object),
            Definition::Enum(e) => draw_enum(&mut out, e, refinements),
            Definition::Union(union) => draw_union(&mut out, &mut edges, union),
        }
    }
    out.push_str(&edges);
    out
}

/// Writes `object` as a class to `out`, and an edge for each name its
/// properties give to `edges`.
fn draw_object(out: &mut String, edges: &mut String, object: &Object) {
    let name = &object.name.text;
    let _ = writeln!(out, "{}: {{\n  shape: class", quote(name));
    tooltip(out, object.description.as_ref());
    for property in &object.properties {
        let property_name = &property.name.text;
        // The field or method's name, its type, and the edge it adds.
        let (field, kind, edge) = match &property.kind {
            PropertyKind::Values(values) => {
                let values: Vec<&str> = values.iter().map(|v| v.text.as_str()).collect();
                (String::from(property_name), values.join(" | "), None)
            }
            PropertyKind::Typed(e) => (
                String::from(property_name),
                e.text.clone(),
                Some((&e.text, String::from(property_name), "typed")),
            ),
            PropertyKind::Component { object, optional } => {
                let mark = if *optional { "?" } else { "" };
                let class = if *optional { "optional" } else { "component" };
                let label = alloc::format!("{property_name}{mark}");
                let field = alloc::format!("has {label}");
                (
                    field,
                    object.text.clone(),
                    Some((&object.text, label, class)),
                )
            }
            PropertyKind::List { element, owning } => {
                let (has, class) = if *owning {
                    ("has ", "owns")
                } else {
                    ("", "refers")
                };
                let label = alloc::format!("{property_name}[]");
                let field = alloc::format!("{has}{property_name}");
                let kind = alloc::format!("{}[]", element.text);
                (field, kind, Some((&element.text, label, class)))
            }
            PropertyKind::Action(argument) => {
                let taken = argument.as_ref().map_or("", |a| a.text.as_str());
                let field = alloc::format!("{property_name}({taken})");
                let edge = argument.as_ref();
                let edge = edge.map(|a| (&a.text, String::from(property_name), "takes"));
                (field, String::new(), edge)
            }
            PropertyKind::Event => (alloc::format!("on {property_name}()"), String::new(), None),
        };
        let constant = if property.constant { "const " } else { "" };
        let field = alloc::format!("{constant}{field}");
        // A method with an empty type shows no `void`.
        let _ = writeln!(out, "  {}: {}", quote(&field), quote(&kind));
        if let Some((target, label, class)) = edge {
            let (from, to, label) = (quote(name), quote(target), quote(&label));
            // D2 draws a source arrowhead, the owner's diamond, only on an
            // edge both ways.
            let owned = matches!(class, "component" | "optional" | "owns");
            let arrow = if owned { "<->" } else { "->" };
            let _ = writeln!(edges, "{from} {arrow} {to}: {label} {{class: {class}}}");
        }
    }
    out.push_str("}\n");
}

/// Writes `e` to `out` as a box of its values, each refined value a box of
/// its kinds, as the first of `refinements` that refines it says.
fn draw_enum(out: &mut String, e: &Enum, refinements: &[Refinement]) {
    let name = &e.name.text;
    let mut below: BTreeMap<&str, &[Text]> = BTreeMap::new();
    let own = refinements.iter().filter(|r| r.enumeration.text == *name);
    for refinement in own {
        below
            .entry(refinement.value.text.as_str())
            .or_insert(&refinement.values);
    }
    let label = quote(&alloc::format!("enum {name}"));
    let _ = writeln!(out, "{}: {{\n  label: {label}", quote(name));
    tooltip(out, e.description.as_ref());
    // A stack of the values still to write at each depth, so a deep
    // refinement takes no recursion. A value opens a box at most once, so
    // even a cycle, which `entail check` flags, ends.
    let mut stack = Vec::from([e.values.iter()]);
    loop {
        let indent = "  ".repeat(stack.len());
        let Some(values) = stack.last_mut() else {
            break;
        };
        match values.next() {
            Some(value) => match below.remove(value.text.as_str()) {
                Some(kinds) => {
                    let _ = writeln!(out, "{indent}{}: {{", quote(&value.text));
                    stack.push(kinds.iter());
                }
                None => {
                    let _ = writeln!(out, "{indent}{}", quote(&value.text));
                }
            },
            None => {
                stack.pop();
                let indent = "  ".repeat(stack.len());
                let _ = writeln!(out, "{indent}}}");
            }
        }
    }
}

/// Writes `union` to `out` as a hexagon, and an edge to each of its
/// objects to `edges`.
fn draw_union(out: &mut String, edges: &mut String, union: &Union) {
    let name = quote(&union.name.text);
    let label = quote(&alloc::format!("union {}", union.name.text));
    let _ = writeln!(out, "{name}: {{\n  shape: hexagon\n  label: {label}");
    tooltip(out, union.description.as_ref());
    out.push_str("}\n");
    for alternative in &union.alternatives {
        let to = quote(&alternative.text);
        let _ = writeln!(edges, "{name} -> {to}: \"is one of\" {{class: is-one-of}}");
    }
}

/// Writes `description`, if any, as the tooltip of the shape being written.
fn tooltip(out: &mut String, description: Option<&Text>) {
    if let Some(description) = description {
        let _ = writeln!(out, "  tooltip: {}", quote(&description.text));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn drawn(source: &str) -> String {
        let (spec, diagnostics) = entail_dsl::parse(source);
        assert_eq!(diagnostics, [], "{source}");
        ontology(&spec.definitions, &spec.refinements)
    }

    #[test]
    fn draws_each_property_as_a_field_or_method_with_its_edge() {
        let source = r#"
            #[description = "Wall-mounted"]
            object Thermostat {
              health: Health
              mode = Idle | Heating
              const market = EU | US
              on reading()
              log(Message)
              heat()
              has display?: Display
              has fan: Fan
              has items: Item[]
              allowed: Item[]
            }
        "#;
        let expected = String::from(HEADER)
            + r#""Thermostat": {
  shape: class
  tooltip: "Wall-mounted"
  "health": "Health"
  "mode": "Idle | Heating"
  "const market": "EU | US"
  "on reading()": ""
  "log(Message)": ""
  "heat()": ""
  "has display?": "Display"
  "has fan": "Fan"
  "has items": "Item[]"
  "allowed": "Item[]"
}
"Thermostat" -> "Health": "health" {class: typed}
"Thermostat" -> "Message": "log" {class: takes}
"Thermostat" <-> "Display": "display?" {class: optional}
"Thermostat" <-> "Fan": "fan" {class: component}
"Thermostat" <-> "Item": "items[]" {class: owns}
"Thermostat" -> "Item": "allowed[]" {class: refers}
"#;
        assert_eq!(drawn(source), expected);
    }

    #[test]
    fn nests_each_refined_value_s_kinds_however_deep() {
        let source = "
            enum Status.Unavailable = Busy | Out
            #[description = \"Car status\"]
            enum Status = Idle | Unavailable | Parked
            enum Status.Out = Broken | Serviced
            enum Status.Unavailable = Ignored
            enum Other.Idle = Napping
        ";
        let expected = String::from(HEADER)
            + r#""Status": {
  label: "enum Status"
  tooltip: "Car status"
  "Idle"
  "Unavailable": {
    "Busy"
    "Out": {
      "Broken"
      "Serviced"
    }
  }
  "Parked"
}
"#;
        assert_eq!(drawn(source), expected);
    }

    #[test]
    fn a_union_points_at_each_of_its_objects_after_every_shape() {
        let source = "
            union Item = Folder | File
            object Folder { }
        ";
        let expected = String::from(HEADER)
            + r#""Item": {
  shape: hexagon
  label: "union Item"
}
"Folder": {
  shape: class
}
"Item" -> "Folder": "is one of" {class: is-one-of}
"Item" -> "File": "is one of" {class: is-one-of}
"#;
        assert_eq!(drawn(source), expected);
    }

    #[test]
    fn a_refinement_cycle_still_ends() {
        let source = "
            enum E = A
            enum E.A = B
            enum E.B = A
        ";
        assert!(drawn(source).ends_with("  \"A\": {\n    \"B\": {\n      \"A\"\n    }\n  }\n}\n"));
    }
}
