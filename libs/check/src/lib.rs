//! Checks on parsed specs. The CLI calls [`check_source`].
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::ToString;
use alloc::vec::Vec;

use entail_dsl::{Diagnostic, Related, Spec};

mod ontology;

/// Parses `src` and checks the result, returning every diagnostic found.
pub fn check_source(src: &str) -> Vec<Diagnostic> {
    let (spec, mut diagnostics) = entail_dsl::parse(src);
    diagnostics.extend(duplicate_ids(&spec));
    diagnostics.extend(ontology::check(&spec.definitions));
    diagnostics.sort_by_key(|d| d.span.start);
    diagnostics
}

fn duplicate_ids(spec: &Spec) -> Vec<Diagnostic> {
    let mut first = BTreeMap::new();
    let mut diagnostics = Vec::new();
    for req in &spec.requirements {
        let Some(&earlier) = first.get(req.id.text.as_str()) else {
            first.insert(req.id.text.as_str(), &req.id.span);
            continue;
        };
        diagnostics.push(Diagnostic {
            message: format!("duplicate requirement ID `{}`", req.id.text),
            label: "an earlier requirement already uses this ID".to_string(),
            span: req.id.span.clone(),
            related: Vec::from([Related {
                source: 0,
                span: earlier.clone(),
                label: "first used here".to_string(),
            }]),
        });
    }
    diagnostics
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;

    #[test]
    fn flags_each_repeat_of_an_id_after_the_first() {
        let src = r#"
            req A-1 { the Heater shall turn-on }
            req A-2 { the Heater shall turn-off }
            req A-1 { the Heater shall stay-on }
            req A-1 { the Heater shall stay-off }
        "#;
        let diagnostics = check_source(src);
        let flagged: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        let repeats: Vec<usize> = src.match_indices("A-1").skip(1).map(|(i, _)| i).collect();
        assert_eq!(flagged, repeats);
        assert_eq!(diagnostics[0].message, "duplicate requirement ID `A-1`");
        let first = src.find("A-1").unwrap();
        for d in &diagnostics {
            let [related] = d.related.as_slice() else {
                panic!("expected one related label, got {d:?}");
            };
            assert_eq!((related.source, related.span.start), (0, first));
            assert_eq!(&src[related.span.clone()], "A-1");
            assert_eq!(related.label, "first used here");
        }
    }

    #[test]
    fn reports_parse_and_check_diagnostics_in_source_order() {
        let src = r#"
            req A-1 { the Heater shall turn-on }
            req A-1 { the Heater shall turn-off }
            req A-2 { the Heater "broken" }
        "#;
        let messages: Vec<String> = check_source(src).into_iter().map(|d| d.message).collect();
        assert_eq!(
            messages,
            ["duplicate requirement ID `A-1`", "unexpected \"broken\""]
        );
    }
}
