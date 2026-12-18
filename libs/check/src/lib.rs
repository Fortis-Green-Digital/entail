//! Checks on parsed specs. The CLI calls [`check_source`].
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(test)]
extern crate std;

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::ToString;
use alloc::vec::Vec;

use entail_dsl::{Diagnostic, Spec};

/// Parses `src` and checks the result, returning every diagnostic found.
pub fn check_source(src: &str) -> Vec<Diagnostic> {
    let (spec, mut diagnostics) = entail_dsl::parse(src);
    diagnostics.extend(duplicate_ids(&spec));
    diagnostics.sort_by_key(|d| d.span.start);
    diagnostics
}

fn duplicate_ids(spec: &Spec) -> Vec<Diagnostic> {
    let mut seen = BTreeSet::new();
    let mut diagnostics = Vec::new();
    for req in &spec.requirements {
        if !seen.insert(req.id.text.as_str()) {
            diagnostics.push(Diagnostic {
                message: format!("duplicate requirement ID `{}`", req.id.text),
                label: "an earlier requirement already uses this ID".to_string(),
                span: req.id.span.clone(),
            });
        }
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
            req A-1 { the Heater shall "turn on" }
            req A-2 { the Heater shall "turn off" }
            req A-1 { the Heater shall "stay on" }
            req A-1 { the Heater shall "stay off" }
        "#;
        let diagnostics = check_source(src);
        let flagged: Vec<usize> = diagnostics.iter().map(|d| d.span.start).collect();
        let repeats: Vec<usize> = src.match_indices("A-1").skip(1).map(|(i, _)| i).collect();
        assert_eq!(flagged, repeats);
        assert_eq!(diagnostics[0].message, "duplicate requirement ID `A-1`");
    }

    #[test]
    fn reports_parse_and_check_diagnostics_in_source_order() {
        let src = r#"
            req A-1 { the Heater shall "turn on" }
            req A-1 { the Heater shall "turn off" }
            req A-2 { the Heater "broken" }
        "#;
        let messages: Vec<String> = check_source(src).into_iter().map(|d| d.message).collect();
        assert_eq!(
            messages,
            ["duplicate requirement ID `A-1`", "unexpected \"broken\""]
        );
    }
}
