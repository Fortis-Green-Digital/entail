//! Diagrams of a project, as D2 text.
//!
//! [`ontology`] draws the objects, enums, and unions an ontology defines,
//! and how they hold and refer to each other. [`states`] draws, for each
//! subject, how its state groups change: one transition for each value a
//! triggered requirement moves a group from and to, as [`formalize`] reads
//! it, so a value stands for its leaves. Each returns the text of a D2
//! file; the CLI writes it, and `d2` renders it, or the playground renders
//! it with D2.js. [`steps`] draws the same groups with only the moves a
//! solver finds some step can make, with every requirement holding, and
//! greys out the values no state that meets the invariants holds.
//! [`project::diagrams`] draws every diagram of a whole project, scoping
//! each product as `entail verify` does.
//!
//! Every name is written as a quoted D2 key, so a name such as `label` or
//! `shutDown` stays a name and never a D2 keyword.
//!
//! Core crates do no I/O, so this one has no `std`; `cargo xtask arch` checks.
//!
//! [`formalize`]: entail_verify::formalize

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod ontology;
pub mod project;
mod states;
mod steps;

pub use ontology::ontology;
pub use states::states;
pub use steps::steps;

use alloc::string::String;

/// `text` as a double-quoted D2 string, with quotes, backslashes, and the
/// `$` that starts a D2 substitution escaped, and line breaks as `\n`.
fn quote(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' | '$' => {
                out.push('\\');
                out.push(c);
            }
            '\n' => out.push_str("\\n"),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quotes_what_d2_would_read_as_syntax() {
        assert_eq!(quote("shutDown"), "\"shutDown\"");
        assert_eq!(
            quote("a \"b\" \\ ${c}\nd"),
            "\"a \\\"b\\\" \\\\ \\${c}\\nd\""
        );
    }
}
