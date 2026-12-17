//! Finds attributes that exempt Rust code from mutation testing.
//!
//! cargo-mutants skips code marked `mutants::skip`, drops mutants matching
//! `mutants::exclude_re`, and skips functions with an attribute whose name
//! ends in `test`. Each exemption gets a key: the item it marks, such as
//! `impl Display for Token::fn fmt`, and the attribute. Keys leave out the
//! file, so moving code keeps its key, except for attributes that apply to a
//! whole file.

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Attribute, ImplItem, Item, TraitItem};

/// One exemption attribute.
#[derive(Debug, PartialEq)]
pub struct Exemption {
    /// The item it marks and the attribute, such as `fn render: #[mutants::skip]`.
    pub key: String,
    /// The 1-based line where the attribute starts.
    pub line: usize,
}

/// Finds the exemptions in one Rust file.
pub fn find(path: &str, src: &str) -> Result<Vec<Exemption>, String> {
    // cargo-mutants only mutates library and binary code.
    let unmutated = ["tests", "benches", "examples"];
    if path.split('/').any(|part| unmutated.contains(&part)) {
        return Ok(Vec::new());
    }
    let file = syn::parse_file(src).map_err(|e| format!("cannot parse {path}: {e}"))?;
    let mut finder = Finder {
        scopes: vec![Scope {
            name: path.to_owned(),
            test_only: file.attrs.iter().any(is_cfg_test),
        }],
        found: Vec::new(),
    };
    finder.visit_file(&file);
    Ok(finder.found)
}

/// An item being visited.
struct Scope {
    /// Such as `fn render`, or the file path for the outermost scope.
    name: String,
    /// Whether the item is `#[cfg(test)]`, so its test attributes are expected.
    test_only: bool,
}

/// Walks a file, tracking which item each attribute belongs to.
struct Finder {
    /// The file, then each enclosing item.
    scopes: Vec<Scope>,
    /// Exemptions found so far.
    found: Vec<Exemption>,
}

impl Finder {
    /// Visits an item's contents with the item as the current scope.
    fn enter(&mut self, name: String, attrs: &[Attribute], visit: impl FnOnce(&mut Self)) {
        let test_only = attrs.iter().any(is_cfg_test);
        self.scopes.push(Scope { name, test_only });
        visit(self);
        self.scopes.pop();
    }

    /// The key prefix for the current scope: the enclosing items, or the file
    /// path for attributes outside any item.
    fn location(&self) -> String {
        match &self.scopes[..] {
            [file] => file.name.clone(),
            [_, items @ ..] => items
                .iter()
                .map(|s| s.name.as_str())
                .collect::<Vec<_>>()
                .join("::"),
            [] => unreachable!("the file scope is never popped"),
        }
    }
}

impl<'ast> Visit<'ast> for Finder {
    fn visit_attribute(&mut self, attr: &'ast Attribute) {
        let in_test_code = self.scopes.iter().any(|s| s.test_only);
        if is_mutants_attr(attr) || (is_test_attr(attr) && !in_test_code) {
            self.found.push(Exemption {
                key: format!("{}: {}", self.location(), compact(attr)),
                line: attr.span().start().line,
            });
        }
    }

    fn visit_item(&mut self, item: &'ast Item) {
        let (name, attrs) = describe_item(item);
        self.enter(name, attrs, |this| syn::visit::visit_item(this, item));
    }

    fn visit_impl_item(&mut self, item: &'ast ImplItem) {
        let (name, attrs) = match item {
            ImplItem::Fn(f) => (format!("fn {}", f.sig.ident), &f.attrs[..]),
            ImplItem::Const(c) => (format!("const {}", c.ident), &c.attrs[..]),
            ImplItem::Type(t) => (format!("type {}", t.ident), &t.attrs[..]),
            _ => ("item".to_owned(), &[][..]),
        };
        self.enter(name, attrs, |this| syn::visit::visit_impl_item(this, item));
    }

    fn visit_trait_item(&mut self, item: &'ast TraitItem) {
        let (name, attrs) = match item {
            TraitItem::Fn(f) => (format!("fn {}", f.sig.ident), &f.attrs[..]),
            TraitItem::Const(c) => (format!("const {}", c.ident), &c.attrs[..]),
            TraitItem::Type(t) => (format!("type {}", t.ident), &t.attrs[..]),
            _ => ("item".to_owned(), &[][..]),
        };
        self.enter(name, attrs, |this| syn::visit::visit_trait_item(this, item));
    }
}

/// A name for an item, such as `fn render` or `impl Display for Token`, and its attributes.
fn describe_item(item: &Item) -> (String, &[Attribute]) {
    match item {
        Item::Fn(f) => (format!("fn {}", f.sig.ident), &f.attrs),
        Item::Mod(m) => (format!("mod {}", m.ident), &m.attrs),
        Item::Trait(t) => (format!("trait {}", t.ident), &t.attrs),
        Item::Const(c) => (format!("const {}", c.ident), &c.attrs),
        Item::Static(s) => (format!("static {}", s.ident), &s.attrs),
        Item::Struct(s) => (format!("struct {}", s.ident), &s.attrs),
        Item::Enum(e) => (format!("enum {}", e.ident), &e.attrs),
        Item::Impl(i) => {
            let target = compact(&i.self_ty);
            let name = match &i.trait_ {
                Some((path, _)) => format!("impl {} for {target}", compact(path)),
                None => format!("impl {target}"),
            };
            (name, &i.attrs)
        }
        _ => ("item".to_owned(), &[]),
    }
}

/// Whether an attribute is `mutants::skip` or `mutants::exclude_re`, directly or inside `cfg_attr`.
fn is_mutants_attr(attr: &Attribute) -> bool {
    let path = compact(attr.path());
    let mutants = |s: &str| s.contains("mutants::skip") || s.contains("mutants::exclude_re");
    path == "mutants::skip"
        || path == "mutants::exclude_re"
        || (path == "cfg_attr" && mutants(&compact(attr)))
}

/// Whether an attribute's name ends in `test`, which makes cargo-mutants skip the function.
fn is_test_attr(attr: &Attribute) -> bool {
    attr.path()
        .segments
        .last()
        .is_some_and(|s| s.ident.to_string().ends_with("test"))
}

/// Whether an attribute is `#[cfg(test)]` or `#![cfg(test)]`.
fn is_cfg_test(attr: &Attribute) -> bool {
    attr.path().is_ident("cfg") && compact(&attr.meta) == "cfg(test)"
}

/// Source text rebuilt from its tokens, so formatting does not change keys.
/// Only adjacent words keep a space; string literals keep their contents.
fn compact(tokens: &impl ToTokens) -> String {
    let mut out = String::new();
    write_compact(tokens.to_token_stream(), &mut out);
    out
}

/// Appends `tokens` to `out` as described for [`compact`].
fn write_compact(tokens: TokenStream, out: &mut String) {
    let mut after_word = false;
    for tree in tokens {
        let word = matches!(tree, TokenTree::Ident(_) | TokenTree::Literal(_));
        if word && after_word {
            out.push(' ');
        }
        after_word = word;
        match tree {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("", ""),
                };
                out.push_str(open);
                write_compact(group.stream(), out);
                out.push_str(close);
            }
            other => out.push_str(&other.to_string()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The keys found in `src`, read as `src/lib.rs`.
    fn keys(src: &str) -> Vec<String> {
        find("src/lib.rs", src)
            .unwrap()
            .into_iter()
            .map(|e| e.key)
            .collect()
    }

    #[test]
    fn keys_name_the_marked_item_not_the_file() {
        let src = "mod a {\n    impl Show for T {\n        #[mutants::skip]\n        fn fmt() {}\n    }\n}\n";
        assert_eq!(
            keys(src),
            ["mod a::impl Show for T::fn fmt: #[mutants::skip]"]
        );
        assert_eq!(
            find("other.rs", src).unwrap(),
            find("src/lib.rs", src).unwrap()
        );
    }

    #[test]
    fn every_kind_of_item_is_named_in_its_key() {
        let src = [
            "#[mutants::skip] const C: u8 = 1;",
            "#[mutants::skip] static S: u8 = 1;",
            "#[mutants::skip] struct St;",
            "#[mutants::skip] enum E {}",
            "trait Tr { #[mutants::skip] fn f(); #[mutants::skip] const K: u8; #[mutants::skip] type Ty; }",
            "impl St { #[mutants::skip] const K: u8 = 1; #[mutants::skip] type Ty = u8; }",
            "#[mutants::skip] trait Marked {}",
        ]
        .join("\n");
        let skip = ": #[mutants::skip]";
        let expected = [
            "const C",
            "static S",
            "struct St",
            "enum E",
            "trait Tr::fn f",
            "trait Tr::const K",
            "trait Tr::type Ty",
            "impl St::const K",
            "impl St::type Ty",
            "trait Marked",
        ];
        assert_eq!(keys(&src), expected.map(|item| format!("{item}{skip}")));
    }

    #[test]
    fn only_cfg_test_marks_test_code() {
        let src = "#[cfg(unix)]\n#[tokio::test]\nfn f() {}\n";
        assert_eq!(keys(src), ["fn f: #[tokio::test]"]);
    }

    #[test]
    fn file_wide_attributes_are_keyed_by_file() {
        assert_eq!(
            keys("#![mutants::skip]\nfn f() {}\n"),
            ["src/lib.rs: #![mutants::skip]"]
        );
    }

    #[test]
    fn attributes_split_across_lines_are_found_at_their_first_line() {
        let src = "fn a() {}\n#[cfg_attr(\n    test,\n    mutants::skip\n)]\nfn f() {}\n";
        let found = find("src/lib.rs", src).unwrap();
        assert_eq!(
            found,
            [Exemption {
                key: "fn f: #[cfg_attr(test,mutants::skip)]".into(),
                line: 2
            }]
        );
    }

    #[test]
    fn exclude_re_on_an_expression_is_keyed_by_its_function() {
        let src = "impl T {\n    fn f(x: u8) -> u8 {\n        #[mutants::exclude_re(\"with 0\")]\n        match x { _ => 1 }\n    }\n}\n";
        assert_eq!(
            keys(src),
            ["impl T::fn f: #[mutants::exclude_re(\"with 0\")]"]
        );
        // Reformatting keeps the key; a different pattern does not.
        let spaced = src.replace("exclude_re(", "exclude_re (  ");
        assert_eq!(keys(&spaced), keys(src));
        assert_ne!(keys(&src.replace("with 0", "with0")), keys(src));
    }

    #[test]
    fn test_attributes_count_only_outside_test_code() {
        let src = "#[tokio::test]\nfn sneaky() {}\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn real() {}\n}\n#[test]\n#[cfg(test)]\nfn also_real() {}\n";
        assert_eq!(keys(src), ["fn sneaky: #[tokio::test]"]);
        assert!(keys("#![cfg(test)]\n#[test]\nfn t() {}\n").is_empty());
    }

    #[test]
    fn mentions_in_docs_strings_and_other_attributes_are_not_exemptions() {
        let src = "/// Unlike #[mutants::skip], this keeps mutants.\n#[doc = \"mutants::skip\"]\n#[cfg(feature = \"x\")]\nfn f() { let _ = \"#[mutants::skip]\"; }\n";
        assert!(keys(src).is_empty());
    }

    #[test]
    fn integration_tests_and_examples_are_not_mutated_so_not_checked() {
        assert!(
            find("apps/cli/tests/run.rs", "#[mutants::skip]\nfn f() {}\n")
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            find("src/lib.rs", "#[mutants::skip]\nfn f() {}\n")
                .unwrap()
                .len(),
            1
        );
    }

    #[test]
    fn unparsable_source_is_an_error() {
        assert!(find("src/lib.rs", "fn f( {").is_err());
    }
}
