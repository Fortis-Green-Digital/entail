//! Finds code that cargo-mutants 27.1.0 will not mutate, so the guard can
//! require a reason for it.
//!
//! cargo-mutants skips items marked `mutants::skip` (also inside `cfg_attr`),
//! functions with an attribute whose last path segment is `test`, `unsafe`
//! functions, methods named `new`, whole `impl Default` blocks, and everything
//! inside macros. It also follows `#[path]` on modules to files the guard may
//! not see. `mutants::exclude_re` attributes are counted too: cargo-mutants
//! honours them in releases after 27.1.0.
//!
//! Each exemption gets a key: the item, such as `impl Display for Token::fn fmt`,
//! and what exempts it. Keys leave out the file, so moving code keeps its
//! key, except for attributes that apply to a whole file. Code under
//! `#[cfg(test)]` is not mutated, so only `mutants::` attributes count there.

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Attribute, ImplItem, Item, Meta, Path, Safety, Token, TraitItem};

/// One exemption.
#[derive(Debug, PartialEq)]
pub struct Exemption {
    /// The item and what exempts it, such as `fn render: #[mutants::skip]`.
    pub key: String,
    /// The 1-based line where the exemption starts.
    pub line: usize,
}

/// Finds the exemptions in one Rust file.
pub fn find(path: &str, src: &str) -> Result<Vec<Exemption>, String> {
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
    /// Whether the item is `#[cfg(test)]`, so cargo-mutants never mutates it.
    test_only: bool,
}

/// Walks a file, tracking which item each exemption belongs to.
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

    /// Whether the current scope is test-only code.
    fn in_test_code(&self) -> bool {
        self.scopes.iter().any(|s| s.test_only)
    }

    /// Records an exemption in the current scope.
    fn push(&mut self, what: String, line: usize) {
        let key = format!("{}: {what}", self.location());
        self.found.push(Exemption { key, line });
    }

    /// Records one of cargo-mutants' built-in skips, unless in test code.
    fn builtin(&mut self, what: String, line: usize) {
        if !self.in_test_code() {
            self.push(what, line);
        }
    }

    /// The key prefix for the current scope: the enclosing items, or the file
    /// path for exemptions outside any item.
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
        let line = attr.span().start().line;
        let paths = attr_paths(attr);
        let mutants = paths.as_ref().is_some_and(|paths| {
            paths
                .iter()
                .any(|p| path_is(p, &["mutants", "skip"]) || path_is(p, &["mutants", "exclude_re"]))
        });
        // A `cfg_attr` whose arguments do not parse could hold anything.
        let other = paths.is_none_or(|paths| paths.iter().any(|p| path_is(p, &["path"])))
            || attr
                .path()
                .segments
                .last()
                .is_some_and(|s| s.ident == "test");
        if mutants {
            self.push(compact(attr), line);
        } else if other {
            self.builtin(compact(attr), line);
        }
    }

    fn visit_item(&mut self, item: &'ast Item) {
        let (name, attrs) = describe_item(item);
        self.enter(name, attrs, |this| {
            match item {
                Item::Fn(f)
                    if matches!(f.sig.safety, Safety::Unsafe(_)) && !f.block.stmts.is_empty() =>
                {
                    this.builtin("unsafe fn".into(), f.sig.span().start().line);
                }
                Item::Impl(i) if is_default_impl(i) => {
                    this.builtin("impl Default".into(), i.impl_token.span.start().line);
                }
                _ => {}
            }
            syn::visit::visit_item(this, item);
        });
    }

    fn visit_impl_item(&mut self, item: &'ast ImplItem) {
        let (name, attrs) = match item {
            ImplItem::Fn(f) => (format!("fn {}", f.sig.ident), &f.attrs[..]),
            ImplItem::Const(c) => (format!("const {}", c.ident), &c.attrs[..]),
            ImplItem::Type(t) => (format!("type {}", t.ident), &t.attrs[..]),
            _ => ("item".to_owned(), &[][..]),
        };
        self.enter(name, attrs, |this| {
            if let ImplItem::Fn(f) = item
                && !f.block.stmts.is_empty()
            {
                this.skipped_method(&f.sig);
            }
            syn::visit::visit_impl_item(this, item);
        });
    }

    fn visit_trait_item(&mut self, item: &'ast TraitItem) {
        let (name, attrs) = match item {
            TraitItem::Fn(f) => (format!("fn {}", f.sig.ident), &f.attrs[..]),
            TraitItem::Const(c) => (format!("const {}", c.ident), &c.attrs[..]),
            TraitItem::Type(t) => (format!("type {}", t.ident), &t.attrs[..]),
            _ => ("item".to_owned(), &[][..]),
        };
        self.enter(name, attrs, |this| {
            if let TraitItem::Fn(f) = item
                && f.default.as_ref().is_some_and(|b| !b.stmts.is_empty())
            {
                this.skipped_method(&f.sig);
            }
            syn::visit::visit_trait_item(this, item);
        });
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let line = mac.path.span().start().line;
        if path_is(&mac.path, &["macro_rules"]) {
            self.builtin("macro_rules!".into(), line);
        } else if path_is(&mac.path, &["include"]) {
            self.builtin(format!("include!({})", compact(&mac.tokens)), line);
        }
        syn::visit::visit_macro(self, mac);
    }
}

impl Finder {
    /// Records a method cargo-mutants skips: an `unsafe` one or one named `new`.
    fn skipped_method(&mut self, sig: &syn::Signature) {
        let line = sig.span().start().line;
        if matches!(sig.safety, Safety::Unsafe(_)) {
            self.builtin("unsafe fn".into(), line);
        } else if sig.ident == "new" {
            self.builtin("method named new".into(), line);
        }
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
        Item::Macro(m) => {
            let name = m
                .ident
                .as_ref()
                .map_or_else(|| compact(&m.mac.path), ToString::to_string);
            (format!("macro {name}"), &m.attrs)
        }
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

/// Whether an impl is a non-empty `impl Default for`, which cargo-mutants skips whole.
fn is_default_impl(i: &syn::ItemImpl) -> bool {
    let default = i
        .trait_
        .as_ref()
        .is_some_and(|(path, _)| path.segments.last().is_some_and(|s| s.ident == "Default"));
    default && !i.items.is_empty()
}

/// The attribute's own path, plus, for `cfg_attr`, the path of each argument.
/// `None` when a `cfg_attr`'s arguments do not parse.
fn attr_paths(attr: &Attribute) -> Option<Vec<Path>> {
    let mut paths = vec![attr.path().clone()];
    if path_is(attr.path(), &["cfg_attr"]) {
        let args = attr
            .parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            .ok()?;
        paths.extend(args.iter().map(|meta| meta.path().clone()));
    }
    Some(paths)
}

/// Whether a path has exactly these segments, ignoring a leading `::`, as
/// cargo-mutants compares them.
fn path_is(path: &Path, idents: &[&str]) -> bool {
    path.segments.iter().map(|s| &s.ident).eq(idents.iter())
}

/// Whether an attribute is `#[cfg(test)]` or `#![cfg(test)]`.
pub fn is_cfg_test(attr: &Attribute) -> bool {
    path_is(attr.path(), &["cfg"]) && compact(&attr.meta) == "cfg(test)"
}

/// Source text rebuilt from its tokens, so formatting does not change keys.
/// Only adjacent words keep a space; string literals keep their contents.
pub fn compact(tokens: &impl ToTokens) -> String {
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
    fn mutants_attributes_match_by_segment_like_cargo_mutants() {
        let src = "#[::mutants::skip]\nfn a() {}\n#[cfg_attr(windows, mutants::skip)]\nfn b() {}\n#[cfg_attr(any(unix, windows), ::mutants::skip)]\nfn c() {}\n#[skip]\nfn d() {}\n#[not_mutants::skip]\nfn e() {}\n";
        assert_eq!(
            keys(src),
            [
                "fn a: #[::mutants::skip]",
                "fn b: #[cfg_attr(windows,mutants::skip)]",
                "fn c: #[cfg_attr(any(unix,windows),::mutants::skip)]",
            ]
        );
        // mutants:: attributes count even in test code.
        assert_eq!(
            keys("#[cfg(test)]\nmod t {\n    #[mutants::skip]\n    fn f() {}\n}\n").len(),
            1
        );
    }

    #[test]
    fn only_a_last_segment_of_exactly_test_skips_a_function() {
        let src =
            "#[rstest]\nfn a() {}\n#[my_crate::no_test]\nfn b() {}\n#[sqlx::test]\nfn c() {}\n";
        assert_eq!(keys(src), ["fn c: #[sqlx::test]"]);
    }

    #[test]
    fn module_paths_count_outside_test_code() {
        let src = "#[path = \"hidden.inc\"]\nmod hidden;\n#[cfg_attr(unix, path = \"u.rs\")]\nmod u;\n#[cfg(test)]\n#[path = \"tests.rs\"]\nmod tests;\n";
        assert_eq!(
            keys(src),
            [
                "mod hidden: #[path=\"hidden.inc\"]",
                "mod u: #[cfg_attr(unix,path=\"u.rs\")]"
            ]
        );
    }

    #[test]
    fn an_unparsable_cfg_attr_counts() {
        assert_eq!(
            keys("#[cfg_attr(unix, = x)]\nfn f() {}\n"),
            ["fn f: #[cfg_attr(unix,=x)]"]
        );
    }

    #[test]
    fn code_cargo_mutants_skips_by_itself_counts() {
        let src = [
            "unsafe fn u() { work() }",
            "unsafe fn empty() {}",
            "fn new() -> u8 { 1 }",
            "impl S { fn new() -> Self { S } unsafe fn m(&self) { work() } fn plain(&self) { work() } }",
            "trait T { fn new() -> Self { make() } fn bare(); }",
            "impl Default for S { fn default() -> Self { S } }",
            "macro_rules! twice { ($x:expr) => { $x * 2 } }",
            "fn f() { include!(\"gen.rs\"); }",
        ]
        .join("\n");
        let found = find("src/lib.rs", &src).unwrap();
        let summary: Vec<_> = found.iter().map(|e| (e.key.as_str(), e.line)).collect();
        assert_eq!(
            summary,
            [
                ("fn u: unsafe fn", 1),
                ("impl S::fn new: method named new", 4),
                ("impl S::fn m: unsafe fn", 4),
                ("trait T::fn new: method named new", 5),
                ("impl Default for S: impl Default", 6),
                ("macro twice: macro_rules!", 7),
                ("fn f: include!(\"gen.rs\")", 8),
            ]
        );
    }

    #[test]
    fn built_in_skips_in_test_code_do_not_count() {
        let src = "#[cfg(test)]\nmod tests {\n    unsafe fn u() { w() }\n    impl Default for S { fn default() -> S { S } }\n    macro_rules! m { () => {} }\n}\n";
        assert!(keys(src).is_empty());
    }

    #[test]
    fn unparsable_source_is_an_error() {
        assert!(find("src/lib.rs", "fn f( {").is_err());
    }
}
