//! Tokens of the DSL.
//!
//! Every keyword the plan needs is reserved here, including ones no parser
//! uses yet, so that adding a feature never turns a name a spec already uses
//! into a keyword.

use core::fmt;

use logos::Logos;

#[derive(Logos, Debug, Clone, Copy, PartialEq, Eq)]
#[logos(skip r"[ \t\r\n]+")]
#[logos(skip(r"//[^\n]*", allow_greedy = true))]
pub(crate) enum Token<'src> {
    /// Text the lexer does not recognise, such as `é` or `@`.
    Invalid(&'src str),
    #[token("import", |_| Keyword::Import)]
    #[token("the", |_| Keyword::The)]
    #[token("shall", |_| Keyword::Shall)]
    #[token("when", |_| Keyword::When)]
    #[token("while", |_| Keyword::While)]
    #[token("if", |_| Keyword::If)]
    #[token("then", |_| Keyword::Then)]
    #[token("where", |_| Keyword::Where)]
    #[token("and", |_| Keyword::And)]
    #[token("or", |_| Keyword::Or)]
    #[token("not", |_| Keyword::Not)]
    #[token("is", |_| Keyword::Is)]
    #[token("of", |_| Keyword::Of)]
    #[token("within", |_| Keyword::Within)]
    #[token("every", |_| Keyword::Every)]
    #[token("after", |_| Keyword::After)]
    #[token("between", |_| Keyword::Between)]
    #[token("before", |_| Keyword::Before)]
    #[token("for", |_| Keyword::For)]
    #[token("until", |_| Keyword::Until)]
    #[token("immediately", |_| Keyword::Immediately)]
    #[token("eventually", |_| Keyword::Eventually)]
    #[token("always", |_| Keyword::Always)]
    #[token("be", |_| Keyword::Be)]
    #[token("input", |_| Keyword::Input)]
    #[token("initially", |_| Keyword::Initially)]
    #[token("object", |_| Keyword::Object)]
    #[token("subject", |_| Keyword::Subject)]
    #[token("enum", |_| Keyword::Enum)]
    #[token("union", |_| Keyword::Union)]
    #[token("requirement", |_| Keyword::Requirement)]
    #[token("invariant", |_| Keyword::Invariant)]
    #[token("has", |_| Keyword::Has)]
    #[token("on", |_| Keyword::On)]
    #[token("const", |_| Keyword::Const)]
    #[token("each", |_| Keyword::Each)]
    #[token("some", |_| Keyword::Some)]
    #[token("one", |_| Keyword::One)]
    #[token("child", |_| Keyword::Child)]
    #[token("descendant", |_| Keyword::Descendant)]
    #[token("parent", |_| Keyword::Parent)]
    #[token("ancestor", |_| Keyword::Ancestor)]
    #[token("in", |_| Keyword::In)]
    #[token("add", |_| Keyword::Add)]
    #[token("remove", |_| Keyword::Remove)]
    #[token("to", |_| Keyword::To)]
    #[token("from", |_| Keyword::From)]
    #[token("its", |_| Keyword::Its)]
    #[token("a", |_| Keyword::A, priority = 3)]
    #[token("an", |_| Keyword::An)]
    Keyword(Keyword),
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token(":")]
    Colon,
    #[token(",")]
    Comma,
    #[token("=")]
    Equals,
    #[token("|")]
    Bar,
    #[token(".")]
    Dot,
    #[token("?")]
    Question,
    #[token("#")]
    Hash,
    #[token("[")]
    LBracket,
    #[token("]")]
    RBracket,
    #[regex(r"[A-Za-z][A-Za-z0-9_]*")]
    Name(&'src str),
    /// A word with a `-` in it, such as `THERM-001`. Only a requirement ID
    /// may be one; a name in snake_case or camelCase may not, and the
    /// parser says so where a name goes.
    #[regex(r"[A-Za-z][A-Za-z0-9_]*-[A-Za-z0-9_-]*")]
    Dashed(&'src str),
    /// Digits, with an optional fraction, such as `30` or `1.5`. A duration
    /// takes only whole numbers, but a fraction lexes as one number so its
    /// diagnostic can say so.
    #[regex(r"[0-9]+(\.[0-9]+)?")]
    Number(&'src str),
    #[regex(r#""[^"\n]*""#)]
    Str(&'src str),
    /// A string with no closing quote on its line. Logos prefers the longest
    /// match, so a closed string always lexes as `Str`.
    #[regex(r#""[^"\n]*"#)]
    UnclosedStr(&'src str),
}

/// A reserved word. None of them can be a name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Keyword {
    Import,
    The,
    Shall,
    When,
    While,
    If,
    Then,
    Where,
    And,
    Or,
    Not,
    Is,
    Of,
    Within,
    Every,
    After,
    Between,
    Before,
    For,
    Until,
    Immediately,
    Eventually,
    Always,
    Be,
    /// Reserved, so that the parser can report `input` before a property:
    /// entail has no state groups the environment sets.
    Input,
    /// Reserved for the states a run starts in.
    Initially,
    /// Starts an object, with a block in an ontology file or without one
    /// in a spec file.
    Object,
    /// Names the object a spec file's requirements are about.
    Subject,
    /// Starts a named set of values.
    Enum,
    /// Reserved for a choice between objects.
    Union,
    /// Starts a requirement, which answers a trigger or forbids an action.
    Requirement,
    /// Starts an invariant, a rule that holds in every state.
    Invariant,
    /// Marks a component, and later an owning list.
    Has,
    /// Marks an event an object receives.
    On,
    /// Reserved for a state group a product may pin.
    Const,
    /// Reserved for every instance or leaf value.
    Each,
    /// Reserved for at least one instance or leaf value.
    Some,
    /// Reserved for exactly one instance or leaf value.
    One,
    /// Reserved for a scope one level down a tree.
    Child,
    /// Reserved for a scope any depth down a tree.
    Descendant,
    /// Reserved for a scope one level up a tree.
    Parent,
    /// Reserved for a scope any depth up a tree.
    Ancestor,
    /// Reserved for membership of a reference list.
    In,
    /// Reserved for adding to a reference list.
    Add,
    /// Reserved for removing from a reference list.
    Remove,
    /// Reserved for the list `add` names.
    To,
    /// Reserved for the list `remove` names.
    From,
    /// Before the list `add` or `remove` names, the subject's own: `add
    /// the User to its allowed`. It means nothing.
    Its,
    /// Before a name, at least one in a `while` state and exactly one in a
    /// response's argument, as English reads it.
    A,
    /// `a` before a vowel, with the same meaning.
    An,
}

impl Keyword {
    /// Keywords that start a top-level item, where recovery stops. None
    /// appears inside an item.
    pub(crate) const ITEM_STARTS: [Keyword; 7] = [
        Keyword::Requirement,
        Keyword::Invariant,
        Keyword::Import,
        Keyword::Object,
        Keyword::Enum,
        Keyword::Union,
        Keyword::Subject,
    ];

    pub(crate) fn text(self) -> &'static str {
        match self {
            Self::Import => "import",
            Self::The => "the",
            Self::Shall => "shall",
            Self::When => "when",
            Self::While => "while",
            Self::If => "if",
            Self::Then => "then",
            Self::Where => "where",
            Self::And => "and",
            Self::Or => "or",
            Self::Not => "not",
            Self::Is => "is",
            Self::Of => "of",
            Self::Within => "within",
            Self::Every => "every",
            Self::After => "after",
            Self::Between => "between",
            Self::Before => "before",
            Self::For => "for",
            Self::Until => "until",
            Self::Immediately => "immediately",
            Self::Eventually => "eventually",
            Self::Always => "always",
            Self::Be => "be",
            Self::Input => "input",
            Self::Initially => "initially",
            Self::Object => "object",
            Self::Subject => "subject",
            Self::Enum => "enum",
            Self::Union => "union",
            Self::Requirement => "requirement",
            Self::Invariant => "invariant",
            Self::Has => "has",
            Self::On => "on",
            Self::Const => "const",
            Self::Each => "each",
            Self::Some => "some",
            Self::One => "one",
            Self::Child => "child",
            Self::Descendant => "descendant",
            Self::Parent => "parent",
            Self::Ancestor => "ancestor",
            Self::In => "in",
            Self::Add => "add",
            Self::Remove => "remove",
            Self::To => "to",
            Self::From => "from",
            Self::Its => "its",
            Self::A => "a",
            Self::An => "an",
        }
    }
}

impl fmt::Display for Token<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let symbol = match self {
            Self::Invalid(text) => return write!(f, "character `{text}`"),
            Self::Keyword(keyword) => keyword.text(),
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::Colon => ":",
            Self::Comma => ",",
            Self::Equals => "=",
            Self::Bar => "|",
            Self::Dot => ".",
            Self::Question => "?",
            Self::Hash => "#",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::Name(text) | Self::Dashed(text) | Self::Number(text) => text,
            Self::Str(text) | Self::UnclosedStr(text) => return write!(f, "{text}"),
        };
        write!(f, "`{symbol}`")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;
    use alloc::vec::Vec;

    fn lex(src: &str) -> Vec<Token<'_>> {
        Token::lexer(src).map(|t| t.unwrap()).collect()
    }

    #[test]
    fn every_keyword_lexes_as_itself_and_prints_its_text() {
        let src = "import the shall when while \
                   if then where and or not is of within every after before for \
                   until immediately eventually always be initially object subject \
                   enum union requirement invariant has on const each some one child \
                   descendant parent ancestor in add remove to from its a an";
        let words: Vec<&str> = src.split_whitespace().collect();
        let tokens = lex(src);
        assert_eq!(tokens.len(), words.len());
        for (token, word) in tokens.iter().zip(words) {
            assert!(
                matches!(token, Token::Keyword(_)),
                "{word} lexed as {token:?}"
            );
            assert_eq!(token.to_string(), alloc::format!("`{word}`"));
        }
    }

    #[test]
    fn a_keyword_inside_a_longer_name_is_a_name() {
        assert_eq!(
            lex("if-1 forecast stated online inside s itself any as"),
            [
                Token::Dashed("if-1"),
                Token::Name("forecast"),
                Token::Name("stated"),
                Token::Name("online"),
                Token::Name("inside"),
                Token::Name("s"),
                Token::Name("itself"),
                Token::Name("any"),
                Token::Name("as"),
            ]
        );
    }

    #[test]
    fn a_number_is_digits_with_an_optional_fraction() {
        assert_eq!(
            lex("30 1.5 007 1. .5 1s"),
            [
                Token::Number("30"),
                Token::Number("1.5"),
                Token::Number("007"),
                Token::Number("1"),
                Token::Dot,
                Token::Dot,
                Token::Number("5"),
                Token::Number("1"),
                Token::Name("s"),
            ]
        );
        assert_eq!(Token::Number("1.5").to_string(), "`1.5`");
    }

    #[test]
    fn prints_punctuation_in_backticks() {
        let printed: Vec<_> = lex("{ } ( ) : , = | . ? # [ ]")
            .iter()
            .map(|t| t.to_string())
            .collect();
        assert_eq!(
            printed,
            [
                "`{`", "`}`", "`(`", "`)`", "`:`", "`,`", "`=`", "`|`", "`.`", "`?`", "`#`", "`[`",
                "`]`"
            ]
        );
    }
}
