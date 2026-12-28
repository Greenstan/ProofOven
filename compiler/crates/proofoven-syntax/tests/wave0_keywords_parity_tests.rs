use std::collections::HashSet;

use proofoven_syntax::keywords::{
    CONTEXTUAL_KEYWORDS, DECLARATION_KEYWORDS, HARD_KEYWORDS, HighlightGroup, IS_POSITION_RULES,
    KeywordRole, OPERATOR_WORDS, SCHEME_KINDS, hard_keyword_token, is_declaration_keyword,
    is_hard_keyword, is_operator_word, is_scheme_kind, lookup_contextual_keyword,
    lookup_declaration_keyword, lookup_hard_keyword,
};
use proofoven_syntax::lexer::{TokenKind, keyword_or_ident, tokenize};
use proofoven_syntax::parse;

#[test]
fn hard_keywords_match_lexer_one_to_one() {
    assert_eq!(HARD_KEYWORDS.len(), 26);

    let mut seen_lexemes = HashSet::new();
    let mut seen_kinds = HashSet::new();

    for spec in HARD_KEYWORDS {
        assert!(
            seen_lexemes.insert(spec.lexeme),
            "duplicate hard keyword lexeme: {}",
            spec.lexeme
        );
        let expected_tok = spec.kind.into_token_kind();
        assert!(
            seen_kinds.insert(format!("{:?}", spec.kind)),
            "duplicate hard keyword kind: {:?}",
            spec.kind
        );
        assert_eq!(lookup_hard_keyword(spec.lexeme), Some(spec));
        assert_eq!(hard_keyword_token(spec.lexeme), Some(expected_tok.clone()));
        assert!(is_hard_keyword(spec.lexeme));
        assert_eq!(keyword_or_ident(spec.lexeme), expected_tok);

        // Lexing the standalone keyword must emit the exact hard-keyword token.
        let toks = tokenize(spec.lexeme).expect("hard keyword must lex");
        assert_eq!(toks[0].kind, expected_tok);
    }

    // Exhaustive check: every hard-keyword TokenKind variant maps to an entry in HARD_KEYWORDS.
    let all_hard_tokens = [
        ("import", TokenKind::Import),
        ("module", TokenKind::Module),
        ("fn", TokenKind::Fn),
        ("if", TokenKind::If),
        ("then", TokenKind::Then),
        ("else", TokenKind::Else),
        ("match", TokenKind::Match),
        ("for", TokenKind::For),
        ("while", TokenKind::While),
        ("loop", TokenKind::Loop),
        ("break", TokenKind::Break),
        ("continue", TokenKind::Continue),
        ("in", TokenKind::In),
        ("return", TokenKind::Return),
        ("verify", TokenKind::Verify),
        ("abort", TokenKind::Abort),
        ("send", TokenKind::Send),
        ("recv", TokenKind::Recv),
        ("and", TokenKind::And),
        ("or", TokenKind::Or),
        ("not", TokenKind::Not),
        ("xor", TokenKind::Xor),
        ("true", TokenKind::True),
        ("false", TokenKind::False),
        ("forall", TokenKind::Forall),
        ("exists", TokenKind::Exists),
    ];
    assert_eq!(all_hard_tokens.len(), HARD_KEYWORDS.len());
    for (lexeme, tok) in all_hard_tokens {
        let spec = lookup_hard_keyword(lexeme).expect("must exist in HARD_KEYWORDS");
        assert_eq!(spec.kind.into_token_kind(), tok);
        // Compile-time guard ensuring every TokenKind variant is classified accurately.
        match tok {
            TokenKind::Import
            | TokenKind::Module
            | TokenKind::Fn
            | TokenKind::If
            | TokenKind::Then
            | TokenKind::Else
            | TokenKind::Match
            | TokenKind::For
            | TokenKind::While
            | TokenKind::Loop
            | TokenKind::Break
            | TokenKind::Continue
            | TokenKind::In
            | TokenKind::Return
            | TokenKind::Verify
            | TokenKind::Abort
            | TokenKind::Send
            | TokenKind::Recv
            | TokenKind::And
            | TokenKind::Or
            | TokenKind::Not
            | TokenKind::Xor
            | TokenKind::True
            | TokenKind::False
            | TokenKind::Forall
            | TokenKind::Exists => {}
            other => panic!("unexpected non-hard token kind in exhaustive list: {other:?}"),
        }
    }
}

#[test]
fn syn16_forall_and_exists_remain_reserved_unsupported_quantifiers() {
    for kw in ["forall", "exists"] {
        let spec = lookup_hard_keyword(kw).expect("quantifier must stay in HARD_KEYWORDS");
        assert_eq!(spec.role, KeywordRole::ReservedUnsupportedQuantifier);
    }

    let errs = parse("theorem q\n  claim: forall x: x == x\nproof:\n  by egg (refl)\n")
        .expect_err("forall must emit E_SYN_UNSUPPORTED_QUANTIFIER");
    assert!(errs.iter().any(|e| e.code == "E_SYN_UNSUPPORTED_QUANTIFIER"));

    let errs2 = parse("assert(exists y: y > 0)\n")
        .expect_err("exists must emit E_SYN_UNSUPPORTED_QUANTIFIER");
    assert!(errs2.iter().any(|e| e.code == "E_SYN_UNSUPPORTED_QUANTIFIER"));
}

#[test]
fn tables_have_unique_entries_and_clean_disjointness() {
    let hard_set: HashSet<&str> = HARD_KEYWORDS.iter().map(|k| k.lexeme).collect();
    assert_eq!(hard_set.len(), HARD_KEYWORDS.len());

    let decl_set: HashSet<&str> = DECLARATION_KEYWORDS.iter().map(|k| k.lexeme).collect();
    assert_eq!(decl_set.len(), DECLARATION_KEYWORDS.len());

    let ctx_set: HashSet<&str> = CONTEXTUAL_KEYWORDS.iter().map(|k| k.lexeme).collect();
    assert_eq!(ctx_set.len(), CONTEXTUAL_KEYWORDS.len());

    let op_set: HashSet<&str> = OPERATOR_WORDS.iter().copied().collect();
    assert_eq!(op_set.len(), OPERATOR_WORDS.len());

    let kind_set: HashSet<&str> = SCHEME_KINDS.iter().copied().collect();
    assert_eq!(kind_set.len(), SCHEME_KINDS.len());

    // Only `module` is shared between HARD_KEYWORDS and DECLARATION_KEYWORDS.
    let hard_decl_overlap: HashSet<&str> = hard_set.intersection(&decl_set).copied().collect();
    assert_eq!(hard_decl_overlap, HashSet::from(["module"]));

    // CONTEXTUAL_KEYWORDS must be completely disjoint from HARD_KEYWORDS and DECLARATION_KEYWORDS.
    let hard_ctx_overlap: Vec<&str> = hard_set.intersection(&ctx_set).copied().collect();
    assert!(
        hard_ctx_overlap.is_empty(),
        "unexpected overlap between HARD_KEYWORDS and CONTEXTUAL_KEYWORDS: {hard_ctx_overlap:?}"
    );
    let decl_ctx_overlap: Vec<&str> = decl_set.intersection(&ctx_set).copied().collect();
    assert!(
        decl_ctx_overlap.is_empty(),
        "unexpected overlap between DECLARATION_KEYWORDS and CONTEXTUAL_KEYWORDS: {decl_ctx_overlap:?}"
    );

    // Every contextual keyword and every non-hard declaration keyword must lex as Ident.
    for spec in CONTEXTUAL_KEYWORDS {
        assert!(
            !spec.position_rule.trim().is_empty(),
            "empty position_rule for contextual keyword {}",
            spec.lexeme
        );
        assert_eq!(
            keyword_or_ident(spec.lexeme),
            TokenKind::Ident(spec.lexeme.to_string()),
            "contextual keyword {} must lex as Ident",
            spec.lexeme
        );
    }
    for spec in DECLARATION_KEYWORDS {
        assert!(
            !spec.position_rule.trim().is_empty(),
            "empty position_rule for declaration keyword {}",
            spec.lexeme
        );
        if spec.lexeme != "module" {
            assert_eq!(
                keyword_or_ident(spec.lexeme),
                TokenKind::Ident(spec.lexeme.to_string()),
                "contextual declaration keyword {} must lex as Ident",
                spec.lexeme
            );
        }
    }
}

#[test]
fn phantom_oracle_model_removed_and_proof_is_clause_not_top_level_decl() {
    assert!(!is_hard_keyword("oracle_model"));
    assert!(!is_declaration_keyword("oracle_model"));
    assert!(lookup_contextual_keyword("oracle_model").is_none());
    assert!(!is_operator_word("oracle_model"));
    assert!(!is_scheme_kind("oracle_model"));

    // `proof` is a clause keyword inside theorem/lemma, NOT a top-level declaration.
    assert!(lookup_declaration_keyword("proof").is_none());
    let proof_spec = lookup_contextual_keyword("proof").expect("proof must be in CONTEXTUAL_KEYWORDS");
    assert_eq!(proof_spec.highlight_group, HighlightGroup::Control);
    assert!(proof_spec.position_rule.contains("theorem"));
}

#[test]
fn tool20_contextual_keywords_is_rules_operator_words_and_scheme_kinds() {
    let required_tool20 = [
        "cohort",
        "on_heal",
        "law",
        "properties",
        "view",
        "forbid",
        "min_bits",
        "synthesize",
        "realizing",
        "network",
        "forward",
        "inject",
        "when",
        "vary",
        "size",
        "into",
        "as",
        "max",
        "threshold",
        "proof",
        "is",
    ];
    for kw in required_tool20 {
        assert!(
            lookup_contextual_keyword(kw).is_some(),
            "TOOL-20 contextual keyword `{kw}` missing from CONTEXTUAL_KEYWORDS"
        );
    }

    // `is` must be ContextualOnly with both Spec 13 §3.1 and Spec 15 D12 position rules.
    let is_spec = lookup_contextual_keyword("is").expect("`is` must exist in CONTEXTUAL_KEYWORDS");
    assert_eq!(is_spec.highlight_group, HighlightGroup::ContextualOnly);
    assert!(is_spec.position_rule.contains("scheme"));
    assert!(is_spec.position_rule.contains("claim:"));
    assert_eq!(IS_POSITION_RULES.len(), 2);
    assert!(IS_POSITION_RULES[0].contains("scheme S is Kind"));
    assert!(IS_POSITION_RULES[1].contains("claim: S is Notion"));

    // `is` stays usable as an ordinary variable identifier in the lexer and parser.
    assert_eq!(keyword_or_ident("is"), TokenKind::Ident("is".to_string()));
    let sf = parse("is = 1\ny = is + 2\n").expect("`is` must parse as an ordinary variable");
    assert_eq!(sf.items.len(), 2);

    // `reduction` is a ContextualDeclaration (highlighted only as a decl head, not `reduction = 2`).
    let red_spec = lookup_declaration_keyword("reduction").expect("reduction must be in DECLARATION_KEYWORDS");
    assert_eq!(red_spec.highlight_group, HighlightGroup::ContextualDeclaration);

    // Operator words and scheme kinds match the canonical sets.
    for op in ["and", "or", "not", "xor", "inter", "union", "tensor", "after", "clmul"] {
        assert!(is_operator_word(op), "missing operator word {op}");
    }
    for kind in ["SymEnc", "PKE", "KEM", "Sig", "MAC", "Hash", "Codec", "BlockCipher"] {
        assert!(is_scheme_kind(kind), "missing scheme kind {kind}");
        assert_eq!(
            keyword_or_ident(kind),
            TokenKind::Ident(kind.to_string()),
            "scheme kind {kind} must lex as Ident"
        );
    }
}
