#![cfg(test)]

use proofoven_syntax::lexer::{tokenize, TokenKind};
use proofoven_syntax::parse;

const BIDI_CODEPOINTS: [char; 12] = [
    '\u{202A}', '\u{202B}', '\u{202C}', '\u{202D}', '\u{202E}',
    '\u{2066}', '\u{2067}', '\u{2068}', '\u{2069}',
    '\u{200E}', '\u{200F}', '\u{061C}',
];

fn kinds(src: &str) -> Vec<TokenKind> {
    tokenize(src)
        .unwrap_or_else(|e| panic!("expected tokenize OK for {src:?}, got: {e:#?}"))
        .into_iter()
        .map(|t| t.kind)
        .collect()
}

// ---------------------------------------------------------------------------
// DS:EXT-GW5-136: UTF-8 safety on malformed escapes & multibyte input
// ---------------------------------------------------------------------------

#[test]
fn ext_gw5_136_malformed_escapes_and_prefixes_before_utf8_no_panic() {
    for src in [
        "\"\\x€a\"",
        "\"\\x4€\"",
        "\"\\xé\"",
        "\"\\x😀\"",
        "\"\\x\"",
        "\"\\x4\"",
        "\"\\u€\"",
        "\"\\u{€}\"",
        "\"\\u{12\"",
        "\"\\u{110000}\"",
        "\"\\u{D800}\"",
        "\"\\u{}\"",
        "\"\\",
        "hex\"€\"",
        "Hex\"€\"",
        "0x€",
        "0b€",
        "0o€",
    ] {
        let errs = tokenize(src).expect_err(&format!("expected lex error for {src:?}"));
        assert!(!errs.is_empty(), "expected non-empty errors for {src:?}");
    }

    // Valid escapes before and alongside multibyte UTF-8 still decode accurately.
    let toks = tokenize("\"\\x41€\\u{20AC}\"").expect("valid escapes with UTF-8 must lex");
    assert_eq!(toks[0].kind, TokenKind::Str("A€€".to_string()));

    // Unicode identifier lexes cleanly without panic.
    let u_toks = tokenize("αβ = 1").expect("unicode ident must lex");
    assert_eq!(u_toks[0].kind, TokenKind::Ident("αβ".to_string()));
}

// ---------------------------------------------------------------------------
// AUD-SYN-2: Unicode Bidi Trojan Source rejection
// ---------------------------------------------------------------------------

#[test]
fn aud_syn_2_rejects_all_bidi_codepoints_everywhere_with_exact_span() {
    for ch in BIDI_CODEPOINTS {
        let tag = format!("U+{:04X}", ch as u32);
        let cases = [
            ("code", format!("x = 1 {ch}y = 2"), 1, 7),
            ("whitespace", format!("  {ch}x = 1"), 1, 3),
            ("ident", format!("foo{ch}bar"), 1, 4),
            ("unicode_ident", format!("α{ch}β"), 1, 2),
            ("line_comment", format!("x = 1 // €{ch}end"), 1, 11),
            ("block_comment", format!("/* €{ch}end */"), 1, 5),
            ("nested_block_comment", format!("/* a\n  /* {ch} */ b */"), 2, 6),
            ("string", format!("s = \"€{ch}x\""), 1, 7),
            ("string_after_backslash", format!("s = \"\\{ch}\""), 1, 7),
            ("string_after_bad_x", format!("s = \"\\x{ch}\""), 1, 8),
            ("hex_bytes", format!("h = hex\"aa{ch}bb\""), 1, 11),
            ("misspelled_hex", format!("h = Hex\"aa{ch}bb\""), 1, 11),
        ];

        for (label, src, expected_line, expected_col) in cases {
            let expected_start = src.find(ch).expect("bidi char present in test input");
            let expected_end = expected_start + ch.len_utf8();
            let errs = tokenize(&src)
                .expect_err(&format!("expected bidi rejection for {tag} in {label}: {src:?}"));
            let err = errs
                .iter()
                .find(|e| e.code == "E_SYN_INVALID_LITERAL" && e.message.contains(&tag))
                .unwrap_or_else(|| {
                    panic!("missing bidi diagnostic for {tag} in {label} ({src:?}): {errs:#?}")
                });
            assert_eq!(err.span.start, expected_start, "bad start for {tag} in {label}");
            assert_eq!(err.span.end, expected_end, "bad end for {tag} in {label}");
            assert_eq!(err.span.line, expected_line, "bad line for {tag} in {label}");
            assert_eq!(err.span.col, expected_col, "bad col for {tag} in {label}");
        }
    }

    // Escaped ASCII `\u{202E}` and benign non-bidi UTF-8 remain accepted.
    let ok_esc = tokenize("s = \"\\u{202E}\"").expect("escaped \\u{202E} must remain allowed");
    assert_eq!(ok_esc[2].kind, TokenKind::Str("\u{202E}".to_string()));
    assert!(tokenize("// café €\n/* 日本語 */\nx ← \"€\"\n").is_ok());
}

// ---------------------------------------------------------------------------
// DEEP-SYN-11: Bit-width suffix vs no-space slices and map literals
// ---------------------------------------------------------------------------

#[test]
fn deep_syn_11_allows_no_space_slices_and_map_literals() {
    for src in [
        "x[16:4]",
        "x[8:0]",
        "x[0:8]",
        "x[ 16:4 ]",
        "x[\n  16:4\n]",
        "a.b[16:4]",
        "f()[16:4]",
        "(a + b)[16:4]",
        "x[16:4][8:0]",
        "m = { 256:8, 1:0 }",
        "m = { 256:8 }",
        "m = {\n  256:8,\n  1:0\n}",
        "m = { 0x100:8, 0b10:1 }",
        "m = { 1: 2, 256:8, 1:0 }",
        "f({ 256:8, 1:0 })",
        "x = 0x3:4",
    ] {
        tokenize(src).unwrap_or_else(|e| {
            panic!("expected {src:?} to tokenize without bit-width error, got: {e:#?}")
        });
    }

    // Parser also accepts no-space bit-slices cleanly (via expr_postfix.rs).
    for src in ["x[16:4]", "x[8:0]", "x[0:8]"] {
        parse(src).unwrap_or_else(|e| panic!("expected {src:?} to parse cleanly, got: {e:#?}"));
    }
}

#[test]
fn deep_syn_11_still_rejects_invalid_bit_width_literals() {
    for src in [
        "0xff:4",
        "x = 0xff:4",
        "x = 1:0",
        "x = 256:8",
        "f(0xff:4)",
        "xs = [0xff:4]",
        "xs = [1:0]",
        "m = { 1: 0xff:4 }",
        "m = { 1: 1:0 }",
        "p = Pr[X == 0xff:4]",
        "x[i + 0xff:4]",
        "x[0xff:4 + 1]",
        "{ f(0xff:4): 1 }",
        "{ 0xff:4; 1:0 }",
        "fn f() { return 0xff:4 }",
        "fn f() { 0xff:4\n  return 0 }",
        "m = { 256:8, 1:0 }\ny = 0xff:4",
    ] {
        let errs = tokenize(src)
            .expect_err(&format!("expected E_SYN_INVALID_LITERAL for {src:?}"));
        assert!(
            errs.iter().any(|e| e.code == "E_SYN_INVALID_LITERAL"),
            "expected E_SYN_INVALID_LITERAL for {src:?}, got: {errs:#?}"
        );
    }
}

// ---------------------------------------------------------------------------
// DEEP-SYN-14: handle_indentation with block comments
// ---------------------------------------------------------------------------

#[test]
fn deep_syn_14_block_comment_before_code_preserves_indentation() {
    for src in [
        "fn f():\n  /* note */ x = 1\n  return x\n",
        "fn f():\n  /* note */x = 1\n  return x\n",
        "fn f():\n  /* a */ /* b */ x = 1\n  return x\n",
        "fn f():\n  /* outer /* nested */ inner */ x = 1\n  return x\n",
        "fn f():\n  /* line1\n     line2 */ x = 1\n  return x\n",
    ] {
        let ks = kinds(src);
        let indent_count = ks.iter().filter(|k| matches!(k, TokenKind::Indent)).count();
        let dedent_count = ks.iter().filter(|k| matches!(k, TokenKind::Dedent)).count();
        assert_eq!(indent_count, 1, "expected 1 Indent for {src:?}, got: {ks:?}");
        assert_eq!(dedent_count, 1, "expected 1 Dedent for {src:?}, got: {ks:?}");
        parse(src).unwrap_or_else(|e| panic!("expected {src:?} to parse cleanly, got: {e:#?}"));
    }
}

#[test]
fn deep_syn_14_comment_only_lines_and_top_level_multiline_comments() {
    // Comment-only lines (including indented, trailing //, multiline, EOF) emit no INDENT/DEDENT.
    for src in [
        "fn f():\n  /* note */\n  x = 1\n",
        "fn f():\n  x = 1\n    /* indented comment */\n  y = 2\n",
        "fn f():\n  x = 1\n  /* c */ // trailing\n  y = 2\n",
        "fn f():\n  /* line1\n     line2 */\n  x = 1\n",
    ] {
        let ks = kinds(src);
        let indent_count = ks.iter().filter(|k| matches!(k, TokenKind::Indent)).count();
        let dedent_count = ks.iter().filter(|k| matches!(k, TokenKind::Dedent)).count();
        assert_eq!(indent_count, 1, "expected 1 Indent for {src:?}, got: {ks:?}");
        assert_eq!(dedent_count, 1, "expected 1 Dedent for {src:?}, got: {ks:?}");
        parse(src).unwrap_or_else(|e| panic!("expected {src:?} to parse cleanly, got: {e:#?}"));
    }

    // Comment-only file at EOF emits only Eof.
    assert_eq!(kinds("  /* note */"), vec![TokenKind::Eof]);

    // Top-level multiline block comment with trailing code emits no bogus Indent.
    let ml_toks = tokenize("/* line1\n line2 */ x = 1\n")
        .expect("top-level multiline block comment with trailing code must lex");
    assert!(
        ml_toks
            .iter()
            .all(|t| !matches!(t.kind, TokenKind::Indent | TokenKind::Dedent)),
        "unexpected Indent/Dedent tokens: {ml_toks:?}"
    );
    assert_eq!(ml_toks[0].kind, TokenKind::Ident("x".to_string()));
    assert_eq!(ml_toks[0].span.line, 2);
    assert_eq!(ml_toks[0].span.col, 11);
    parse("/* line1\n line2 */ x = 1\n").expect("top-level multiline comment must parse");

    // Dedented line starting with a block comment closes the indented block cleanly.
    let dedent_src = "fn f():\n  x = 1\n/* c */ y = 2\n";
    let dedent_ks = kinds(dedent_src);
    let dedent_pos = dedent_ks
        .iter()
        .position(|k| matches!(k, TokenKind::Dedent))
        .expect("expected Dedent before y");
    assert_eq!(dedent_ks.get(dedent_pos + 1), Some(&TokenKind::Ident("y".to_string())));
    parse(dedent_src).expect("dedented block-comment line must parse");
}
