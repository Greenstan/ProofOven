use proofoven_syntax::ast::{Expr, Level, Pattern, Stmt, TopDecl};
use proofoven_syntax::lexer::tokenize;
use proofoven_syntax::parse;

// ---------------------------------------------------------------------------
// SYN-01: Statement Separators
// ---------------------------------------------------------------------------

#[test]
fn syn01_rejects_missing_statement_separators() {
    let cases = [
        ("a = 1 b = 2", "identifier"),
        ("retur 42", "integer literal"),
        ("g() h()", "identifier"),
        ("fnn foo(x) = x", "identifier"),
        ("fn f():\n  a = 1 b = 2\n  return b\n", "identifier"),
        ("fn f(): a = 1 b = 2; return b\n", "identifier"),
        ("fn f() { a = 1 b = 2 }\n", "identifier"),
        ("protocol P:\n  L: a <-$ Z_q A = g^a\n", "identifier"),
    ];

    for (src, expected_found) in cases {
        let errs = parse(src)
            .expect_err(&format!("expected SYN-01 parse error for:\n{src}"));
        assert!(
            errs.iter().any(|e| {
                e.code == "E_SYN_UNEXPECTED_TOKEN"
                    && e.message.contains("expected newline or ';' after statement")
                    && e.message.contains(expected_found)
            }),
            "unexpected diagnostics for `{src}`: {errs:#?}"
        );
    }
}

#[test]
fn syn01_accepts_valid_separators_and_single_line_blocks() {
    let valid_sources = [
        "a = 1; b = 2\n",
        "protocol P:\n  L: a <-$ Z_q; A = g^a\n",
        "fn f(c):\n  if c: return 1\n  return 0\n",
        "fn f(c):\n  if c: return 1 else: return 2\n",
        "fn f():\n  x = 0\n  for i in 0..4: x = x + 1\n  return x\n",
        "fn f() {\n  a = 1\n  b = 2\n  return a + b\n}\n",
        "fn f() { a = 1; b = 2; return a + b }\n",
        "fn f(c):\n  if c:\n    a = 1\n  b = 2\n  return b\n",
    ];

    for src in valid_sources {
        parse(src).unwrap_or_else(|errs| {
            panic!("expected valid source to parse cleanly:\n{src}\ngot: {errs:#?}")
        });
    }
}

// ---------------------------------------------------------------------------
// SYN-02: Assignment Targets
// ---------------------------------------------------------------------------

#[test]
fn syn02_rejects_invalid_assignment_targets() {
    let cases = [
        ("1 = 2", 0usize, 1usize),
        ("\"a\" = 3", 0, 3),
        ("g(x) = 1", 0, 4),
        ("(a + b) = 3", 1, 6),
        ("a + b = 3", 0, 5),
        ("g()[0] = 1", 0, 6),
        ("1.f = 2", 0, 3),
        ("() = 1", 0, 2),
        ("(a, 1) = t", 0, 6),
        ("1 <-$ Z_q", 0, 1),
        ("g(x) <- recv(P)", 0, 4),
        ("1 += 2", 0, 1),
        ("g(x) xor= 0xff", 0, 4),
        ("(a, b) += 1", 0, 6),
        ("1: Int = 2", 0, 1),
    ];

    for (src, expected_start, expected_end) in cases {
        let errs = parse(src)
            .expect_err(&format!("expected E_SYN_INVALID_ASSIGN_TARGET for `{src}`"));
        let err = errs
            .iter()
            .find(|e| e.code == "E_SYN_INVALID_ASSIGN_TARGET")
            .unwrap_or_else(|| {
                panic!("expected E_SYN_INVALID_ASSIGN_TARGET for `{src}`, got: {errs:#?}")
            });
        assert_eq!(err.span.line, 1, "wrong line for `{src}`: {err:?}");
        assert!(
            err.span.start <= expected_start && err.span.end >= expected_end,
            "expected span covering {expected_start}..{expected_end} for `{src}`, got {:?}",
            err.span
        );
    }
}

#[test]
fn syn02_accepts_valid_assignment_targets() {
    let src = r#"
x = 1
_ = 2
(a, b) = t
(c, (d, e)) = nested
a[0] = 1
a[0][1] = 2
s.f = 2
s.f[0] = 3
a[0].f = 4
x += 1
a[0] xor= 0xff
s.f &= 0x0f
r <-$ Z_q
(u, v) <- recv(Alice)
z: Int = 42
"#;
    let sf = parse(src).expect("valid assignment targets must parse cleanly");
    assert_eq!(sf.items.len(), 15);
}

// ---------------------------------------------------------------------------
// SYN-03: Numeric & Fixed-Width Bit Literals
// ---------------------------------------------------------------------------

#[test]
fn syn03_rejects_malformed_numeric_and_bit_literals() {
    let cases = [
        // Invalid digits right after base prefix
        "x = 0b12",
        "x = 0b2",
        "x = 0x1g",
        "x = 0x",
        "x = 0b",
        "x = 0o8",
        "x = 0o",
        // Trailing underscore
        "x = 123_",
        "x = 0xff_",
        "x = 0b10_",
        "x = 0o77_",
        "x = 1.5_",
        "x = 1e5_",
        // Width suffix overflow & zero width
        "x = 0x1ff:8",
        "x = 0x1_ff:8",
        "x = 0xff:8_",
        "x = 256:8",
        "x = 0x1234:12",
        "x = 0x1234:0",
        "x = 0:0",
        "x = 0b100:2",
        "x = 0x2:1",
        // > u128 overflow without panicking
        "x = 0x100000000000000000000000000000000:128",
        "x = 340282366920938463463374607431768211456:128",
        // Misspelled Hex"..."
        "x = Hex\"ff\"",
        "x = HeX\"00\"",
    ];

    for src in cases {
        let errs = parse(src)
            .expect_err(&format!("expected E_SYN_INVALID_LITERAL for `{src}`"));
        assert!(
            errs.iter().any(|e| e.code == "E_SYN_INVALID_LITERAL"),
            "expected E_SYN_INVALID_LITERAL for `{src}`, got: {errs:#?}"
        );
    }

    // Specifically verify `0b12` is rejected at lex time (not split into `0b1` + `2`).
    let lex_errs = tokenize("0b12").expect_err("0b12 must fail tokenization");
    assert_eq!(lex_errs[0].code, "E_SYN_INVALID_LITERAL");
    assert_eq!(lex_errs[0].span.start, 0);
    assert_eq!(lex_errs[0].span.end, 4);

    // Specifically verify `Hex"ff"` advises `hex"ff"` and `Hex("ff")`.
    let hex_errs = tokenize("Hex\"ff\"").expect_err("Hex\"ff\" must fail tokenization");
    assert_eq!(hex_errs[0].code, "E_SYN_INVALID_LITERAL");
    let hint = hex_errs[0].hint.as_deref().unwrap_or("");
    assert!(
        hint.contains("hex\"ff\"") && hint.contains("Hex(\"ff\")"),
        "expected hint advising hex\"ff\" and Hex(\"ff\"), got: {hint:?}"
    );
}

#[test]
fn syn03_accepts_valid_numeric_and_bit_literals() {
    let src = r#"
a = 0xff:8
b = 0x00:8
c = 255:8
d = 0:8
e = 0x00:256
f = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF:128
g = 0b10110:5
h = hex"deadbeef"
i = HEX"DEADBEEF"
j = Hex("deadbeef")
k = 1_000
l = 0x0000_0001
m = { 1: 2, 0x03: 0x04 }
"#;
    let sf = parse(src).expect("valid literals must parse cleanly");
    assert_eq!(sf.items.len(), 13);

    // Verify `255:8` parses as Expr::Bits { raw: "255", width: Some(8) }
    match &sf.items[2].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => match &value.node {
            Expr::Bits { raw, width } => {
                assert_eq!(raw, "255");
                assert_eq!(*width, Some(8));
            }
            other => panic!("expected Expr::Bits for 255:8, got {other:?}"),
        },
        other => panic!("expected Assign, got {other:?}"),
    }

    // Verify `Hex("deadbeef")` parses as an ordinary function call
    match &sf.items[9].node {
        TopDecl::Stmt(Stmt::Assign { value, .. }) => match &value.node {
            Expr::Call { callee, args, .. } => {
                assert_eq!(callee.node, Expr::Ident("Hex".to_string()));
                assert_eq!(args.len(), 1);
            }
            other => panic!("expected Call for Hex(\"deadbeef\"), got {other:?}"),
        },
        other => panic!("expected Assign, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// DCL-17 (Parser side): `level` declaration strictness
// ---------------------------------------------------------------------------

#[test]
fn dcl17_rejects_invalid_level_and_preserves_level_identifier() {
    let errs = parse("level L4\n").expect_err("level L4 must fail with invalid level error");
    assert_eq!(errs.len(), 1, "expected single clean error, got: {errs:#?}");
    assert_eq!(errs[0].code, "E_SYN_UNEXPECTED_TOKEN");
    assert!(
        errs[0].message.contains("invalid level 'L4'"),
        "expected invalid level 'L4' error, got: {:?}",
        errs[0]
    );

    let errs_eof = parse("level L99").expect_err("level L99 at EOF must fail");
    assert!(errs_eof[0].message.contains("invalid level 'L99'"));

    let errs_mod = parse("module M:\n  level L4\n").expect_err("module-scoped level L4 must fail");
    assert!(errs_mod[0].message.contains("invalid level 'L4'"));

    // Valid levels L0..L3
    for (src, expected) in [
        ("level L0", Level::L0),
        ("level L1", Level::L1),
        ("level L2", Level::L2),
        ("level L3", Level::L3),
    ] {
        let sf = parse(src).unwrap_or_else(|e| panic!("expected `{src}` to parse, got {e:?}"));
        assert_eq!(sf.items.len(), 1);
        assert_eq!(sf.items[0].node, TopDecl::Level(expected));
    }

    // `level` still works as an ordinary identifier in assignments and calls
    let sf = parse("level = 3\nlevel(4)\n").expect("level identifier usage must still parse");
    assert_eq!(sf.items.len(), 2);
    match &sf.items[0].node {
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Ident(name),
            ..
        }) => assert_eq!(name, "level"),
        other => panic!("expected Assign to `level`, got {other:?}"),
    }
    match &sf.items[1].node {
        TopDecl::Stmt(Stmt::Expr(expr)) => match &expr.node {
            Expr::Call { callee, .. } => {
                assert_eq!(callee.node, Expr::Ident("level".to_string()));
            }
            other => panic!("expected Call to `level`, got {other:?}"),
        },
        other => panic!("expected Expr stmt calling `level`, got {other:?}"),
    }
}

#[test]
fn corpus_oven_files_parse_cleanly_under_wave2_strictness() {
    use std::path::{Path, PathBuf};

    fn collect_oven_files(dir: &Path, exclude_audit: bool, out: &mut Vec<PathBuf>) {
        if !dir.exists() {
            return;
        }
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                if exclude_audit
                    && matches!(
                        path.file_name().and_then(|n| n.to_str()),
                        Some("audit" | "must_fail" | "negative" | "invalid")
                    )
                {
                    continue;
                }
                collect_oven_files(&path, exclude_audit, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("oven") {
                out.push(path);
            }
        }
    }

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .expect("repo root");

    let mut files = Vec::new();
    collect_oven_files(&repo_root.join("tests"), true, &mut files);
    collect_oven_files(&repo_root.join("benchmarks"), false, &mut files);
    collect_oven_files(
        &repo_root.join("compiler/crates/proofoven-eval/stdlib"),
        false,
        &mut files,
    );
    files.sort();
    assert!(!files.is_empty(), "expected corpus .oven files");

    let mut failures = Vec::new();
    for path in &files {
        let src = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        if let Err(errs) = parse(&src) {
            let rel = path.strip_prefix(repo_root).unwrap_or(path);
            failures.push((rel.display().to_string(), errs));
        }
    }

    if !failures.is_empty() {
        let mut report = format!(
            "{} / {} corpus .oven files failed parsing:\n",
            failures.len(),
            files.len()
        );
        for (rel, errs) in &failures {
            report.push_str(&format!("\n--- {rel} ({} errors) ---\n", errs.len()));
            for e in errs.iter().take(5) {
                report.push_str(&format!(
                    "  [{}] line {}:{} — {}\n",
                    e.code, e.span.line, e.span.col, e.message
                ));
            }
        }
        panic!("{report}");
    }
}

