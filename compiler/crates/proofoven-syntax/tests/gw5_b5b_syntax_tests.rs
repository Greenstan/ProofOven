//! Regression tests for Spec 17 Batch 5B syntax fixes (`B5B-B` / `FAM-35`):
//! - `DS:EXT-GW5-136`: `\x` hex escape before multibyte UTF-8 must error cleanly, never panic.
//! - `DS:EXT-GW5-164` & `Q3.8:EXT-GW5-25`: recursion depth guard (`E_SYN_NESTING_LIMIT`).
//! - `DS:EXT-GW5-208`: qualified enum constructor patterns with payloads (`E.A(x, y)`, `Mod.E.A(x, y)`).
//! - `Kimi:RT-5-7`: `output -1` parses as `Stmt::Output(Expr::Unary { op: Neg, expr: 1 })`.
//! - `Q3.8:EXT-GW5-21`: malformed protocol headers rejected cleanly.
//! - `Q3.8:EXT-GW5-26`: bare `leak`, empty `state:`, and empty `phase ""` rejected cleanly.

use proofoven_syntax::ast::{Expr, Pattern, ProtoStmt, Stmt, TopDecl, UnaryOp};
use proofoven_syntax::lexer::tokenize;
use proofoven_syntax::{parse, parse_expr, ParseError, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("expected parse OK for:\n{src}\ngot: {e:#?}"))
}

fn parse_err(src: &str) -> Vec<ParseError> {
    parse(src)
        .err()
        .unwrap_or_else(|| panic!("expected parse error for:\n{src}"))
}

// ------------------------------------------------------------------
// DS:EXT-GW5-136: `\x` hex escape before multibyte UTF-8
// ------------------------------------------------------------------

#[test]
fn ext_gw5_136_hex_escape_before_multibyte_utf8_no_panic() {
    for src in [
        "level L1\nfn f() -> Str:\n  return \"\\x€a\"\n",
        "level L1\nfn f() -> Str:\n  return \"\\x4€\"\n",
        "level L1\nfn f() -> Str:\n  return \"\\xé\"\n",
        "level L1\nfn f() -> Str:\n  return \"\\x😀\"\n",
        "level L1\nfn f() -> Str:\n  return \"\\x\"\n",
        "level L1\nfn f() -> Str:\n  return \"\\x4\"\n",
    ] {
        let errs = tokenize(src).expect_err("expected lex error for malformed \\x escape");
        assert!(
            errs.iter()
                .any(|e| e.code == "E_SYN_UNEXPECTED_TOKEN" && e.message.contains("\\x")),
            "unexpected errors for {src:?}: {errs:#?}"
        );
    }

    // Valid hex escape followed by multibyte UTF-8 still lexes cleanly.
    let ok = tokenize("level L1\nfn f() -> Str:\n  return \"\\x41€\"\n")
        .expect("valid \\x41 before UTF-8 must lex cleanly");
    assert!(!ok.is_empty());
}

// ------------------------------------------------------------------
// DS:EXT-GW5-164 & Q3.8:EXT-GW5-25: recursion depth guard
// ------------------------------------------------------------------

#[test]
fn ext_gw5_164_q38_25_deep_nested_parens_returns_nesting_limit() {
    let depth = 10_000;
    let opens = "(".repeat(depth);
    let closes = ")".repeat(depth);
    let src = format!("level L1\nfn f() -> Int:\n  return {opens}1{closes}\n");

    let errs = parse_err(&src);
    assert!(
        errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT, got: {errs:#?}"
    );
    assert_eq!(
        errs.len(),
        1,
        "expected a single clean nesting-limit diagnostic, got: {errs:#?}"
    );

    let expr_src = format!("{opens}1{closes}");
    let expr_errs = parse_expr(&expr_src).expect_err("deep parse_expr must fail cleanly");
    assert!(
        expr_errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT in parse_expr, got: {expr_errs:#?}"
    );
}

#[test]
fn ext_gw5_164_deep_nested_unary_types_patterns_and_blocks_guarded() {
    // Deep unary negation
    let unary_src = format!("level L1\nfn f() -> Int:\n  return {}1\n", "-".repeat(400));
    let unary_errs = parse_err(&unary_src);
    assert!(
        unary_errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for unary chain, got: {unary_errs:#?}"
    );

    // Deep nested parenthesized types
    let ty_src = format!(
        "level L1\nfn f(x: {}Int{}) -> Int:\n  return 0\n",
        "(".repeat(400),
        ")".repeat(400)
    );
    let ty_errs = parse_err(&ty_src);
    assert!(
        ty_errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for nested types, got: {ty_errs:#?}"
    );

    // Deep nested constructor patterns
    let pat_src = format!(
        "level L1\nfn f(x: Int) -> Int:\n  match x:\n    {}a{} => 0\n",
        "C(".repeat(400),
        ")".repeat(400)
    );
    let pat_errs = parse_err(&pat_src);
    assert!(
        pat_errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for nested patterns, got: {pat_errs:#?}"
    );

    // Deep nested if blocks
    let mut blk_src = String::from("level L1\nfn f(x: Bool) -> Int:\n");
    for i in 0..300 {
        blk_src.push_str(&"  ".repeat(i + 1));
        blk_src.push_str("if x:\n");
    }
    blk_src.push_str(&"  ".repeat(301));
    blk_src.push_str("return 1\n");
    let blk_errs = parse_err(&blk_src);
    assert!(
        blk_errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for nested blocks, got: {blk_errs:#?}"
    );

    // Moderate nesting continues to parse cleanly.
    let ok_src = format!(
        "level L1\nfn f() -> Int:\n  return {}1{}\n",
        "(".repeat(32),
        ")".repeat(32)
    );
    parse_ok(&ok_src);
}

// ------------------------------------------------------------------
// DS:EXT-GW5-208: qualified enum constructor patterns with payloads
// ------------------------------------------------------------------

#[test]
fn ext_gw5_208_qualified_enum_constructor_patterns() {
    let src = r#"
level L1
enum E:
  A(Int, Int)
  B
fn unpack(e: E) -> Int:
  match e:
    E.A(x, y) => x + y
    Mod.E.A(a, b) => a + b
    E.B => 0
    _ => -1
"#;
    let sf = parse_ok(src);
    let TopDecl::Fn { body, .. } = &sf.items[2].node else {
        panic!("expected fn unpack");
    };
    let Stmt::Match { arms, .. } = &body[0].node else {
        panic!("expected match stmt");
    };
    assert_eq!(arms.len(), 4);
    assert!(matches!(
        &arms[0].0,
        Pattern::Constructor { name, args }
            if name == "E.A" && args.len() == 2
    ));
    assert!(matches!(
        &arms[1].0,
        Pattern::Constructor { name, args }
            if name == "Mod.E.A" && args.len() == 2
    ));
    assert!(matches!(
        &arms[2].0,
        Pattern::Field { base, field }
            if base == "E" && field == "B"
    ));
    assert!(matches!(&arms[3].0, Pattern::Wildcard));

    // Nested qualified constructor pattern and trailing dot error
    let nested = r#"
level L1
fn f(e: E) -> Int:
  match e:
    Mod.E.A(E.A(x, _), y) => x + y
    _ => 0
"#;
    let sf_nested = parse_ok(nested);
    let TopDecl::Fn { body, .. } = &sf_nested.items[1].node else {
        panic!("expected fn f");
    };
    let Stmt::Match { arms, .. } = &body[0].node else {
        panic!("expected match stmt");
    };
    assert!(matches!(
        &arms[0].0,
        Pattern::Constructor { name, args }
            if name == "Mod.E.A"
                && matches!(&args[0], Pattern::Constructor { name: inner, .. } if inner == "E.A")
    ));

    parse_err("level L1\nfn bad(e: E) -> Int:\n  match e:\n    E. => 0\n");
}

// ------------------------------------------------------------------
// Kimi:RT-5-7: `output -1` inside protocol bodies
// ------------------------------------------------------------------

#[test]
fn kimi_rt_5_7_protocol_output_unary_minus() {
    let src = r#"
level L1
protocol P:
  round 1:
    A:
      output -1
"#;
    let sf = parse_ok(src);
    let TopDecl::Protocol { body, .. } = &sf.items[1].node else {
        panic!("expected protocol P");
    };
    let ProtoStmt::ManualRound { body: rbody, .. } = &body[0].node else {
        panic!("expected round 1");
    };
    let ProtoStmt::PartyBlock { body: pbody, .. } = &rbody[0].node else {
        panic!("expected party block A");
    };
    match &pbody[0].node {
        Stmt::Output(expr) => match &expr.node {
            Expr::Unary { op, expr: inner } => {
                assert_eq!(*op, UnaryOp::Neg);
                assert!(matches!(inner.node, Expr::Int(1)));
            }
            other => panic!("expected Expr::Unary Neg, got {other:?}"),
        },
        other => panic!("expected Stmt::Output, got {other:?}"),
    }

    // Also verify `output -x`, `output - 1` inside protocol, and `output [1, 2]`.
    for valid in [
        "level L1\nprotocol P:\n  round 1:\n    A:\n      x = 2\n      output -x\n",
        "level L1\nprotocol P:\n  round 1:\n    A:\n      output - 1\n",
        "level L1\nprotocol P:\n  round 1:\n    A:\n      output [1, 2]\n",
        "level L1\nprotocol P:\n  round 1:\n    A:\n      output = 1\n",
        "level L1\nfn f(output: Int) -> Int:\n  output - 1\n  return output\n",
    ] {
        parse_ok(valid);
    }
}

// ------------------------------------------------------------------
// Q3.8:EXT-GW5-21: malformed protocol headers rejected
// ------------------------------------------------------------------

#[test]
fn q38_ext_gw5_21_malformed_protocol_headers_rejected() {
    for src in [
        "level L1\nprotocol P:\n  phase init round 1:\n    A: x = 1\n",
        "level L1\nprotocol P:\n  phase init setup:\n    A: x = 1\n",
        "level L1\nprotocol P:\n  phase 123:\n    round 1:\n      A: x = 1\n",
        "level L1\nprotocol P:\n  phase:\n    round 1:\n      A: x = 1\n",
        "level L1\nprotocol P:\n  round one:\n    A: x = 1\n",
        "level L1\nprotocol P:\n  round:\n    A: x = 1\n",
        "level L1\nprotocol P:\n  round 1 2:\n    A: x = 1\n",
        "level L1\nprotocol P:\n  party:\n    x = 1\n",
        "level L1\nprotocol P:\n  hello world\n",
        "level L1\nprotocol P:\n  parties: A, B extra\n  round 1:\n    A: output 1\n",
        "level L1\nprotocol P extra_header:\n  round 1:\n    A: output 1\n",
    ] {
        let errs = parse_err(src);
        assert!(
            !errs.is_empty(),
            "expected syntax error for malformed protocol header:\n{src}"
        );
    }

    // Valid protocol headers and contextual variable names continue to parse.
    for valid in [
        "level L1\nprotocol P:\n  phase init:\n    round 1:\n      A: x = 1\n      A -> B: x\n",
        "level L1\nprotocol P:\n  phase \"handshake\":\n    round 1:\n      A: x = 1\n      A -> B: x\n",
        "level L1\nprotocol P:\n  parties: A, B\n  round 1:\n    A: output 1\n",
        "level L1\nprotocol P:\n  round 1:\n    party A:\n      output 1\n",
    ] {
        parse_ok(valid);
    }
}

// ------------------------------------------------------------------
// Q3.8:EXT-GW5-26: bare `leak`, empty `state:`, empty `phase ""`
// ------------------------------------------------------------------

#[test]
fn q38_ext_gw5_26_bare_leak_empty_state_and_empty_phase_rejected() {
    let leak_errs = parse_err("level L1\nprotocol P:\n  round 1:\n    A:\n      leak\n");
    assert!(
        leak_errs.iter().any(|e| e.message.contains("`leak`")),
        "expected leak error, got: {leak_errs:#?}"
    );

    let leak_inline_errs = parse_err("level L1\nprotocol P: round 1: A: leak\n");
    assert!(
        leak_inline_errs.iter().any(|e| e.message.contains("`leak`")),
        "expected inline leak error, got: {leak_inline_errs:#?}"
    );

    for state_src in [
        "level L1\nprotocol P:\n  state:\n  round 1:\n    A: x = 1\n",
        "level L1\nprotocol P: state: round 1: A: x = 1\n",
        "level L1\nprotocol P:\n  state:\n",
        "level L1\nfunctionality F:\n  parties: A\n  state:\n  on input(A, Go(x)):\n    output x\n",
    ] {
        let errs = parse_err(state_src);
        assert!(
            !errs.is_empty(),
            "expected error for empty/malformed state block:\n{state_src}"
        );
    }

    for phase_src in [
        "level L1\nprotocol P:\n  phase \"\":\n    round 1:\n      A: x = 1\n",
        "level L1\nprotocol P:\n  phase \"   \":\n    round 1:\n      A: x = 1\n",
    ] {
        let errs = parse_err(phase_src);
        assert!(
            errs.iter().any(|e| e.message.contains("cannot be empty")),
            "expected empty phase name error for:\n{phase_src}\ngot: {errs:#?}"
        );
    }

    // Valid non-empty `state:`, `leak(...)`, and `phase "init":` still parse cleanly.
    parse_ok(
        "level L1\nfunctionality F:\n  parties: A\n  state: count = 0\n  on input(A, Go(x)):\n    leak(size = |x|)\n    output x\n",
    );
    parse_ok(
        "level L1\nprotocol P:\n  state: n = 0\n  phase \"init\":\n    round 1:\n      A: output n\n",
    );
}
