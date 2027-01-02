#![cfg(test)]

//! Regression tests for Spec 17 Wave W6-A3 (`proofoven-syntax` decl parser):
//! - `R2-CMP-02`: stray `}` recovery in indented `struct`, `enum`, `state:` (protocol,
//!   functionality, zk_tx), and `scenario expect:` blocks (including when nested inside `{}`).
//! - `DEEP-SYN-05`: duplicate `claim:` / `threat:` / `bound:` / `requires` / `assuming`
//!   headers rejected in `theorem` and `lemma`.
//! - `Q3.8:EXT-GW5-21` & `Q3.8:EXT-GW5-26`: malformed protocol headers, empty `parties:`,
//!   empty `threat:`, bare `leak`, empty `state:`, empty `phase ""`, and stray bare idents.
//! - `R2-SEC-06`: nesting depth cap (`E_SYN_NESTING_LIMIT`) on nested `module`, `proof case`,
//!   and `protocol phase` declarations.

use std::sync::mpsc;
use std::time::Duration;

use proofoven_syntax::{parse, ParseError, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("expected parse OK for:\n{src}\ngot: {e:#?}"))
}

fn parse_err(src: &str) -> Vec<ParseError> {
    parse(src)
        .err()
        .unwrap_or_else(|| panic!("expected parse error for:\n{src}"))
}

fn parse_err_bounded(src: &str) -> Vec<ParseError> {
    let owned = src.to_string();
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(parse(&owned));
    });
    match rx.recv_timeout(Duration::from_secs(2)) {
        Ok(Err(errs)) => errs,
        Ok(Ok(_)) => panic!("expected parse error (not Ok) for:\n{src}"),
        Err(_) => panic!("parser hung (possible infinite loop) on:\n{src}"),
    }
}

// ------------------------------------------------------------------
// R2-CMP-02: stray `}` recovery (no infinite loop / unbounded growth)
// ------------------------------------------------------------------

#[test]
fn r2_cmp_02_stray_rbrace_in_indented_decls_terminates_with_error() {
    let cases = [
        // The 4 reported R2-CMP-02 sites:
        "struct P:\n  y: I}\n",
        "enum E:\n  A}\n",
        "protocol P:\n  parties: A, B\n  state:\n    x = 1}\n",
        "functionality F:\n  parties: A, B\n  state:\n    x = 1}\n",
        // Leading stray `}` inside indented blocks:
        "struct P:\n  }\n",
        "enum E:\n  }\n",
        "protocol P:\n  parties: A, B\n  state:\n    }\n",
        "functionality F:\n  parties: A, B\n  state:\n    }\n",
        // Sibling indented `state:` and `expect:` sites:
        "zk_tx T:\n  state:\n    x = 1}\n",
        "scenario \"s\" for P:\n  expect:\n    }\n",
        // Nested inside a braced `module { ... }` (`in_braced_block == true`):
        "module M {\n  struct P:\n    y: I}\n}\n",
        "module M {\n  enum E:\n    A}\n}\n",
        "module M {\n  protocol P:\n    parties: A, B\n    state:\n      x = 1}\n}\n",
        "module M {\n  functionality F:\n    parties: A, B\n    state:\n      x = 1}\n}\n",
        // Stray `}` followed by valid field still terminates cleanly:
        "struct P:\n  y: Int}\n  z: Bool\n",
    ];
    for src in cases {
        let errs = parse_err_bounded(src);
        assert!(!errs.is_empty(), "expected parse error for:\n{src}");
    }

    // Valid indented structs/enums inside an indented module and braced module syntax still parse cleanly.
    parse_ok(
        "module M:\n  struct P:\n    x: Int\n    y: Bool\n  enum E:\n    A\n    B(Int)\n",
    );
    parse_ok(
        "module M {\n  struct P { x: Int, y: Bool }\n  enum E { A, B(Int) }\n}\n",
    );
}

// ------------------------------------------------------------------
// DEEP-SYN-05: duplicate theorem / lemma headers rejected
// ------------------------------------------------------------------

#[test]
fn deep_syn_05_duplicate_theorem_and_lemma_headers_rejected() {
    let cases = [
        (
            "claim",
            "level L3\ntheorem T\n  claim: G0 === G1\n  claim: G2 === G3\n",
        ),
        (
            "threat",
            "level L3\ntheorem T\n  threat: PPT\n  threat: QPT\n  claim: G0 === G1\n",
        ),
        (
            "bound",
            "level L3\ntheorem T\n  claim: G0 === G1\n  bound: 0\n  bound: 1\n",
        ),
        (
            "requires",
            "level L3\ntheorem T\n  requires a\n  requires b\n  claim: G0 === G1\n",
        ),
        (
            "assuming",
            "level L3\ntheorem T\n  assuming DDH(G)\n  assuming CDH(G)\n  claim: G0 === G1\n",
        ),
        (
            "claim",
            "level L3\nlemma L\n  claim: G0 === G1\n  claim: G1 === G2\n",
        ),
    ];
    for (hdr, src) in cases {
        let errs = parse_err(src);
        assert!(
            errs.iter()
                .any(|e| e.message.contains("duplicate") && e.message.contains(hdr)),
            "expected duplicate `{hdr}` error for:\n{src}\ngot: {errs:#?}"
        );
    }

    // Valid theorem with each header once (and comma-separated lists) parses cleanly.
    parse_ok(
        "level L3\ntheorem T\n  requires a, b\n  assuming DDH(G), CDH(G)\n  threat: PPT\n  claim: G0 === G1\n  bound: Adv(DDH(G))\nproof:\n  G0 ~> G1 by eq\n",
    );
}

// ------------------------------------------------------------------
// Q3.8:EXT-GW5-21 & Q3.8:EXT-GW5-26: protocol header & body checks
// ------------------------------------------------------------------

#[test]
fn ext_gw5_21_and_26_malformed_protocol_headers_and_empty_constructs_rejected() {
    let cases = [
        ("expected", "level L1\nprotocol P:\n  phase init round 1:\n    A: x = 1\n"),
        ("expected", "level L1\nprotocol P:\n  phase init round 1:\n    round 1:\n      A: x = 1\n"),
        ("round", "level L1\nprotocol P:\n  round one:\n    A: x = 1\n"),
        ("round", "level L1\nprotocol P:\n  round -1:\n    A: x = 1\n"),
        ("round", "level L1\nprotocol P:\n  round 1.5:\n    A: x = 1\n"),
        ("out of range", "level L1\nprotocol P:\n  round 999999999999999999999999999999:\n    A: x = 1\n"),
        ("party", "level L1\nprotocol P:\n  party:\n    x = 1\n"),
        ("parties", "level L1\nprotocol P:\n  parties:\n  round 1:\n    A: x = 1\n"),
        ("parties", "level L1\nprotocol P\n  parties:\n:\n  round 1:\n    A: x = 1\n"),
        ("parties", "level L1\nprotocol P:\n  parties: []\n  round 1:\n    A: x = 1\n"),
        ("parties", "level L1\nfunctionality F:\n  parties:\n  on input(A, Go(x)):\n    output x\n"),
        ("leak", "level L1\nprotocol P:\n  round 1:\n    A:\n      leak\n"),
        ("state", "level L1\nprotocol P:\n  state:\n  round 1:\n    A: x = 1\n"),
        ("cannot be empty", "level L1\nprotocol P:\n  phase \"\":\n    round 1:\n      A: x = 1\n"),
        ("threat", "level L1\nprotocol P:\n  threat:\n  round 1:\n    A: x = 1\n"),
        ("threat", "level L1\nprotocol P\n  parties: A, B\n  threat:\n:\n  round 1:\n    A: x = 1\n"),
        ("bare identifier", "level L1\nprotocol P:\n  hello\n  round 1:\n    A: x = 1\n"),
        ("phase", "level L1\nprotocol P:\n  phase\n  round 1:\n    A: x = 1\n"),
        ("expected", "level L1\nprotocol P\n  parties: A, B\n  stray_text\n  threat: PPT\n:\n  round 1:\n    A: x = 1\n"),
    ];
    for (needle, src) in cases {
        let errs = parse_err(src);
        assert!(
            errs.iter()
                .any(|e| e.message.to_ascii_lowercase().contains(&needle.to_ascii_lowercase())),
            "expected error containing `{needle}` for:\n{src}\ngot: {errs:#?}"
        );
    }

    // Valid protocols continue to parse cleanly.
    parse_ok(
        "level L1\nprotocol P\n  parties: [Client, Server]\n  threat: malicious (PPT) in ROM(H)\n:\n  state: count = 0\n  phase \"init\":\n    round 1:\n      Client:\n        leak(n = count)\n        output count\n      Client -> Server: count\n",
    );
    parse_ok(
        "level L1\nprotocol P:\n  parties: A, B\n  phase init:\n    round r in 1..=3:\n      party A:\n        output r\n",
    );
}

// ------------------------------------------------------------------
// R2-SEC-06: nesting depth cap on declarations
// ------------------------------------------------------------------

#[test]
fn r2_sec_06_deeply_nested_decls_return_nesting_limit() {
    // Deeply nested indented `module` declarations.
    let mut mod_indent = String::from("level L1\n");
    for i in 0..300 {
        mod_indent.push_str(&"  ".repeat(i));
        mod_indent.push_str("module M:\n");
    }
    mod_indent.push_str(&"  ".repeat(300));
    mod_indent.push_str("const x = 1\n");
    let errs = parse_err(&mod_indent);
    assert!(
        errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for nested indented modules, got: {errs:#?}"
    );
    assert_eq!(errs.len(), 1, "expected single nesting error: {errs:#?}");

    // Deeply nested braced `module` declarations.
    let mut mod_braced = String::from("level L1\n");
    for _ in 0..300 {
        mod_braced.push_str("module M { ");
    }
    mod_braced.push_str("const x = 1");
    for _ in 0..300 {
        mod_braced.push_str(" }");
    }
    let errs = parse_err(&mod_braced);
    assert!(
        errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for nested braced modules, got: {errs:#?}"
    );
    assert_eq!(errs.len(), 1, "expected single nesting error: {errs:#?}");

    // Deeply nested `case honest:` proof blocks.
    let mut proof_src = String::from("level L3\ntheorem T\n  claim: G0 === G1\nproof:\n");
    for i in 0..300 {
        proof_src.push_str(&"  ".repeat(i + 1));
        proof_src.push_str("case honest:\n");
    }
    proof_src.push_str(&"  ".repeat(301));
    proof_src.push_str("G0 ~> G1 by eq\n");
    let errs = parse_err(&proof_src);
    assert!(
        errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for nested proof cases, got: {errs:#?}"
    );
    assert_eq!(errs.len(), 1, "expected single nesting error: {errs:#?}");

    // Deeply nested `phase p:` inside a protocol.
    let mut proto_src = String::from("level L1\nprotocol P:\n");
    for i in 0..300 {
        proto_src.push_str(&"  ".repeat(i + 1));
        proto_src.push_str("phase p:\n");
    }
    proto_src.push_str(&"  ".repeat(301));
    proto_src.push_str("round 1:\n");
    proto_src.push_str(&"  ".repeat(302));
    proto_src.push_str("A: output 1\n");
    let errs = parse_err(&proto_src);
    assert!(
        errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for nested protocol phases, got: {errs:#?}"
    );
    assert_eq!(errs.len(), 1, "expected single nesting error: {errs:#?}");

    // Moderate module nesting still parses cleanly.
    let mut ok_mod = String::from("level L1\n");
    for i in 0..16 {
        ok_mod.push_str(&"  ".repeat(i));
        ok_mod.push_str("module M:\n");
    }
    ok_mod.push_str(&"  ".repeat(16));
    ok_mod.push_str("const x = 1\n");
    parse_ok(&ok_mod);
}

#[test]
fn multidimensional_array_type_folds_outer_to_inner() {
    let src = "fn f(rks: Byte[11][4][4]) -> Byte[4][4]:\n  return rks[0]\n";
    let ast = parse_ok(src);
    let proofoven_syntax::TopDecl::Fn { params, ret, .. } = &ast.items[0].node else {
        panic!("expected fn");
    };
    let outer = params[0].ty.as_ref().expect("param type");
    match outer {
        proofoven_syntax::TypeExpr::Array { elem, len: Some(n11) } => {
            assert!(matches!(n11.node, proofoven_syntax::Expr::Int(11)));
            match elem.as_ref() {
                proofoven_syntax::TypeExpr::Array { elem: inner, len: Some(n4a) } => {
                    assert!(matches!(n4a.node, proofoven_syntax::Expr::Int(4)));
                    assert!(matches!(
                        inner.as_ref(),
                        proofoven_syntax::TypeExpr::Array { len: Some(n4b), .. }
                            if matches!(n4b.node, proofoven_syntax::Expr::Int(4))
                    ));
                }
                other => panic!("expected inner array, got {other:?}"),
            }
        }
        other => panic!("expected outer array, got {other:?}"),
    }
    assert!(matches!(
        ret,
        Some(proofoven_syntax::TypeExpr::Array { len: Some(n), .. })
            if matches!(n.node, proofoven_syntax::Expr::Int(4))
    ));
}
