//! Focused regression tests for Spec 17 Wave W5-D syntax fixes
//! (`W6-J-01`, `W6-J-02`, `W6-J-05`, `W6-J-06`, `W6-J-07`, `W6-J-08`, `W6-J-09`,
//!  `W6-K-01`, `W6-K-02`, `W6-K-03`, `W6-K-06`, `W6-K-07`, `W6-K-09`, `W6-K-10`,
//!  `W6-K-13`, `W6-K-15`, `W6-K-17`).

use proofoven_syntax::ast::{ProtoStmt, Stmt, TopDecl, TypeExpr};
use proofoven_syntax::parse;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|e| panic!("expected parse OK for:\n{src}\ngot: {e:#?}"))
}

fn parse_err(src: &str) -> Vec<proofoven_syntax::ParseError> {
    parse(src)
        .err()
        .unwrap_or_else(|| panic!("expected parse error for:\n{src}"))
}

#[test]
fn w6_j_01_circuit_arrow_types_parse() {
    for src in [
        "level L1\nfn eval_sbox_circ(c: Circuit(Bits(8) -> Bits(8))) -> Int:\n  return 0\n",
        "level L1\nfn circuit_depth(g: Circuit(Bits(16) -> Bits(16))) -> Int:\n  return 1\n",
        "level L1\nfn gate_count(c: Circuit(Byte[4] -> Byte[4])) -> Int:\n  return 4\n",
    ] {
        let sf = parse_ok(src);
        let TopDecl::Fn { params, .. } = &sf.items[1].node else {
            panic!("expected fn decl");
        };
        assert!(matches!(params[0].ty, Some(TypeExpr::Circuit { .. })));
    }
    parse_err("level L1\nfn bad(c: Circuit(Bits(8))) -> Int:\n  return 0\n");
}

#[test]
fn w6_j_02_empty_import_group_rejected() {
    let errs = parse_err("level L1\nimport std.text.{}\n");
    assert!(
        errs.iter().any(|e| e.message.contains("empty import group")),
        "unexpected errors: {errs:#?}"
    );
}

#[test]
fn w6_j_05_k_13_empty_loop_rejected() {
    let errs = parse_err("level L1\nfn f():\n  loop:\n");
    assert!(
        errs.iter().any(|e| e.message.contains("cannot be empty")),
        "unexpected errors: {errs:#?}"
    );
    parse_ok("level L1\nfn f() -> Int:\n  loop:\n    break 1\n");
}

#[test]
fn w6_j_06_empty_indented_lambda_rejected() {
    let errs = parse_err("level L1\nfn f():\n  g = (x) =>:\n");
    assert!(
        errs.iter().any(|e| e.message.contains("lambda block body cannot be empty")),
        "unexpected errors: {errs:#?}"
    );
    parse_ok("level L1\nfn f():\n  g = (x) =>:\n    return x\n");
}

#[test]
fn w6_j_07_bare_realizes_rejected() {
    let errs_body = parse_err("level L3\nprotocol P:\n  realizes\n  parties: A, B\n");
    assert!(
        errs_body.iter().any(|e| e.message.contains("realizes")),
        "unexpected errors: {errs_body:#?}"
    );
    let errs_hdr = parse_err("level L3\nprotocol P\n  realizes\n  parties: A, B\n:\n  round 1:\n    A: output 1\n");
    assert!(
        errs_hdr.iter().any(|e| e.message.contains("realizes")),
        "unexpected errors: {errs_hdr:#?}"
    );
}

#[test]
fn w6_j_08_malformed_hop_arrows_rejected() {
    let e1 = parse_err("level L3\ntheorem th\n  claim: G0 === G1\nproof:\n  G0 ~> by eq\n");
    assert!(
        e1.iter().any(|e| e.message.contains("target game")),
        "unexpected errors: {e1:#?}"
    );
    let e2 = parse_err("level L3\ntheorem th2\n  claim: G0 === G1\nproof:\n  G0 ~> G1\n");
    assert!(
        e2.iter().any(|e| e.message.contains("by <strategy>")),
        "unexpected errors: {e2:#?}"
    );
    parse_ok("level L3\ntheorem ok_th\n  claim: G0 === G1\nproof:\n  G0 ~> G1 by eq\n");
}

#[test]
fn w6_j_09_fn_type_missing_return_rejected() {
    let errs = parse_err("level L1\nfn f(cb: Fn()) -> Int:\n  return 0\n");
    assert!(
        errs.iter().any(|e| e.message.contains("->")),
        "unexpected errors: {errs:#?}"
    );
    let sf = parse_ok("level L1\nfn f(cb: Fn(Int, Int) -> Int) -> Int:\n  return cb(1, 2)\n");
    let TopDecl::Fn { params, .. } = &sf.items[1].node else {
        panic!("expected fn decl");
    };
    assert!(matches!(params[0].ty, Some(TypeExpr::Fn { ref params, .. }) if params.len() == 2));
}

#[test]
fn w6_k_01_top_level_scheme_alias_parses() {
    let sf = parse_ok(
        "level L1\nscheme BaseSym:\n  fn id(x: Int) -> Int:\n    return x\nscheme SymAlias = BaseSym\n",
    );
    assert!(matches!(
        &sf.items[2].node,
        TopDecl::SchemeAlias { name, .. } if name == "SymAlias"
    ));
}

#[test]
fn w6_k_02_phase_ident_and_string_parse() {
    for src in [
        "level L1\nprotocol P:\n  phase init:\n    round 1:\n      A: x = 1\n      A -> B: x\n",
        "level L1\nprotocol P:\n  phase \"handshake\":\n    round 1:\n      A: x = 1\n      A -> B: x\n",
    ] {
        let sf = parse_ok(src);
        let TopDecl::Protocol { body, .. } = &sf.items[1].node else {
            panic!("expected protocol");
        };
        assert!(matches!(body[0].node, ProtoStmt::Phase { .. }));
    }
}

#[test]
fn w6_k_03_k_15_big_o_and_bigo_parse_and_empty_rejected() {
    for src in [
        "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: 1..8))\n",
        "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  bigo(f, vary = (n: 1..8))\n",
    ] {
        let sf = parse_ok(src);
        let TopDecl::Bench { body, .. } = &sf.items[2].node else {
            panic!("expected bench");
        };
        assert!(matches!(body[0].node, Stmt::BigO { .. }));
    }
    let errs = parse_err("level L1\nbench \"b\":\n  big_o()\n");
    assert!(
        errs.iter().any(|e| e.message.contains("requires a target")),
        "unexpected errors: {errs:#?}"
    );
}

#[test]
fn w6_k_06_empty_enum_rejected() {
    let errs = parse_err("level L1\nenum Empty:\n");
    assert!(
        errs.iter().any(|e| e.message.contains("at least one variant")),
        "unexpected errors: {errs:#?}"
    );
}

#[test]
fn w6_k_07_empty_algebra_colon_rejected() {
    let errs1 = parse_err("level L1\nalgebra H :\n");
    assert!(!errs1.is_empty());
    let errs2 = parse_err("level L1\nalgebra H :");
    assert!(!errs2.is_empty());
}

#[test]
fn w6_k_09_reduction_missing_for_rejected() {
    let errs = parse_err("level L2\nreduction BadRed(ch):\n  return ch\n");
    assert!(
        errs.iter().any(|e| e.message.contains("for <Assumption>")),
        "unexpected errors: {errs:#?}"
    );
}

#[test]
fn w6_k_10_bare_output_rejected() {
    let errs = parse_err("level L1\nprotocol P:\n  round 1:\n    A:\n      output\n");
    assert!(
        errs.iter().any(|e| e.message.contains("`output` statement requires a value expression")),
        "unexpected errors: {errs:#?}"
    );
}

#[test]
fn w6_k_17_empty_protocol_and_handler_bodies_rejected() {
    for src in [
        "level L1\nprotocol P:\n  round 1:\n",
        "level L1\nprotocol P:\n  round r in 1..=3:\n",
        "level L1\nprotocol P:\n  round 1:\n    A:\n",
        "level L1\nfunctionality F:\n  parties: A\n  on input(A, Go(x)):\n",
    ] {
        let errs = parse_err(src);
        assert!(
            errs.iter().any(|e| e.message.contains("cannot be empty")),
            "expected empty-body error for:\n{src}\ngot: {errs:#?}"
        );
    }
}

#[test]
fn rt_w5_11_empty_phase_body_rejected() {
    for src in [
        "level L1\nprotocol P:\n  phase init:\n",
        "level L1\nprotocol P:\n  phase \"handshake\":\n",
        "level L1\nprotocol P:\n  phase init {}\n",
    ] {
        let errs = parse_err(src);
        assert!(
            errs.iter().any(|e| e.message.contains("cannot be empty")),
            "expected empty-body error for:\n{src}\ngot: {errs:#?}"
        );
    }
    parse_ok("level L1\nprotocol P:\n  phase init:\n    round 1:\n      A: output 1\n");
}
