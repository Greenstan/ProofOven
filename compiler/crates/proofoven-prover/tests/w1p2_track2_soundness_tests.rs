use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::bound_algebra::{
    format_expr_compact, parse_bound_ast, parse_bound_ast_lower,
};
use proofoven_prover::game_lower::{
    canonicalize_game_stmts, check_adjacent_games_equiv, check_reduction_hop_with_context,
    lower_canon_expr_to_crypto_expr, lower_canon_stmts_to_crypto_expr, CanonExpr, DeepCryptoConst,
    DeepCryptoExpr, GameEquivResult, ReductionCheckResult,
};
use proofoven_prover::{prove_ir, ProverConfig, ProverReport};
use proofoven_syntax::{parse, parse_expr, TopDecl};

fn prove_strict(src: &str) -> ProverReport {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(
        &compiled.ir,
        &ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        },
    )
}

fn has_code(rep: &ProverReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
        || rep
            .theorems
            .iter()
            .any(|t| t.diagnostics.iter().any(|d| d.code == code))
}

fn extract_games<'a>(file: &'a proofoven_syntax::SourceFile) -> BTreeMap<String, &'a [proofoven_syntax::Spanned<proofoven_syntax::Stmt>]> {
    let mut out = BTreeMap::new();
    for item in &file.items {
        if let TopDecl::Game { name, body, .. } = &item.node {
            out.insert(name.clone(), body.as_slice());
        }
    }
    out
}

// ============================================================================
// W1-P2-18: `max(...)` Polarity on RHS (Claimed Bounds)
// ============================================================================

#[test]
fn w1p2_18_max_on_rhs_never_inflates_to_sum_or_additive_symcoeff() {
    let lhs_sum = parse_bound_ast(&parse_expr("Adv(DDH(G)) + Adv(DLOG(G))").unwrap().node);
    let rhs_max = parse_bound_ast_lower(&parse_expr("max(Adv(DDH(G)), Adv(DLOG(G)))").unwrap().node);
    assert!(
        !lhs_sum.check_le(&rhs_max).is_empty(),
        "Adv(DDH(G)) + Adv(DLOG(G)) <= max(Adv(DDH(G)), Adv(DLOG(G))) MUST be rejected!"
    );

    // Incomparable symbolic coefficients: SymCoeff::max_with MUST NOT inflate max(q1, q2) to q1 + q2 on RHS.
    let lhs_sym = parse_bound_ast(&parse_expr("(q1 + q2) * Adv(DDH(G))").unwrap().node);
    let rhs_sym =
        parse_bound_ast_lower(&parse_expr("max(q1 * Adv(DDH(G)), q2 * Adv(DDH(G)))").unwrap().node);
    assert!(
        !lhs_sym.check_le(&rhs_sym).is_empty(),
        "(q1 + q2) * Adv(DDH(G)) <= max(q1 * Adv(DDH(G)), q2 * Adv(DDH(G))) MUST be rejected!"
    );

    // Provably dominant argument on RHS is still simplified cleanly.
    let lhs_single = parse_bound_ast(&parse_expr("Adv(DDH(G))").unwrap().node);
    let rhs_dom =
        parse_bound_ast_lower(&parse_expr("max(Adv(DDH(G)), 2 * Adv(DDH(G)))").unwrap().node);
    assert!(
        lhs_single.check_le(&rhs_dom).is_empty(),
        "Adv(DDH(G)) <= max(Adv(DDH(G)), 2 * Adv(DDH(G))) should hold"
    );

    // Upper-bound polarity (LHS) still soundly upper-bounds max(A, B) <= A + B.
    let lhs_max = parse_bound_ast(&parse_expr("max(Adv(DDH(G)), Adv(DLOG(G)))").unwrap().node);
    let rhs_sum = parse_bound_ast_lower(&parse_expr("Adv(DDH(G)) + Adv(DLOG(G))").unwrap().node);
    assert!(
        lhs_max.check_le(&rhs_sum).is_empty(),
        "max(Adv(DDH(G)), Adv(DLOG(G))) <= Adv(DDH(G)) + Adv(DLOG(G)) should hold"
    );

    // End-to-end theorem: claiming `bound: max(Adv(DDH(G)), Adv(DLOG(G)))` when proof accumulates both MUST fail.
    let src = r#"
level L2
import std.assump.DDH
import std.assump.DLOG

game G0():
  return 0
game G1():
  return 1
game G2():
  return 2

theorem T_MaxRhs
  assuming DDH(G), DLOG(G)
  claim: G0 ~=_c G2
  bound: max(Adv(DDH(G)), Adv(DLOG(G)))
proof:
  G0 ~> G1 by reduce DDH(G) | loss: Adv(DDH(G))
  G1 ~> G2 by reduce DLOG(G) | loss: Adv(DLOG(G))
"#;
    let rep = prove_strict(src);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Burnt,
        "theorem claiming max(DDH, DLOG) for DDH + DLOG loss must be Burnt: {rep:?}"
    );
}

// ============================================================================
// W1-P2-19: Negative Multiplier on `StatTerm::Negl(p)`
// ============================================================================

#[test]
fn w1p2_19_negative_multiplier_on_negl_is_never_dropped() {
    let claimed_neg =
        parse_bound_ast_lower(&parse_expr("Adv(DDH(G)) + (-q) * negl(lambda)").unwrap().node);
    assert!(
        claimed_neg.has_negative_term(),
        "(-q) * negl(lambda) MUST produce a negative term, got: {:?}",
        claimed_neg
    );
    let summed = parse_bound_ast(&parse_expr("Adv(DDH(G)) + q / 2^lambda").unwrap().node);
    assert!(
        !summed.check_le(&claimed_neg).is_empty(),
        "loss Adv(DDH(G)) + q / 2^lambda MUST NOT be accepted by Adv(DDH(G)) + (-q) * negl(lambda)"
    );

    // Even `2 * negl(lambda) + (-q) * negl(lambda)` must retain negativity and NOT cancel into `+1 * negl(lambda)`.
    let claimed_cancel_attempt = parse_bound_ast_lower(
        &parse_expr("Adv(DDH(G)) + 2 * negl(lambda) + (-q) * negl(lambda)")
            .unwrap()
            .node,
    );
    assert!(
        claimed_cancel_attempt.has_negative_term(),
        "2 * negl(lambda) + (-q) * negl(lambda) must retain negative term!"
    );
    assert!(!summed.check_le(&claimed_cancel_attempt).is_empty());

    // Mixed-sign symbolic factor `(q1 - q2) * negl(lambda)` must also be flagged negative.
    let claimed_mixed = parse_bound_ast_lower(
        &parse_expr("Adv(DDH(G)) + (q1 - q2) * negl(lambda)")
            .unwrap()
            .node,
    );
    assert!(claimed_mixed.has_negative_term());
    assert!(!summed.check_le(&claimed_mixed).is_empty());

    // Positive control: `Adv(DDH(G)) + q * negl(lambda)` still accepts `Adv(DDH(G)) + q / 2^lambda`.
    let claimed_pos =
        parse_bound_ast_lower(&parse_expr("Adv(DDH(G)) + q * negl(lambda)").unwrap().node);
    assert!(!claimed_pos.has_negative_term());
    assert!(summed.check_le(&claimed_pos).is_empty());
}

// ============================================================================
// W1-P2-20: Parenthesize `format_expr_compact`
// ============================================================================

#[test]
fn w1p2_20_format_expr_compact_preserves_division_and_binary_grouping() {
    let e_right = parse_expr("q / (2^lambda / q)").unwrap().node;
    let e_left = parse_expr("(q / 2^lambda) / q").unwrap().node;
    let s_right = format_expr_compact(&e_right);
    let s_left = format_expr_compact(&e_left);
    assert_ne!(
        s_right, s_left,
        "format_expr_compact must distinguish `q / (2^lambda / q)` from `(q / 2^lambda) / q`"
    );

    let b_right = parse_bound_ast(&e_right);
    let b_left = parse_bound_ast_lower(&e_left);
    assert_ne!(b_right, b_left);
    assert!(
        !b_right.check_le(&b_left).is_empty(),
        "`q / (2^lambda / q) <= (q / 2^lambda) / q` MUST be rejected!"
    );

    // Non-associative subtraction grouping must also remain distinct.
    let sub_r = format_expr_compact(&parse_expr("a - (b - c)").unwrap().node);
    let sub_l = format_expr_compact(&parse_expr("(a - b) - c").unwrap().node);
    assert_ne!(sub_r, sub_l);

    // Clean formatting preserved for atomic/simple expressions.
    assert_eq!(
        format_expr_compact(&parse_expr("Adv(DDH(G))").unwrap().node),
        "Adv(DDH(G))"
    );
    assert_eq!(
        format_expr_compact(&parse_expr("2 * Adv(DDH(G))").unwrap().node),
        "2 * Adv(DDH(G))"
    );
}

// ============================================================================
// W1-P2-21: `eval_check_bound_expr` RHS Polarity
// ============================================================================

#[test]
fn w1p2_21_check_bound_rejects_unsound_sqrt_and_max_inflation_on_rhs() {
    // Unsound direction: sqrt(A) + sqrt(B) <= sqrt(A + B) MUST be rejected!
    let src_bad_sqrt = r#"
level L2
game G0():
  return 0
game G1():
  return 0

theorem T_CheckBoundBadSqrt
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by rewrite
  check_bound sqrt(Adv(DDH(G))) + sqrt(Adv(DLOG(G))) <= sqrt(Adv(DDH(G)) + Adv(DLOG(G)))
"#;
    let rep_bad = prove_strict(src_bad_sqrt);
    assert!(
        has_code(&rep_bad, "E_PROVER_CHECK_BOUND_FAILED"),
        "expected E_PROVER_CHECK_BOUND_FAILED for sqrt(A)+sqrt(B) <= sqrt(A+B), got: {:?}",
        rep_bad.diagnostics
    );

    // Sound direction: sqrt(A + B) <= sqrt(A) + sqrt(B) MUST pass!
    let src_good_sqrt = r#"
level L2
game G0():
  return 0
game G1():
  return 0

theorem T_CheckBoundGoodSqrt
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by rewrite
  check_bound sqrt(Adv(DDH(G)) + Adv(DLOG(G))) <= sqrt(Adv(DDH(G))) + sqrt(Adv(DLOG(G)))
"#;
    let rep_good = prove_strict(src_good_sqrt);
    assert!(
        !has_code(&rep_good, "E_PROVER_CHECK_BOUND_FAILED"),
        "sound sqrt(A+B) <= sqrt(A)+sqrt(B) should pass, got: {:?}",
        rep_good.diagnostics
    );

    // Unsound `check_bound A + B <= max(A, B)` MUST be rejected, while `max(A, B) <= max(A, B)` passes!
    let src_bad_max = r#"
level L2
game G0():
  return 0
game G1():
  return 0

theorem T_CheckBoundBadMax
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by rewrite
  check_bound Adv(DDH(G)) + Adv(DLOG(G)) <= max(Adv(DDH(G)), Adv(DLOG(G)))
"#;
    let rep_bad_max = prove_strict(src_bad_max);
    assert!(
        has_code(&rep_bad_max, "E_PROVER_CHECK_BOUND_FAILED"),
        "expected E_PROVER_CHECK_BOUND_FAILED for A+B <= max(A, B)"
    );

    let src_good_max = r#"
level L2
game G0():
  return 0
game G1():
  return 0

theorem T_CheckBoundGoodMax
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by rewrite
  check_bound max(Adv(DDH(G)), Adv(DLOG(G))) <= max(Adv(DDH(G)), Adv(DLOG(G)))
"#;
    let rep_good_max = prove_strict(src_good_max);
    assert!(
        !has_code(&rep_good_max, "E_PROVER_CHECK_BOUND_FAILED"),
        "exact max(A, B) <= max(A, B) should pass, got: {:?}",
        rep_good_max.diagnostics
    );

    // O6 kill guard (MUT-LIVE-04): SymCoeff::sqrt_with_polarity(false) MUST refuse
    // to split multi-term sums (sqrt(q + 1) cannot be lower-bounded by sqrt(q) + 1).
    let mut sym_q_plus_1 = proofoven_prover::bound_algebra::SymCoeff::var("q");
    sym_q_plus_1.add_assign(&proofoven_prover::bound_algebra::SymCoeff::constant(1.0));
    assert!(
        sym_q_plus_1.sqrt_with_polarity(false).is_none(),
        "SymCoeff::sqrt_with_polarity(false) must refuse to split multi-term sum q + 1"
    );
    assert!(
        sym_q_plus_1.sqrt_with_polarity(true).is_some(),
        "SymCoeff::sqrt_with_polarity(true) may upper-bound sqrt(q + 1)"
    );
}

// ============================================================================
// W1-P2-22: Eliminate Silent `i128 as u64` Truncation in `game_lower.rs`
// ============================================================================

#[test]
fn w1p2_22_i128_literals_never_truncate_to_u64() {
    let two_pow_64: i128 = 1i128 << 64; // 18446744073709551616
    let big_pos = lower_canon_expr_to_crypto_expr(&CanonExpr::Int(two_pow_64));
    let zero = lower_canon_expr_to_crypto_expr(&CanonExpr::Int(0));
    assert_ne!(
        big_pos, zero,
        "2^64 must NEVER truncate to 0 in DeepCryptoExpr!"
    );
    assert_ne!(
        big_pos.to_sexp(),
        zero.to_sexp(),
        "2^64 must NEVER truncate to 0 in s-exp!"
    );
    assert_eq!(
        big_pos,
        DeepCryptoExpr::Const(DeepCryptoConst::Sym(format!("$bigint${two_pow_64}")))
    );

    let neg_two_pow_64: i128 = -(1i128 << 64);
    let big_neg = lower_canon_expr_to_crypto_expr(&CanonExpr::Int(neg_two_pow_64));
    assert_ne!(big_neg, zero);
    assert_ne!(big_neg.to_sexp(), "(neg 0)");

    // End-to-end game equivalence check: `return 18446744073709551616` vs `return 0` MUST NOT equate!
    let src = r#"
game G_Big():
  return 18446744073709551616

game G_Zero():
  return 0
"#;
    let ast = parse(src).unwrap();
    let games = extract_games(&ast);
    match check_adjacent_games_equiv(games["G_Big"], games["G_Zero"]) {
        GameEquivResult::NotEquivalent { .. } => {}
        other => panic!("G_Big (2^64) must NOT be equivalent to G_Zero (0), got: {other:?}"),
    }
}

// ============================================================================
// W1-P2-23: Early `return` vs Fall-Through Branch Collapse
// ============================================================================

#[test]
fn w1p2_23_early_return_vs_fallthrough_branches_never_collapse() {
    let src = r#"
game G_Flip0(c):
  if c:
    return 0
  return 1

game G_Flip1(c):
  if c:
    dead = 1
  else:
    return 0
  return 1

game G_Explicit0(c):
  if c:
    return 0
  else:
    return 1

game G_EmptyElse(c):
  if c:
    return 0

game G_BothZero(c):
  if c:
    return 0
  else:
    return 0
"#;
    let ast = parse(src).unwrap();
    let games = extract_games(&ast);

    // G_Flip0(c) returns 0 when c else 1; G_Flip1(c) returns 1 when c else 0 — MUST NOT equate!
    match check_adjacent_games_equiv(games["G_Flip0"], games["G_Flip1"]) {
        GameEquivResult::NotEquivalent { .. } => {}
        other => panic!("G_Flip0 and G_Flip1 are opposite functions and MUST NOT equate: {other:?}"),
    }

    // G_EmptyElse has fall-through when !c (NOT `return 0`) — MUST NOT equate with G_BothZero!
    match check_adjacent_games_equiv(games["G_EmptyElse"], games["G_BothZero"]) {
        GameEquivResult::NotEquivalent { .. } => {}
        other => panic!("empty fallthrough branch must NOT collapse to `return 0`: {other:?}"),
    }

    // Direct lowering of empty block must be `$fallthrough$`, never `Zero`.
    let empty_lowered = lower_canon_stmts_to_crypto_expr(&[]);
    assert_ne!(empty_lowered, DeepCryptoExpr::Const(DeepCryptoConst::Zero));

    // Positive control: `if c: return 0; return 1` IS genuinely equivalent to `if c: return 0 else: return 1`!
    match check_adjacent_games_equiv(games["G_Flip0"], games["G_Explicit0"]) {
        GameEquivResult::CanonIdentical { .. } | GameEquivResult::RewriteProved { .. } => {}
        other => panic!("G_Flip0 and G_Explicit0 should be equivalent, got: {other:?}"),
    }
}

// ============================================================================
// W1-P2-24: Index/Field Assignment Collapse (`T[0] = 1` vs `T[1] = 1`)
// ============================================================================

#[test]
fn w1p2_24_index_and_field_assignments_produce_distinct_asts() {
    let src = r#"
game G_Idx0():
  T[0] = 1
  return T

game G_Idx1():
  T[1] = 1
  return T

game G_IdxDead0():
  T[0] = 1
  return 0

game G_IdxDead1():
  T[1] = 1
  return 0

game G_FldA():
  obj.a = 1
  return obj

game G_FldB():
  obj.b = 1
  return obj
"#;
    let ast = parse(src).unwrap();
    let games = extract_games(&ast);

    match check_adjacent_games_equiv(games["G_Idx0"], games["G_Idx1"]) {
        GameEquivResult::NotEquivalent { .. } => {}
        other => panic!("T[0] = 1 must NOT equate with T[1] = 1: {other:?}"),
    }
    match check_adjacent_games_equiv(games["G_IdxDead0"], games["G_IdxDead1"]) {
        GameEquivResult::NotEquivalent { .. } => {}
        other => panic!("side-effecting T[0] = 1 must NOT collapse with T[1] = 1: {other:?}"),
    }
    match check_adjacent_games_equiv(games["G_FldA"], games["G_FldB"]) {
        GameEquivResult::NotEquivalent { .. } => {}
        other => panic!("obj.a = 1 must NOT equate with obj.b = 1: {other:?}"),
    }

    // Verify canonical AST actually contains `tbl_upd` / `field_upd`.
    let c0 = canonicalize_game_stmts(games["G_Idx0"]);
    let e0 = lower_canon_stmts_to_crypto_expr(&c0).to_sexp();
    assert!(e0.contains("tbl_upd"), "expected tbl_upd in lowered s-exp, got: {e0}");
    let cf = canonicalize_game_stmts(games["G_FldA"]);
    let ef = lower_canon_stmts_to_crypto_expr(&cf).to_sexp();
    assert!(ef.contains("field_upd"), "expected field_upd in lowered s-exp, got: {ef}");
}

// ============================================================================
// W1-P2-25: Pass `impure_fns` & `param_types` into Reduction Endpoint Lowering
// ============================================================================

#[test]
fn w1p2_25_reduction_endpoints_respect_impure_fns_and_never_self_cancel() {
    let src = r#"
level L2
import std.assump.DDH

fn coin() -> Bits(128):
  r <-$ Bits(128)
  return r

game Real_Bad():
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, g^(a * b), 0)

game Ideal_Bad():
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, g^c, 0)

reduction Red_ImpureXor(ga, gb, gz) for DDH(G):
  return (ga, gb, gz, coin() xor coin())

theorem T_ImpureReduction
  assuming DDH(G)
  claim: Real_Bad ~=_c Ideal_Bad
  bound: Adv(DDH(G))
proof:
  Real_Bad ~> Ideal_Bad by reduce DDH(G) using Red_ImpureXor | loss: Adv(DDH(G))
"#;
    let rep = prove_strict(src);
    assert!(
        has_code(&rep, "E_PROVER_REDUCTION_ENDPOINT_MISMATCH"),
        "impure `coin() xor coin()` MUST NOT collapse to `0` inside reduction endpoint! Got: {:?}",
        rep.diagnostics
    );

    // Direct API test on `check_reduction_hop_with_context`.
    let ast = parse(src).unwrap();
    let games = extract_games(&ast);
    let (red_params, red_body) = ast
        .items
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Reduction { params, body, .. } => Some((params.as_slice(), body.as_slice())),
            _ => None,
        })
        .unwrap();
    let mut impure = BTreeSet::new();
    impure.insert("coin".to_string());
    let empty_types = BTreeMap::new();
    match check_reduction_hop_with_context(
        "DDH(G)",
        None,
        red_params,
        red_body,
        games["Real_Bad"],
        &[],
        &empty_types,
        games["Ideal_Bad"],
        &[],
        &empty_types,
        &impure,
    ) {
        ReductionCheckResult::Mismatch { .. } => {}
        other => panic!(
            "check_reduction_hop_with_context with impure `coin` must reject `coin() xor coin() == 0`, got: {other:?}"
        ),
    }
}

// ============================================================================
// W1-P2-26: Reject Fractional Reduction Loss (`< 1 * Adv(A)`)
// ============================================================================

#[test]
fn w1p2_26_fractional_reduction_loss_below_one_adv_is_rejected() {
    let src_tiny = r#"
level L2
import std.assump.DDH

game Real_EG():
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, g^(a * b))

game Ideal_EG():
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, g^c)

reduction Red_EG(ga, gb, gz) for DDH(G):
  return (ga, gb, gz)

theorem T_FracLoss
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: (1 / 10^9) * Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: (1 / 10^9) * Adv(DDH(G))
"#;
    let rep_tiny = prove_strict(src_tiny);
    assert!(
        has_code(&rep_tiny, "E_PROVER_REDUCE_INVALID_LOSS"),
        "expected E_PROVER_REDUCE_INVALID_LOSS for (1/10^9)*Adv(DDH(G)), got: {:?}",
        rep_tiny.diagnostics
    );

    let src_half = r#"
level L2
import std.assump.DDH

game Real_EG():
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, g^(a * b))

game Ideal_EG():
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, g^c)

reduction Red_EG(ga, gb, gz) for DDH(G):
  return (ga, gb, gz)

theorem T_HalfLoss
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: (1 / 2) * Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: (1 / 2) * Adv(DDH(G))
"#;
    let rep_half = prove_strict(src_half);
    assert!(
        has_code(&rep_half, "E_PROVER_REDUCE_INVALID_LOSS"),
        "expected E_PROVER_REDUCE_INVALID_LOSS for (1/2)*Adv(DDH(G)), got: {:?}",
        rep_half.diagnostics
    );

    // Positive controls: `Adv(DDH(G))` and `q * Adv(DDH(G))` continue to pass!
    let src_sym = r#"
level L2
import std.assump.DDH

game Real_EG():
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, g^(a * b))

game Ideal_EG():
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, g^c)

reduction Red_EG(ga, gb, gz) for DDH(G):
  return (ga, gb, gz)

theorem T_SymLoss
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: q * Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: q * Adv(DDH(G))
"#;
    let rep_sym = prove_strict(src_sym);
    assert!(
        !has_code(&rep_sym, "E_PROVER_REDUCE_INVALID_LOSS"),
        "symbolic q * Adv(DDH(G)) reduction loss should be accepted, got: {:?}",
        rep_sym.diagnostics
    );
}
