//! Wave W1-C regression tests covering `bound_algebra`, `game_lower`, `prover`, and `cegis`.

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::bound_algebra::{try_extract_hybrid_multiplier, ExactRat};
use proofoven_prover::{
    check_adjacent_games_equiv, parse_bound_str, prove_ir, synthesize_simulator, GameEquivResult,
    HopStatus, ProverConfig,
};
use proofoven_syntax::parse;

fn strict_cfg() -> ProverConfig {
    let mut cfg = ProverConfig::default();
    cfg.strict_l3 = true;
    cfg.cli_strict = true;
    cfg
}

fn compile_and_prove(src: &str, cfg: &ProverConfig) -> proofoven_prover::ProverReport {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(&compiled.ir, cfg)
}

fn all_diags(rep: &proofoven_prover::ProverReport) -> Vec<String> {
    let mut out = Vec::new();
    for d in &rep.diagnostics {
        out.push(format!("{}: {}", d.code, d.message));
    }
    for t in &rep.theorems {
        for d in &t.diagnostics {
            out.push(format!("{}: {}", d.code, d.message));
        }
    }
    out
}

fn has_code(rep: &proofoven_prover::ProverReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
        || rep
            .theorems
            .iter()
            .any(|t| t.diagnostics.iter().any(|d| d.code == code))
}

// ============================================================================
// 1. `bound_algebra.rs` — Exact Semiring, Parentheses, Multiset, `negl`, `sqrt`, Hybrid Ranges
// ============================================================================

#[test]
fn w1c_bound_algebra_soundness_regressions() {
    // AUD-PRV-4: `(q * delta)^2 / 2^lambda` must NOT collapse to `q * delta^2 / 2^lambda`
    let prod_sq = parse_bound_str("(q * delta)^2 / 2^lambda");
    let weak = parse_bound_str("q * delta^2 / 2^lambda");
    assert!(
        !prod_sq.check_le(&weak).is_empty(),
        "(q * delta)^2 / 2^lambda must NOT be <= q * delta^2 / 2^lambda"
    );
    assert!(
        prod_sq.check_le(&prod_sq).is_empty(),
        "(q * delta)^2 / 2^lambda <= itself must hold"
    );
    assert!(
        weak.check_le(&prod_sq).is_empty(),
        "q * delta^2 / 2^lambda <= (q * delta)^2 / 2^lambda must hold"
    );

    // AUD-PRV-23: `format_canonical` parenthesizes multi-term coefficients
    let sum_adv = parse_bound_str("(1 + q_H) * Adv(DDH(G))");
    let formatted = sum_adv.format_canonical();
    assert!(
        formatted.contains("(1 + q_H) * Adv(DDH(G))"),
        "expected parenthesized multi-term coefficient, got '{formatted}'"
    );

    // DEEP-LAT-05: negative terms in claimed bound are ALWAYS rejected
    let zero = parse_bound_str("0");
    let neg_adv = parse_bound_str("Adv(DDH(G)) - Adv(DLOG(G))");
    let neg_const = parse_bound_str("-1");
    assert!(
        !zero.check_le(&neg_adv).is_empty(),
        "negative Adv term in claimed bound must be rejected even against 0"
    );
    assert!(
        !zero.check_le(&neg_const).is_empty(),
        "negative constant in claimed bound must be rejected"
    );

    // AUD-PRV-01 / AUD-BOUND-02 / AUD-PRV-48: multiset numerator comparison
    let dup_numer = parse_bound_str("(q_H + q_H) / 2^lambda");
    let single_numer = parse_bound_str("q_H / 2^lambda");
    let double_numer = parse_bound_str("2 * q_H / 2^lambda");
    assert!(
        !dup_numer.check_le(&single_numer).is_empty(),
        "(q_H + q_H) / 2^lambda must NOT be <= q_H / 2^lambda"
    );
    assert!(
        dup_numer.check_le(&double_numer).is_empty(),
        "(q_H + q_H) / 2^lambda <= 2 * q_H / 2^lambda must hold"
    );

    // AUD-PRV-01: budget consumption (cannot reuse one claimed term twice)
    let two_q = parse_bound_str("q_H / 2^lambda + q_H / 2^lambda");
    assert!(
        !two_q.check_le(&single_numer).is_empty(),
        "two q_H/2^lambda terms must NOT both consume one claimed q_H/2^lambda"
    );

    // AUD-PRV-24: dominating monomials (`2 * q_H <= q_H + 5 * q_H^2`)
    let lhs_dom = parse_bound_str("2 * q_H * Adv(DDH(G))");
    let rhs_dom = parse_bound_str("(q_H + 5 * q_H^2) * Adv(DDH(G))");
    assert!(
        lhs_dom.check_le(&rhs_dom).is_empty(),
        "2 * q_H <= q_H + 5 * q_H^2 must hold"
    );

    // AUD-PRV-8: looser concrete denominator (`q_V / 2^128 <= q_V / 2^64`)
    let tight = parse_bound_str("q_V / 2^128");
    let loose = parse_bound_str("q_V / 2^64");
    assert!(
        tight.check_le(&loose).is_empty(),
        "q_V / 2^128 <= q_V / 2^64 must hold"
    );
    assert!(
        !loose.check_le(&tight).is_empty(),
        "q_V / 2^64 <= q_V / 2^128 must fail"
    );

    // AUD-PRV-47: `q_H / 2^lambda <= q_H^2 / 2^lambda`
    let quad_numer = parse_bound_str("q_H^2 / 2^lambda");
    assert!(
        single_numer.check_le(&quad_numer).is_empty(),
        "q_H / 2^lambda <= q_H^2 / 2^lambda must hold"
    );
    assert!(
        !quad_numer.check_le(&single_numer).is_empty(),
        "q_H^2 / 2^lambda <= q_H / 2^lambda must fail"
    );

    // AUD-PRV-3 / AUD-BOUND-01: `negl(lambda)` never absorbs fixed `q/2^20` or `2^lambda / 2^lambda`
    let negl_b = parse_bound_str("negl(lambda)");
    let fixed_20 = parse_bound_str("q / 2^20");
    let one_ratio = parse_bound_str("2^lambda / 2^lambda");
    assert!(
        !fixed_20.check_le(&negl_b).is_empty(),
        "negl(lambda) must NEVER absorb fixed-denominator q / 2^20"
    );
    assert!(
        !one_ratio.check_le(&negl_b).is_empty(),
        "negl(lambda) must NEVER absorb 2^lambda / 2^lambda = 1"
    );
    assert_eq!(one_ratio.exact_constant, ExactRat::one());
    assert!(
        quad_numer.check_le(&negl_b).is_empty(),
        "negl(lambda) covers symbolic polynomial q_H^2 / 2^lambda"
    );

    // DEEP-LAT-04 / AUD-PRV-46: `sqrt(...)` and `^(1/2)` preserve additive constants & root coeffs
    let sq_plus_half = parse_bound_str("sqrt(Adv(DLOG(P521)) + 1/2)");
    let sq_only = parse_bound_str("sqrt(Adv(DLOG(P521)))");
    assert!(
        sq_plus_half.exact_constant > ExactRat::from_ratio(1, 2).unwrap(),
        "sqrt(Adv + 1/2) must preserve sqrt(1/2) > 1/2 constant: {:?}",
        sq_plus_half.exact_constant
    );
    assert!(
        !sq_plus_half.check_le(&sq_only).is_empty(),
        "sqrt(Adv + 1/2) must NOT be <= sqrt(Adv)"
    );
    let pow_half = parse_bound_str("(Adv(DLOG(P521)) + 1/2)^(1/2)");
    assert_eq!(
        sq_plus_half.exact_constant, pow_half.exact_constant,
        "sqrt(X) and X^(1/2) must agree on additive constant"
    );
    let sq_quarter = parse_bound_str("sqrt(1/4 * Adv(DLOG(P521)))");
    let half_sq = parse_bound_str("1/2 * sqrt(Adv(DLOG(P521)))");
    assert!(
        sq_quarter.check_le(&half_sq).is_empty(),
        "sqrt(1/4 * Adv) <= 1/2 * sqrt(Adv) must hold"
    );
    let sq_tiny = parse_bound_str("sqrt(1 / 2^2000)");
    assert_eq!(
        sq_tiny.exact_constant,
        ExactRat::pow2_i32(-1000),
        "sqrt(1 / 2^2000) must equal 1 / 2^1000 without underflow"
    );

    // AUD-PRV-9: division by zero is rejected by `check_le`
    let div0 = parse_bound_str("1 / 0");
    assert!(
        !div0.check_le(&parse_bound_str("1")).is_empty(),
        "1 / 0 must fail check_le"
    );

    // R3-PRV-13: hybrid range step counts
    let parse_expr = |s: &str| {
        let src = format!("fn f():\n  x = {s}\n  return x\n");
        let ast = parse(&src).unwrap();
        match &ast.items[0].node {
            proofoven_syntax::TopDecl::Fn { body, .. } => match &body[0].node {
                proofoven_syntax::Stmt::Assign { value, .. } => value.node.clone(),
                other => panic!("unexpected stmt: {other:?}"),
            },
            other => panic!("unexpected decl: {other:?}"),
        }
    };
    let r_inc = try_extract_hybrid_multiplier(&parse_expr("0..=N")).expect("0..=N valid");
    assert_eq!(r_inc.format_inline(), "1 + N");
    let r_neg = try_extract_hybrid_multiplier(&parse_expr("-5..N")).expect("-5..N valid");
    assert_eq!(r_neg.format_inline(), "5 + N");
    assert!(
        try_extract_hybrid_multiplier(&parse_expr("5..=1")).is_err(),
        "reversed range 5..=1 must error"
    );
    assert!(
        try_extract_hybrid_multiplier(&parse_expr("5..5")).is_err(),
        "empty range 5..5 must error"
    );
}

// ============================================================================
// 2. `game_lower.rs` — PRF Two-Time Pad, No Dropped Stmts/Reassigns, Impure Fn, `with:`, 3-Tuple, KI-02
// ============================================================================

#[test]
fn w1c_r3_prv_01_prf_two_time_pad_rejected_and_distinct_nonces_accepted() {
    let bad_src = r#"
level L3
import std.assump.PRF

game G_Real(m1: Bits(lambda), m2: Bits(lambda)):
  k <-$ Bits(lambda)
  c1 = m1 xor F(k, 0)
  c2 = m2 xor F(k, 0)
  return (c1, c2)

game G_Ideal(m1: Bits(lambda), m2: Bits(lambda)):
  r1 <-$ Bits(lambda)
  r2 <-$ Bits(lambda)
  c1 = m1 xor r1
  c2 = m2 xor r2
  return (c1, c2)

reduction Red_TwoTimePad(f) for PRF:
  c1 = m1 xor f(0)
  c2 = m2 xor f(0)
  return (c1, c2)

theorem bad_prf_two_time_pad
  assuming PRF
  claim: G_Real ~=_c G_Ideal
  bound: Adv(PRF)
proof:
  G_Real ~> G_Ideal by reduce PRF using Red_TwoTimePad | loss: Adv(PRF)
"#;
    let rep_bad = compile_and_prove(bad_src, &strict_cfg());
    assert_ne!(
        rep_bad.verdict,
        OvenVerdict::Baked,
        "PRF two-time pad f(0); f(0) MUST NOT bake: {:?}",
        all_diags(&rep_bad)
    );
    assert_eq!(rep_bad.verdict, OvenVerdict::Burnt);

    // Control: distinct constant inputs f(0); f(1) MUST still bake!
    let good_src = bad_src
        .replace("c2 = m2 xor F(k, 0)", "c2 = m2 xor F(k, 1)")
        .replace("c2 = m2 xor f(0)", "c2 = m2 xor f(1)");
    let rep_good = compile_and_prove(&good_src, &strict_cfg());
    assert_eq!(
        rep_good.verdict,
        OvenVerdict::Baked,
        "distinct-nonce PRF f(0); f(1) should bake: {:?}",
        all_diags(&rep_good)
    );
}

#[test]
fn w1c_r3_prv_03_04_match_and_branch_reassignments_never_dropped() {
    let src = r#"
level L3
game G_Match(b: Bool, sk: Bits(128)):
  x = 0:128
  match b {
    true => sk,
    false => 0:128
  }
  return x

game G_Zero(b: Bool, sk: Bits(128)):
  x = 0:128
  return x

game G_IfMut(b: Bool, sk: Bits(128)):
  x = 0:128
  if b:
    x = sk
  return x

game G_ConstZero(b: Bool, sk: Bits(128)):
  x = 0:128
  if b:
    x = 0:128
  return x

theorem t_match
  claim: G_Match === G_Zero
  bound: 0
proof:
  G_Match ~> G_Zero by egg

theorem t_ifmut
  claim: G_IfMut === G_ConstZero
  bound: 0
proof:
  G_IfMut ~> G_ConstZero by egg
"#;
    let rep = compile_and_prove(src, &strict_cfg());
    assert_ne!(rep.theorems[0].verdict, OvenVerdict::Baked);
    assert_ne!(rep.theorems[1].verdict, OvenVerdict::Baked);
}

#[test]
fn w1c_aud_prv_21_impure_fn_sampling_not_cancelled() {
    let src = r#"
level L3
fn coin_bit() -> Int:
  b <-$ Z(2)
  return b

game G_Diff:
  return coin_bit() - coin_bit()

game G_Zero:
  return 0

theorem t_impure_fn
  claim: G_Diff === G_Zero
  bound: 0
proof:
  G_Diff ~> G_Zero by egg
"#;
    let rep = compile_and_prove(src, &strict_cfg());
    assert_eq!(
        rep.verdict,
        OvenVerdict::Underbaked,
        "impure fn coin_bit() - coin_bit() must NOT collapse to 0 (Opus:RT-3-4: unproved saturation is Underbaked): {:?}",
        all_diags(&rep)
    );
}

#[test]
fn w1c_aud_prv_7_and_22_dist_params_empty_range_and_modint_pow() {
    // Distinct distributions and empty uniform(5..2) must NOT prove equivalent
    let src = r#"
game G_U10:
  x <-$ uniform(0..10)
  return x

game G_U100:
  x <-$ uniform(0..100)
  return x

game G_Empty:
  x <-$ uniform(5..2)
  return x
"#;
    let ast = parse(src).unwrap();
    let bodies: Vec<_> = ast
        .items
        .iter()
        .map(|it| match &it.node {
            proofoven_syntax::TopDecl::Game { body, .. } => body.as_slice(),
            other => panic!("unexpected decl: {other:?}"),
        })
        .collect();
    let res_dist = check_adjacent_games_equiv(bodies[0], bodies[1]);
    assert!(
        matches!(res_dist, GameEquivResult::NotEquivalent { .. }),
        "uniform(0..10) vs uniform(0..100) must NOT be equivalent, got {res_dist:?}"
    );
    let res_empty = check_adjacent_games_equiv(bodies[2], bodies[2]);
    assert!(
        matches!(res_empty, GameEquivResult::NotEquivalent { .. }),
        "empty uniform(5..2) must fail closed, got {res_empty:?}"
    );
}

#[test]
fn w1c_r3_prv_09_game_with_patches_in_place_and_checked() {
    let src = r#"
level L3
game Base:
  k <-$ Bits(128)
  c = m xor k
  return c

game BadPatch = Base with:
  replace nonexistent by 42

game BadBase = UnknownBase with:
  replace c by 0

theorem t_bad_patch
  claim: Base === BadPatch
  bound: 0
proof:
  Base ~> BadPatch by egg

theorem t_bad_base
  claim: Base === BadBase
  bound: 0
proof:
  Base ~> BadBase by egg
"#;
    let rep = compile_and_prove(src, &strict_cfg());
    assert!(
        has_code(&rep, "E_PROVER_INVALID_GAME_PATCH"),
        "invalid game with: patch/base must emit E_PROVER_INVALID_GAME_PATCH: {:?}",
        all_diags(&rep)
    );
    assert_eq!(rep.verdict, OvenVerdict::Burnt);
}

#[test]
fn w1c_ki02_out_of_order_independent_samples_canonicalize_fast() {
    // KI-02 Part 2: out-of-order independent samples + interleaved effect should resolve cleanly in < 50ms
    let src = r#"
game G1:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  t = A.oracle(a)
  return (g^a, g^b, g^c, t)

game G2:
  c <-$ Z_q
  a <-$ Z_q
  t = A.oracle(a)
  b <-$ Z_q
  return (g^a, g^b, g^c, t)
"#;
    let ast = parse(src).unwrap();
    let (g1, g2) = match (&ast.items[0].node, &ast.items[1].node) {
        (
            proofoven_syntax::TopDecl::Game { body: a, .. },
            proofoven_syntax::TopDecl::Game { body: b, .. },
        ) => (a, b),
        _ => panic!("expected two games"),
    };
    let start = std::time::Instant::now();
    let res = check_adjacent_games_equiv(g1, g2);
    let elapsed = start.elapsed();
    assert!(
        matches!(
            res,
            GameEquivResult::CanonIdentical { .. } | GameEquivResult::RewriteProved { .. }
        ),
        "KI-02 out-of-order independent samples should prove equivalent, got {res:?}"
    );
    assert!(
        elapsed.as_millis() < 150,
        "KI-02 canonicalization should be fast (<150ms), took {}ms",
        elapsed.as_millis()
    );
}

// ============================================================================
// 3. `prover.rs` & `cegis.rs` — Endpoints, DDH(H) vs DDH(G), Cases, Lemmas, Zero-Loss, V3, CEGIS
// ============================================================================

#[test]
fn w1c_r3_prv_02_unanchored_and_disconnected_hop_chains_rejected() {
    let unanchored = r#"
level L3
game G0:
  return 0
game G1:
  return 0
game G2:
  return 1

theorem unanchored_thm
  claim: G0 === G2
  bound: 0
proof:
  G0 ~> G1 by egg
"#;
    let rep1 = compile_and_prove(unanchored, &strict_cfg());
    assert!(
        has_code(&rep1, "E_PROVER_ENDPOINT_MISMATCH"),
        "expected E_PROVER_ENDPOINT_MISMATCH, got {:?}",
        all_diags(&rep1)
    );
    assert_eq!(rep1.verdict, OvenVerdict::Burnt);

    let disconnected = r#"
level L3
game G0:
  return 0
game G1:
  return 0
game G2:
  return 1
game G3:
  return 1

theorem disconn_thm
  claim: G0 === G3
  bound: 0
proof:
  G0 ~> G1 by egg
  G2 ~> G3 by egg
"#;
    let rep2 = compile_and_prove(disconnected, &strict_cfg());
    assert!(
        has_code(&rep2, "E_PROVER_HOP_DISCONTINUITY"),
        "expected E_PROVER_HOP_DISCONTINUITY, got {:?}",
        all_diags(&rep2)
    );
    assert_eq!(rep2.verdict, OvenVerdict::Burnt);
}

#[test]
fn w1c_aud_prv_2_ddh_group_mismatch_via_bare_reduce_rejected() {
    let src = r#"
level L3
import std.assump.DDH
game EG_Real:
  x <-$ Z_q
  y <-$ Z_q
  return (g^x, g^y, g^(x * y))

game EG_Ideal:
  x <-$ Z_q
  y <-$ Z_q
  z <-$ Z_q
  return (g^x, g^y, g^z)

reduction R(ch) for DDH(H):
  return ch

theorem ddh_mismatch
  assuming DDH(G)
  claim: EG_Real ~=_c EG_Ideal
  bound: Adv(DDH(G))
proof:
  EG_Real ~> EG_Ideal by reduce DDH using R | loss: Adv(DDH(G))
"#;
    let rep = compile_and_prove(src, &strict_cfg());
    assert_eq!(
        rep.verdict,
        OvenVerdict::Burnt,
        "DDH(H) reduction must NOT discharge assuming DDH(G) via bare reduce DDH: {:?}",
        all_diags(&rep)
    );
}

#[test]
fn w1c_r3_prv_08_case_splits_sum_top_plus_max_and_reject_duplicates() {
    let src = r#"
level L2
import std.assump.DDH
import std.assump.DLOG

game G0:
  return 0
game G1:
  return 0
game G2:
  return 0

theorem top_plus_case_undercount
  assuming DDH(G), DLOG(G)
  claim: G0 ~=_c G2
  bound: Adv(DDH(G))
proof:
  G0 ~> G1 by reduce DDH(G) | loss: Adv(DDH(G))
  case corrupt(A):
    G1 ~> G2 by reduce DLOG(G) | loss: Adv(DLOG(G))
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(
        rep.verdict,
        OvenVerdict::Burnt,
        "top_bound + max(cases) must detect missing Adv(DLOG(G)): {:?}",
        all_diags(&rep)
    );

    let dup_case = r#"
level L2
game G0:
  return 0
game G1:
  return 0

theorem dup_cases
  claim: G0 === G1
  bound: 0
proof:
  case corrupt(A):
    G0 ~> G1 by egg
  case corrupt(A):
    G0 ~> G1 by egg
"#;
    let rep_dup = compile_and_prove(dup_case, &ProverConfig::default());
    assert!(
        has_code(&rep_dup, "E_PROVER_DUPLICATE_CASE"),
        "duplicate case branch must emit E_PROVER_DUPLICATE_CASE: {:?}",
        all_diags(&rep_dup)
    );
}

#[test]
fn w1c_s17_a_06_deferred_v3_hops_never_marked_verified_in_stage3() {
    let src = r#"
level L3
import std.notions.EUF_CMA
import std.assump.PRF

scheme MyMac is MAC:
  keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  mac(k: Bits(128), m: Bits(128)) -> Bits(128):
    return PRF(k, m)
  verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
    return PRF(k, m) == t

reduction R(O) for PRF:
  return O

theorem mac_euf
  assuming PRF
  claim: MyMac is EUF_CMA
  bound: Adv(PRF) + q_V / 2^128
proof:
  by reduce PRF using R
  by bad_event(forge) | loss: q_V / 2^128
"#;
    let rep = compile_and_prove(src, &strict_cfg());
    assert!(!rep.theorems.is_empty());
    for h in &rep.theorems[0].hops {
        assert_ne!(
            h.status,
            HopStatus::Verified,
            "Stage 3 deferred-to-V3 hop '{}' must NEVER be HopStatus::Verified: {:?}",
            h.detail,
            h
        );
        assert_eq!(h.status, HopStatus::Inconclusive);
    }
}

#[test]
fn w1c_r4_prv_08_cegis_returns_false_for_unsupported_malicious_protocol() {
    let src = r#"
functionality F_Plain:
  parties: A, B
  on input(A, x):
    deliver(B, x)

protocol PlainProto
  realizes F_Plain
  threat malicious static (1-of-2, PPT)
:
  round 1:
    A -> B: x
"#;
    let ast = parse(src).unwrap();
    let compiled = lower_and_check(ast.clone());
    let res = synthesize_simulator(&ast, &compiled.ir, None);
    assert!(
        !res.is_empty() && res.iter().all(|r| !r.synthesized),
        "bare malicious protocol without ROM/ZKP/HVZK must return synthesized=false, got {res:?}"
    );
}

#[test]
fn rt_w14_14_negl_coefficient_comparison_and_symbolic_multiplier() {
    let huge = parse_bound_str("1000 * negl(lambda)");
    let tiny = parse_bound_str("(1 / 2^1000) * negl(lambda)");
    assert!(
        !huge.check_le(&tiny).is_empty(),
        "RT-W14-14: 1000 * negl(lambda) <= (1/2^1000) * negl(lambda) must be rejected"
    );

    let one_negl = parse_bound_str("1 * negl(lambda)");
    let two_negl = parse_bound_str("2 * negl(lambda)");
    assert!(
        one_negl.check_le(&two_negl).is_empty(),
        "RT-W14-14: 1 * negl(lambda) <= 2 * negl(lambda) must be accepted"
    );

    let q_coeff = proofoven_prover::bound_algebra::SymCoeff::var("q");
    let scaled = one_negl.mul_by_coeff(&q_coeff);
    assert!(
        !scaled.check_le(&one_negl).is_empty(),
        "RT-W14-14: q * negl(lambda) must not silently drop `q` and satisfy <= negl(lambda)"
    );
    let q_negl = parse_bound_str("q * negl(lambda)");
    assert!(
        scaled.check_le(&q_negl).is_empty(),
        "RT-W14-14: q * negl(lambda) <= q * negl(lambda) must be accepted"
    );
}

#[test]
fn rt_w14_24_subst_var_capture_avoiding_and_block_lambda_preserves_stmts() {
    use proofoven_prover::game_lower::{lower_syntax_expr, CanonExpr, DeepCryptoExpr};

    let sample = DeepCryptoExpr::Sample(
        "k".to_string(),
        "Bits(128)".to_string(),
        Box::new(DeepCryptoExpr::Var("alias".to_string())),
    );
    let subst_s = sample.subst_var("alias", &DeepCryptoExpr::Var("k".to_string()));
    assert_eq!(
        subst_s,
        DeepCryptoExpr::Sample(
            "k_1".to_string(),
            "Bits(128)".to_string(),
            Box::new(DeepCryptoExpr::Var("k".to_string())),
        ),
        "RT-W14-24: Sample binder must alpha-rename to avoid capturing free `k`"
    );

    let let_e = DeepCryptoExpr::LetBind(
        "k".to_string(),
        Box::new(DeepCryptoExpr::Var("alias".to_string())),
        Box::new(DeepCryptoExpr::Var("alias".to_string())),
    );
    let subst_l = let_e.subst_var("alias", &DeepCryptoExpr::Var("k".to_string()));
    assert_eq!(
        subst_l,
        DeepCryptoExpr::LetBind(
            "k_1".to_string(),
            Box::new(DeepCryptoExpr::Var("k".to_string())),
            Box::new(DeepCryptoExpr::Var("k".to_string())),
        ),
        "RT-W14-24: LetBind must substitute RHS without capture and alpha-rename binder"
    );

    let eff = DeepCryptoExpr::App(
        "effect_bind".to_string(),
        vec![
            DeepCryptoExpr::Var("k".to_string()),
            DeepCryptoExpr::Var("alias".to_string()),
            DeepCryptoExpr::Var("alias".to_string()),
        ],
    );
    let subst_eff = eff.subst_var("alias", &DeepCryptoExpr::Var("k".to_string()));
    assert_eq!(
        subst_eff,
        DeepCryptoExpr::App(
            "effect_bind".to_string(),
            vec![
                DeepCryptoExpr::Var("k_1".to_string()),
                DeepCryptoExpr::Var("k".to_string()),
                DeepCryptoExpr::Var("k".to_string()),
            ],
        ),
        "RT-W14-24: effect_bind must alpha-rename binder to avoid capturing free `k`"
    );

    // §5 #3: Block lambda must preserve non-final statements instead of dropping them.
    let src = r#"
level L1
fn test_lam() -> Int:
  f = (a) => {
    r = a + 1
    return r
  }
  return f(1)
"#;
    let ast = parse(src).expect("parse block lambda");
    let mut found_lam = false;
    for item in &ast.items {
        if let proofoven_syntax::TopDecl::Fn { body, .. } = &item.node {
            for stmt in body {
                if let proofoven_syntax::Stmt::Assign { value, .. } = &stmt.node {
                    let canon = lower_syntax_expr(&value.node);
                    if let CanonExpr::Lambda { body, .. } = canon {
                        found_lam = true;
                        match *body {
                            CanonExpr::Call { ref callee, ref args } => {
                                assert_eq!(callee, "__lambda_let");
                                assert_eq!(args.len(), 3);
                            }
                            other => panic!("expected __lambda_let preserving non-final stmt, got {other:?}"),
                        }
                    }
                }
            }
        }
    }
    assert!(found_lam, "expected to lower a block lambda");
}

// ============================================================================
// Track N Corpus Blockers: `===` Computational-Assumption Check & `requires` Validation
// ============================================================================

#[test]
fn track_n_indist_perf_rejects_computational_assumptions_and_requires_validates() {
    let cfg = strict_cfg();

    // 1. `===` with `requires DDH(G)` and `bound: 0` MUST be Burnt.
    let perf_requires_ddh = r#"
level L3
import std.assump.DDH

module M1(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game G0:
    k <-$ Bits(lambda)
    return m xor k
  game G1:
    c <-$ Bits(lambda)
    return c
  theorem perf_req_ddh
    requires DDH(G)
    threat unbounded passive adversary
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;
    let rep1 = compile_and_prove(perf_requires_ddh, &cfg);
    assert_eq!(rep1.verdict, OvenVerdict::Burnt, "diags: {:?}", all_diags(&rep1));
    assert!(
        has_code(&rep1, "E_PROVER_STAT_COMPUTATIONAL_ASSUMP"),
        "expected E_PROVER_STAT_COMPUTATIONAL_ASSUMP: {:?}",
        all_diags(&rep1)
    );

    // 2. `===` with `assuming DDH(G)` + `unbounded` threat and `bound: 0` MUST be Burnt.
    let perf_assuming_ddh = r#"
level L3
import std.assump.DDH

module M2(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game Real_UD:
    a <-$ Z_q
    return g^a
  game Ideal_UD:
    b <-$ Z_q
    return g^b
  theorem unbounded_ddh
    assuming DDH(G)
    threat unbounded passive adversary
    claim: Real_UD === Ideal_UD
    bound: 0
  proof:
    Real_UD ~> Ideal_UD by egg | loss: 0
"#;
    let rep2 = compile_and_prove(perf_assuming_ddh, &cfg);
    assert_eq!(rep2.verdict, OvenVerdict::Burnt, "diags: {:?}", all_diags(&rep2));
    assert!(
        has_code(&rep2, "E_PROVER_STAT_COMPUTATIONAL_ASSUMP"),
        "expected E_PROVER_STAT_COMPUTATIONAL_ASSUMP: {:?}",
        all_diags(&rep2)
    );

    // 3. `theorem` with `requires Nonsense.Capability` MUST fail closed (never Proofed/Baked).
    let bogus_req = r#"
level L3
module M3(secparam lambda = 128):
  game G0:
    x <-$ Z_q
    return x
  game G1:
    y <-$ Z_q
    return y
  theorem bogus_requires
    requires Nonsense.Capability
    threat chosen-plaintext adversary (PPT)
    claim: G0 ~=_c G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;
    let ast3 = parse(bogus_req).expect("parse bogus_requires");
    let compiled3 = lower_and_check(ast3);
    assert!(
        compiled3
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "IR check must emit E_PROVER_UNKNOWN_ASSUMPTION for bogus requires: {:?}",
        compiled3.diagnostics
    );
    let rep3 = prove_ir(&compiled3.ir, &cfg);
    assert_ne!(rep3.verdict, OvenVerdict::Proofed, "diags: {:?}", all_diags(&rep3));
    assert_ne!(rep3.verdict, OvenVerdict::Baked, "diags: {:?}", all_diags(&rep3));
    assert!(
        has_code(&rep3, "E_PROVER_UNKNOWN_ASSUMPTION"),
        "prover must emit E_PROVER_UNKNOWN_ASSUMPTION for bogus requires: {:?}",
        all_diags(&rep3)
    );

    // 4. Positive controls: arithmetic precondition `requires delta >= 1` on `===` succeeds,
    //    and `ZKP.KnowledgeSoundness, SigmaBullets.HVZK` emits no E_PROVER_UNKNOWN_ASSUMPTION.
    let arith_req = r#"
level L3
module M4(secparam lambda = 128, delta = 4):
  game G0:
    x <-$ Z_q
    return x
  game G1:
    x <-$ Z_q
    return x
  theorem perf_arith_req
    requires delta >= 1
    threat unbounded passive adversary
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;
    let ast4 = parse(arith_req).expect("parse arith_req");
    let compiled4 = lower_and_check(ast4);
    assert!(
        !compiled4
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "arithmetic precondition must not fail requires check: {:?}",
        compiled4.diagnostics
    );
    let rep4 = prove_ir(&compiled4.ir, &cfg);
    assert_eq!(rep4.verdict, OvenVerdict::Baked, "diags: {:?}", all_diags(&rep4));

    let zkp_req = r#"
level L3
import std.zk.SigmaBullets
module M5(secparam lambda = 128):
  game G0:
    x <-$ Z_q
    return x
  game G1:
    x <-$ Z_q
    return x
  theorem zkp_cap_req
    requires ZKP.KnowledgeSoundness, SigmaBullets.HVZK
    threat chosen-plaintext adversary (PPT)
    claim: G0 ~=_c G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;
    let ast5 = parse(zkp_req).expect("parse zkp_req");
    let compiled5 = lower_and_check(ast5);
    assert!(
        !compiled5
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "ZKP/SigmaBullets capabilities must resolve cleanly in IR: {:?}",
        compiled5.diagnostics
    );
    let rep5 = prove_ir(&compiled5.ir, &cfg);
    assert!(
        !has_code(&rep5, "E_PROVER_UNKNOWN_ASSUMPTION"),
        "ZKP/SigmaBullets capabilities must resolve cleanly in prover: {:?}",
        all_diags(&rep5)
    );
}
