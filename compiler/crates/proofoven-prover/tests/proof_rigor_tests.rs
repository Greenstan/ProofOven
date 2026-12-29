//! Wave 2B Proof Rigor & Soundness Tests:
//! - Step 1: `PrimeOrderGroup` disambiguation, `refine` cross-check, GGM estimator labels, `c02_p192_weak.oven`
//! - Step 2: Typed indistinguishability operators (`~=_c`, `~=_s`, `===`)
//! - Step 3: Claim endpoint resolution (`W_PROVER_UNBOUND_GAME` / `E_PROVER_UNBOUND_GAME`, `cli_strict`)
//! - Step 4: Verifiable `reduction` blocks, two-endpoint game equivalence, functional-oracle passing,
//!           user-defined `assumption` games, opaque reduction checks, and `MUT-RED-*` mutants.

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::{
    curve_order_bits, estimate_pollard_rho, prove_ir, HopStatus, ProverConfig, SecurityRegime,
};

fn compile_and_prove(
    src: &str,
    cfg: &ProverConfig,
) -> (proofoven_ir::CompileResult, proofoven_prover::ProverReport) {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, cfg);
    (compiled, report)
}

fn find_thm<'a>(
    report: &'a proofoven_prover::ProverReport,
    name: &str,
) -> &'a proofoven_prover::TheoremProofReport {
    report
        .theorems
        .iter()
        .find(|t| t.theorem_name == name)
        .unwrap_or_else(|| {
            panic!(
                "theorem '{name}' not found; available: {:?}",
                report
                    .theorems
                    .iter()
                    .map(|t| &t.theorem_name)
                    .collect::<Vec<_>>()
            )
        })
}

// ============================================================================
// Step 1 — `PrimeOrderGroup` Disambiguation, `refine` Cross-Check & GGM Labels
// ============================================================================

#[test]
fn step1_estimator_ggm_labels_and_curve_order_bits() {
    assert_eq!(estimate_pollard_rho("Curve.P192").2, "PollardRho/GGM(P-192)");
    assert_eq!(estimate_pollard_rho("Ristretto255").2, "PollardRho/GGM(Ristretto255)");
    assert_eq!(estimate_pollard_rho("Curve.P256").2, "PollardRho/GGM(P-256)");
    assert_eq!(estimate_pollard_rho("Curve.P384").2, "PollardRho/GGM(P-384)");
    assert_eq!(estimate_pollard_rho("Curve.P521").2, "PollardRho/GGM(P-521)");
    assert_eq!(estimate_pollard_rho("Curve448").2, "PollardRho/GGM(Curve448)");
    assert_eq!(estimate_pollard_rho("unknown_group").2, "PollardRho/GGM(256-bit)");

    assert_eq!(curve_order_bits("Curve.P192"), Some(192.0));
    assert_eq!(curve_order_bits("Ristretto255"), Some(252.8));
    assert_eq!(curve_order_bits("Curve.P256"), Some(256.0));
    assert_eq!(curve_order_bits("Curve.P384"), Some(384.0));
    assert_eq!(curve_order_bits("Curve.P521"), Some(521.0));
    assert_eq!(curve_order_bits("BLS12-381"), Some(255.0));
    assert_eq!(curve_order_bits("BN254"), Some(254.0));
}

#[test]
fn step1_prime_order_group_order_bits_secparam_bare_int_and_mismatch() {
    // 1. Explicit `order_bits = 192` without `refine` -> uses 0.5 * 192 = 96.0 bits,
    //    label "PollardRho/GGM(192-bit)", BurntWeak, NO ambiguity warning!
    let src_order_bits = r#"
level L2
module OrderBits192(secparam lambda = 128):
  algebra G : PrimeOrderGroup(order_bits = 192)

  theorem eg_192
    assuming DDH(G)
    claim: Real_EG ~= Ideal_EG
    bound: Adv(DDH(G))
  proof:
    Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    let (_, rep_ob) = compile_and_prove(src_order_bits, &ProverConfig::default());
    assert_eq!(rep_ob.verdict, OvenVerdict::BurntWeak);
    assert!(
        !rep_ob.diagnostics.iter().any(|d| d.code == "W_ALGEBRA_AMBIGUOUS_PARAM"),
        "explicit order_bits must not emit W_ALGEBRA_AMBIGUOUS_PARAM"
    );
    let thm_ob = find_thm(&rep_ob, "eg_192");
    let est_ob = thm_ob.complexity.as_ref().unwrap();
    assert!((est_ob.overall_provable_bits - 96.0).abs() <= 0.1);
    assert_eq!(est_ob.components[0].estimator, "PollardRho/GGM(192-bit)");

    // 2. Explicit `secparam = lambda` + `Curve.P256` -> Baked, no warnings, no mismatch.
    let src_secparam = r#"
level L2
module SecParamOk(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  theorem eg_p256
    assuming DDH(G)
    claim: Real_EG ~= Ideal_EG
    bound: Adv(DDH(G))
  proof:
    Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))

  refine eg_p256:
    target: classical 128 bits
    params: G = P256
"#;
    let (_, rep_sp) = compile_and_prove(src_secparam, &ProverConfig::default());
    // Spec 15 F3: L2 opaque `by reduce` yields ParBaked while algebra param checks remain clean.
    assert_eq!(rep_sp.verdict, OvenVerdict::ParBaked, "diags: {:?}", rep_sp.diagnostics);
    assert!(!rep_sp.diagnostics.iter().any(|d| d.code == "W_ALGEBRA_AMBIGUOUS_PARAM"));
    assert!(!rep_sp.diagnostics.iter().any(|d| d.code == "E_REFINE_PARAM_MISMATCH"));

    // 3. Bare identifier `PrimeOrderGroup(lambda)` is NOT ambiguous!
    let src_lambda_ident = r#"
level L2
module LambdaIdent(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  theorem eg_lambda
    assuming DDH(G)
    claim: Real_EG ~= Ideal_EG
    bound: Adv(DDH(G))
  proof:
    Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    let (_, rep_li) = compile_and_prove(src_lambda_ident, &ProverConfig::default());
    assert_eq!(rep_li.verdict, OvenVerdict::ParBaked);
    assert!(
        !rep_li.diagnostics.iter().any(|d| d.code == "W_ALGEBRA_AMBIGUOUS_PARAM"),
        "PrimeOrderGroup(lambda) must NOT trigger W_ALGEBRA_AMBIGUOUS_PARAM"
    );

    // 4. Bare integer `PrimeOrderGroup(192)` emits W_ALGEBRA_AMBIGUOUS_PARAM AND still gives 96b!
    let src_bare = r#"
level L2
module BareInt(secparam lambda = 128):
  algebra G : PrimeOrderGroup(192)

  theorem eg_bare
    assuming DDH(G)
    claim: Real_EG ~= Ideal_EG
    bound: Adv(DDH(G))
  proof:
    Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    let (_, rep_bare) = compile_and_prove(src_bare, &ProverConfig::default());
    assert_eq!(rep_bare.verdict, OvenVerdict::BurntWeak);
    assert!(
        rep_bare.diagnostics.iter().any(|d| d.code == "W_ALGEBRA_AMBIGUOUS_PARAM"),
        "bare integer PrimeOrderGroup(192) must emit W_ALGEBRA_AMBIGUOUS_PARAM: {:?}",
        rep_bare.diagnostics
    );
    let est_bare = find_thm(&rep_bare, "eg_bare").complexity.as_ref().unwrap();
    assert!((est_bare.overall_provable_bits - 96.0).abs() <= 0.1);

    // 5. Cross-check mismatch: `order_bits = 256` with `Curve.P192` -> E_REFINE_PARAM_MISMATCH (Underbaked)
    let src_mismatch = r#"
level L2
module ParamMismatch(secparam lambda = 128):
  algebra G : PrimeOrderGroup(order_bits = 256)

  theorem eg_mismatch
    assuming DDH(G)
    claim: Real_EG ~= Ideal_EG
    bound: Adv(DDH(G))
  proof:
    Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))

  refine eg_mismatch:
    target: classical 128 bits
    params: G = Curve.P192
"#;
    let (_, rep_mm) = compile_and_prove(src_mismatch, &ProverConfig::default());
    assert_eq!(
        rep_mm.verdict,
        OvenVerdict::Underbaked,
        "mismatch must yield Underbaked, got: {:?}",
        rep_mm.diagnostics
    );
    assert!(
        rep_mm.diagnostics.iter().any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "expected E_REFINE_PARAM_MISMATCH, got: {:?}",
        rep_mm.diagnostics
    );
}

#[test]
fn step1_c02_p192_weak_benchmark_remains_burnt_weak_without_ambiguity_or_mismatch() {
    let c02_src = include_str!("../../../../benchmarks/v2/correctness_suite/cases/weak/c02_p192_weak.oven");
    let (_, rep) = compile_and_prove(c02_src, &ProverConfig::default());
    assert_eq!(
        rep.verdict,
        OvenVerdict::BurntWeak,
        "c02_p192_weak must remain BurntWeak, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E_COMPLEX_BELOW_TARGET"),
        "expected E_COMPLEX_BELOW_TARGET"
    );
    assert!(
        !rep.diagnostics.iter().any(|d| d.code == "W_ALGEBRA_AMBIGUOUS_PARAM"),
        "updated c02_p192_weak should use secparam = lambda without ambiguity warning"
    );
    assert!(
        !rep.diagnostics.iter().any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "updated c02_p192_weak must not emit E_REFINE_PARAM_MISMATCH"
    );
    let est = rep.theorems[0].complexity.as_ref().unwrap();
    assert!((est.overall_provable_bits - 96.0).abs() <= 0.1);
    assert_eq!(est.components[0].estimator, "PollardRho/GGM(P-192)");
}

// ============================================================================
// Step 2 — Typed Indistinguishability Operators (`===`, `~=_s`, `~=_c`)
// ============================================================================

#[test]
fn step2_typed_indistinguishability_operators_enforced() {
    // 1. Positive `===` with zero bound and exact rewrite
    let perf_ok = r#"
level L3
game Real_OTP:
  m <-$ Bits(128)
  k <-$ Bits(128)
  c = k xor m
  return c

game Ideal_OTP:
  u <-$ Bits(128)
  return u

theorem otp_perfect_eq
  claim: Real_OTP === Ideal_OTP
  bound: 0
proof:
  Real_OTP ~> Ideal_OTP by egg
"#;
    let (_, rep_ok) = compile_and_prove(perf_ok, &ProverConfig::default());
    assert_eq!(rep_ok.verdict, OvenVerdict::Baked, "diags: {:?}", rep_ok.diagnostics);
    assert_eq!(find_thm(&rep_ok, "otp_perfect_eq").regime, SecurityRegime::PerfectIT);

    // 2. Negative `===` with non-zero bound -> E_PROVER_PERF_NONZERO_BOUND (Burnt)
    let perf_nonzero = r#"
level L2
theorem perf_bad_bound
  claim: Real_G === Ideal_G
  bound: 1/4
proof:
  Real_G ~> Ideal_G by stat_tvd (birthday_bound) | loss: 1/4
"#;
    let (_, rep_pnz) = compile_and_prove(perf_nonzero, &ProverConfig::default());
    assert_eq!(rep_pnz.verdict, OvenVerdict::Burnt);
    assert!(rep_pnz
        .diagnostics
        .iter()
        .any(|d| d.code == "E_PROVER_PERF_NONZERO_BOUND"));

    // 3. Negative `===` with computational `by reduce` -> E_PROVER_PERF_NONZERO_BOUND (Burnt)
    let perf_reduce = r#"
level L2
theorem perf_with_reduce
  assuming DDH(G)
  claim: Real_G === Ideal_G
  bound: Adv(DDH(G))
proof:
  Real_G ~> Ideal_G by reduce DDH(G) using Red_G | loss: Adv(DDH(G))
"#;
    let (_, rep_pr) = compile_and_prove(perf_reduce, &ProverConfig::default());
    assert_eq!(rep_pr.verdict, OvenVerdict::Burnt);
    assert!(rep_pr
        .diagnostics
        .iter()
        .any(|d| d.code == "E_PROVER_PERF_NONZERO_BOUND"));

    // 4. Positive `~=_s` with stat_tvd / renyi / bad_event / h_coeff
    let stat_ok = r#"
level L2
theorem stat_ok_tvd
  claim: Real_S ~=_s Ideal_S
  bound: q^2 / 2^256
proof:
  Real_S ~> Ideal_S by stat_tvd (birthday_bound) | loss: q^2 / 2^256

theorem stat_ok_renyi
  claim: Real_R ~=_s Ideal_R
  bound: q^2 / 2^256
proof:
  Real_R ~> Ideal_R by renyi (alpha = 2) | loss: q^2 / 2^256

refine stat_ok_tvd:
  profile: q = 2^20

refine stat_ok_renyi:
  profile: q = 2^20
"#;
    let (_, rep_sok) = compile_and_prove(stat_ok, &ProverConfig::default());
    // Spec 15 F3: L2 `stat_tvd` / `renyi` pass structural checks and yield ParBaked until Core porting lands.
    assert_eq!(rep_sok.verdict, OvenVerdict::ParBaked, "diags: {:?}", rep_sok.diagnostics);

    // 5. Negative `~=_s` with computational assumption -> E_PROVER_STAT_COMPUTATIONAL_ASSUMP (Burnt)
    let stat_comp_assump = r#"
level L2
theorem stat_bad_assump
  assuming DDH(G)
  claim: Real_S ~=_s Ideal_S
  bound: Adv(DDH(G))
proof:
  Real_S ~> Ideal_S by reduce DDH(G) using Red_S | loss: Adv(DDH(G))
"#;
    let (_, rep_sca) = compile_and_prove(stat_comp_assump, &ProverConfig::default());
    assert_eq!(rep_sca.verdict, OvenVerdict::Burnt);
    assert!(rep_sca
        .diagnostics
        .iter()
        .any(|d| d.code == "E_PROVER_STAT_COMPUTATIONAL_ASSUMP"));

    // 6. `~=_c` with unbounded threat -> non-fatal warning W_PROVER_COMP_UNBOUNDED_THREAT
    let comp_unbounded = r#"
level L2
theorem comp_unb
  assuming DDH(G)
  threat unbounded adversary
  claim: Real_C ~=_c Ideal_C
  bound: Adv(DDH(G))
proof:
  Real_C ~> Ideal_C by reduce DDH(G) using Red_C | loss: Adv(DDH(G))
"#;
    let (_, rep_cu) = compile_and_prove(comp_unbounded, &ProverConfig::default());
    // Spec 15 F3: L2 opaque `by reduce` yields ParBaked while `W_PROVER_COMP_UNBOUNDED_THREAT` still fires.
    assert_eq!(rep_cu.verdict, OvenVerdict::ParBaked);
    assert!(
        rep_cu
            .diagnostics
            .iter()
            .any(|d| d.code == "W_PROVER_COMP_UNBOUNDED_THREAT"),
        "expected W_PROVER_COMP_UNBOUNDED_THREAT, got: {:?}",
        rep_cu.diagnostics
    );
}

// ============================================================================
// Step 3 — Claim Endpoint Resolution
// ============================================================================

#[test]
fn step3_claim_endpoint_resolution_l2_warn_l3_strict_and_game_decl_error() {
    let unbound_l2 = r#"
level L2
theorem unbound_at_l2
  claim: Ghost_Real ~= Ghost_Ideal
  bound: 0
proof:
  Ghost_Real ~> Ghost_Ideal by egg (otp_perfect)
"#;
    let (_, rep_l2) = compile_and_prove(unbound_l2, &ProverConfig::default());
    // Spec 15 F3: L2 `by egg (otp_perfect)` without concrete games yields ParBaked with W_PROVER_UNBOUND_GAME.
    assert_eq!(rep_l2.verdict, OvenVerdict::ParBaked);
    assert!(
        rep_l2
            .diagnostics
            .iter()
            .any(|d| d.code == "W_PROVER_UNBOUND_GAME"),
        "expected W_PROVER_UNBOUND_GAME at L2"
    );

    // L3 file without `game` blocks MUST ALWAYS fail with E_PROVER_UNBOUND_GAME (even without cli_strict)!
    let unbound_l3_legacy = r#"
level L3
theorem unbound_l3_legacy
  claim: Ghost_Real ~= Ghost_Ideal
  bound: 0
proof:
  Ghost_Real ~> Ghost_Ideal by egg (otp_perfect)
"#;
    let (_, rep_legacy) = compile_and_prove(unbound_l3_legacy, &ProverConfig::default());
    assert_eq!(
        rep_legacy.verdict,
        OvenVerdict::Underbaked,
        "L3 without game decls must unconditionally fail with E_PROVER_UNBOUND_GAME, got: {:?}",
        rep_legacy.diagnostics
    );
    assert!(
        rep_legacy
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNBOUND_GAME"),
        "expected E_PROVER_UNBOUND_GAME at L3 even without cli_strict, got: {:?}",
        rep_legacy.diagnostics
    );

    // Same L3 file WITH `cli_strict: true` -> E_PROVER_UNBOUND_GAME (Underbaked)!
    let strict_cfg = ProverConfig {
        cli_strict: true,
        ..ProverConfig::default()
    };
    let (_, rep_strict) = compile_and_prove(unbound_l3_legacy, &strict_cfg);
    assert_eq!(rep_strict.verdict, OvenVerdict::Underbaked);
    assert!(
        rep_strict
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNBOUND_GAME"),
        "expected E_PROVER_UNBOUND_GAME under cli_strict, got: {:?}",
        rep_strict.diagnostics
    );

    // L3 file WITH at least one `game` block declared -> unbound other endpoint fails even without cli_strict!
    let unbound_l3_with_game = r#"
level L3
game Real_Defined:
  k <-$ BitVec
  return k

theorem partial_bound_l3
  claim: Real_Defined === Ghost_Ideal
  bound: 0
proof:
  Real_Defined ~> Ghost_Ideal by egg (otp_perfect)
"#;
    let (_, rep_wg) = compile_and_prove(unbound_l3_with_game, &ProverConfig::default());
    assert_eq!(rep_wg.verdict, OvenVerdict::Underbaked);
    assert!(rep_wg
        .diagnostics
        .iter()
        .any(|d| d.code == "E_PROVER_UNBOUND_GAME" && d.message.contains("Ghost_Ideal")));

    // L3 with `cli_strict: true`: `Real(MyProto)` and `Ideal(Sim_P)` resolve when protocol + simulator are defined!
    let defined_proto_sim = r#"
level L3
functionality F_Id:
  parties: A, B
  on input(A, x):
    deliver(B, x)

protocol MyProto realizes F_Id:
  round 1:
    A -> B: x

simulator Sim_P for MyProto realizing F_Id:
  output 0

theorem proto_sim_resolved
  claim: Real(MyProto) === Ideal(Sim_P)
  bound: 0
proof:
  Real(MyProto) ~> Ideal(Sim_P) by egg (otp_perfect)
"#;
    let (_, rep_ps) = compile_and_prove(defined_proto_sim, &strict_cfg);
    // Endpoints `Real(MyProto)` and `Ideal(Sim_P)` resolve cleanly (no E_PROVER_UNBOUND_GAME),
    // while Spec 15 F3 flags the unchecked `by egg (otp_perfect)` hint at L3 as Underbaked.
    assert!(
        !rep_ps
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNBOUND_GAME"),
        "Real(MyProto) and Ideal(Sim_P) must resolve under cli_strict without E_PROVER_UNBOUND_GAME: {:?}",
        rep_ps.diagnostics
    );
    assert_eq!(rep_ps.verdict, OvenVerdict::Underbaked);
    assert!(rep_ps
        .diagnostics
        .iter()
        .any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC"));
}

// ============================================================================
// Step 4 — Verifiable `reduction` Blocks & Two-Endpoint Game Equivalence
// ============================================================================

#[test]
fn step4_positive_elgamal_ddh_reduction_direct_and_gexp_rewrite_and_additive() {
    // 1. Multiplicative ElGamal using `pk = g^a; c2 = m * pk^b` (requires `rw_gexp_mul` on real endpoint!)
    let src_mul = r#"
level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * pk^b
  return (pk, c1, c2)

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^c
  return (pk, c1, c2)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  c2 = m * z
  return (pk, c1, c2)

theorem elgamal_ddh_verified
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    let strict_cfg = ProverConfig {
        cli_strict: true,
        ..ProverConfig::default()
    };
    let (_, rep_mul) = compile_and_prove(src_mul, &strict_cfg);
    assert_eq!(
        rep_mul.verdict,
        OvenVerdict::Baked,
        "ElGamal->DDH with pk^b should prove Baked: {:?}",
        rep_mul.diagnostics
    );
    let hop = &find_thm(&rep_mul, "elgamal_ddh_verified").hops[0];
    assert_eq!(hop.status, HopStatus::Verified);
    let rtrace = hop
        .reduction_real_trace
        .as_ref()
        .expect("real endpoint trace must be attached");
    let itrace = hop
        .reduction_ideal_trace
        .as_ref()
        .expect("ideal endpoint trace must be attached");
    assert!(rtrace.replayed_valid);
    assert!(itrace.replayed_valid);
    assert!(
        !rtrace.steps.is_empty(),
        "pk^b vs g^(a*b) should produce non-empty rw_gexp_mul steps"
    );
    assert!(itrace.steps.is_empty(), "ideal endpoint should be 0-step canon identical");

    // 2. Reversed orientation (`Ideal_EG ~> Real_EG`) also verifies cleanly!
    let src_rev = r#"
level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, m * g^(a * b))

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, m * g^c)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  return (pk, c1, m * z)

theorem elgamal_ddh_reversed
  assuming DDH(G)
  claim: Ideal_EG ~=_c Real_EG
  bound: Adv(DDH(G))
proof:
  Ideal_EG ~> Real_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    let (_, rep_rev) = compile_and_prove(src_rev, &strict_cfg);
    assert_eq!(
        rep_rev.verdict,
        OvenVerdict::Baked,
        "reversed orientation ElGamal->DDH failed: {:?}",
        rep_rev.diagnostics
    );

    // 3. Additive group notation (`a * G`, `m + z`)
    let src_add = r#"
level L3
game Real_AddEG:
  a <-$ Z_q
  b <-$ Z_q
  return (a * G, b * G, m + (a * b) * G)

game Ideal_AddEG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (a * G, b * G, m + c * G)

reduction Red_AddEG(ch) for DDH(G):
  (pk, c1, z) = ch
  return (pk, c1, m + z)

theorem elgamal_additive_ddh
  assuming DDH(G)
  claim: Real_AddEG ~=_c Ideal_AddEG
  bound: Adv(DDH(G))
proof:
  Real_AddEG ~> Ideal_AddEG by reduce DDH(G) using Red_AddEG | loss: Adv(DDH(G))
"#;
    let (_, rep_add) = compile_and_prove(src_add, &strict_cfg);
    assert_eq!(
        rep_add.verdict,
        OvenVerdict::Baked,
        "additive ElGamal->DDH failed: {:?}",
        rep_add.diagnostics
    );
}

#[test]
fn step4_positive_prf_ind_cpa_challenge_and_functional_oracle_and_user_assumption() {
    let strict_cfg = ProverConfig {
        cli_strict: true,
        ..ProverConfig::default()
    };

    // 1. Functional-oracle parameter passing `reduction Red_PRF_CPA(f) for PRF:` (fresh sample ideal)
    let src_oracle_fresh = r#"
level L3
game Real_CPA:
  k <-$ Bits(lambda)
  r <-$ Bits(lambda)
  y = F(k, r)
  c = y xor m
  return (r, c)

game H_Rand:
  r <-$ Bits(lambda)
  y <-$ Bits(lambda)
  c = y xor m
  return (r, c)

reduction Red_PRF_CPA(f) for PRF:
  r <-$ Bits(lambda)
  y = f(r)
  c = y xor m
  return (r, c)

theorem prf_cpa_oracle_fresh
  assuming PRF
  claim: Real_CPA ~=_c H_Rand
  bound: Adv(PRF)
proof:
  Real_CPA ~> H_Rand by reduce PRF using Red_PRF_CPA | loss: Adv(PRF)
"#;
    let (_, rep_of) = compile_and_prove(src_oracle_fresh, &strict_cfg);
    assert_eq!(
        rep_of.verdict,
        OvenVerdict::Baked,
        "PRF functional-oracle fresh-sample failed: {:?}",
        rep_of.diagnostics
    );
    let hop_of = &find_thm(&rep_of, "prf_cpa_oracle_fresh").hops[0];
    assert!(hop_of.reduction_real_trace.is_some());
    assert!(hop_of.reduction_ideal_trace.is_some());

    // 2. Functional-oracle parameter passing with `R(r)` ideal game
    let src_oracle_rf = r#"
level L3
game Real_CPA:
  k <-$ Bits(lambda)
  r <-$ Bits(lambda)
  c = F(k, r) xor m
  return (r, c)

game Ideal_CPA:
  r <-$ Bits(lambda)
  c = R(r) xor m
  return (r, c)

reduction Red_PRF_CPA(f) for PRF:
  r <-$ Bits(lambda)
  c = f(r) xor m
  return (r, c)

theorem prf_cpa_oracle_rf
  assuming PRF
  claim: Real_CPA ~=_c Ideal_CPA
  bound: Adv(PRF)
proof:
  Real_CPA ~> Ideal_CPA by reduce PRF using Red_PRF_CPA | loss: Adv(PRF)
"#;
    let (_, rep_rf) = compile_and_prove(src_oracle_rf, &strict_cfg);
    assert_eq!(
        rep_rf.verdict,
        OvenVerdict::Baked,
        "PRF functional-oracle R(r) failed: {:?}",
        rep_rf.diagnostics
    );

    // 3. Challenge-value PRF reduction + OTP rewrite to fully uniform Ideal
    let src_ch = r#"
level L3
game Real_CPA:
  k <-$ Bits(lambda)
  y = F(k, x)
  m <-$ Bits(lambda)
  c = y xor m
  return c

game Ideal_CPA:
  u <-$ Bits(lambda)
  return u

reduction Red_CPA_Ch(ch) for PRF:
  m <-$ Bits(lambda)
  c = ch xor m
  return c

theorem prf_cpa_challenge_to_uniform
  assuming PRF
  claim: Real_CPA ~=_c Ideal_CPA
  bound: Adv(PRF)
proof:
  Real_CPA ~> Ideal_CPA by reduce PRF using Red_CPA_Ch | loss: Adv(PRF)
"#;
    let (_, rep_ch) = compile_and_prove(src_ch, &strict_cfg);
    assert_eq!(
        rep_ch.verdict,
        OvenVerdict::Baked,
        "PRF challenge-value + OTP rewrite failed: {:?}",
        rep_ch.diagnostics
    );

    // 4. User-defined `assumption` with custom `game Real:` / `game Ideal:` overriding built-ins
    let src_custom = r#"
level L3
assumption MyCustomAssump:
  game Real:
    s <-$ BitVec
    return (s, mask_real(s))
  game Ideal:
    s <-$ BitVec
    t <-$ BitVec
    return (s, t)

game G_Start:
  s <-$ BitVec
  return (s, mask_real(s) xor m)

game G_End:
  s <-$ BitVec
  t <-$ BitVec
  return (s, t xor m)

reduction Red_Custom(ch) for MyCustomAssump:
  (u, v) = ch
  return (u, v xor m)

theorem custom_assump_verified
  assuming MyCustomAssump
  claim: G_Start ~=_c G_End
  bound: Adv(MyCustomAssump)
proof:
  G_Start ~> G_End by reduce MyCustomAssump using Red_Custom | loss: Adv(MyCustomAssump)
"#;
    let (_, rep_cust) = compile_and_prove(src_custom, &strict_cfg);
    assert_eq!(
        rep_cust.verdict,
        OvenVerdict::Baked,
        "user-defined assumption games failed: {:?}",
        rep_cust.diagnostics
    );
}

#[test]
fn step4_negative_broken_endpoints_and_capture_avoidance_and_opaque_reductions() {
    let strict_cfg = ProverConfig {
        cli_strict: true,
        ..ProverConfig::default()
    };

    // 1. Broken REAL endpoint -> E_PROVER_REDUCTION_ENDPOINT_MISMATCH (Burnt) naming `real`
    let bad_real = r#"
level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, m * g^(a + b))

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, m * g^c)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  return (pk, c1, m * z)

theorem bad_real_thm
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    let (_, rep_br) = compile_and_prove(bad_real, &strict_cfg);
    assert_eq!(rep_br.verdict, OvenVerdict::Burnt);
    assert!(
        rep_br.diagnostics.iter().any(|d| {
            d.code == "E_PROVER_REDUCTION_ENDPOINT_MISMATCH" && d.message.contains("real endpoint")
        }),
        "expected E_PROVER_REDUCTION_ENDPOINT_MISMATCH naming real endpoint, got: {:?}",
        rep_br.diagnostics
    );

    // 2. Broken IDEAL endpoint -> E_PROVER_REDUCTION_ENDPOINT_MISMATCH (Burnt) naming `ideal`
    let bad_ideal = r#"
level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, m * g^(a * b))

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, m * g^a)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  return (pk, c1, m * z)

theorem bad_ideal_thm
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    let (_, rep_bi) = compile_and_prove(bad_ideal, &strict_cfg);
    assert_eq!(rep_bi.verdict, OvenVerdict::Burnt);
    assert!(
        rep_bi.diagnostics.iter().any(|d| {
            d.code == "E_PROVER_REDUCTION_ENDPOINT_MISMATCH" && d.message.contains("ideal endpoint")
        }),
        "expected E_PROVER_REDUCTION_ENDPOINT_MISMATCH naming ideal endpoint, got: {:?}",
        rep_bi.diagnostics
    );

    // 3. Capture-avoidance: local variable `a` inside reduction does NOT collide with DDH's `a <-$ Z_q`!
    let capture_safe = r#"
level L3
game Real_EG:
  x <-$ Z_q
  y <-$ Z_q
  t = m * g^(x * y)
  return (g^x, g^y, t)

game Ideal_EG:
  x <-$ Z_q
  y <-$ Z_q
  z <-$ Z_q
  t = m * g^z
  return (g^x, g^y, t)

reduction Red_ReuseNameA(ch) for DDH(G):
  (pk, c1, z) = ch
  a = m * z
  return (pk, c1, a)

theorem capture_avoidance_ok
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_ReuseNameA | loss: Adv(DDH(G))
"#;
    let (_, rep_ca) = compile_and_prove(capture_safe, &strict_cfg);
    assert_eq!(
        rep_ca.verdict,
        OvenVerdict::Baked,
        "capture-avoiding alpha-renaming must prevent `a` collision: {:?}",
        rep_ca.diagnostics
    );

    // 4. Negative opaque reduction at L3 `--strict` -> E_PROVER_OPAQUE_REDUCTION (Underbaked)
    let opaque_l3 = r#"
level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  return (g^a, g^b, m * g^(a * b))

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  return (g^a, g^b, m * g^c)

theorem opaque_l3_thm
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using MissingRed | loss: Adv(DDH(G))
"#;
    // Fails even with default ProverConfig because both endpoints are defined games at L3!
    let (_, rep_op_def) = compile_and_prove(opaque_l3, &ProverConfig::default());
    assert_eq!(rep_op_def.verdict, OvenVerdict::Underbaked);
    assert!(
        rep_op_def
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_OPAQUE_REDUCTION"),
        "expected E_PROVER_OPAQUE_REDUCTION when both endpoints are defined games at L3: {:?}",
        rep_op_def.diagnostics
    );

    // Also fails with cli_strict even when endpoints are opaque!
    let opaque_l3_strict_only = r#"
level L3
theorem opaque_strict
  assuming DDH(G)
  claim: Real_X ~=_c Ideal_X
  bound: Adv(DDH(G))
proof:
  Real_X ~> Ideal_X by reduce DDH(G) using MissingRed | loss: Adv(DDH(G))
"#;
    let (_, rep_op_strict) = compile_and_prove(opaque_l3_strict_only, &strict_cfg);
    assert_eq!(rep_op_strict.verdict, OvenVerdict::Underbaked);
    assert!(rep_op_strict
        .diagnostics
        .iter()
        .any(|d| d.code == "E_PROVER_OPAQUE_REDUCTION"));

    // At L2, opaque reduction emits non-fatal warning W_PROVER_OPAQUE_REDUCTION
    let opaque_l2 = r#"
level L2
theorem opaque_l2_thm
  assuming DDH(G)
  claim: Real_X ~=_c Ideal_X
  bound: Adv(DDH(G))
proof:
  Real_X ~> Ideal_X by reduce DDH(G) using MissingRed | loss: Adv(DDH(G))
"#;
    let (_, rep_op_l2) = compile_and_prove(opaque_l2, &ProverConfig::default());
    // Spec 15 F3: L2 opaque reduction yields ParBaked with W_PROVER_OPAQUE_REDUCTION + W_PROVER_UNCHECKED_TACTIC.
    assert_eq!(rep_op_l2.verdict, OvenVerdict::ParBaked);
    assert!(rep_op_l2
        .diagnostics
        .iter()
        .any(|d| d.code == "W_PROVER_OPAQUE_REDUCTION"));
}
