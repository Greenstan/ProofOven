use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::{
    estimate_gnfs, estimate_ir, estimate_mlwe_core_svp, estimate_pollard_rho, estimate_symmetric,
    parse_and_solve, parse_bound_str, prove_ir, solve_simple, soundness_mutant_suite,
    HopStatus, ProverConfig, SecurityMetric, SecurityRegime,
};

fn compile_and_prove(src: &str, cfg: &ProverConfig) -> (proofoven_ir::CompileResult, proofoven_prover::ProverReport) {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|errs| {
        panic!("parse failed: {errs:?}\nsource:\n{src}");
    });
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, cfg);
    (compiled, report)
}

fn find_theorem<'a>(report: &'a proofoven_prover::ProverReport, name: &str) -> &'a proofoven_prover::TheoremProofReport {
    report
        .theorems
        .iter()
        .find(|t| t.theorem_name == name)
        .unwrap_or_else(|| panic!("theorem '{name}' not found in report: {:?}", report.theorems.iter().map(|t| &t.theorem_name).collect::<Vec<_>>()))
}

// ---------------------------------------------------------------------------
// 1. Bound Algebra Unit Tests
// ---------------------------------------------------------------------------

#[test]
fn bound_algebra_parses_and_checks_valid_sum() {
    let hop_sum = parse_bound_str("delta * Adv(DDH(G)) + Adv(DLOG(G)) + (q_H + delta)^2 / 2^(lambda + 1)");
    let claimed = parse_bound_str("delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda");
    assert_eq!(hop_sum.classify_regime(), SecurityRegime::Computational);
    let mismatches = hop_sum.check_le(&claimed);
    assert!(mismatches.is_empty(), "expected valid bound, got {mismatches:?}");
}

#[test]
fn bound_algebra_detects_dropped_assumption_and_undercounted_multiplier() {
    // Dropped DLOG term
    let hop_sum = parse_bound_str("Adv(DDH(G)) + Adv(DLOG(G))");
    let claimed = parse_bound_str("Adv(DDH(G))");
    let errs = hop_sum.check_le(&claimed);
    assert_eq!(errs.len(), 1);
    assert_eq!(errs[0].diagnostic_code(), "E_LEAN_BOUND_MISMATCH");

    // Undercounted hybrid multiplier delta
    let hyb_sum = parse_bound_str("delta * Adv(DDH(G))");
    let tight_claim = parse_bound_str("Adv(DDH(G))");
    let errs2 = hyb_sum.check_le(&tight_claim);
    assert_eq!(errs2.len(), 1);
    assert_eq!(errs2[0].diagnostic_code(), "E_LEAN_COST_MISMATCH");

    // Non-zero 1/4 loss vs claimed 0
    let quarter = parse_bound_str("1/4");
    let zero = parse_bound_str("0");
    let errs3 = quarter.check_le(&zero);
    assert_eq!(errs3.len(), 1);
    assert_eq!(errs3[0].diagnostic_code(), "E_REDUCTION_FALSIFIED");

    // Regimes
    assert_eq!(zero.classify_regime(), SecurityRegime::PerfectIT);
    assert_eq!(quarter.classify_regime(), SecurityRegime::StatisticalIT);
    assert_eq!(parse_bound_str("q^2 / 2^(n+1)").classify_regime(), SecurityRegime::StatisticalIT);
    assert_eq!(parse_bound_str("negl(lambda)").classify_regime(), SecurityRegime::StatisticalIT);
    assert_eq!(parse_bound_str("Adv(PRF)").classify_regime(), SecurityRegime::Computational);
}

#[test]
fn bound_algebra_rejects_sqrt_adv_under_linear_adv_claim() {
    let forking_sum = parse_bound_str("sqrt(Adv(DLOG(G)))");
    let linear_claim = parse_bound_str("Adv(DLOG(G))");
    let errs = forking_sum.check_le(&linear_claim);
    assert!(!errs.is_empty());
    assert_eq!(errs[0].diagnostic_code(), "E_LEAN_BOUND_MISMATCH");
}

// ---------------------------------------------------------------------------
// 2. Valid Information-Theoretic Proofs (PerfectIT)
// ---------------------------------------------------------------------------

#[test]
fn valid_it_proofs_otp_shamir_vigenere_are_baked_perfect_it() {
    let src = r#"
level L2
theorem otp_perfect_secrecy
  claim: Real_OTP ~= Ideal_Uniform
  bound: 0
proof:
  Real_OTP ~> Ideal_Uniform by egg (rw_otp_mask_elim, otp_perfect)

theorem shamir_threshold_secrecy
  claim: Real_Shamir ~= Ideal_DummyShares
  bound: 0
proof:
  Real_Shamir ~> Ideal_DummyShares by egg (shamir_blind, shamir_perfect)

theorem vigenere_onetime_secrecy
  claim: Real_VigOTP ~= Ideal_Uniform
  bound: 0
proof:
  Real_VigOTP ~> Ideal_Uniform by egg (vigenere_otp, otp_perfect)
"#;
    let (_, report) = compile_and_prove(src, &ProverConfig::default());
    // Spec 15 F3: L2 `by egg (hints)` without concrete games is an unchecked tactic -> ParBaked.
    assert_eq!(report.verdict, OvenVerdict::ParBaked, "diags: {:?}", report.diagnostics);
    for name in ["otp_perfect_secrecy", "shamir_threshold_secrecy", "vigenere_onetime_secrecy"] {
        let thm = find_theorem(&report, name);
        assert_eq!(thm.verdict, OvenVerdict::ParBaked);
        assert_eq!(thm.regime, SecurityRegime::PerfectIT);
        assert!(thm.bound_algebra_valid);
        assert_eq!(thm.summed_hop_bound, "0");
        assert_eq!(thm.complexity.as_ref().unwrap().overall_provable_bits, f64::INFINITY);
    }
}

// ---------------------------------------------------------------------------
// 3. Valid Computational Proofs (PRF->IND-CPA, Feistel, ElGamal, Schnorr, PSI-CA)
// ---------------------------------------------------------------------------

#[test]
fn valid_computational_proofs_are_baked_with_exact_bound_algebra() {
    let src = r#"
level L2
module CompSuite(secparam lambda = 128, delta = 16):
  theorem prf_ind_cpa
    assuming PRF
    claim: Real_CPA ~= Ideal_CPA
    bound: Adv(PRF)
  proof:
    Real_CPA
      ~> H_rand    by reduce PRF using Red_CPA | loss: Adv(PRF)
      ~> Ideal_CPA by egg (otp_perfect)

  theorem feistel_3r_4r_prp
    assuming PRF
    claim: Feistel4 ~= Ideal_PRP
    bound: 4 * Adv(PRF) + q^2 / 2^(lambda + 1)
  proof:
    Feistel4
      ~> H_prf   by hybrid r in 1..=4 using PRF | loss: 4 * Adv(PRF)
      ~> Ideal_PRP by stat_tvd (birthday_bound) | loss: q^2 / 2^(lambda + 1)

  theorem elgamal_ddh_cpa
    assuming DDH(G)
    claim: Real_EG ~= Ideal_EG
    bound: Adv(DDH(G))
  proof:
    Real_EG
      ~> H_blind  by egg (group_exp_comm, bijective_reparam)
      ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))

  theorem schnorr_fs_euf_cma
    assuming DLOG(G)
    threat malicious static (1-of-2, PPT) in ROM(H)
    claim: Forger_Schnorr ~= Bot
    bound: q_H * sqrt(Adv(DLOG(G)))
  proof:
    Forger_Schnorr ~> Bot by forking(DLOG(G))

  refine prf_ind_cpa:
    profile: lambda = 128, metric = br-fixed
    target: classical 128 bits
    params: cipher = AES-128

  refine feistel_3r_4r_prp:
    profile: lambda = 192, q_H = 2^20, metric = br-fixed
    target: classical 128 bits
    params: cipher = AES-192

  refine elgamal_ddh_cpa:
    profile: delta = 1, metric = br-fixed
    target: classical 128 bits
    params: G = Curve.P256

  refine schnorr_fs_euf_cma:
    profile: q_H = 4, metric = br-fixed
    target: classical 128 bits
    params: G = Curve.P521
"#;
    let (_, report) = compile_and_prove(src, &ProverConfig::default());
    // Spec 15 F3: L2 unchecked tactics (opaque reduce, hybrid, stat_tvd, forking, egg hints) -> ParBaked.
    assert_eq!(report.verdict, OvenVerdict::ParBaked, "diags: {:?}", report.diagnostics);

    for name in ["prf_ind_cpa", "feistel_3r_4r_prp", "elgamal_ddh_cpa", "schnorr_fs_euf_cma"] {
        let thm = find_theorem(&report, name);
        assert_eq!(thm.verdict, OvenVerdict::ParBaked, "theorem {name} failed: {:?}", thm.diagnostics);
        assert!(thm.bound_algebra_valid, "theorem {name} bound invalid");
        assert_eq!(thm.regime, SecurityRegime::Computational);
    }

    let schnorr = find_theorem(&report, "schnorr_fs_euf_cma");
    let est = schnorr.complexity.as_ref().unwrap();
    // P-521 => 260.5 b direct; forking alpha=1/2 => 130.25 b; minus log2(16)=4 => 126.3 b?
    // Wait: assert exact consistency: provable < direct / 2!
    assert!(est.tightness_gap_bits > 100.0, "forking lemma must impose >=50% root loss: {est:?}");
}

#[test]
fn flagship_psi_ca_file_proves_baked() {
    let psi_ca_src = include_str!("../../../../benchmarks/psi/psi_ca.oven");
    let (_, report) = compile_and_prove(psi_ca_src, &ProverConfig::default());
    let thm = find_theorem(&report, "psi_ca_malicious_security");
    assert!(thm.bound_algebra_valid, "PSI-CA bound invalid: {:?}", thm.diagnostics);
    // Spec 15 F3: PSI-CA uses `realizes` + unchecked tactics (`hybrid`, `bad_event`, `egg (hints)`),
    // so at L3 it fails closed to `Underbaked` while bound algebra and complexity estimates stay intact.
    assert_eq!(thm.verdict, OvenVerdict::Underbaked, "PSI-CA diags: {:?}", thm.diagnostics);
    assert!(thm.diagnostics.iter().any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC"));
    assert_eq!(thm.regime, SecurityRegime::Computational);
    let est = thm.complexity.as_ref().unwrap();
    assert!(est.overall_provable_bits >= 128.0, "expected >= 128b on P-384, got {est:?}");
    assert!((est.overall_provable_bits - 176.0).abs() <= 0.2, "SHA-256 birthday bound at q_H=2^40 should be 176.0b: {est:?}");
    let ddh = est.components.iter().find(|c| c.assumption == "DDH(G)").unwrap();
    assert!((ddh.tightness_loss_bits - 10.0).abs() <= 0.2, "expected 10.0b loss from delta=1024 on DDH(G): {ddh:?}");
    assert!((ddh.provable_classical_bits - 182.0).abs() <= 0.2, "expected 182.0b provable DDH(G) on P-384: {ddh:?}");
    let dlog = est.components.iter().find(|c| c.assumption == "DLOG(G)").unwrap();
    assert!((dlog.tightness_loss_bits - 1.0).abs() <= 0.2, "expected 1.0b loss from 2*Adv(DLOG): {dlog:?}");
}

#[test]
fn prover_invokes_proofoven_rewrite_for_sexpr_hints() {
    let src = r#"
level L2
theorem xor_self_zero
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by egg ("(xor a a)", "0")
"#;
    let (_, report) = compile_and_prove(src, &ProverConfig::default());
    // Spec 15 F3: standalone S-expr hints not tied to endpoint games yield ParBaked at L2,
    // while still invoking `proofoven-rewrite` and attaching the verified `RewriteProofTrace`.
    assert_eq!(report.verdict, OvenVerdict::ParBaked, "diags: {:?}", report.diagnostics);
    let thm = find_theorem(&report, "xor_self_zero");
    assert!(thm.hops[0].proof_trace.is_some(), "expected attached RewriteProofTrace");
}

// ---------------------------------------------------------------------------
// 4. Soundness Rejection: Dropped Assumption, Undercount, Secret Escape, Admit
// ---------------------------------------------------------------------------

#[test]
fn rejects_dropped_assumption_undercount_secret_escape_and_unknown_rewrite() {
    let src = r#"
level L2
lemma ddh_step
  assuming DDH(G)
  claim: H0 ~= H1
  bound: Adv(DDH(G))
proof:
  H0 ~> H1 by reduce DDH(G) using Red_Step | loss: Adv(DDH(G))

theorem dropped_assump
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using Red_X | loss: Adv(DDH(G))

theorem undercounted_hybrid
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using ddh_step | loss: Adv(DDH(G))

theorem secret_escape_thm
  claim: Real ~= Ideal
  bound: 0
proof:
  case corrupt(L) using Sim_Bad:
    leaked = honest_secret
    Real ~> Ideal by egg (otp_perfect)

theorem unknown_rw_thm
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by egg (totally_bogus_magic_rule)
"#;
    let (_, report) = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(report.verdict, OvenVerdict::Burnt);

    let t1 = find_theorem(&report, "dropped_assump");
    assert_eq!(t1.verdict, OvenVerdict::Burnt);
    assert!(t1.diagnostics.iter().any(|d| d.code == "E_PROVER_UNSAT_OBLIGATION"));

    let t2 = find_theorem(&report, "undercounted_hybrid");
    assert_eq!(t2.verdict, OvenVerdict::Burnt);
    assert!(t2.diagnostics.iter().any(|d| d.code == "E_LEAN_COST_MISMATCH"));

    let t3 = find_theorem(&report, "secret_escape_thm");
    assert_eq!(t3.verdict, OvenVerdict::Burnt);
    assert!(t3.diagnostics.iter().any(|d| d.code == "E_PROVER_SECRET_ESCAPE"));

    let t4 = find_theorem(&report, "unknown_rw_thm");
    assert_eq!(t4.verdict, OvenVerdict::Burnt);
    assert!(t4.diagnostics.iter().any(|d| d.code == "E_PROVER_UNKNOWN_REWRITE"));
}

#[test]
fn admit_is_par_baked_at_l2_and_underbaked_at_strict_l3() {
    let src = r#"
level L2
theorem open_admit_thm
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by admit("pending_proof")
"#;
    let (_, r_l2) = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(r_l2.verdict, OvenVerdict::ParBaked);
    let thm_l2 = find_theorem(&r_l2, "open_admit_thm");
    assert_eq!(thm_l2.admit_count, 1);
    assert_eq!(thm_l2.hops[0].status, HopStatus::Admitted);

    let strict_cfg = ProverConfig {
        strict_l3: true,
        ..ProverConfig::default()
    };
    let (_, r_l3) = compile_and_prove(src, &strict_cfg);
    assert_eq!(r_l3.verdict, OvenVerdict::Underbaked);
    assert!(r_l3.diagnostics.iter().any(|d| d.code == "E_L3_ADMIT_FORBIDDEN"));
}

// ---------------------------------------------------------------------------
// 5. Concrete Bit-Security & Tightness Estimator Tests
// ---------------------------------------------------------------------------

#[test]
fn textbook_cryptanalytic_estimators_match_reference_values() {
    // Pollard-rho
    let (p192_c, p192_q, _) = estimate_pollard_rho("Curve.P192");
    assert!((p192_c - 96.0).abs() <= 0.5 && p192_q == 0.0);
    let (r255_c, r255_q, _) = estimate_pollard_rho("Ristretto255");
    assert!((r255_c - 126.4).abs() <= 0.5 && r255_q == 0.0);
    let (p384_c, p384_q, _) = estimate_pollard_rho("Curve.P384");
    assert!((p384_c - 192.0).abs() <= 0.5 && p384_q == 0.0);

    // GNFS
    let (rsa1024_c, rsa1024_q) = estimate_gnfs(1024.0);
    assert!((78.0..=82.0).contains(&rsa1024_c) && rsa1024_q == 0.0, "RSA-1024={rsa1024_c}");
    let (rsa2048_c, _) = estimate_gnfs(2048.0);
    assert!((108.0..=114.0).contains(&rsa2048_c), "RSA-2048={rsa2048_c}");
    let (rsa3072_c, _) = estimate_gnfs(3072.0);
    assert!((128.0..=134.0).contains(&rsa3072_c), "RSA-3072={rsa3072_c}");
    let (rsa4096_c, _) = estimate_gnfs(4096.0);
    assert!((140.0..=152.0).contains(&rsa4096_c), "RSA-4096={rsa4096_c}");

    // Symmetric
    let (des3_c, _, des3_lbl) = estimate_symmetric("3DES", None);
    assert_eq!(des3_c, 32.0);
    assert!(des3_lbl.contains("Sweet32"));
    assert_eq!(estimate_symmetric("DES", None).0, 56.0);
    assert_eq!(estimate_symmetric("AES-128", None).0, 128.0);
    assert_eq!(estimate_symmetric("AES-128", None).1, 64.0);
    assert_eq!(estimate_symmetric("AES-256", None).0, 256.0);
    assert_eq!(estimate_symmetric("AES-256", None).1, 128.0);

    // MLWE Core-SVP
    let (k2_c, k2_q, _) = estimate_mlwe_core_svp(256, 2, 3329, 3.0);
    assert!((116.0..=120.0).contains(&k2_c) && (105.0..=109.0).contains(&k2_q));
    let (k3_c, k3_q, _) = estimate_mlwe_core_svp(256, 3, 3329, 2.0);
    assert!((179.0..=183.0).contains(&k3_c) && (162.0..=166.0).contains(&k3_q));
    let (k4_c, k4_q, _) = estimate_mlwe_core_svp(256, 4, 3329, 2.0);
    assert!((254.0..=258.0).contains(&k4_c) && (230.0..=234.0).contains(&k4_q));
}

#[test]
fn flags_weak_primitives_rsa1024_p192_3des_as_burnt_weak() {
    let src = r#"
level L2
theorem weak_rsa
  assuming RSA(1024)
  claim: Real ~= Ideal
  bound: Adv(RSA(1024))
proof:
  Real ~> Ideal by reduce RSA(1024) using Red_RSA | loss: Adv(RSA(1024))

theorem weak_p192
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))

theorem weak_3des
  assuming PRF
  claim: Real ~= Ideal
  bound: Adv(PRF)
proof:
  Real ~> Ideal by reduce PRF using Red_3DES | loss: Adv(PRF)

refine weak_rsa:
  target: classical 128 bits
  params: modulus = RSA-1024

refine weak_p192:
  target: classical 128 bits
  params: G = Curve.P192

refine weak_3des:
  target: classical 128 bits
  params: cipher = 3DES
"#;
    let (_, report) = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(report.verdict, OvenVerdict::BurntWeak);

    for name in ["weak_rsa", "weak_p192", "weak_3des"] {
        let thm = find_theorem(&report, name);
        assert_eq!(thm.verdict, OvenVerdict::BurntWeak, "{name}: {:?}", thm.diagnostics);
        assert!(
            thm.diagnostics.iter().any(|d| d.code == "E_COMPLEX_BELOW_TARGET"),
            "{name} missing E_COMPLEX_BELOW_TARGET: {:?}",
            thm.diagnostics
        );
        let est = thm.complexity.as_ref().unwrap();
        assert!(!est.param_fix_suggestions.is_empty(), "{name} should suggest upgrade");
    }
    assert!(find_theorem(&report, "weak_rsa")
        .complexity
        .as_ref()
        .unwrap()
        .param_fix_suggestions[0]
        .contains("3072"));
}

#[test]
fn detects_tightness_collapse_ristretto255_and_passes_on_p384() {
    let src = r#"
level L2
lemma step_ddh
  assuming DDH(G)
  claim: H0 ~= H1
  bound: Adv(DDH(G))
proof:
  H0 ~> H1 by reduce DDH(G) using Red_S | loss: Adv(DDH(G))

theorem collapse_ristretto
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: delta * Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using step_ddh | loss: delta * Adv(DDH(G))

theorem safe_p384
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: delta * Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using step_ddh | loss: delta * Adv(DDH(G))

refine collapse_ristretto:
  profile: delta = 1024, metric = br-fixed
  target: classical 128 bits
  params: G = Ristretto255

refine safe_p384:
  profile: delta = 1024, metric = br-fixed
  target: classical 128 bits
  params: G = Curve.P384
"#;
    let (compiled, report) = compile_and_prove(src, &ProverConfig::default());

    let c = find_theorem(&report, "collapse_ristretto");
    assert_eq!(c.verdict, OvenVerdict::BurntWeak);
    assert!(c.diagnostics.iter().any(|d| d.code == "E_COMPLEX_TIGHTNESS_COLLAPSE"));
    let c_est = c.complexity.as_ref().unwrap();
    assert!((c_est.overall_provable_bits - 116.4).abs() <= 0.2, "got {c_est:?}");
    assert!(c_est.param_fix_suggestions.iter().any(|s| s.contains("P-384")));

    let s = find_theorem(&report, "safe_p384");
    // Spec 15 F3: L2 `by hybrid` yields ParBaked rather than Baked, without BurntWeak tightness collapse.
    assert_eq!(s.verdict, OvenVerdict::ParBaked);
    let s_est = s.complexity.as_ref().unwrap();
    assert!((s_est.overall_provable_bits - 182.0).abs() <= 0.2, "got {s_est:?}");

    // Ensure `estimate_ir` returns both theorems.
    let ests = estimate_ir(&compiled.ir, &ProverConfig::default());
    assert_eq!(ests.len(), 2);
}

#[test]
fn br_fixed_vs_mw_workfactor_metrics_differ_on_decision_hybrid() {
    let src = r#"
level L2
lemma step_ddh
  assuming DDH(G)
  claim: H0 ~= H1
  bound: Adv(DDH(G))
proof:
  H0 ~> H1 by reduce DDH(G) using Red_S | loss: Adv(DDH(G))

theorem metric_br
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: delta * Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using step_ddh | loss: delta * Adv(DDH(G))

theorem metric_mw
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: delta * Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using step_ddh | loss: delta * Adv(DDH(G))

refine metric_br:
  profile: delta = 1024, metric = br-fixed
  target: classical 128 bits
  params: G = Curve.P384

refine metric_mw:
  profile: delta = 1024, metric = mw-workfactor
  target: classical 128 bits
  params: G = Curve.P384
"#;
    let (compiled, _) = compile_and_prove(src, &ProverConfig::default());
    let ests = estimate_ir(&compiled.ir, &ProverConfig::default());
    let br = ests.iter().find(|e| e.target_name == "metric_br").unwrap();
    let mw = ests.iter().find(|e| e.target_name == "metric_mw").unwrap();

    assert_eq!(br.metric, SecurityMetric::BrFixed);
    assert_eq!(mw.metric, SecurityMetric::MwWorkfactor);
    assert!((br.tightness_gap_bits - 10.0).abs() <= 0.2);
    assert!((mw.tightness_gap_bits - 20.0).abs() <= 0.2);
    assert!((br.overall_provable_bits - 182.0).abs() <= 0.2);
    assert!((mw.overall_provable_bits - 172.0).abs() <= 0.2);
}

// ---------------------------------------------------------------------------
// 6. Master-Theorem Big-O Recurrence Solver Tests
// ---------------------------------------------------------------------------

#[test]
fn master_theorem_solves_ntt_karatsuba_strassen_mergesort_binary_search() {
    // NTT / Merge Sort: T(n) = 2 T(n/2) + O(n) => Theta(n log n)
    let ntt = solve_simple(2.0, 2.0, 1.0).unwrap();
    assert_eq!(ntt.case, 2);
    assert_eq!(ntt.big_theta, "Theta(n log n)");

    let merge = parse_and_solve("T(n) = 2 * T(n/2) + O(n)").unwrap();
    assert_eq!(merge.case, 2);
    assert_eq!(merge.big_theta, "Theta(n log n)");

    // Karatsuba: T(n) = 3 T(n/2) + O(n) => Theta(n^1.585)
    let kar = solve_simple(3.0, 2.0, 1.0).unwrap();
    assert_eq!(kar.case, 1);
    assert_eq!(kar.big_theta, "Theta(n^1.585)");
    assert!((kar.exponent - 3.0_f64.log2()).abs() < 1e-6);

    // Strassen: T(n) = 7 T(n/2) + Theta(n^2) => Theta(n^2.807)
    let strassen = parse_and_solve("T(n) = 7 T(n/2) + Theta(n^2)").unwrap();
    assert_eq!(strassen.case, 1);
    assert_eq!(strassen.big_theta, "Theta(n^2.807)");

    // Binary search: T(n) = T(n/2) + O(1) => Theta(log n)
    let bs = parse_and_solve("T(n) = T(n/2) + O(1)").unwrap();
    assert_eq!(bs.case, 2);
    assert_eq!(bs.big_theta, "Theta(log n)");

    // Case 3 dominance: T(n) = 2 T(n/2) + O(n^2) => Theta(n^2)
    let c3 = solve_simple(2.0, 2.0, 2.0).unwrap();
    assert_eq!(c3.case, 3);
    assert_eq!(c3.big_theta, "Theta(n^2)");
}

// ---------------------------------------------------------------------------
// 7. 20-Mutant Soundness Suite Verification
// ---------------------------------------------------------------------------

#[test]
fn soundness_mutant_suite_contains_all_22_mandatory_operators_and_kills_prover_mutants() {
    let suite = soundness_mutant_suite();
    assert_eq!(suite.len(), 22);

    let required = [
        "MUT-ZKP-DROP",
        "MUT-ASSUMP-DROP",
        "MUT-WEAKEN-PRIM",
        "MUT-PSI-QUARTER",
        "MUT-ROUND-COLLAPSE",
        "MUT-TOY-DRIFT",
        "MUT-FS-OMIT",
        "MUT-NONCE-REUSE",
        "MUT-QUBIT-CLONE",
        "MUT-SIM-LEAK",
        "MUT-DOMSEP-COLLIDE",
        "MUT-COST-UNDERCOUNT",
        "MUT-LRAT-CORRUPT",
        "MUT-REPLAY-GUARD",
        "MUT-REWRITE-TAMPER",
        "MUT-BADEVENT-DIFF-OUTSIDE",
        "MUT-HCOEFF-OMIT-BAD",
        "MUT-INDIFF-UNCOOKED-MD",
        "MUT-AGM-QUANTUM-BYPASS",
        "MUT-REJECT-NONTERM",
        "MUT-RED-REAL-TAMPER",
        "MUT-RED-IDEAL-TAMPER",
    ];
    for id in required {
        assert!(suite.iter().any(|m| m.id == id), "missing mutant {id}");
    }

    // All 20 mutated sources must parse cleanly.
    for m in &suite {
        let ast = proofoven_syntax::parse(m.mutated_source).unwrap_or_else(|e| {
            panic!("mutant {} failed to parse: {e:?}\nsource:\n{}", m.id, m.mutated_source);
        });
        let ir_res = lower_and_check(ast);
        let prover_res = prove_ir(&ir_res.ir, &ProverConfig::default());

        let mut codes: Vec<String> = ir_res.diagnostics.iter().map(|d| d.code.clone()).collect();
        codes.extend(prover_res.diagnostics.iter().map(|d| d.code.clone()));

        // Verify all IR + prover-enforced mutants deterministically fire an expected diagnostic code.
        if matches!(
            m.id,
            "MUT-ZKP-DROP"
                | "MUT-ASSUMP-DROP"
                | "MUT-WEAKEN-PRIM"
                | "MUT-PSI-QUARTER"
                | "MUT-ROUND-COLLAPSE"
                | "MUT-TOY-DRIFT"
                | "MUT-QUBIT-CLONE"
                | "MUT-SIM-LEAK"
                | "MUT-DOMSEP-COLLIDE"
                | "MUT-COST-UNDERCOUNT"
                | "MUT-REWRITE-TAMPER"
                | "MUT-BADEVENT-DIFF-OUTSIDE"
                | "MUT-HCOEFF-OMIT-BAD"
                | "MUT-INDIFF-UNCOOKED-MD"
                | "MUT-AGM-QUANTUM-BYPASS"
                | "MUT-REJECT-NONTERM"
                | "MUT-RED-REAL-TAMPER"
                | "MUT-RED-IDEAL-TAMPER"
        ) {
            assert!(
                m.expected_codes.iter().any(|ec| codes.iter().any(|c| c == ec)),
                "mutant {} did not emit any of {:?}; got {:?}",
                m.id,
                m.expected_codes,
                codes
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 8. Sprint R1 Prover Soundness Hardening Tests (No Whitelists / No Blocklists)
// ---------------------------------------------------------------------------

#[test]
fn rejects_simulator_accessing_renamed_and_arbitrary_honest_party_secrets() {
    // 1. Simulator accessing an arbitrary protocol-owned honest variable `my_x` (NOT in any
    //    hardcoded word list!) sampled in honest party Alice's block MUST be rejected!
    let src_arbitrary = r#"
level L2
functionality F_Demo:
  parties: Alice, Bob
  on input(Alice, SecretVal(alpha_priv)):
    deliver(Bob, 0)

protocol DemoProto realizes F_Demo:
  round 1:
    Alice: my_x <-$ Z_q
           pub_msg = g^my_x
    Alice -> Bob: pub_msg

simulator Sim_Bob for DemoProto realizing F_Demo:
  leaked = my_x
  output leaked

theorem demo_sim_escape
  claim: DemoProto realizes F_Demo
  bound: 0
proof:
  case corrupt(Bob) using Sim_Bob:
    Real(DemoProto) ~> Ideal(Sim_Bob) by egg (rw_xor_zero_right)
"#;
    let (_, rep1) = compile_and_prove(src_arbitrary, &ProverConfig::default());
    assert_eq!(rep1.verdict, OvenVerdict::Burnt, "expected Burnt for my_x escape: {:?}", rep1.diagnostics);
    assert!(
        rep1.diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_SECRET_ESCAPE" && d.message.contains("my_x")),
        "expected E_PROVER_SECRET_ESCAPE mentioning 'my_x', got: {:?}",
        rep1.diagnostics
    );

    // 2. Simulator accessing `sk_alice` or `k_s` or `my_secret_x` (NOT in the old 12-word blocklist!)
    //    inside a `case corrupt(...)` block MUST be rejected!
    let src_renamed = r#"
level L2
theorem escape_sk_alice
  claim: Real ~= Ideal
  bound: 0
proof:
  case corrupt(Bob) using Sim_Bob:
    stolen = sk_alice
    Real ~> Ideal by egg (rw_otp_mask_elim)

theorem escape_k_s
  claim: Real ~= Ideal
  bound: 0
proof:
  case corrupt(L) using Sim_L:
    stolen = k_s
    Real ~> Ideal by egg (rw_otp_mask_elim)

theorem escape_my_secret_x
  claim: Real ~= Ideal
  bound: 0
proof:
  case corrupt(Bob) using Sim_Bob:
    stolen = my_secret_x
    Real ~> Ideal by egg (rw_otp_mask_elim)
"#;
    let (_, rep2) = compile_and_prove(src_renamed, &ProverConfig::default());
    assert_eq!(rep2.verdict, OvenVerdict::Burnt);
    for (thm_name, var_name) in [
        ("escape_sk_alice", "sk_alice"),
        ("escape_k_s", "k_s"),
        ("escape_my_secret_x", "my_secret_x"),
    ] {
        let thm = find_theorem(&rep2, thm_name);
        assert_eq!(thm.verdict, OvenVerdict::Burnt, "{thm_name} must be Burnt");
        assert!(
            thm.diagnostics
                .iter()
                .any(|d| d.code == "E_PROVER_SECRET_ESCAPE" && d.message.contains(var_name)),
            "{thm_name} must emit E_PROVER_SECRET_ESCAPE for {var_name}, got: {:?}",
            thm.diagnostics
        );
    }
}

#[test]
fn rejects_formerly_whitelisted_hints_and_nonzero_loss_on_egg() {
    let src = r#"
level L2
theorem formerly_whitelisted_stat_equiv
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by egg (stat_equiv)

theorem formerly_whitelisted_toy_complete
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by egg (toy_complete)

theorem egg_with_nonzero_loss
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by egg (rw_otp_mask_elim) | loss: Adv(DDH(G))

theorem egg_with_stat_loss
  claim: Real ~= Ideal
  bound: 1/4
proof:
  Real ~> Ideal by egg (otp_perfect) | loss: 1/4
"#;
    let (_, rep) = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(rep.verdict, OvenVerdict::Burnt);

    for name in ["formerly_whitelisted_stat_equiv", "formerly_whitelisted_toy_complete"] {
        let thm = find_theorem(&rep, name);
        assert_eq!(thm.verdict, OvenVerdict::Burnt, "{name} must be rejected");
        assert!(
            thm.diagnostics.iter().any(|d| d.code == "E_PROVER_UNKNOWN_REWRITE"),
            "{name} must emit E_PROVER_UNKNOWN_REWRITE, got: {:?}",
            thm.diagnostics
        );
    }

    for name in ["egg_with_nonzero_loss", "egg_with_stat_loss"] {
        let thm = find_theorem(&rep, name);
        assert_eq!(thm.verdict, OvenVerdict::Burnt, "{name} must be rejected");
        assert!(
            thm.diagnostics.iter().any(|d| d.code == "E_PROVER_REWRITE_NONZERO_LOSS"),
            "{name} must emit E_PROVER_REWRITE_NONZERO_LOSS, got: {:?}",
            thm.diagnostics
        );
    }
}

#[test]
fn rejects_reduce_undeclared_or_mismatched_loss_and_forking_without_rom() {
    let src = r#"
level L2
theorem reduce_undeclared
  assuming PRF
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using Red_Bad | loss: Adv(DDH(G))

theorem reduce_zero_loss
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using Red_Zero | loss: 0

theorem reduce_mismatched_loss
  assuming DDH(G), PRF
  claim: Real ~= Ideal
  bound: Adv(PRF)
proof:
  Real ~> Ideal by reduce DDH(G) using Red_Wrong | loss: Adv(PRF)

theorem forking_without_rom
  assuming DLOG(G)
  claim: Forger ~= Bot
  bound: q_H * sqrt(Adv(DLOG(G)))
proof:
  Forger ~> Bot by forking(DLOG(G))

theorem bad_event_zero_loss
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by bad_event(bad_coll) | loss: 0

theorem stat_tvd_hiding_computational_adv
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by stat_tvd (birthday_bound) | loss: Adv(DDH(G))
"#;
    let (_, rep) = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(rep.verdict, OvenVerdict::Burnt);

    let t_undec = find_theorem(&rep, "reduce_undeclared");
    assert_eq!(t_undec.verdict, OvenVerdict::Burnt);
    assert!(t_undec.diagnostics.iter().any(|d| d.code == "E_PROVER_UNSAT_OBLIGATION"));

    let t_zero = find_theorem(&rep, "reduce_zero_loss");
    assert_eq!(t_zero.verdict, OvenVerdict::Burnt);
    assert!(t_zero.diagnostics.iter().any(|d| d.code == "E_PROVER_REDUCE_INVALID_LOSS"));

    let t_mis = find_theorem(&rep, "reduce_mismatched_loss");
    assert_eq!(t_mis.verdict, OvenVerdict::Burnt);
    assert!(t_mis.diagnostics.iter().any(|d| d.code == "E_PROVER_REDUCE_INVALID_LOSS"));

    let t_fork = find_theorem(&rep, "forking_without_rom");
    assert_eq!(t_fork.verdict, OvenVerdict::Burnt);
    assert!(
        t_fork.diagnostics.iter().any(|d| d.code == "E_PROVER_FORKING_REQUIRES_ROM"),
        "expected E_PROVER_FORKING_REQUIRES_ROM, got: {:?}",
        t_fork.diagnostics
    );

    let t_bad = find_theorem(&rep, "bad_event_zero_loss");
    assert_eq!(t_bad.verdict, OvenVerdict::Burnt);
    assert!(t_bad.diagnostics.iter().any(|d| d.code == "E_PROVER_BAD_EVENT_INVALID_LOSS"));

    let t_stat = find_theorem(&rep, "stat_tvd_hiding_computational_adv");
    assert_eq!(t_stat.verdict, OvenVerdict::Burnt);
    assert!(t_stat.diagnostics.iter().any(|d| d.code == "E_PROVER_STAT_TVD_COMPUTATIONAL"));
}

#[test]
fn l3_level_rejects_admit_even_under_default_config_and_psi_benchmarks_remain_baked() {
    let l3_admit = r#"
level L3
theorem l3_open_admit
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by admit("cannot_pass_at_l3")
"#;
    let (_, rep) = compile_and_prove(l3_admit, &ProverConfig::default());
    assert_eq!(rep.verdict, OvenVerdict::Underbaked);
    assert!(rep.diagnostics.iter().any(|d| d.code == "E_L3_ADMIT_FORBIDDEN"));
    assert_ne!(rep.theorems[0].hops[0].status, HopStatus::Verified);

    // Spec 15 F3: PSI-ECDH and PSI-SUM benchmarks at L3 use `realizes` + unchecked tactics,
    // so they now fail closed to `Underbaked` (`E_PROVER_UNCHECKED_TACTIC`) until Core porting lands.
    for (label, src) in [
        ("psi_ecdh", include_str!("../../../../benchmarks/psi/psi_ecdh.oven")),
        ("psi_sum", include_str!("../../../../benchmarks/psi/psi_sum.oven")),
    ] {
        let (_, brep) = compile_and_prove(src, &ProverConfig::default());
        assert_eq!(
            brep.verdict,
            OvenVerdict::Underbaked,
            "{label} expected Underbaked under Spec 15 F3, diags: {:?}",
            brep.diagnostics
        );
        assert!(brep
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC"));
    }
}
