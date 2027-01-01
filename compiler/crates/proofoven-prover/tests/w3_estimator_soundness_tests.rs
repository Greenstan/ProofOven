//! Wave W3 Stage 3 Track C comprehensive estimator & prover soundness regression tests.

use std::collections::BTreeSet;

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::estimator::{
    estimate_gnfs, estimate_mlwe_core_svp_log2_q, estimate_sis_core_svp,
    estimate_theorem_with_issues, estimate_theorem_with_issues_forked, ResolvedAssumptionArg,
};
use proofoven_prover::{
    parse_bound_str, prove_ir, AdvKey, BoundExpr, ProverConfig, ProverReport, RefineProfile,
    SecurityMetric, SymCoeff,
};

fn compile_and_prove(src: &str, cfg: &ProverConfig) -> ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(&compiled.ir, cfg)
}

fn find_thm<'a>(rep: &'a ProverReport, name: &str) -> &'a proofoven_prover::TheoremProofReport {
    rep.theorems
        .iter()
        .find(|t| t.theorem_name == name)
        .unwrap_or_else(|| {
            panic!(
                "theorem '{name}' not found; available: {:?}",
                rep.theorems
                    .iter()
                    .map(|t| &t.theorem_name)
                    .collect::<Vec<_>>()
            )
        })
}

#[test]
fn aud_est_1_union_bound_four_128_bit_terms_is_126() {
    let b = parse_bound_str("Adv(PRF(AES128)) + Adv(PRP(AES128)) + Adv(DDH(P256)) + Adv(RSA(3072))");
    let mut prof = RefineProfile::default();
    prof.target_bits = Some(128.0);
    let (est, issues) = estimate_theorem_with_issues("ub4", &b, &prof, &ProverConfig::default(), false);
    assert!(issues.is_empty(), "unexpected issues: {issues:?}");
    assert_eq!(est.overall_provable_bits, 126.0, "{est:?}");
    assert!(!est.meets_target, "126.0 b must not meet 128.0 b target");

    // Single term stays unchanged (128.0 b).
    let b1 = parse_bound_str("Adv(PRF(AES128))");
    let (e1, _) = estimate_theorem_with_issues("ub1", &b1, &prof, &ProverConfig::default(), false);
    assert_eq!(e1.overall_provable_bits, 128.0);
    assert!(e1.meets_target);
}

#[test]
fn aud_est_2_no_upward_rounding_for_1_03_factor() {
    let b = parse_bound_str("1.03 * Adv(PRF(AES128))");
    let mut prof = RefineProfile::default();
    prof.target_bits = Some(128.0);
    let (est, issues) = estimate_theorem_with_issues("tight", &b, &prof, &ProverConfig::default(), false);
    assert!(issues.is_empty(), "unexpected issues: {issues:?}");
    assert_eq!(est.overall_provable_bits, 127.9, "must floor 127.957 -> 127.9, not round to 128.0");
    assert!(!est.meets_target, "127.957 b must not satisfy 128.0 b target");
    assert!(!est.components[0].meets_target);

    let src = r#"
level L2
import std.assump.PRF
import std.crypto.AES128

theorem near_128_fails
  assuming PRF(AES128)
  claim: Real_N ~= Ideal_N
  bound: 1.03 * Adv(PRF(AES128))
proof:
  Real_N ~> Ideal_N by reduce PRF(AES128) using Red_N | loss: 1.03 * Adv(PRF(AES128))
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let thm = find_thm(&rep, "near_128_fails");
    assert!(
        thm.diagnostics
            .iter()
            .any(|d| d.code == "E_COMPLEX_BELOW_TARGET" || d.code == "E_COMPLEX_TIGHTNESS_COLLAPSE"),
        "expected below-target / tightness diagnostic: {:?}",
        thm.diagnostics
    );
    assert_eq!(thm.verdict, OvenVerdict::BurntWeak);
}

#[test]
fn aud_est_3_override_argument_matching_is_exact() {
    // DDH(P256) override must NOT apply to DDH(P384).
    let mut prof = RefineProfile::default();
    prof.target_bits = Some(128.0);
    prof.estimators
        .insert("DDH(P256)".to_string(), "PollardRho(P-256)".to_string());
    let (est384, issues384) = estimate_theorem_with_issues(
        "p384",
        &parse_bound_str("Adv(DDH(P384))"),
        &prof,
        &ProverConfig::default(),
        false,
    );
    assert!(issues384.is_empty(), "{issues384:?}");
    assert_eq!(est384.overall_provable_bits, 192.0);
    assert_eq!(est384.components[0].estimator, "PollardRho/GGM(P-384)");

    // DDH(P384) override must NOT apply to bare DDH.
    let mut prof2 = RefineProfile::default();
    prof2.estimators
        .insert("DDH(P384)".to_string(), "PollardRho(P-384)".to_string());
    let (est_bare, issues_bare) = estimate_theorem_with_issues(
        "bare_ddh",
        &parse_bound_str("Adv(DDH)"),
        &prof2,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est_bare.overall_provable_bits, 0.0);
    assert!(
        issues_bare.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"),
        "expected missing-param error on bare DDH: {issues_bare:?}"
    );
}

#[test]
fn aud_est_4_5_6_7_9_lambda_query_validation_and_module_scoping() {
    // AUD-EST-4: refine lambda=128 contradicting declared secparam lambda=40 clamps to 40 and errors.
    let src_mismatch = r#"
level L2
module LamConflict(secparam lambda = 40):
  theorem bad_lam
    claim: Real_L ~= Ideal_L
    bound: q_H / 2^lambda
  proof:
    Real_L ~> Ideal_L by stat_tvd | loss: q_H / 2^lambda

refine bad_lam:
  profile: lambda = 128, q_H = 2^10
"#;
    let rep = compile_and_prove(src_mismatch, &ProverConfig::default());
    let thm = find_thm(&rep, "bad_lam");
    let est = thm.complexity.as_ref().unwrap();
    assert_eq!(est.overall_provable_bits, 30.0, "must clamp lambda to 40: {est:?}");
    assert!(
        thm.diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "expected E_REFINE_PARAM_MISMATCH: {:?}",
        thm.diagnostics
    );

    // AUD-EST-5: negative / fractional query counts and contradictory case-only duplicates.
    let src_queries = r#"
level L2
theorem bad_queries
  claim: Real_Q ~= Ideal_Q
  bound: q_V / 2^256
proof:
  Real_Q ~> Ideal_Q by stat_tvd | loss: q_V / 2^256

refine bad_queries:
  profile: q_V = -16, Q_V = 2^40
"#;
    let rep_q = compile_and_prove(src_queries, &ProverConfig::default());
    let tq = find_thm(&rep_q, "bad_queries");
    assert!(
        tq.diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "expected invalid query count error: {:?}",
        tq.diagnostics
    );

    // AUD-EST-6: secparam lambda = 20 + 20 evaluates to 40.0; undeclared lambda errors with 0.0 b.
    let src_arith_lam = r#"
level L2
secparam lambda = 20 + 20
theorem arith_lam
  claim: Real_A ~= Ideal_A
  bound: q_H / 2^lambda
proof:
  Real_A ~> Ideal_A by stat_tvd | loss: q_H / 2^lambda

refine arith_lam:
  profile: q_H = 2^8
"#;
    let rep_a = compile_and_prove(src_arith_lam, &ProverConfig::default());
    let ta = find_thm(&rep_a, "arith_lam");
    assert_eq!(ta.complexity.as_ref().unwrap().overall_provable_bits, 32.0);

    let mut prof_no_lam = RefineProfile::default();
    prof_no_lam.target_bits = Some(128.0);
    prof_no_lam.q_h = Some(16.0);
    let (est_no_lam, issues_no_lam) = estimate_theorem_with_issues(
        "no_lam",
        &parse_bound_str("q_H / 2^lambda"),
        &prof_no_lam,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est_no_lam.overall_provable_bits, 0.0);
    assert!(!est_no_lam.meets_target);
    assert!(issues_no_lam.iter().any(|i| i.code == "E_NAME_UNDEFINED"));

    // AUD-EST-7: module A (lambda = 128) must NOT leak into module B (lambda = 40).
    let src_mod = r#"
level L2
module ModA(secparam lambda = 128):
  theorem thm_a
    claim: Real_A ~= Ideal_A
    bound: q_H / 2^lambda
  proof:
    Real_A ~> Ideal_A by stat_tvd | loss: q_H / 2^lambda

module ModB(secparam lambda = 40):
  theorem thm_b
    claim: Real_B ~= Ideal_B
    bound: q_H / 2^lambda
  proof:
    Real_B ~> Ideal_B by stat_tvd | loss: q_H / 2^lambda

refine thm_a:
  profile: q_H = 2^0

refine thm_b:
  profile: q_H = 2^0
"#;
    let rep_m = compile_and_prove(src_mod, &ProverConfig::default());
    assert_eq!(
        find_thm(&rep_m, "thm_a")
            .complexity
            .as_ref()
            .unwrap()
            .overall_provable_bits,
        128.0
    );
    assert_eq!(
        find_thm(&rep_m, "thm_b")
            .complexity
            .as_ref()
            .unwrap()
            .overall_provable_bits,
        40.0
    );

    // AUD-EST-9: `q` and `q_H` are separate.
    let mut prof_sep = RefineProfile::default();
    prof_sep.lambda = Some(256.0);
    prof_sep.q = Some(16.0);
    let (est_sep, issues_sep) = estimate_theorem_with_issues(
        "sep_qh",
        &parse_bound_str("q_H / 2^lambda"),
        &prof_sep,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est_sep.overall_provable_bits, 0.0);
    assert!(issues_sep.iter().any(|i| i.code == "E_NAME_UNDEFINED"));

    let mut prof_sep2 = RefineProfile::default();
    prof_sep2.lambda = Some(256.0);
    prof_sep2.q_h = Some(16.0);
    let (est_sep2, issues_sep2) = estimate_theorem_with_issues(
        "sep_q",
        &parse_bound_str("q / 2^lambda"),
        &prof_sep2,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est_sep2.overall_provable_bits, 0.0);
    assert!(issues_sep2.iter().any(|i| i.code == "E_NAME_UNDEFINED"));
}

#[test]
fn aud_est_01_04_and_deep_lat_07_statistical_terms() {
    // AUD-EST-01: recursive descent catches UNBOUND_GHOST_VAR inside product.
    let mut prof = RefineProfile::default();
    prof.q_h = Some(16.0);
    prof.delta = Some(4.0);
    let (est_ghost, issues_ghost) = estimate_theorem_with_issues(
        "ghost",
        &parse_bound_str("(q_H^2 * delta * UNBOUND_GHOST_VAR) / 2^256"),
        &prof,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(est_ghost.overall_provable_bits, 0.0);
    assert!(
        issues_ghost
            .iter()
            .any(|i| i.code == "E_NAME_UNDEFINED" && i.message.contains("UNBOUND_GHOST_VAR")),
        "{issues_ghost:?}"
    );

    // AUD-EST-04: stub RO output width `Bits(256)` does NOT supply `lambda`.
    let src_ro = r#"
level L2
stub H: Bytes -> Bits(256) as RandomOracle
theorem ro_no_lambda
  claim: Real_RO ~= Ideal_RO
  bound: q_H / 2^lambda
proof:
  Real_RO ~> Ideal_RO by stat_tvd | loss: q_H / 2^lambda

refine ro_no_lambda:
  profile: q_H = 16
"#;
    let rep_ro = compile_and_prove(src_ro, &ProverConfig::default());
    let tro = find_thm(&rep_ro, "ro_no_lambda");
    assert_eq!(tro.complexity.as_ref().unwrap().overall_provable_bits, 0.0);
    assert!(tro.diagnostics.iter().any(|d| d.code == "E_NAME_UNDEFINED"));

    // DEEP-LAT-07: q_H / 2^256 at q_H = 2^128 -> 0.0 b quantum.
    let mut p_lin = RefineProfile::default();
    p_lin.explicit_params.insert("q_H".to_string(), "2^128".to_string());
    p_lin.q_h = Some(2.0_f64.powi(128));
    let (e_lin, _) = estimate_theorem_with_issues(
        "lin_128",
        &parse_bound_str("q_H / 2^256"),
        &p_lin,
        &ProverConfig {
            quantum: true,
            ..ProverConfig::default()
        },
        false,
    );
    assert_eq!(e_lin.overall_provable_bits, 0.0);
    assert_eq!(e_lin.components[0].estimator, "GroverBound");

    // DEEP-LAT-07: q_H^2 / 2^256 at q_H = 2^86 -> 0.0 b quantum.
    let mut p_col = RefineProfile::default();
    p_col.explicit_params.insert("q_H".to_string(), "2^86".to_string());
    p_col.q_h = Some(2.0_f64.powi(86));
    let (e_col, _) = estimate_theorem_with_issues(
        "col_86",
        &parse_bound_str("q_H^2 / 2^256"),
        &p_col,
        &ProverConfig {
            quantum: true,
            ..ProverConfig::default()
        },
        false,
    );
    assert_eq!(e_col.overall_provable_bits, 0.0);
    assert_eq!(e_col.components[0].estimator, "BirthdayBound");

    // DEEP-LAT-07: q_H^3 / 2^256 accepted as QromBound.
    let mut p_cub = RefineProfile::default();
    p_cub.explicit_params.insert("q_H".to_string(), "2^20".to_string());
    p_cub.q_h = Some(2.0_f64.powi(20));
    let (e_cub, issues_cub) = estimate_theorem_with_issues(
        "cub_20",
        &parse_bound_str("q_H^3 / 2^256"),
        &p_cub,
        &ProverConfig::default(),
        false,
    );
    assert!(issues_cub.is_empty(), "{issues_cub:?}");
    assert_eq!(e_cub.components[0].estimator, "QromBound");
    assert_eq!(e_cub.components[0].direct_classical_bits, 196.0);
    assert_eq!(e_cub.components[0].direct_quantum_bits, Some(128.0));

    // Huge q_H = 2^2000 stays finite in log2 space and yields 0.0 b.
    let mut p_huge = RefineProfile::default();
    p_huge.explicit_params.insert("q_H".to_string(), "2^2000".to_string());
    p_huge.q_h = Some(f64::MAX);
    let (e_huge, issues_huge) = estimate_theorem_with_issues(
        "huge_qh",
        &parse_bound_str("q_H / 2^256"),
        &p_huge,
        &ProverConfig::default(),
        false,
    );
    assert!(issues_huge.is_empty(), "{issues_huge:?}");
    assert_eq!(e_huge.overall_provable_bits, 0.0);
}

#[test]
fn aud_est_02_07_08_10_13_and_deep_lat_13_s17_a_10() {
    // DEEP-LAT-13 + O4: GNFS NIST SP 800-57 Rev 5 calibration anchors.
    let check_gnfs = |bits: f64, expected: f64, tol: f64| {
        let (c, q) = estimate_gnfs(bits);
        assert!(
            (c - expected).abs() <= tol,
            "GNFS({bits}) = {c:.2}, expected {expected:.2} +/- {tol}"
        );
        assert_eq!(q, 0.0);
    };
    check_gnfs(512.0, 57.2, 0.2);
    check_gnfs(1024.0, 80.0, 0.01);
    check_gnfs(2048.0, 112.0, 0.01);
    let (gnfs_2900, _) = estimate_gnfs(2900.0);
    assert!(gnfs_2900 < 128.0 && (gnfs_2900 - 125.6).abs() <= 0.3, "GNFS(2900)={gnfs_2900}");
    check_gnfs(3072.0, 128.0, 0.01);
    check_gnfs(4096.0, 145.7, 0.3);
    check_gnfs(7680.0, 192.0, 0.01);
    check_gnfs(15360.0, 256.0, 0.01);
    assert_eq!(estimate_gnfs(f64::NAN), (0.0, 0.0));
    assert_eq!(estimate_gnfs(16.0), (0.0, 0.0));

    // AUD-EST-13: params: N = 2900 sets rsa_bits -> < 128.0 b.
    let src_rsa_n = r#"
level L2
import std.assump.RSA
theorem rsa_2900
  assuming RSA
  claim: Real_R ~= Ideal_R
  bound: Adv(RSA)
proof:
  Real_R ~> Ideal_R by reduce RSA using Red_R | loss: Adv(RSA)

refine rsa_2900:
  params: N = 2900
"#;
    let rep_rsa = compile_and_prove(src_rsa_n, &ProverConfig::default());
    let tr = find_thm(&rep_rsa, "rsa_2900");
    assert!(tr.complexity.as_ref().unwrap().overall_provable_bits < 128.0);
    assert_eq!(tr.verdict, OvenVerdict::BurntWeak);

    // DEEP-LAT-13: beta_sis = -5 -> (0.0, 0.0, 0).
    assert_eq!(estimate_sis_core_svp(256, 6, 8_380_417, -5.0), (0.0, 0.0, 0));

    // AUD-EST-02: bare numeric DDH(2048) rejected as ambiguous.
    let (e_amb, i_amb) = estimate_theorem_with_issues(
        "ddh_2048",
        &parse_bound_str("Adv(DDH(2048))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_amb.overall_provable_bits, 0.0);
    assert!(i_amb.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"));

    // Z_p^* DDH broken (Burnt), DLOG uses GNFS.
    let (e_zp_ddh, i_zp_ddh) = estimate_theorem_with_issues(
        "ddh_zp",
        &parse_bound_str("Adv(DDH(ZpStar(p=2048)))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_zp_ddh.overall_provable_bits, 0.0);
    assert_eq!(e_zp_ddh.components[0].estimator, "Broken(DDH-in-Zp*)");
    assert!(i_zp_ddh.iter().any(|i| i.verdict == OvenVerdict::Burnt));

    let (e_zp_dl, i_zp_dl) = estimate_theorem_with_issues(
        "dl_zp",
        &parse_bound_str("Adv(DLOG(ZpStar(p=2048)))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i_zp_dl.is_empty(), "{i_zp_dl:?}");
    assert_eq!(e_zp_dl.overall_provable_bits, 112.0);
    assert!(e_zp_dl.components[0].estimator.starts_with("GNFS-Zp*"));

    // Symmetric pairing breaks DDH.
    let mut prof_sym_pair = RefineProfile::default();
    prof_sym_pair.algebra_is_symmetric_pairing = true;
    let (e_sp, i_sp) = estimate_theorem_with_issues(
        "ddh_sym_pair",
        &parse_bound_str("Adv(DDH(G))"),
        &prof_sym_pair,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_sp.overall_provable_bits, 0.0);
    assert_eq!(e_sp.components[0].estimator, "Broken(DDH-in-SymmetricPairing)");
    assert!(i_sp.iter().any(|i| i.verdict == OvenVerdict::Burnt));

    // Pairing assumption on non-pairing-friendly curve (P256) fails Burnt; BLS12-381 succeeds.
    let (e_bdh_p256, i_bdh_p256) = estimate_theorem_with_issues(
        "bdh_p256",
        &parse_bound_str("Adv(BDH(P256))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_bdh_p256.overall_provable_bits, 0.0);
    assert_eq!(e_bdh_p256.components[0].estimator, "Inapplicable(non-pairing-curve)");
    assert!(i_bdh_p256.iter().any(|i| i.verdict == OvenVerdict::Burnt));

    let (e_bdh_bls, i_bdh_bls) = estimate_theorem_with_issues(
        "bdh_bls",
        &parse_bound_str("Adv(BDH(BLS12-381))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i_bdh_bls.is_empty(), "{i_bdh_bls:?}");
    assert!(e_bdh_bls.overall_provable_bits > 120.0);

    // AUD-EST-07/13: unrecognized group fails closed, never 128.0 b PollardRho/GGM.
    let mut prof_bad_g = RefineProfile::default();
    prof_bad_g.group_param = Some("Curve.Fake999".to_string());
    let (e_bg, i_bg) = estimate_theorem_with_issues(
        "bad_g",
        &parse_bound_str("Adv(DDH(G))"),
        &prof_bad_g,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_bg.overall_provable_bits, 0.0);
    assert_eq!(e_bg.components[0].estimator, "UnrecognizedGroup");
    assert!(i_bg.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"));

    // S17-A-10: GGH broken, LowOrder quantum-broken.
    let (e_ggh, i_ggh) = estimate_theorem_with_issues(
        "ggh_broken",
        &parse_bound_str("Adv(GGH)"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_ggh.overall_provable_bits, 0.0);
    assert_eq!(e_ggh.components[0].estimator, "Broken(ggh)");
    assert!(i_ggh.iter().any(|i| i.verdict == OvenVerdict::Burnt));

    let src_lo = r#"
level L2
theorem low_order_q
  assuming LowOrder
  threat malicious (QPT)
  claim: Real_LO ~= Ideal_LO
  bound: Adv(LowOrder)
proof:
  Real_LO ~> Ideal_LO by reduce LowOrder using Red_LO | loss: Adv(LowOrder)
"#;
    let rep_lo = compile_and_prove(src_lo, &ProverConfig::default());
    let tlo = find_thm(&rep_lo, "low_order_q");
    assert_eq!(tlo.verdict, OvenVerdict::Burnt);
    assert!(
        tlo.diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP")
    );

    // AUD-EST-08: notion-aware hash/MAC estimates + AUD-CA-2 hash_out_bits cap.
    for (expr, exp_c, exp_q) in [
        ("Adv(CRHF(HMAC_SHA256))", 128.0, 85.3),
        ("Adv(CRHF(SHA256))", 128.0, 85.3),
        ("Adv(CRHF(BLAKE3))", 128.0, 85.3),
        ("Adv(PRF(HMAC_SHA256))", 128.0, 128.0),
        ("Adv(OWF(BLAKE3))", 256.0, 128.0),
    ] {
        let (e, iss) = estimate_theorem_with_issues(
            expr,
            &parse_bound_str(expr),
            &RefineProfile::default(),
            &ProverConfig::default(),
            false,
        );
        assert!(iss.is_empty(), "{expr}: {iss:?}");
        assert_eq!(e.components[0].direct_classical_bits, exp_c, "{expr}: {e:?}");
        assert_eq!(e.components[0].direct_quantum_bits, Some(exp_q), "{expr}: {e:?}");
    }
    // FAM-29 (DS:EXT-GW5-153): Unkeyed hash `SHA256` cannot instantiate keyed `PRF` — must fail closed.
    let (e_unkeyed_prf, iss_unkeyed_prf) = estimate_theorem_with_issues(
        "Adv(PRF(SHA256))",
        &parse_bound_str("Adv(PRF(SHA256))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_unkeyed_prf.overall_provable_bits, 0.0);
    assert!(!e_unkeyed_prf.meets_target);
    assert!(
        iss_unkeyed_prf.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"),
        "expected E_REFINE_PARAM_MISMATCH for unkeyed PRF(SHA256), got {iss_unkeyed_prf:?}"
    );

    let mut prof_crhf_cap = RefineProfile::default();
    prof_crhf_cap.scheme_hash_out_bits = Some(64.0);
    let (e_cap, _) = estimate_theorem_with_issues(
        "crhf_cap",
        &parse_bound_str("Adv(CRHF(SHA256))"),
        &prof_crhf_cap,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_cap.components[0].direct_classical_bits, 32.0);
    assert_eq!(e_cap.components[0].direct_quantum_bits, Some(21.3));

    // AUD-EST-10: UnknownTerm/AsymptoticNegligible still trigger E_COMPLEX_BELOW_TARGET.
    let src_negl = r#"
level L2
theorem negl_below_target
  claim: Real_Neg ~= Ideal_Neg
  bound: negl(lambda)
proof:
  Real_Neg ~> Ideal_Neg by stat_tvd | loss: negl(lambda)
"#;
    let rep_neg = compile_and_prove(src_negl, &ProverConfig::default());
    let tn = find_thm(&rep_neg, "negl_below_target");
    assert!(
        tn.diagnostics
            .iter()
            .any(|d| d.code == "E_COMPLEX_BELOW_TARGET"),
        "AUD-EST-10: negl(lambda) must not skip E_COMPLEX_BELOW_TARGET: {:?}",
        tn.diagnostics
    );
}

#[test]
fn aud_est_05_06_07_11_deep_lat_01_02_03_05_06_and_r5_est_02_04() {
    // AUD-EST-05: MLWE(768) + partial params: n = 64 overrides preset.
    let src_partial = r#"
level L2
theorem mlwe_override_n
  assuming MLWE(768)
  claim: Real_M1 ~= Ideal_M1
  bound: Adv(MLWE(768))
proof:
  Real_M1 ~> Ideal_M1 by reduce MLWE(768) using Red_M1 | loss: Adv(MLWE(768))

theorem mlwe_override_eta
  assuming MLWE(768)
  claim: Real_M2 ~= Ideal_M2
  bound: Adv(MLWE(768))
proof:
  Real_M2 ~> Ideal_M2 by reduce MLWE(768) using Red_M2 | loss: Adv(MLWE(768))

refine mlwe_override_n:
  params: n = 64

refine mlwe_override_eta:
  params: eta = 10000
"#;
    let rep_p = compile_and_prove(src_partial, &ProverConfig::default());
    let m1 = find_thm(&rep_p, "mlwe_override_n");
    assert!(
        m1.complexity.as_ref().unwrap().overall_provable_bits < 100.0,
        "partial n=64 must override MLWE(768): {:?}",
        m1.complexity
    );
    let m2 = find_thm(&rep_p, "mlwe_override_eta");
    assert_eq!(m2.complexity.as_ref().unwrap().overall_provable_bits, 0.0);
    assert!(m2.diagnostics.iter().any(|d| d.code == "E_REFINE_PARAM_MISMATCH"));

    // AUD-EST-06: LWE with only sigma (missing n, q) must fail closed.
    let mut prof_lwe_inc = RefineProfile::default();
    prof_lwe_inc.param_sigma = Some(2.0);
    let (e_inc, i_inc) = estimate_theorem_with_issues(
        "lwe_inc",
        &parse_bound_str("Adv(LWE)"),
        &prof_lwe_inc,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_inc.overall_provable_bits, 0.0);
    assert!(i_inc.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"));

    // AUD-EST-07: LWE honors explicit m and secret_sigma.
    let mut prof_lwe_a = RefineProfile::default();
    prof_lwe_a.param_n = Some(512);
    prof_lwe_a.param_q_log2 = Some(3329.0_f64.log2());
    prof_lwe_a.param_sigma = Some(2.0);
    prof_lwe_a.param_m = Some(512);
    prof_lwe_a.param_secret_sigma = Some(2.0);

    let mut prof_lwe_b = prof_lwe_a.clone();
    prof_lwe_b.param_secret_sigma = Some(1.0);
    let (ea, ia) = estimate_theorem_with_issues(
        "lwe_a",
        &parse_bound_str("Adv(LWE)"),
        &prof_lwe_a,
        &ProverConfig::default(),
        false,
    );
    let (eb, ib) = estimate_theorem_with_issues(
        "lwe_b",
        &parse_bound_str("Adv(LWE)"),
        &prof_lwe_b,
        &ProverConfig::default(),
        false,
    );
    assert!(ia.is_empty() && ib.is_empty(), "{ia:?} {ib:?}");
    assert!(
        (ea.overall_provable_bits - eb.overall_provable_bits).abs() > 0.1,
        "secret_sigma must affect LWE Core-SVP: {} vs {}",
        ea.overall_provable_bits,
        eb.overall_provable_bits
    );

    // AUD-EST-11: named params MLWE(q=3329, k=1, n=256, eta=2) via ResolvedAssumptionArg::named_params
    // (and inline k=v args when present in the assumption string).
    let mut prof_named = RefineProfile::default();
    let mut named_params = std::collections::BTreeMap::new();
    named_params.insert("q".to_string(), "3329".to_string());
    named_params.insert("k".to_string(), "1".to_string());
    named_params.insert("n".to_string(), "256".to_string());
    named_params.insert("eta".to_string(), "2".to_string());
    prof_named.resolved_assumptions.insert(
        "MLWE".to_string(),
        ResolvedAssumptionArg {
            family_id: "mlwe".to_string(),
            resolved: true,
            meta: proofoven_ir::assumptions::lookup_assumption_meta("MLWE"),
            named_params,
            ..ResolvedAssumptionArg::default()
        },
    );
    let (e_named, i_named) = estimate_theorem_with_issues(
        "mlwe_named",
        &parse_bound_str("Adv(MLWE)"),
        &prof_named,
        &ProverConfig::default(),
        false,
    );
    assert!(i_named.is_empty(), "{i_named:?}");
    assert!(e_named.components[0].estimator.contains("n=256,k=1,q=3329"));
    assert!(e_named.overall_provable_bits < 100.0);

    // DEEP-LAT-01: q = 2^40 + 3329 and q = 2^100 never truncate to q=3329 or overflow.
    let src_big_q = r#"
level L2
theorem mlwe_q40
  assuming MLWE
  claim: Real_Q40 ~= Ideal_Q40
  bound: Adv(MLWE)
proof:
  Real_Q40 ~> Ideal_Q40 by reduce MLWE using Red_Q40 | loss: Adv(MLWE)

theorem mlwe_q100
  assuming MLWE
  claim: Real_Q100 ~= Ideal_Q100
  bound: Adv(MLWE)
proof:
  Real_Q100 ~> Ideal_Q100 by reduce MLWE using Red_Q100 | loss: Adv(MLWE)

refine mlwe_q40:
  params: n=256, k=3, q=2^40 + 3329, eta=2

refine mlwe_q100:
  params: n=256, k=3, q=2^100, eta=2
"#;
    let rep_bq = compile_and_prove(src_big_q, &ProverConfig::default());
    let lbl40 = &find_thm(&rep_bq, "mlwe_q40").complexity.as_ref().unwrap().components[0].estimator;
    assert!(
        (lbl40.contains("q=2^40.0") || lbl40.contains("q=1099511631105"))
            && !lbl40.contains("q=3329"),
        "unexpected q40 label: {lbl40}"
    );
    let mut prof_q40_lit = RefineProfile::default();
    prof_q40_lit.param_n = Some(256);
    prof_q40_lit.param_k = Some(3);
    prof_q40_lit.param_q = Some(1_099_511_631_105);
    prof_q40_lit.param_q_log2 = Some(1_099_511_631_105.0_f64.log2());
    prof_q40_lit.param_eta = Some(2.0);
    let (e_q40_lit, _) = estimate_theorem_with_issues(
        "mlwe_q40_lit",
        &parse_bound_str("Adv(MLWE)"),
        &prof_q40_lit,
        &ProverConfig::default(),
        false,
    );
    assert!(
        e_q40_lit.components[0]
            .estimator
            .contains("q=1099511631105"),
        "unexpected literal q40 label: {}",
        e_q40_lit.components[0].estimator
    );
    let lbl100 = &find_thm(&rep_bq, "mlwe_q100").complexity.as_ref().unwrap().components[0].estimator;
    assert!(lbl100.contains("q=2^100.0"), "unexpected q100 label: {lbl100}");

    // DEEP-LAT-02: eta = 0.0001 and sigma = 0.0001 fail closed to 0.0 b.
    let mut prof_eta_tiny = RefineProfile::default();
    prof_eta_tiny.param_n = Some(256);
    prof_eta_tiny.param_k = Some(3);
    prof_eta_tiny.param_q_log2 = Some(3329.0_f64.log2());
    prof_eta_tiny.param_eta = Some(0.0001);
    let (e_et, i_et) = estimate_theorem_with_issues(
        "eta_tiny",
        &parse_bound_str("Adv(MLWE)"),
        &prof_eta_tiny,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_et.overall_provable_bits, 0.0);
    assert!(i_et.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"));

    let mut prof_sig_tiny = RefineProfile::default();
    prof_sig_tiny.param_n = Some(512);
    prof_sig_tiny.param_q_log2 = Some(3329.0_f64.log2());
    prof_sig_tiny.param_sigma = Some(0.0001);
    let (e_st, _) = estimate_theorem_with_issues(
        "sig_tiny",
        &parse_bound_str("Adv(LWE)"),
        &prof_sig_tiny,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_st.overall_provable_bits, 0.0);

    // DEEP-LAT-03: override cannot raise unknown (`CustomSym` / `BrokenToy`), broken (`GGH`),
    // or invalid-param `MLWE(eta=10000)`.
    let src_ovr = r#"
level L2
assumption BrokenToy:
  game Real:
    x <-$ Bits(128)
    return x
  game Ideal:
    x <-$ Bits(128)
    return x

theorem bypass_custom
  assuming BrokenToy
  claim: Real_BT ~= Ideal_BT
  bound: Adv(BrokenToy)
proof:
  Real_BT ~> Ideal_BT by reduce BrokenToy using Red_BT | loss: Adv(BrokenToy)

theorem bypass_invalid_mlwe
  assuming MLWE
  claim: Real_IM ~= Ideal_IM
  bound: Adv(MLWE)
proof:
  Real_IM ~> Ideal_IM by reduce MLWE using Red_IM | loss: Adv(MLWE)

refine bypass_custom:
  estimators:
    BrokenToy = Grover(4096)

refine bypass_invalid_mlwe:
  params: n=256, k=3, q=3329, eta=10000
  estimators:
    MLWE = ML-KEM-768
"#;
    let rep_ov = compile_and_prove(src_ovr, &ProverConfig::default());
    let t_bt = find_thm(&rep_ov, "bypass_custom");
    assert_eq!(t_bt.complexity.as_ref().unwrap().overall_provable_bits, 0.0);
    assert!(t_bt.diagnostics.iter().any(|d| d.code == "E_REFINE_PARAM_MISMATCH"));
    let t_im = find_thm(&rep_ov, "bypass_invalid_mlwe");
    assert_eq!(t_im.complexity.as_ref().unwrap().overall_provable_bits, 0.0);
    assert!(t_im.diagnostics.iter().any(|d| d.code == "E_REFINE_PARAM_MISMATCH"));

    // DEEP-LAT-05: negative bound term fails closed as Burnt with 0.0 b.
    let mut neg_b = BoundExpr::default();
    let neg_coeff = SymCoeff::constant_int(-1);
    neg_b
        .adv_terms
        .insert(AdvKey::linear("PRF(AES128)"), neg_coeff);
    let (e_neg, i_neg) = estimate_theorem_with_issues(
        "neg",
        &neg_b,
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_neg.overall_provable_bits, 0.0);
    assert!(!e_neg.meets_target);
    assert!(i_neg.iter().any(|i| i.verdict == OvenVerdict::Burnt));

    // DEEP-LAT-06: universal keyspace cap applies to GroupDlog too (DDH(P256) with 16-bit key).
    let mut prof_cap = RefineProfile::default();
    prof_cap.scheme_key_bits = Some(16.0);
    let (e_cap, _) = estimate_theorem_with_issues(
        "weak_pke_ddh",
        &parse_bound_str("Adv(DDH(P256))"),
        &prof_cap,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_cap.overall_provable_bits, 16.0);

    // R5-EST-02: MwWorkfactor is threaded into MLWE Core-SVP estimator.
    let (br_c, br_q, _) =
        estimate_mlwe_core_svp_log2_q(256, 3, 3329.0_f64.log2(), 2.0, SecurityMetric::BrFixed);
    let (mw_c, mw_q, _) =
        estimate_mlwe_core_svp_log2_q(256, 3, 3329.0_f64.log2(), 2.0, SecurityMetric::MwWorkfactor);
    assert!(
        (br_c - mw_c).abs() > 1e-6 || (br_q - mw_q).abs() > 1e-6,
        "MwWorkfactor must differ from BrFixed: br=({br_c},{br_q}) mw=({mw_c},{mw_q})"
    );

    // R5-EST-04: StatTerm::Raw halves bits under quantum mode.
    let mut raw_b = BoundExpr::default();
    raw_b.exact_stat_terms.insert(
        proofoven_prover::StatTerm::Raw("1/2^128".to_string()),
        proofoven_prover::bound_algebra::ExactRat::one(),
    );
    let (er_c, _) = estimate_theorem_with_issues(
        "raw_c",
        &raw_b,
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    let (er_q, _) = estimate_theorem_with_issues(
        "raw_q",
        &raw_b,
        &RefineProfile::default(),
        &ProverConfig {
            quantum: true,
            ..ProverConfig::default()
        },
        false,
    );
    assert_eq!(er_c.overall_provable_bits, 128.0);
    assert_eq!(er_q.overall_provable_bits, 64.0);

    // Also verify user-defined resolved assumption descriptor cannot be raised by override.
    let mut prof_ud = RefineProfile::default();
    prof_ud
        .estimators
        .insert("PRF(MyCipher)".to_string(), "Grover(256)".to_string());
    prof_ud.resolved_assumptions.insert(
        "PRF(MyCipher)".to_string(),
        ResolvedAssumptionArg {
            family_id: "prf".to_string(),
            arg_name: Some("MyCipher".to_string()),
            user_defined: true,
            user_defined_name: Some("MyCipher".to_string()),
            resolved: true,
            meta: proofoven_ir::assumptions::lookup_assumption_meta("PRF"),
            ..ResolvedAssumptionArg::default()
        },
    );
    let (e_ud, i_ud) = estimate_theorem_with_issues(
        "ud_ovr",
        &parse_bound_str("Adv(PRF(MyCipher))"),
        &prof_ud,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_ud.overall_provable_bits, 128.0);
    assert!(i_ud.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"));
}

#[test]
fn aud_quant_01_structural_pq_hybrid_guard() {
    let src = r#"
level L2
theorem fake_hybrid_comma
  assuming X25519, MLWE
  threat malicious (QPT)
  claim: Real_FH ~= Ideal_FH
  bound: Adv(MLWE)
proof:
  Real_FH ~> Ideal_FH by reduce MLWE using Red_FH | loss: Adv(MLWE)

theorem bad_hybrid_pair
  assuming X25519 | RSA
  threat malicious (QPT)
  claim: Real_BH ~= Ideal_BH
  bound: Adv(RSA)
proof:
  Real_BH ~> Ideal_BH by reduce RSA using Red_BH | loss: Adv(RSA)

theorem good_hybrid_or
  assuming X25519 | MLWE
  threat malicious (QPT)
  claim: Real_GH ~= Ideal_GH
  bound: Adv(MLWE)
proof:
  Real_GH ~> Ideal_GH by reduce MLWE using Red_GH | loss: Adv(MLWE)

refine fake_hybrid_comma:
  params: n=256, k=3, q=3329, eta=2

refine good_hybrid_or:
  params: n=256, k=3, q=3329, eta=2
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());

    let fh = find_thm(&rep, "fake_hybrid_comma");
    assert_eq!(fh.verdict, OvenVerdict::Burnt);
    assert!(
        fh.diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "comma-separated X25519, MLWE with 'hybrid' in name must NOT bypass QPT guard"
    );

    let bh = find_thm(&rep, "bad_hybrid_pair");
    assert_eq!(bh.verdict, OvenVerdict::Burnt);
    assert!(
        bh.diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP")
    );

    let gh = find_thm(&rep, "good_hybrid_or");
    assert_eq!(gh.verdict, OvenVerdict::ParBaked, "{:?}", gh.diagnostics);
    assert!(
        !gh.diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP")
    );
}

#[test]
fn aud_prv_03_forking_requires_sqrt_loss_and_targets_only_forked_assumption() {
    // Part 2: explicit linear `| loss:` on `by forking` fails with E_PROVER_FORKING_INVALID_LOSS.
    let src_lin = r#"
level L2
import std.assump.DDH
theorem fork_linear
  assuming DDH(P256)
  threat malicious (PPT) in ROM(H)
  claim: Real_FL ~= Ideal_FL
  bound: q_H * Adv(DDH(P256))
proof:
  Real_FL ~> Ideal_FL by forking(DDH(P256)) | loss: q_H * Adv(DDH(P256))

refine fork_linear:
  profile: q_H = 16
"#;
    let rep = compile_and_prove(src_lin, &ProverConfig::default());
    let t = find_thm(&rep, "fork_linear");
    assert_eq!(t.verdict, OvenVerdict::Burnt);
    assert!(
        t.diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_FORKING_INVALID_LOSS"),
        "expected E_PROVER_FORKING_INVALID_LOSS on linear forking loss: {:?}",
        t.diagnostics
    );

    // Part 3: targeted forking root exponent halves ONLY DDH(P256), NOT PRF(AES128).
    let mut forked = BTreeSet::new();
    forked.insert("DDH(P256)".to_string());
    let b = parse_bound_str("Adv(DDH(P256)) + Adv(PRF(AES128))");
    let (est, iss) = estimate_theorem_with_issues_forked(
        "targeted_fork",
        &b,
        &RefineProfile::default(),
        &ProverConfig::default(),
        &forked,
    );
    assert!(iss.is_empty(), "{iss:?}");
    let ddh = est.components.iter().find(|c| c.assumption == "DDH(P256)").unwrap();
    let prf = est.components.iter().find(|c| c.assumption == "PRF(AES128)").unwrap();
    assert_eq!(ddh.provable_classical_bits, 64.0, "DDH should be halved by forking");
    assert_eq!(prf.provable_classical_bits, 128.0, "PRF must NOT be halved by forking DDH");
}

#[test]
fn conflicting_lambda_does_not_emit_spurious_below_target_when_bits_meet_target() {
    let src = r#"
level L3
import std.assump.MLWE

module M(secparam lambda = 128):
  assumption MLWE:
    game Real:
      s <-$ Z_q
      e <-$ Z_q
      b = A * s + e
      return (A, b)
    game Ideal:
      u <-$ Z_q
      return (A, u)

  game Real_MLKEM:
    s <-$ Z_q
    e <-$ Z_q
    b = A * s + e
    return (A, b)

  game Ideal_MLKEM:
    u <-$ Z_q
    return (A, u)

  reduction Red_MLKEM(ch) for MLWE:
    (pk_A, pk_b) = ch
    return (pk_A, pk_b)

  theorem mlkem1024_192q
    assuming MLWE
    threat chosen-plaintext adversary (QPT)
    claim: Real_MLKEM ~=_c Ideal_MLKEM
    bound: Adv(MLWE)
  proof:
    Real_MLKEM ~> Ideal_MLKEM by reduce MLWE using Red_MLKEM | loss: Adv(MLWE)

  refine mlkem1024_192q:
    profile: lambda = 192, metric = br-fixed
    target: quantum 192 bits
    params: n = 256, k = 4, q = 3329, eta = 2
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let t = find_thm(&rep, "mlkem1024_192q");
    assert_eq!(t.verdict, OvenVerdict::Underbaked, "{:?}", t.diagnostics);
    assert!(
        t.diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "expected E_REFINE_PARAM_MISMATCH: {:?}",
        t.diagnostics
    );
    assert!(
        !t.diagnostics
            .iter()
            .any(|d| d.code == "E_COMPLEX_BELOW_TARGET" || d.code == "E_COMPLEX_TIGHTNESS_COLLAPSE"),
        "must not emit spurious below-target diagnostic when provable bits >= target: {:?}",
        t.diagnostics
    );
}

#[test]
fn w3_red_team_h1_h3_h4_h5_h6_m1_m2_m3_and_low_regressions() {
    // H1: params: q = 3329 (lattice modulus) must NEVER overwrite profile: q = 2^30 (queries).
    let h1_src = r#"
level L2
import std.assump.MLWE
theorem h1_q_sep
  assuming MLWE
  claim: Real ~= Ideal
  bound: Adv(MLWE) + q / 2^lambda
proof:
  Real ~> Ideal by egg | loss: 0
refine h1_q_sep:
  profile: lambda = 128, q = 2^30
  params: n = 256, k = 3, q = 3329, eta = 2
  target: classical 110 bits
"#;
    let h1_rep = compile_and_prove(h1_src, &ProverConfig::default());
    let h1_t = find_thm(&h1_rep, "h1_q_sep");
    let h1_est = h1_t.complexity.as_ref().unwrap();
    assert!(
        (h1_est.overall_provable_bits - 98.0).abs() <= 0.2,
        "H1: expected ~98.0 b using profile q=2^30, got {h1_est:?}"
    );
    assert!(!h1_est.meets_target);

    // H3: non-PQ assumptions (DES, MD5, AES128) must NOT bypass quantum-broken Shor guard.
    for (broken_assump, fake_pq) in [
        ("RSA(2048)", "DES"),
        ("DDH(P256)", "MD5"),
        ("DDH(P256)", "AES128"),
    ] {
        let src = format!(
            r#"
level L2
theorem h3_bypass
  assuming {broken_assump} | {fake_pq}
  threat chosen-plaintext adversary (QPT)
  claim: Real ~= Ideal
  bound: Adv({broken_assump})
proof:
  Real ~> Ideal by egg | loss: 0
refine h3_bypass:
  target: quantum 128 bits
"#
        );
        let rep = compile_and_prove(&src, &ProverConfig::default());
        let t = find_thm(&rep, "h3_bypass");
        assert!(
            t.diagnostics
                .iter()
                .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
            "H3: {broken_assump} | {fake_pq} must emit E_ADEQ_QUANTUM_BROKEN_ASSUMP: {:?}",
            t.diagnostics
        );
        assert_eq!(t.verdict, OvenVerdict::Burnt);
    }

    // H4: ambiguous 2-arg positional RSA(65537, 2048) must fail closed; named RSA(N=2048, e=65537) works.
    let h4_bad = r#"
level L2
import std.assump.RSA
theorem h4_ambig
  assuming RSA(65537, 2048)
  claim: Real ~= Ideal
  bound: Adv(RSA(65537, 2048))
proof:
  Real ~> Ideal by egg | loss: 0
refine h4_ambig:
  target: classical 100 bits
"#;
    let h4_bad_rep = compile_and_prove(h4_bad, &ProverConfig::default());
    let h4_bad_t = find_thm(&h4_bad_rep, "h4_ambig");
    assert!(
        h4_bad_t
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION_ARG"),
        "H4: positional RSA(65537, 2048) must be rejected: {:?}",
        h4_bad_t.diagnostics
    );

    let h4_ok = r#"
level L2
import std.assump.RSA
theorem h4_named
  assuming RSA(N=2048, e=65537)
  claim: Real ~= Ideal
  bound: Adv(RSA(N=2048, e=65537))
proof:
  Real ~> Ideal by egg | loss: 0
refine h4_named:
  target: classical 100 bits
"#;
    let h4_ok_rep = compile_and_prove(h4_ok, &ProverConfig::default());
    let h4_ok_t = find_thm(&h4_ok_rep, "h4_named");
    let h4_ok_est = h4_ok_t.complexity.as_ref().unwrap();
    assert!(
        (h4_ok_est.overall_provable_bits - 112.0).abs() <= 0.2,
        "H4: named RSA(N=2048, e=65537) must score ~112.0 b: {h4_ok_est:?}"
    );

    // H5: explicit NaN override args must fail closed instead of substituting defaults.
    for (assump, ov) in [
        ("MSIS", "MSIS(n=256, k=6, q=8380417, beta=NaN)"),
        ("RSA", "GNFS(NaN)"),
        ("PRF(AES128)", "Grover(-10)"),
    ] {
        let src = format!(
            r#"
level L2
theorem h5_nan
  assuming {assump}
  claim: Real ~= Ideal
  bound: Adv({assump})
proof:
  Real ~> Ideal by egg | loss: 0
refine h5_nan:
  target: classical 100 bits
  estimators:
    {assump} = {ov}
"#
        );
        let rep = compile_and_prove(&src, &ProverConfig::default());
        let t = find_thm(&rep, "h5_nan");
        assert!(
            t.diagnostics
                .iter()
                .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
            "H5/Low#4: override {ov} must fail closed: {:?}",
            t.diagnostics
        );
        assert!(!t.complexity.as_ref().unwrap().meets_target, "override {ov} must not meet target");
    }

    // H6: linear q_H * Adv(DDH(P256)) paired with sqrt(Adv(PRF(AES128))) must fail forking(DDH(P256)).
    let h6_src = r#"
level L2
import std.assump.{DDH, PRF}
theorem h6_fork_mismatch
  assuming DDH(P256), PRF(AES128)
  threat chosen-message adversary (PPT) in ROM(H)
  claim: Real ~= Ideal
  bound: q_H * Adv(DDH(P256)) + sqrt(Adv(PRF(AES128)))
proof:
  Real ~> Ideal by forking(DDH(P256)) | loss: q_H * Adv(DDH(P256)) + sqrt(Adv(PRF(AES128)))
refine h6_fork_mismatch:
  profile: q_H = 2^10
  target: classical 50 bits
"#;
    let h6_rep = compile_and_prove(h6_src, &ProverConfig::default());
    let h6_t = find_thm(&h6_rep, "h6_fork_mismatch");
    assert!(
        h6_t.diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_FORKING_INVALID_LOSS"),
        "H6: linear target inside mixed loss must fail E_PROVER_FORKING_INVALID_LOSS: {:?}",
        h6_t.diagnostics
    );

    // M1: QROM degree >= 3 quantum bound must be monotonically <= degree == 2 bound.
    let mut p_m1 = RefineProfile::default();
    p_m1.lambda = Some(128.0);
    p_m1.q_h = Some(2.0_f64.powi(20));
    p_m1.explicit_profile_params
        .insert("q_H".to_string(), "2^20".to_string());
    let qcfg = ProverConfig {
        quantum: true,
        ..ProverConfig::default()
    };
    let (e2, _) = estimate_theorem_with_issues(
        "m1_d2",
        &parse_bound_str("Adv(PRF(AES256)) + q_H^2 / 2^128"),
        &p_m1,
        &qcfg,
        false,
    );
    let (e3, _) = estimate_theorem_with_issues(
        "m1_d3",
        &parse_bound_str("Adv(PRF(AES256)) + q_H^3 / 2^128"),
        &p_m1,
        &qcfg,
        false,
    );
    assert!(
        e3.overall_provable_bits <= e2.overall_provable_bits + 1e-9,
        "M1: q_H^3 ({}) must be <= q_H^2 ({}) in quantum mode",
        e3.overall_provable_bits,
        e2.overall_provable_bits
    );

    // M2: cyclic const must NOT fall through to assumed RSA-3072.
    let m2_src = r#"
level L2
import std.assump.RSA
const A = B + 1
const B = A + 1
theorem m2_cyclic
  assuming RSA(A)
  claim: Real ~= Ideal
  bound: Adv(RSA(A))
proof:
  Real ~> Ideal by egg | loss: 0
refine m2_cyclic:
  target: classical 100 bits
"#;
    let m2_rep = compile_and_prove(m2_src, &ProverConfig::default());
    let m2_t = find_thm(&m2_rep, "m2_cyclic");
    assert!(
        m2_t.diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION_ARG"),
        "M2: cyclic const must emit E_PROVER_UNKNOWN_ASSUMPTION_ARG: {:?}",
        m2_t.diagnostics
    );

    // M3: user fn AES128(k: Bits(16), ...) shadowing stdlib must cap keyspace at 16.0 b.
    let m3_src = r#"
level L2
import std.assump.PRP
fn AES128(k: Bits(16), m: Bits(128)) -> Bits(128):
  return m
theorem m3_shadow
  assuming PRP(AES128)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by egg | loss: 0
refine m3_shadow:
  target: classical 128 bits
"#;
    let m3_rep = compile_and_prove(m3_src, &ProverConfig::default());
    let m3_t = find_thm(&m3_rep, "m3_shadow");
    let m3_est = m3_t.complexity.as_ref().unwrap();
    assert_eq!(
        m3_est.overall_provable_bits, 16.0,
        "M3: shadowed fn AES128(k: Bits(16), ...) must cap at 16.0 b: {m3_est:?}"
    );
    assert!(!m3_est.meets_target);

    // Low #2: profile/param-only failure must NOT say "admitted or unchecked tactics".
    let l2_src = r#"
level L2
import std.assump.DDH
game G:
  x <-$ Bits(128)
  return x
theorem l2_cond_msg
  assuming DDH(P256)
  claim: G ~= G
  bound: Adv(DDH(P256))
proof:
  G ~> G by egg | loss: 0
refine l2_cond_msg:
  profile: q_V = 0
  target: classical 128 bits
"#;
    let l2_rep = compile_and_prove(l2_src, &ProverConfig::default());
    let l2_t = find_thm(&l2_rep, "l2_cond_msg");
    let conds = &l2_t.complexity.as_ref().unwrap().conditional_on;
    assert!(
        conds.iter().all(|c| !c.contains("admitted or unchecked tactics")),
        "Low #2: misleading conditional_on message: {conds:?}"
    );
    assert!(
        conds.iter().any(|c| c.contains("profile/parameter")),
        "Low #2: expected profile/parameter conditional_on message: {conds:?}"
    );

    // Low #3: conflicting sigma on CBD/eta preset MLWE(768) must emit E_REFINE_PARAM_MISMATCH.
    let l3_src = r#"
level L2
import std.assump.MLWE
theorem l3_sigma_conflict
  assuming MLWE(768)
  claim: Real ~= Ideal
  bound: Adv(MLWE(768))
proof:
  Real ~> Ideal by egg | loss: 0
refine l3_sigma_conflict:
  params: sigma = 0.001
  target: classical 128 bits
"#;
    let l3_rep = compile_and_prove(l3_src, &ProverConfig::default());
    let l3_t = find_thm(&l3_rep, "l3_sigma_conflict");
    assert!(
        l3_t.diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "Low #3: sigma on MLWE(768) preset must emit E_REFINE_PARAM_MISMATCH: {:?}",
        l3_t.diagnostics
    );
    assert!(!l3_t.complexity.as_ref().unwrap().meets_target);
}

#[test]
fn w3_rt_w14_28_29_30_31_33_regressions() {
    use proofoven_prover::estimator::{eval_log2_numeric_str, eval_numeric_str};

    // RT-W14-28: `params: Q_H = 1` must NEVER shadow `profile: q_H = 2^40` via ASCII case order.
    let rt28_src = r#"
level L2
import std.assump.PRP
import std.crypto.AES256
theorem rt28_atk
  assuming PRP(AES256)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES256)) + q_H^2 / 2^lambda
proof:
  Real ~> Ideal by egg | loss: 0
refine rt28_atk:
  profile: lambda = 128, q_H = 2^40
  params: Q_H = 1
  target: classical 128 bits
"#;
    let rt28_rep = compile_and_prove(rt28_src, &ProverConfig::default());
    let rt28_est = find_thm(&rt28_rep, "rt28_atk").complexity.as_ref().unwrap();
    assert!(
        (rt28_est.overall_provable_bits - 48.0).abs() <= 0.2,
        "RT-W14-28: expected 48.0 b (not 128.0 b), got {rt28_est:?}"
    );
    assert!(!rt28_est.meets_target);

    // Control: contradictory case duplicate INSIDE `profile:` is still flagged.
    let rt28_ctrl = r#"
level L2
import std.assump.PRP
import std.crypto.AES256
theorem rt28_dup
  assuming PRP(AES256)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES256)) + q_H^2 / 2^lambda
proof:
  Real ~> Ideal by egg | loss: 0
refine rt28_dup:
  profile: lambda = 128, q_H = 2^40, Q_H = 1
  target: classical 128 bits
"#;
    let rt28_ctrl_rep = compile_and_prove(rt28_ctrl, &ProverConfig::default());
    let rt28_ctrl_t = find_thm(&rt28_ctrl_rep, "rt28_dup");
    assert!(!rt28_ctrl_t.complexity.as_ref().unwrap().meets_target);
    assert!(
        rt28_ctrl_t
            .diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH")
    );

    // RT-W14-29: `(q_H^2 / (q_H^2 * 0 + 1)) / 2^lambda` and compound divisors must preserve degree 2.
    let mut p_q = RefineProfile::default();
    p_q.lambda = Some(128.0);
    p_q.lambda_explicit_in_refine = true;
    p_q.q_h = Some(2.0_f64.powi(40));
    p_q.explicit_profile_params
        .insert("q_H".to_string(), "2^40".to_string());
    let qcfg = ProverConfig {
        quantum: true,
        ..ProverConfig::default()
    };
    let (ctrl_q, _) = estimate_theorem_with_issues(
        "rt29_ctrl",
        &parse_bound_str("q_H^2 / 2^lambda"),
        &p_q,
        &qcfg,
        false,
    );
    for expr in [
        "(q_H^2 / (q_H^2 * 0 + 1)) / 2^lambda",
        "(q_H^2 / (q_H^2 - q_H^2 + 1)) / 2^lambda",
    ] {
        let (spoof_q, _) =
            estimate_theorem_with_issues("rt29_spoof", &parse_bound_str(expr), &p_q, &qcfg, false);
        assert!(
            (spoof_q.overall_provable_bits - ctrl_q.overall_provable_bits).abs() <= 0.1,
            "RT-W14-29: `{expr}` expected {} b, got {} b ({:?})",
            ctrl_q.overall_provable_bits,
            spoof_q.overall_provable_bits,
            spoof_q.components
        );
        assert_eq!(spoof_q.components[0].estimator, "BirthdayBound");
    }
    // `q_H^2 * (1 / q_H^2)` has numeric value 1 (128 b classical) and conservatively retains
    // degree 2 (`BirthdayBound` -> 85.3 b quantum, never under-scaling).
    let (inv_q, _) = estimate_theorem_with_issues(
        "rt29_inv",
        &parse_bound_str("(q_H^2 * (1 / q_H^2)) / 2^lambda"),
        &p_q,
        &qcfg,
        false,
    );
    assert_eq!(inv_q.components[0].estimator, "BirthdayBound");
    assert_eq!(inv_q.components[0].direct_classical_bits, 128.0);
    assert!((inv_q.overall_provable_bits - 85.3).abs() <= 0.1);
    // At q_H = 2^40, `q_H^2 - 1` rounds to `q_H^2` in f64 (div-by-zero) -> must fail closed at 0 b.
    let (cancel_q, _) = estimate_theorem_with_issues(
        "rt29_cancel",
        &parse_bound_str("(q_H^2 / (q_H^2 - (q_H^2 - 1))) / 2^lambda"),
        &p_q,
        &qcfg,
        false,
    );
    assert_eq!(cancel_q.overall_provable_bits, 0.0);
    assert!(!cancel_q.meets_target);
    // At q_H = 2^20 (q_H^2 = 2^40 is exact in f64), compound divisor `q_H^2 - (q_H^2 - 1) = 1`
    // must still NOT cancel `q_H^2`'s query degree.
    let mut p_q20 = p_q.clone();
    p_q20.q_h = Some(2.0_f64.powi(20));
    p_q20
        .explicit_profile_params
        .insert("q_H".to_string(), "2^20".to_string());
    let (ctrl_q20, _) = estimate_theorem_with_issues(
        "rt29_ctrl20",
        &parse_bound_str("q_H^2 / 2^lambda"),
        &p_q20,
        &qcfg,
        false,
    );
    let (spoof_q20, _) = estimate_theorem_with_issues(
        "rt29_spoof20",
        &parse_bound_str("(q_H^2 / (q_H^2 - (q_H^2 - 1))) / 2^lambda"),
        &p_q20,
        &qcfg,
        false,
    );
    assert!(
        (spoof_q20.overall_provable_bits - ctrl_q20.overall_provable_bits).abs() <= 0.1,
        "RT-W14-29 (q_H=2^20): expected {} b, got {} b ({:?})",
        ctrl_q20.overall_provable_bits,
        spoof_q20.overall_provable_bits,
        spoof_q20.components
    );
    assert_eq!(spoof_q20.components[0].estimator, "BirthdayBound");
    // Control: genuine positive monomial division `q_H^2 / q_H` reduces degree to 1 (GroverBound).
    let (mono_div, _) = estimate_theorem_with_issues(
        "rt29_mono",
        &parse_bound_str("(q_H^2 / q_H) / 2^lambda"),
        &p_q,
        &qcfg,
        false,
    );
    assert_eq!(mono_div.components[0].estimator, "GroverBound");

    // RT-W14-30: Non-finite numeric literals must return None (never silent 0.0).
    assert_eq!(eval_numeric_str("1e400"), None);
    assert_eq!(eval_numeric_str("(1e400)"), None);
    assert_eq!(eval_numeric_str("1e400 + 1"), None);
    assert_eq!(eval_log2_numeric_str("1e400 + 1"), None);
    assert_eq!(eval_log2_numeric_str("(1e400)"), None);
    assert_eq!(eval_numeric_str("1e308 ^ 2"), None);
    assert!((eval_log2_numeric_str("1e308 ^ 2").unwrap() - 2046.3077).abs() < 1e-3);
    assert_eq!(eval_log2_numeric_str("1e308 ^ 1e308"), None);
    assert!((eval_log2_numeric_str("1e308 * 10 + 1").unwrap() - 1026.4758).abs() < 1e-3);

    // RT-W14-31: `refine ... params:` contradicting explicit `assuming MLWE(...)` emits E_REFINE_PARAM_MISMATCH.
    let rt31_src = r#"
level L2
import std.assump.MLWE
theorem rt31_conflict
  assuming MLWE(n = 256, k = 3, q = 4294967297, eta = 2)
  claim: Real ~= Ideal
  bound: Adv(MLWE(n = 256, k = 3, q = 4294967297, eta = 2))
proof:
  Real ~> Ideal by egg | loss: 0
refine rt31_conflict:
  params: n = 256, k = 3, q = 3329, eta = 2
  target: classical 128 bits
"#;
    let rt31_rep = compile_and_prove(rt31_src, &ProverConfig::default());
    let rt31_t = find_thm(&rt31_rep, "rt31_conflict");
    assert!(
        rt31_t
            .diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "RT-W14-31: conflicting params must emit E_REFINE_PARAM_MISMATCH: {:?}",
        rt31_t.diagnostics
    );
    assert_eq!(rt31_t.complexity.as_ref().unwrap().overall_provable_bits, 0.0);
    assert!(!rt31_t.complexity.as_ref().unwrap().meets_target);

    // Control: matching `refine ... params:` succeeds cleanly.
    let rt31_ok_src = r#"
level L2
import std.assump.MLWE
theorem rt31_match
  assuming MLWE(n = 256, k = 3, q = 3329, eta = 2)
  claim: Real ~= Ideal
  bound: Adv(MLWE(n = 256, k = 3, q = 3329, eta = 2))
proof:
  Real ~> Ideal by egg | loss: 0
refine rt31_match:
  params: n = 256, k = 3, q = 3329, eta = 2
  target: classical 128 bits
"#;
    let rt31_ok_rep = compile_and_prove(rt31_ok_src, &ProverConfig::default());
    let rt31_ok_t = find_thm(&rt31_ok_rep, "rt31_match");
    assert!(
        !rt31_ok_t
            .diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "RT-W14-31 control: matching params must succeed: {:?}",
        rt31_ok_t.diagnostics
    );
    assert!(rt31_ok_t.complexity.as_ref().unwrap().overall_provable_bits > 170.0);

    // RT-W14-33: `estimators: CDH(G) = PollardRho(P-521)` must NOT suppress missing Z_p^* modulus.
    let rt33_src = r#"
level L2
import std.assump.CDH
module ZpOverride(secparam lambda = 128):
  algebra G : MultiplicativeGroup
  theorem zp_override
    assuming CDH(G)
    claim: Real ~= Ideal
    bound: Adv(CDH(G))
  proof:
    Real ~> Ideal by reduce CDH(G) using Red_Z | loss: Adv(CDH(G))
  refine zp_override:
    target: classical 128 bits
    estimators:
      CDH(G) = PollardRho(P-521)
"#;
    let rt33_rep = compile_and_prove(rt33_src, &ProverConfig::default());
    let rt33_t = find_thm(&rt33_rep, "zp_override");
    assert!(
        rt33_t
            .diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "RT-W14-33: Z_p^* override must emit E_REFINE_PARAM_MISMATCH: {:?}",
        rt33_t.diagnostics
    );
    assert_eq!(rt33_t.complexity.as_ref().unwrap().overall_provable_bits, 0.0);
    assert!(!rt33_t.complexity.as_ref().unwrap().meets_target);
}

#[test]
fn disjunctive_assumption_combiner_takes_max_security_and_fails_closed_on_unknown() {
    let q_cfg = ProverConfig {
        quantum: true,
        target_bits: 128.0,
        ..ProverConfig::default()
    };

    // A12: RSA(2048) | MLWE(768) under quantum 128b -> MLWE wins (>= 160b, meets target).
    let (a12, a12_issues) = estimate_theorem_with_issues(
        "a12_hybrid",
        &parse_bound_str("Adv(RSA(2048) | MLWE(n=256, k=3, q=3329, eta=2))"),
        &RefineProfile::default(),
        &q_cfg,
        false,
    );
    assert!(a12_issues.is_empty(), "{a12_issues:?}");
    assert!(a12.overall_provable_bits >= 160.0, "{a12:?}");
    assert!(a12.meets_target, "{a12:?}");
    assert!(a12.components[0].estimator.starts_with("HybridOr("), "{a12:?}");

    // G27: DDH(P256) | MLWE(768) under quantum 128b -> MLWE wins (>= 160b, meets target).
    let (g27, g27_issues) = estimate_theorem_with_issues(
        "g27_xwing",
        &parse_bound_str("Adv(DDH(P256) | MLWE(n=256, k=3, q=3329, eta=2))"),
        &RefineProfile::default(),
        &q_cfg,
        false,
    );
    assert!(g27_issues.is_empty(), "{g27_issues:?}");
    assert!(g27.overall_provable_bits >= 160.0, "{g27:?}");
    assert!(g27.meets_target, "{g27:?}");

    // A13: RSA(2048) | PRP(DES) under classical 128b -> max(112, 0/56) = 112.0b < 128b.
    let (a13, a13_issues) = estimate_theorem_with_issues(
        "a13_broken",
        &parse_bound_str("Adv(RSA(2048) | PRP(DES))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(a13_issues.is_empty(), "{a13_issues:?}");
    assert!((a13.overall_provable_bits - 112.0).abs() <= 0.5, "{a13:?}");
    assert!(!a13.meets_target, "{a13:?}");

    // B19: DDH(P256) | PRP(AES128) under quantum 128b -> max(0, 64) = 64.0b < 128b.
    let (b19, b19_issues) = estimate_theorem_with_issues(
        "b19_quantum",
        &parse_bound_str("Adv(DDH(P256) | PRP(AES128))"),
        &RefineProfile::default(),
        &q_cfg,
        false,
    );
    assert!(b19_issues.is_empty(), "{b19_issues:?}");
    assert!((b19.overall_provable_bits - 64.0).abs() <= 0.5, "{b19:?}");
    assert!(!b19.meets_target, "{b19:?}");

    // Unknown disjunct fails closed even alongside strong MLWE.
    let (unk, _) = estimate_theorem_with_issues(
        "unk_hybrid",
        &parse_bound_str("Adv(MLWE(n=256, k=3, q=3329, eta=2) | UnknownFooTypo)"),
        &RefineProfile::default(),
        &q_cfg,
        false,
    );
    assert!(!unk.meets_target, "{unk:?}");
    assert!(!unk.components[0].meets_target, "{unk:?}");
}
