//! Spec 17 Gate G-W5 Batch 5A (`FAM-26..29`) estimator core, bound algebra,
//! and prover `delta < 1` regression tests.

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_prover::estimator::{
    assumption_game_min_key_bits, estimate_sis_core_svp, estimate_theorem_with_issues,
    RefineProfile,
};
use proofoven_prover::{parse_bound_str, prove_ir, ProverConfig, ProverReport};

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

// ============================================================================
// FAM-26: Assumption-game keyspace entropy (`Z_q`, `uniform(2^16)`) & MAC tag cap
// ============================================================================

#[test]
fn fam26_assumption_game_keyspace_zq_and_uniform_cap_at_16_bits() {
    let src_zq = r#"
level L2
const q = 65536
assumption ToyZQ:
  game Real:
    k <-$ Z_q
    return k
  game Ideal:
    r <-$ Bits(128)
    return r

theorem toy_zq_thm
  assuming ToyZQ
  claim: Real_ZQ ~= Ideal_ZQ
  bound: Adv(ToyZQ)
proof:
  Real_ZQ ~> Ideal_ZQ by reduce ToyZQ using Red_ZQ | loss: Adv(ToyZQ)
"#;
    let ast_zq = proofoven_syntax::parse(src_zq).expect("parse zq");
    let compiled_zq = lower_and_check(ast_zq);
    assert_eq!(
        assumption_game_min_key_bits(&compiled_zq.ir, "ToyZQ"),
        Some(16.0),
        "Z_q with const q = 65536 must cap assumption game keyspace at 16.0 b"
    );

    let src_uni = r#"
level L2
assumption ToyUni:
  game Real:
    k <-$ uniform(2^16)
    return k
  game Ideal:
    r <-$ Bits(128)
    return r

theorem toy_uni_thm
  assuming ToyUni
  claim: Real_U ~= Ideal_U
  bound: Adv(ToyUni)
proof:
  Real_U ~> Ideal_U by reduce ToyUni using Red_U | loss: Adv(ToyUni)
"#;
    let ast_uni = proofoven_syntax::parse(src_uni).expect("parse uniform");
    let compiled_uni = lower_and_check(ast_uni);
    assert_eq!(
        assumption_game_min_key_bits(&compiled_uni.ir, "ToyUni"),
        Some(16.0),
        "uniform(2^16) must cap assumption game keyspace at 16.0 b"
    );
}

#[test]
fn fam26_mac_tag_size_cap_32bit_qv16_and_8bit() {
    // Direct estimator test: 32-bit MAC tag with q_V = 16 -> ~28.0 b classical.
    let mut prof32 = RefineProfile::default();
    prof32.scheme_mac_tag_bits = Some(32.0);
    prof32
        .explicit_profile_params
        .insert("q_V".to_string(), "16".to_string());
    let (est32, issues32) = estimate_theorem_with_issues(
        "mac32",
        &parse_bound_str("Adv(PRF(AES128))"),
        &prof32,
        &ProverConfig::default(),
        false,
    );
    assert!(issues32.is_empty(), "{issues32:?}");
    assert!(
        (est32.overall_provable_bits - 28.0).abs() <= 0.1,
        "32-bit MAC tag with q_V=16 must report ~28.0 b classical, got {est32:?}"
    );
    assert!(!est32.meets_target);

    // Direct estimator test: 8-bit MAC tag -> <= 8.0 b classical.
    let mut prof8 = RefineProfile::default();
    prof8.scheme_mac_tag_bits = Some(8.0);
    let (est8, issues8) = estimate_theorem_with_issues(
        "mac8",
        &parse_bound_str("Adv(PRF(AES128))"),
        &prof8,
        &ProverConfig::default(),
        false,
    );
    assert!(issues8.is_empty(), "{issues8:?}");
    assert!(
        est8.overall_provable_bits <= 8.0 + 1e-6,
        "8-bit MAC tag must report <= 8.0 b classical, got {est8:?}"
    );
    assert!(!est8.meets_target);

    // E2E MAC theorem (`EUF_CMA`) with 32-bit tag and q_V = 16.
    let src_mac = r#"
level L2
import std.notions.EUF_CMA
import std.assump.PRF
module MacTag32(secparam lambda = 128):
  stub F : Bits(128) -> Bits(128) -> Bits(32)
  scheme ShortMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    mac(k: Bits(128), m: Bits(128)) -> Bits(32):
      return F(k, m)
    verify(k: Bits(128), m: Bits(128), t: Bits(32)) -> Bool:
      return t == F(k, m)
  theorem short_mac_euf
    assuming PRF(AES128)
    claim: ShortMac is EUF_CMA
    bound: Adv(PRF(AES128))
  proof:
    Real ~> Ideal by reduce PRF(AES128) using Red_M | loss: Adv(PRF(AES128))
  refine short_mac_euf:
    profile: q_V = 16
    target: classical 128 bits
"#;
    let rep = compile_and_prove(src_mac, &ProverConfig::default());
    let thm = find_thm(&rep, "short_mac_euf");
    let est = thm.complexity.as_ref().unwrap();
    assert!(
        est.overall_provable_bits <= 28.0 + 1e-6,
        "E2E EUF_CMA with 32-bit tag and q_V=16 must be capped <= 28.0 b: {est:?}"
    );
    assert!(!est.meets_target);
}

// ============================================================================
// FAM-27: `delta < 1` rejection & scoped `const` in algebra / assumptions
// ============================================================================

#[test]
fn fam27_profile_delta_below_one_fails_closed_and_cannot_discharge_unit_adv() {
    let src = r#"
level L2
import std.assump.DDH
theorem delta_half
  assuming DDH(P256)
  claim: Real_D ~= Ideal_D
  bound: delta * Adv(DDH(P256))
proof:
  Real_D ~> Ideal_D by reduce DDH(P256) using Red_D | loss: Adv(DDH(P256))
refine delta_half:
  profile: delta = 0.5
  target: classical 128 bits
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let thm = find_thm(&rep, "delta_half");
    assert_eq!(
        thm.verdict,
        OvenVerdict::Underbaked,
        "profile delta = 0.5 must fail closed (Underbaked): {:?}",
        thm.diagnostics
    );
    assert!(!thm.bound_algebra_valid);
    assert!(
        thm.diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "expected E_REFINE_PARAM_MISMATCH for delta = 0.5: {:?}",
        thm.diagnostics
    );
}

#[test]
fn fam27_const_resolution_in_prime_order_group_dlog_and_mlwe() {
    // Kimi:RT-7-9: `const OB = 16` in `PrimeOrderGroup(order_bits = OB)`
    let src_ob_mismatch = r#"
level L2
module ConstOBMismatch(secparam lambda = 128):
  const OB = 16
  algebra G : PrimeOrderGroup(order_bits = OB)
  theorem ob_mm
    assuming DDH(G)
    claim: Real_O ~= Ideal_O
    bound: Adv(DDH(G))
  proof:
    Real_O ~> Ideal_O by reduce DDH(G) using Red_O | loss: Adv(DDH(G))
  refine ob_mm:
    params: G = P256
    target: classical 128 bits
"#;
    let rep_mm = compile_and_prove(src_ob_mismatch, &ProverConfig::default());
    let t_mm = find_thm(&rep_mm, "ob_mm");
    assert_eq!(t_mm.verdict, OvenVerdict::Underbaked);
    assert!(
        t_mm.diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "const OB=16 vs P256 must emit E_REFINE_PARAM_MISMATCH: {:?}",
        t_mm.diagnostics
    );

    let src_ob_noparams = r#"
level L2
module ConstOBNoParams(secparam lambda = 128):
  const OB = 16
  algebra G : PrimeOrderGroup(order_bits = OB)
  theorem ob_np
    assuming DDH(G)
    claim: Real_O ~= Ideal_O
    bound: Adv(DDH(G))
  proof:
    Real_O ~> Ideal_O by reduce DDH(G) using Red_O | loss: Adv(DDH(G))
"#;
    let rep_np = compile_and_prove(src_ob_noparams, &ProverConfig::default());
    let est_np = find_thm(&rep_np, "ob_np").complexity.as_ref().unwrap();
    assert!(
        (est_np.overall_provable_bits - 8.0).abs() <= 0.1,
        "const OB=16 without params must score 8.0 b, got {est_np:?}"
    );

    // Kimi:RT-7-8 / RT-7-11: `const DSIZE = 64` in `DLOG(DSIZE)` -> 32.0 b.
    let src_dsize = r#"
level L2
const DSIZE = 64
theorem dlog_const
  assuming DLOG(DSIZE)
  claim: Real_DL ~= Ideal_DL
  bound: Adv(DLOG(DSIZE))
proof:
  Real_DL ~> Ideal_DL by egg | loss: 0
refine dlog_const:
  target: classical 128 bits
"#;
    let rep_dl = compile_and_prove(src_dsize, &ProverConfig::default());
    let est_dl = find_thm(&rep_dl, "dlog_const").complexity.as_ref().unwrap();
    assert!(
        (est_dl.overall_provable_bits - 32.0).abs() <= 0.1,
        "DLOG(DSIZE) with const DSIZE=64 must score 32.0 b, got {est_dl:?}"
    );

    // Kimi:RT-7-8: `const BIG_Q = 4294967297` in `MLWE` conflicts with `params: q = 3329`.
    let src_bigq = r#"
level L2
import std.assump.MLWE
const BIG_Q = 4294967297
theorem mlwe_bigq
  assuming MLWE(n = 256, k = 3, q = BIG_Q, eta = 2)
  claim: Real_M ~= Ideal_M
  bound: Adv(MLWE(n = 256, k = 3, q = BIG_Q, eta = 2))
proof:
  Real_M ~> Ideal_M by egg | loss: 0
refine mlwe_bigq:
  params: n = 256, k = 3, q = 3329, eta = 2
  target: classical 128 bits
"#;
    let rep_bq = compile_and_prove(src_bigq, &ProverConfig::default());
    let t_bq = find_thm(&rep_bq, "mlwe_bigq");
    assert!(
        t_bq.diagnostics
            .iter()
            .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "const BIG_Q mismatch must emit E_REFINE_PARAM_MISMATCH: {:?}",
        t_bq.diagnostics
    );
    assert_eq!(t_bq.complexity.as_ref().unwrap().overall_provable_bits, 0.0);
}

// ============================================================================
// FAM-28: QROM per-variable degree tracking & compound Pow exponent parens
// ============================================================================

#[test]
fn fam28_qrom_div_by_delta_sq_preserves_qh_degree_and_pow_parens() {
    let mut prof = RefineProfile::default();
    prof.lambda = Some(128.0);
    prof.lambda_explicit_in_refine = true;
    prof.q_h = Some(2.0_f64.powi(40));
    prof.delta = Some(2.0_f64.powi(10));
    prof.explicit_profile_params
        .insert("q_H".to_string(), "2^40".to_string());
    prof.explicit_profile_params
        .insert("delta".to_string(), "2^10".to_string());
    let qcfg = ProverConfig {
        quantum: true,
        ..ProverConfig::default()
    };

    // DS:EXT-GW5-15: `delta^2` must NEVER cancel `q_H^2`.
    let (est, issues) = estimate_theorem_with_issues(
        "qrom_div_delta",
        &parse_bound_str("(q_H^2 / delta^2) / 2^lambda"),
        &prof,
        &qcfg,
        false,
    );
    assert!(issues.is_empty(), "{issues:?}");
    assert_eq!(est.components[0].estimator, "BirthdayBound");

    // Kimi:RT-7-1: compound exponent formatting & evaluation (`q_H^(1 + 1)`, `q_H^(0 + 2)`, `2^(-128)`).
    let expr_neg = proofoven_syntax::parse_expr("2^(-128)").expect("parse 2^(-128)");
    assert_eq!(format_expr_compact(&expr_neg.node), "2^(-128)");
    let expr_add = proofoven_syntax::parse_expr("q_H^(1 + 1)").expect("parse q_H^(1 + 1)");
    assert_eq!(format_expr_compact(&expr_add.node), "q_H^(1 + 1)");

    let mut p_pow = RefineProfile::default();
    p_pow.lambda = Some(20.0);
    p_pow.lambda_explicit_in_refine = true;
    p_pow.q_h = Some(16.0);
    p_pow
        .explicit_profile_params
        .insert("q_H".to_string(), "16".to_string());
    let (e_ref, _) = estimate_theorem_with_issues(
        "ref_sq",
        &parse_bound_str("q_H^2 / 2^lambda"),
        &p_pow,
        &qcfg,
        false,
    );
    let (e_1p1, _) = estimate_theorem_with_issues(
        "e_1p1",
        &parse_bound_str("q_H^(1 + 1) / 2^lambda"),
        &p_pow,
        &qcfg,
        false,
    );
    let (e_0p2, _) = estimate_theorem_with_issues(
        "e_0p2",
        &parse_bound_str("q_H^(0 + 2) / 2^lambda"),
        &p_pow,
        &qcfg,
        false,
    );
    assert!((e_ref.overall_provable_bits - 8.0).abs() <= 0.1);
    assert_eq!(e_1p1.overall_provable_bits, e_ref.overall_provable_bits);
    assert_eq!(e_0p2.overall_provable_bits, e_ref.overall_provable_bits);
    assert_eq!(e_1p1.components[0].estimator, "BirthdayBound");
    assert_eq!(e_0p2.components[0].estimator, "BirthdayBound");
}

// ============================================================================
// FAM-29: RSA e=1, target_bits_explicit, DDH/DLOG(8), scoped algebra,
//         PreimageResistance, Adv(A|A|A), SIS/MSIS, PRF(SHA256), CRHF(16), multi-curve
// ============================================================================

#[test]
fn fam29_rsa_invalid_e_and_target_bits_explicit_override() {
    // DS:EXT-GW5-106: `RSA(bits=3072, e=1)` -> 0.0 b + E_REFINE_PARAM_MISMATCH (Burnt).
    let (e_bad, i_bad) = estimate_theorem_with_issues(
        "rsa_e1",
        &parse_bound_str("Adv(RSA(bits=3072, e=1))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_bad.overall_provable_bits, 0.0);
    assert!(!e_bad.meets_target);
    assert!(i_bad.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH" && i.verdict == OvenVerdict::Burnt));

    let (e_ok, i_ok) = estimate_theorem_with_issues(
        "rsa_e65537",
        &parse_bound_str("Adv(RSA(bits=3072, e=65537))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i_ok.is_empty(), "{i_ok:?}");
    assert!((e_ok.overall_provable_bits - 128.0).abs() <= 0.5, "got {}", e_ok.overall_provable_bits);

    // Reordered named args and positional args must preserve `bits` vs `e` (not overwrite modulus).
    let (e_reord_bad, i_reord_bad) = estimate_theorem_with_issues(
        "rsa_reord_e1",
        &parse_bound_str("Adv(RSA(e=1, bits=3072))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_reord_bad.overall_provable_bits, 0.0);
    assert!(i_reord_bad.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH" && i.verdict == OvenVerdict::Burnt));

    let (e_reord_ok, i_reord_ok) = estimate_theorem_with_issues(
        "rsa_reord_ok",
        &parse_bound_str("Adv(RSA(e=65537, bits=3072))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i_reord_ok.is_empty(), "{i_reord_ok:?}");
    assert!((e_reord_ok.overall_provable_bits - 128.0).abs() <= 0.5, "got {}", e_reord_ok.overall_provable_bits);

    let (e_pos_ok, i_pos_ok) = estimate_theorem_with_issues(
        "rsa_pos_ok",
        &parse_bound_str("Adv(RSA(3072, 65537))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i_pos_ok.is_empty(), "{i_pos_ok:?}");
    assert!((e_pos_ok.overall_provable_bits - 128.0).abs() <= 0.5, "got {}", e_pos_ok.overall_provable_bits);

    // DS:EXT-GW5-141: explicit CLI `--target-bits` cannot be weakened by `refine target:`.
    let mut prof_weak = RefineProfile::default();
    prof_weak.target_bits = Some(64.0);
    let cfg_explicit = ProverConfig {
        target_bits: 128.0,
        target_bits_explicit: true,
        ..ProverConfig::default()
    };
    let (e_exp, _) = estimate_theorem_with_issues(
        "tgt_exp",
        &parse_bound_str("Adv(DDH(P192))"),
        &prof_weak,
        &cfg_explicit,
        false,
    );
    assert_eq!(e_exp.target_bits, 128.0);
    assert!(!e_exp.meets_target);

    let mut prof_strong = RefineProfile::default();
    prof_strong.target_bits = Some(192.0);
    let (e_str, _) = estimate_theorem_with_issues(
        "tgt_str",
        &parse_bound_str("Adv(DDH(P256))"),
        &prof_strong,
        &cfg_explicit,
        false,
    );
    assert_eq!(e_str.target_bits, 192.0);
    assert!(!e_str.meets_target);

    let (e_def, _) = estimate_theorem_with_issues(
        "tgt_def",
        &parse_bound_str("Adv(DDH(P192))"),
        &prof_weak,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_def.target_bits, 64.0);
    assert!(e_def.meets_target);
}

#[test]
fn fam29_small_group_sizes_and_scoped_algebras() {
    // DS:EXT-GW5-46 / DS:EXT-GW5-59: `DDH(8)` / `DLOG(8)` -> <= 1.5 b (never assumed 128 b).
    for expr in ["Adv(DDH(8))", "Adv(DLOG(8))"] {
        let (est, iss) = estimate_theorem_with_issues(
            expr,
            &parse_bound_str(expr),
            &RefineProfile::default(),
            &ProverConfig::default(),
            false,
        );
        assert!(iss.is_empty(), "{expr}: {iss:?}");
        assert!(
            est.overall_provable_bits <= 1.5 + 1e-6 && est.overall_provable_bits > 0.0,
            "{expr} must score ~1.5 b, got {est:?}"
        );
        assert!(!est.meets_target);
    }

    let (e_zero, i_zero) = estimate_theorem_with_issues(
        "ddh_0",
        &parse_bound_str("Adv(DDH(0))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert_eq!(e_zero.overall_provable_bits, 0.0);
    assert!(i_zero.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"));

    // DS:EXT-GW5-88 / Kimi:RT-7-10: unrelated algebra `Strong` never leaks into `DDH(Weak)` or `DLOG(64)`.
    let mut prof_scoped = RefineProfile::default();
    prof_scoped
        .algebra_order_bits_by_name
        .insert("Strong".to_string(), 521.0);
    prof_scoped
        .algebra_secparam_by_name
        .insert("Strong".to_string(), 256.0);
    prof_scoped
        .algebra_order_bits_by_name
        .insert("Weak".to_string(), 16.0);

    let (e_weak, _) = estimate_theorem_with_issues(
        "weak_alg",
        &parse_bound_str("Adv(DDH(Weak))"),
        &prof_scoped,
        &ProverConfig::default(),
        false,
    );
    assert!((e_weak.overall_provable_bits - 8.0).abs() <= 0.1, "{e_weak:?}");

    let (e_d64, _) = estimate_theorem_with_issues(
        "dlog_64",
        &parse_bound_str("Adv(DLOG(64))"),
        &prof_scoped,
        &ProverConfig::default(),
        false,
    );
    assert!((e_d64.overall_provable_bits - 32.0).abs() <= 0.1, "{e_d64:?}");
}

#[test]
fn fam29_preimage_vs_crhf_and_unkeyed_hash_prf_mac_and_crhf_bits() {
    // DS:EXT-GW5-89: PreimageResistance(SHA256/512) vs CRHF(SHA256).
    let (pre256, i256) = estimate_theorem_with_issues(
        "pre256",
        &parse_bound_str("Adv(PreimageResistance(SHA256))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i256.is_empty(), "{i256:?}");
    assert_eq!(pre256.components[0].direct_classical_bits, 256.0);
    assert_eq!(pre256.components[0].direct_quantum_bits, Some(128.0));

    let (pre512, i512) = estimate_theorem_with_issues(
        "pre512",
        &parse_bound_str("Adv(PreimageResistance(SHA512))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i512.is_empty(), "{i512:?}");
    assert_eq!(pre512.components[0].direct_classical_bits, 512.0);
    assert_eq!(pre512.components[0].direct_quantum_bits, Some(256.0));

    let (cr256, icr) = estimate_theorem_with_issues(
        "cr256",
        &parse_bound_str("Adv(CRHF(SHA256))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(icr.is_empty(), "{icr:?}");
    assert_eq!(cr256.components[0].direct_classical_bits, 128.0);
    assert_eq!(cr256.components[0].direct_quantum_bits, Some(85.3));

    // Kimi:RT-7-15: PRF(SHA256) and MAC(SHA256) reject unkeyed hash primitives.
    for expr in ["Adv(PRF(SHA256))", "Adv(MAC(SHA256))"] {
        let (est, iss) = estimate_theorem_with_issues(
            expr,
            &parse_bound_str(expr),
            &RefineProfile::default(),
            &ProverConfig::default(),
            false,
        );
        assert_eq!(est.overall_provable_bits, 0.0, "{expr}: {est:?}");
        assert!(!est.meets_target);
        assert!(
            iss.iter().any(|i| i.code == "E_REFINE_PARAM_MISMATCH"),
            "{expr} must emit E_REFINE_PARAM_MISMATCH: {iss:?}"
        );
    }

    // Kimi:RT-7-16: CRHF(16) and CRHF(64) honor explicit numeric bit-length.
    let (cr16, i16) = estimate_theorem_with_issues(
        "cr16",
        &parse_bound_str("Adv(CRHF(16))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i16.is_empty(), "{i16:?}");
    assert_eq!(cr16.components[0].direct_classical_bits, 8.0);
    assert_eq!(cr16.components[0].direct_quantum_bits, Some(5.3));
    assert_eq!(cr16.components[0].estimator, "CollisionSearch(16-bit)");

    let (cr64, i64) = estimate_theorem_with_issues(
        "cr64",
        &parse_bound_str("Adv(CRHF(64))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(i64.is_empty(), "{i64:?}");
    assert_eq!(cr64.components[0].direct_classical_bits, 32.0);
    assert_eq!(cr64.components[0].direct_quantum_bits, Some(21.3));
    assert_eq!(cr64.components[0].estimator, "CollisionSearch(64-bit)");
}

#[test]
fn fam29_nested_disjunction_sis_gsa_and_multicurve_groups() {
    // Kimi:RT-5-1: `Adv(A | A | A)` flattens without extra inner parens.
    let e_tri = proofoven_syntax::parse_expr("Adv(RSA(1024) | RSA(1024) | RSA(1024))")
        .expect("parse triple disjunction");
    assert_eq!(
        format_expr_compact(&e_tri.node),
        "Adv(RSA(1024) | RSA(1024) | RSA(1024))"
    );
    let (est_tri, iss_tri) = estimate_theorem_with_issues(
        "tri",
        &parse_bound_str("Adv(RSA(1024) | RSA(1024) | RSA(1024))"),
        &RefineProfile::default(),
        &ProverConfig {
            target_bits: 70.0,
            ..ProverConfig::default()
        },
        false,
    );
    assert!(iss_tri.is_empty(), "{iss_tri:?}");
    assert!((est_tri.overall_provable_bits - 80.0).abs() <= 0.5);
    assert!(est_tri.meets_target);

    // Kimi:RT-7-12: Plain SIS vs Module-SIS GSA + unsatisfiable fallback -> (0.0, 0.0, 0).
    let (s_c, s_q, s_bkz) = estimate_sis_core_svp(16, 32, 1021, 120.0);
    assert_eq!(s_bkz, 2);
    assert!((s_c - 0.584).abs() < 1e-3);
    assert!((s_q - 0.530).abs() < 1e-3);

    let (m_c, m_q, m_bkz) = estimate_sis_core_svp(256, 6, 8_380_417, 262_144.0);
    assert!(m_bkz >= 600 && m_bkz <= 3072, "got bkz={m_bkz}");
    assert!(m_c >= 180.0 && m_q >= 164.0, "got ({m_c}, {m_q})");

    let (u_c, u_q, u_bkz) = estimate_sis_core_svp(4, 4, 1_000_003, 1.0);
    assert_eq!((u_c, u_q, u_bkz), (0.0, 0.0, 0));

    // Kimi:RT-7-13: `assuming SIS(...)` baseline and conflict check.
    let (sis_base, sis_iss) = estimate_theorem_with_issues(
        "sis_base",
        &parse_bound_str("Adv(SIS(16, 32, 1021, 120))"),
        &RefineProfile::default(),
        &ProverConfig::default(),
        false,
    );
    assert!(sis_iss.is_empty(), "{sis_iss:?}");
    assert!(sis_base.overall_provable_bits < 1.0);
    assert!(sis_base.components[0].estimator.contains("bkz=2"));

    let mut prof_sis_conflict = RefineProfile::default();
    prof_sis_conflict.param_n = Some(256);
    let (sis_conf, sis_conf_iss) = estimate_theorem_with_issues(
        "sis_conf",
        &parse_bound_str("Adv(SIS(n=16, k=32, q=1021, beta_sis=120))"),
        &prof_sis_conflict,
        &ProverConfig::default(),
        false,
    );
    assert_eq!(sis_conf.overall_provable_bits, 0.0);
    assert!(
        sis_conf_iss
            .iter()
            .any(|i| i.code == "E_REFINE_PARAM_MISMATCH")
    );

    // Kimi:RT-7-17: Multi-curve `BDH(P256, BLS12-381)` rejects in both orders; `DLOG(P192, P521)` takes min.
    for expr in ["Adv(BDH(P256, BLS12-381))", "Adv(BDH(BLS12-381, P256))"] {
        let (est, iss) = estimate_theorem_with_issues(
            expr,
            &parse_bound_str(expr),
            &RefineProfile::default(),
            &ProverConfig::default(),
            false,
        );
        assert_eq!(est.overall_provable_bits, 0.0, "{expr}: {est:?}");
        assert_eq!(est.components[0].estimator, "Inapplicable(non-pairing-curve)");
        assert!(iss.iter().any(|i| i.verdict == OvenVerdict::Burnt));
    }

    for expr in ["Adv(DLOG(P192, P521))", "Adv(DLOG(P521, P192))"] {
        let (est, iss) = estimate_theorem_with_issues(
            expr,
            &parse_bound_str(expr),
            &RefineProfile::default(),
            &ProverConfig::default(),
            false,
        );
        assert!(iss.is_empty(), "{expr}: {iss:?}");
        assert!((est.overall_provable_bits - 96.0).abs() <= 0.1, "{expr}: {est:?}");
        assert_eq!(est.components[0].estimator, "PollardRho/GGM(P-192)");
    }
}
