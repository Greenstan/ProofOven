//! Spec 15 Slice 2 (`Gate G-S2`) integration tests for `core_v3_mac`:
//! - Honest PRF-MAC passes `check_mac_cert_v3` & `check_mac_cert_v3_json`
//!   (both `qV = 1` with `1 / 2^128` and `qV = 16` with `16 / 2^128`).
//! - All 4 Slice 2 mutants rejected + BLAKE3 digest tamper + JSON duplicate key rejected.
//! - Small-instance finite EUF-CMA executor verifies honest = `1/T`, constant-tag = `1.0`,
//!   key-leaking oracle = `1.0`, and replay without `not (m in Q)` = `1.0`.
//! - Standalone Lean 4 module emission sanity check.

use num_bigint::BigUint;
use proofoven_certcheck::core_v3_mac::{
    canonical_prf_tag_expr, canonical_prf_verify_expr, check_mac_cert_v3, check_mac_cert_v3_json,
    compute_mac_v3_blake3, emit_lean_v3_mac_module, eval_euf_cma_fin_rust, uses_key_outside_prf,
    MacExpr, MacFinAdvStrategy, MacFinAdversary, MacSchemeCore, ProofCertificateV3Mac,
    CORE_V3_MAC_KIND, CORE_V3_MAC_SCHEMA_VERSION,
};

fn pow2_decimal(bits: usize) -> String {
    (BigUint::from(1u8) << bits).to_string()
}

fn make_honest_mac_cert(tag_bits: u32, q_t: u64, q_v: u64, num: &str, den: &str) -> ProofCertificateV3Mac {
    let mut cert = ProofCertificateV3Mac {
        schema_version: CORE_V3_MAC_SCHEMA_VERSION,
        kind: CORE_V3_MAC_KIND.to_string(),
        theorem_name: "prf_mac_euf_cma".to_string(),
        scheme_name: "PrfMac".to_string(),
        notion_name: "EUF_CMA".to_string(),
        assumption_name: "PRF".to_string(),
        reduction_name: "R_MAC".to_string(),
        tag_expr: canonical_prf_tag_expr(),
        verify_expr: canonical_prf_verify_expr(),
        checks_fresh_msg: true,
        tag_bits,
        q_t,
        q_v,
        claimed_guess_num: num.to_string(),
        claimed_guess_den: den.to_string(),
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

#[test]
fn honest_prf_mac_single_verify_passes_struct_and_json() {
    let den = pow2_decimal(128);
    let cert = make_honest_mac_cert(128, 1024, 1, "1", &den);

    let res = check_mac_cert_v3(&cert);
    assert!(res.accepted, "expected accept, got error: {:?}", res.error);
    assert_eq!(res.core_blake3, compute_mac_v3_blake3(&cert));
    assert_eq!(res.tag_bits, 128);
    assert_eq!(res.q_t, 1024);
    assert_eq!(res.q_v, 1);

    let json = serde_json::to_string(&cert).expect("serialize cert");
    let json_res = check_mac_cert_v3_json(&json);
    assert!(
        json_res.accepted,
        "expected JSON accept, got error: {:?}",
        json_res.error
    );
    assert_eq!(json_res.core_blake3, cert.core_blake3);
}

#[test]
fn honest_prf_mac_multi_verify_16_passes_struct_and_json() {
    let den = pow2_decimal(128);
    let cert = make_honest_mac_cert(128, 1024, 16, "16", &den);

    let res = check_mac_cert_v3(&cert);
    assert!(res.accepted, "expected accept, got error: {:?}", res.error);
    assert_eq!(res.q_v, 16);

    let json = serde_json::to_string(&cert).expect("serialize multi-verify cert");
    let json_res = check_mac_cert_v3_json(&json);
    assert!(
        json_res.accepted,
        "expected JSON accept, got error: {:?}",
        json_res.error
    );
}

#[test]
fn mutant_1_constant_tag_rejected() {
    let den = pow2_decimal(128);
    let mut cert = make_honest_mac_cert(128, 1024, 1, "1", &den);
    cert.tag_expr = MacExpr::ConstTag(0);
    cert.verify_expr = MacExpr::EqTag(Box::new(MacExpr::TagArg), Box::new(MacExpr::ConstTag(0)));
    cert.seal_core_blake3();

    let res = check_mac_cert_v3(&cert);
    assert!(!res.accepted, "constant-tag mutant must be rejected");
    assert!(res.error.as_deref().unwrap_or("").contains("tag_expr"));
}

#[test]
fn mutant_2_key_leaking_oracle_rejected() {
    let den = pow2_decimal(128);
    let mut cert = make_honest_mac_cert(128, 1024, 1, "1", &den);
    cert.tag_expr = MacExpr::LeakPair(Box::new(canonical_prf_tag_expr()), Box::new(MacExpr::Key));
    cert.seal_core_blake3();

    assert!(uses_key_outside_prf(&cert.tag_expr));
    assert!(cert.to_scheme().oracle_leaks_key());

    let res = check_mac_cert_v3(&cert);
    assert!(!res.accepted, "key-leaking oracle mutant must be rejected");
    assert!(
        res.error
            .as_deref()
            .unwrap_or("")
            .contains("leaks secret key"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn mutant_3_missing_freshness_check_rejected() {
    let den = pow2_decimal(128);
    let mut cert = make_honest_mac_cert(128, 1024, 1, "1", &den);
    cert.checks_fresh_msg = false;
    cert.seal_core_blake3();

    let res = check_mac_cert_v3(&cert);
    assert!(
        !res.accepted,
        "missing `not (m in Q)` mutant must be rejected"
    );
    assert!(
        res.error.as_deref().unwrap_or("").contains("not (m in Q)"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn mutant_4_wrong_bounds_rejected() {
    let den128 = pow2_decimal(128);
    let den129 = pow2_decimal(129);

    // 4a: 1 / 2^128 claimed when qV = 16 (needs >= 16 / 2^128).
    let cert_multi_too_small = make_honest_mac_cert(128, 1024, 16, "1", &den128);
    let res_a = check_mac_cert_v3(&cert_multi_too_small);
    assert!(!res_a.accepted, "1/2^128 for qV=16 must be rejected");

    // 4b: 0 / 1 claimed.
    let cert_zero = make_honest_mac_cert(128, 1024, 1, "0", "1");
    let res_b = check_mac_cert_v3(&cert_zero);
    assert!(!res_b.accepted, "0/1 bound must be rejected");

    // 4c: 1 / 2^129 claimed for tagBits = 128.
    let cert_too_tight = make_honest_mac_cert(128, 1024, 1, "1", &den129);
    let res_c = check_mac_cert_v3(&cert_too_tight);
    assert!(!res_c.accepted, "1/2^129 for 128-bit tags must be rejected");

    // 4d: zero denominator rejected.
    let cert_zero_den = make_honest_mac_cert(128, 1024, 1, "1", "0");
    let res_d = check_mac_cert_v3(&cert_zero_den);
    assert!(!res_d.accepted, "zero denominator must be rejected");

    // 4e: qV = 0 rejected.
    let cert_zero_qv = make_honest_mac_cert(128, 1024, 0, "1", &den128);
    let res_e = check_mac_cert_v3(&cert_zero_qv);
    assert!(!res_e.accepted, "q_v = 0 must be rejected");
}

#[test]
fn digest_tamper_and_duplicate_json_key_rejected() {
    let den = pow2_decimal(128);
    let mut cert = make_honest_mac_cert(128, 1024, 1, "1", &den);
    let orig_digest = cert.core_blake3.clone();

    // Tamper q_v without re-sealing digest.
    cert.q_v = 2;
    let res_tamper = check_mac_cert_v3(&cert);
    assert!(!res_tamper.accepted, "tampered cert must be rejected");
    assert!(
        res_tamper
            .error
            .as_deref()
            .unwrap_or("")
            .contains("digest mismatch"),
        "unexpected error: {:?}",
        res_tamper.error
    );

    // Restore honest cert and inject a duplicate JSON key.
    cert.q_v = 1;
    cert.core_blake3 = orig_digest;
    let valid_json = serde_json::to_string(&cert).expect("serialize honest cert");
    let dup_json = valid_json.replacen(
        "\"checks_fresh_msg\":true",
        "\"checks_fresh_msg\":false,\"checks_fresh_msg\":true",
        1,
    );
    let res_dup = check_mac_cert_v3_json(&dup_json);
    assert!(!res_dup.accepted, "duplicate JSON key must be rejected");
    assert!(
        res_dup
            .error
            .as_deref()
            .unwrap_or("")
            .contains("DuplicateJsonKey")
            || res_dup.error.as_deref().unwrap_or("").contains("duplicate"),
        "unexpected error: {:?}",
        res_dup.error
    );

    // Unknown JSON field rejected via `#[serde(deny_unknown_fields)]`.
    let unknown_field_json = format!("{},\"extra_field\":1}}", &valid_json[..valid_json.len() - 1]);
    let res_unknown = check_mac_cert_v3_json(&unknown_field_json);
    assert!(!res_unknown.accepted, "unknown JSON field must be rejected");
}

#[test]
fn finite_euf_cma_executor_matches_exact_probabilities() {
    let tag_space = 16u64;
    let honest = MacSchemeCore::honest_prf_mac();

    let guess_adv = MacFinAdversary {
        name: "guess_or_const".to_string(),
        q_t: 1,
        q_v: 1,
        strategy: MacFinAdvStrategy::GuessOrConstantForger,
    };
    let key_leak_adv = MacFinAdversary {
        name: "key_leak".to_string(),
        q_t: 1,
        q_v: 1,
        strategy: MacFinAdvStrategy::KeyLeakForger,
    };
    let replay_adv = MacFinAdversary {
        name: "replay".to_string(),
        q_t: 1,
        q_v: 1,
        strategy: MacFinAdvStrategy::ReplayForger,
    };
    let multi_adv = MacFinAdversary {
        name: "multi_guess_4".to_string(),
        q_t: 1,
        q_v: 4,
        strategy: MacFinAdvStrategy::MultiVerifyGuessForger,
    };

    // 1. Honest PRF-MAC over T = 16 -> exact forgery probability 1/16 (16/256), replay blocked (0/256).
    let (w_honest, tot_honest) = eval_euf_cma_fin_rust(tag_space, &honest, &guess_adv);
    assert_eq!((w_honest, tot_honest), (16, 256));
    assert_eq!(w_honest * 16, tot_honest);

    let (w_honest_kl, tot_honest_kl) = eval_euf_cma_fin_rust(tag_space, &honest, &key_leak_adv);
    assert_eq!((w_honest_kl, tot_honest_kl), (16, 256));

    let (w_honest_rep, tot_honest_rep) = eval_euf_cma_fin_rust(tag_space, &honest, &replay_adv);
    assert_eq!((w_honest_rep, tot_honest_rep), (0, 256));

    let (w_honest_multi, tot_honest_multi) = eval_euf_cma_fin_rust(tag_space, &honest, &multi_adv);
    assert_eq!((w_honest_multi, tot_honest_multi), (64, 256));
    assert_eq!(w_honest_multi * 4, tot_honest_multi); // 4/16 = 1/4

    // 2. Constant-tag MAC -> forgery probability 1.0 (256/256).
    let const_scheme = MacSchemeCore {
        tag_expr: MacExpr::ConstTag(0),
        verify_expr: MacExpr::EqTag(Box::new(MacExpr::TagArg), Box::new(MacExpr::ConstTag(0))),
        checks_fresh_msg: true,
    };
    let (w_const, tot_const) = eval_euf_cma_fin_rust(tag_space, &const_scheme, &guess_adv);
    assert_eq!((w_const, tot_const), (256, 256));

    // 3. Key-leaking oracle -> forgery probability 1.0 (256/256).
    let leak_scheme = MacSchemeCore {
        tag_expr: MacExpr::LeakPair(Box::new(canonical_prf_tag_expr()), Box::new(MacExpr::Key)),
        verify_expr: canonical_prf_verify_expr(),
        checks_fresh_msg: true,
    };
    let (w_leak, tot_leak) = eval_euf_cma_fin_rust(tag_space, &leak_scheme, &key_leak_adv);
    assert_eq!((w_leak, tot_leak), (256, 256));

    // 4. Missing `not (m in Q)` replay -> forgery probability 1.0 (256/256).
    let no_fresh_scheme = MacSchemeCore {
        tag_expr: canonical_prf_tag_expr(),
        verify_expr: canonical_prf_verify_expr(),
        checks_fresh_msg: false,
    };
    let (w_rep, tot_rep) = eval_euf_cma_fin_rust(tag_space, &no_fresh_scheme, &replay_adv);
    assert_eq!((w_rep, tot_rep), (256, 256));
}

#[test]
fn emit_lean_v3_mac_module_contains_cert_and_soundness_instantiation() {
    let den = pow2_decimal(128);
    let cert = make_honest_mac_cert(128, 1024, 16, "16", &den);
    let lean_src = emit_lean_v3_mac_module(&cert);

    assert!(lean_src.contains("import ProofOven.Kernel.CoreV3Mac"));
    assert!(lean_src.contains("def cert : EufCmaCertV3"));
    assert!(lean_src.contains("tagBits := 128"));
    assert!(lean_src.contains("qV := 16"));
    assert!(lean_src.contains(&den));
    assert!(lean_src.contains("checkEufCmaCertV3 cert = true := by decide"));
    assert!(lean_src.contains("checkEufCmaCertV3_sound cert cert_valid"));
    assert!(lean_src.contains("#print axioms security_theorem"));
}
