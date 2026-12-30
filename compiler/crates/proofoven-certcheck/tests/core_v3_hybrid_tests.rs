//! Spec 15 Slice 4 (`Gate G-S4`) — Pure-Rust integration test suite for
//! `proofoven_certcheck::core_v3_hybrid`.

use proofoven_certcheck::core_v3_hybrid::{
    check_hybrid_cert_v3, check_hybrid_cert_v3_json, compute_hybrid_v3_blake3,
    emit_lean_v3_hybrid_module, nat_dist, HybridExpr, HybridGame, ProofCertificateV3Hybrid,
    CORE_V3_HYBRID_KIND, CORE_V3_HYBRID_SCHEMA_VERSION,
};

fn honest_mlkem_aes_gcm_cert() -> ProofCertificateV3Hybrid {
    ProofCertificateV3Hybrid::honest_instantiation(
        "HybridPKE(MLKEM, AES_GCM)",
        "KEM_IND_CPA(MLKEM)",
        "DEM_IND_CPA(AES_GCM)",
        1,
        1,
    )
}

#[test]
fn honest_hybrid_mlkem_aes_gcm_passes_struct_and_json() {
    let cert = honest_mlkem_aes_gcm_cert();
    assert_eq!(cert.schema_version, CORE_V3_HYBRID_SCHEMA_VERSION);
    assert_eq!(cert.kind, CORE_V3_HYBRID_KIND);
    assert_eq!(cert.real_cipher_expr, HybridGame::GameReal.expr());
    assert_eq!(cert.h1_cipher_expr, HybridGame::GameH1.expr());
    assert_eq!(cert.ideal_cipher_expr, HybridGame::GameIdeal.expr());

    let res = check_hybrid_cert_v3(&cert);
    assert!(res.accepted, "expected honest cert to pass: {:?}", res);
    assert_eq!(res.core_blake3, compute_hybrid_v3_blake3(&cert));
    assert_eq!(res.kem_coeff_checked, 1);
    assert_eq!(res.dem_coeff_checked, 1);
    assert!(res.error.is_none());

    let json = serde_json::to_string(&cert).expect("serialize honest hybrid cert");
    let json_res = check_hybrid_cert_v3_json(&json);
    assert!(
        json_res.accepted,
        "expected honest JSON cert to pass: {:?}",
        json_res
    );
    assert_eq!(json_res.core_blake3, cert.core_blake3);
}

#[test]
fn mutant1_dropped_dem_encryption_rejected() {
    let mut cert = honest_mlkem_aes_gcm_cert();
    cert.real_cipher_expr = HybridExpr::pair(HybridExpr::KemCt, HybridExpr::PlainMsg);
    cert.seal_core_blake3();

    let res = check_hybrid_cert_v3(&cert);
    assert!(!res.accepted);
    assert!(res
        .error
        .as_deref()
        .unwrap_or("")
        .contains("real_cipher_expr"));

    let json = serde_json::to_string(&cert).unwrap();
    assert!(!check_hybrid_cert_v3_json(&json).accepted);
}

#[test]
fn mutant2_constant_reused_dem_key_rejected() {
    let mut cert = honest_mlkem_aes_gcm_cert();
    cert.real_cipher_expr = HybridExpr::pair(
        HybridExpr::KemCt,
        HybridExpr::dem_encrypt(HybridExpr::ConstKey, HybridExpr::PlainMsg),
    );
    cert.seal_core_blake3();

    let res = check_hybrid_cert_v3(&cert);
    assert!(!res.accepted);
    assert!(res
        .error
        .as_deref()
        .unwrap_or("")
        .contains("real_cipher_expr"));
}

#[test]
fn mutant3_missing_kem_advantage_term_rejected() {
    let mut cert = honest_mlkem_aes_gcm_cert();
    cert.claimed_kem_coeff = 0;
    cert.seal_core_blake3();

    let res = check_hybrid_cert_v3(&cert);
    assert!(!res.accepted);
    assert!(res
        .error
        .as_deref()
        .unwrap_or("")
        .contains("claimed_kem_coeff"));
}

#[test]
fn mutant4_missing_dem_advantage_term_and_undeclared_dem_assumption_rejected() {
    // 4a: Missing Adv(DEM) coefficient
    let mut cert_zero_dem = honest_mlkem_aes_gcm_cert();
    cert_zero_dem.claimed_dem_coeff = 0;
    cert_zero_dem.seal_core_blake3();

    let res_zero = check_hybrid_cert_v3(&cert_zero_dem);
    assert!(!res_zero.accepted);
    assert!(res_zero
        .error
        .as_deref()
        .unwrap_or("")
        .contains("claimed_dem_coeff"));

    // 4b: Undeclared DEM assumption
    let mut cert_undeclared = honest_mlkem_aes_gcm_cert();
    cert_undeclared.assumptions = vec!["KEM_IND_CPA(MLKEM)".to_string()];
    cert_undeclared.seal_core_blake3();

    let res_undeclared = check_hybrid_cert_v3(&cert_undeclared);
    assert!(!res_undeclared.accepted);
    assert!(res_undeclared
        .error
        .as_deref()
        .unwrap_or("")
        .contains("DEM assumption"));
}

#[test]
fn leaked_kem_shared_secret_and_broken_hops_rejected() {
    // Leaked KEM shared secret in ciphertext
    let mut leaked = honest_mlkem_aes_gcm_cert();
    leaked.real_cipher_expr = HybridExpr::pair(
        HybridExpr::KemSsReal,
        HybridExpr::dem_encrypt(HybridExpr::KemSsReal, HybridExpr::PlainMsg),
    );
    leaked.seal_core_blake3();
    assert!(!check_hybrid_cert_v3(&leaked).accepted);

    // Broken H1 hop (no KEM real->ideal transition)
    let mut broken_h1 = honest_mlkem_aes_gcm_cert();
    broken_h1.h1_cipher_expr = HybridExpr::canonical_real();
    broken_h1.seal_core_blake3();
    let res_h1 = check_hybrid_cert_v3(&broken_h1);
    assert!(!res_h1.accepted);
    assert!(res_h1
        .error
        .as_deref()
        .unwrap_or("")
        .contains("h1_cipher_expr"));

    // WrongHybridOp in ideal ciphertext
    let mut wrong_ideal = honest_mlkem_aes_gcm_cert();
    wrong_ideal.ideal_cipher_expr = HybridExpr::pair(
        HybridExpr::KemCt,
        HybridExpr::WrongHybridOp {
            tag: "forged_ideal".to_string(),
        },
    );
    wrong_ideal.seal_core_blake3();
    let res_ideal = check_hybrid_cert_v3(&wrong_ideal);
    assert!(!res_ideal.accepted);
    assert!(res_ideal
        .error
        .as_deref()
        .unwrap_or("")
        .contains("ideal_cipher_expr"));
}

#[test]
fn digest_tamper_rejected() {
    let mut cert = honest_mlkem_aes_gcm_cert();
    // Flip a hex character in `core_blake3`.
    let mut bytes = cert.core_blake3.clone().into_bytes();
    bytes[0] = if bytes[0] == b'0' { b'1' } else { b'0' };
    cert.core_blake3 = String::from_utf8(bytes).unwrap();

    let res = check_hybrid_cert_v3(&cert);
    assert!(!res.accepted);
    assert!(res.error.as_deref().unwrap_or("").contains("core_blake3"));

    // Modify semantic field without re-sealing digest.
    let mut unsealed = honest_mlkem_aes_gcm_cert();
    unsealed.claimed_kem_coeff = 2;
    let res2 = check_hybrid_cert_v3(&unsealed);
    assert!(!res2.accepted);
    assert!(res2.error.as_deref().unwrap_or("").contains("core_blake3"));
}

#[test]
fn json_duplicate_key_and_unknown_field_rejected() {
    let cert = honest_mlkem_aes_gcm_cert();
    let valid_json = serde_json::to_string(&cert).unwrap();

    // Inject duplicate top-level key `"claimed_kem_coeff": 1`
    let dup_json = valid_json.replacen(
        "\"claimed_kem_coeff\":1",
        "\"claimed_kem_coeff\":1,\"claimed_kem_coeff\":1",
        1,
    );
    let dup_res = check_hybrid_cert_v3_json(&dup_json);
    assert!(!dup_res.accepted);
    assert!(dup_res
        .error
        .as_deref()
        .unwrap_or("")
        .contains("strict JSON prescan"));

    // Inject unknown field (must be rejected by `#[serde(deny_unknown_fields)]`)
    let unknown_json = valid_json.replacen(
        "\"schema_version\":3",
        "\"schema_version\":3,\"extra_untrusted\":true",
        1,
    );
    let unknown_res = check_hybrid_cert_v3_json(&unknown_json);
    assert!(!unknown_res.accepted);
    assert!(unknown_res
        .error
        .as_deref()
        .unwrap_or("")
        .contains("malformed ProofCertificateV3Hybrid JSON"));
}

#[test]
fn wrong_schema_version_and_kind_rejected() {
    let mut wrong_ver = honest_mlkem_aes_gcm_cert();
    wrong_ver.schema_version = 2;
    wrong_ver.seal_core_blake3();
    assert!(!check_hybrid_cert_v3(&wrong_ver).accepted);

    let mut wrong_kind = honest_mlkem_aes_gcm_cert();
    wrong_kind.kind = "not_hybrid".to_string();
    wrong_kind.seal_core_blake3();
    assert!(!check_hybrid_cert_v3(&wrong_kind).accepted);
}

#[test]
fn triangle_inequality_and_lean_module_emitter_sanity() {
    for (a, b, c) in [(0u128, 5, 12), (100, 37, 88), (42, 42, 42), (999, 0, 500)] {
        assert!(nat_dist(a, c) <= nat_dist(a, b) + nat_dist(b, c));
    }

    let cert = honest_mlkem_aes_gcm_cert();
    let lean = emit_lean_v3_hybrid_module(&cert);
    assert!(lean.contains("import ProofOven.Kernel.CoreV3Hybrid"));
    assert!(lean.contains("def cert : HybridCertV3"));
    assert!(lean.contains("theoremName := \"HybridPKE(MLKEM, AES_GCM)_ind_cpa\""));
    assert!(lean.contains("notionName := \"IND_CPA\""));
    assert!(lean.contains("HybridPKE(MLKEM, AES_GCM)"));
    assert!(lean.contains("(.pair .kemCt (.demEncrypt .kemSsReal .plainMsg))"));
    assert!(lean.contains("(.pair .kemCt (.demEncrypt .kemSsIdeal .plainMsg))"));
    assert!(lean.contains("(.pair .kemCt .demIdealCt)"));
    assert!(lean.contains("theorem cert_valid : checkHybridCertV3 cert = true := by decide"));
    assert!(lean.contains("checkHybridCertV3_sound cert cert_valid M"));
    assert!(lean.contains("#print axioms hybrid_security_theorem"));
}

#[test]
fn g2_theorem_name_and_notion_name_enforced_and_sealed_in_digest() {
    // Custom theorem_name with IND_CPA passes
    let custom = honest_mlkem_aes_gcm_cert()
        .with_theorem_and_notion("hybrid_pke_ind_cpa_thm", "IND_CPA");
    assert!(check_hybrid_cert_v3(&custom).accepted);

    // Forged IND_CCA2 notion rejected even when re-sealed
    let cca2 = honest_mlkem_aes_gcm_cert()
        .with_theorem_and_notion("hybrid_pke_ind_cca2", "IND_CCA2");
    let res_cca2 = check_hybrid_cert_v3(&cca2);
    assert!(!res_cca2.accepted);
    assert!(res_cca2
        .error
        .as_deref()
        .unwrap_or("")
        .contains("notion_name"));

    // Empty notion_name rejected
    let empty_notion = honest_mlkem_aes_gcm_cert().with_theorem_and_notion("thm", "");
    assert!(!check_hybrid_cert_v3(&empty_notion).accepted);

    // Blank theorem_name rejected
    let blank_thm = honest_mlkem_aes_gcm_cert().with_theorem_and_notion("   ", "IND_CPA");
    assert!(!check_hybrid_cert_v3(&blank_thm).accepted);

    // Tampering theorem_name without re-sealing breaks core_blake3
    let mut tampered = custom.clone();
    tampered.theorem_name = "forged_thm".to_string();
    let res_tamper = check_hybrid_cert_v3(&tampered);
    assert!(!res_tamper.accepted);
    assert!(res_tamper
        .error
        .as_deref()
        .unwrap_or("")
        .contains("core_blake3"));
}
