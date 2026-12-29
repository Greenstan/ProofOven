//! Phase 11 Step 7 (Wave 7) — Tier D L3 scheme correctness certificates.
use proofoven_ir::lower_and_check;
use proofoven_lean_bridge::{
    certify_correct_v3_with_lean, synthesize_correct_v3_for_ir, synthesize_correct_v3_for_scheme,
    V3_ALLOWED_AXIOMS,
};
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3, check_correct_cert_v3_json, sanitize_lean_ident, CExpr,
    ProofCertificateV3Correct,
};
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}
fn lean_root() -> PathBuf {
    repo_root().join("lean")
}
fn load_src(rel: &str) -> String {
    let p = repo_root().join(rel);
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()))
}
fn compile(rel: &str) -> proofoven_ir::TypedIr {
    let src = load_src(rel);
    let ast = proofoven_syntax::parse(&src).unwrap_or_else(|e| panic!("parse {rel}: {e:?}"));
    lower_and_check(ast).ir
}

#[test]
fn correct_xor_otp_symenc_certifies_rust_and_lean() {
    let ir = compile("tests/phase11_wave7/xor_otp_symenc.oven");
    let outcomes = synthesize_correct_v3_for_ir(&ir);
    assert_eq!(outcomes.len(), 1);
    let (_, res) = &outcomes[0];
    let out = res.as_ref().expect("lowering must succeed");
    assert!(out.rust_accepted, "rust check failed: {:?}", out.failure_reason);
    assert_eq!(out.theorem_name, "XorOtp_correct");
    assert_eq!(out.certificate.as_ref().unwrap().proof.kind_label(), "xor_zip_key");
    let cert = out.certificate.as_ref().unwrap();
    let json = serde_json::to_string_pretty(cert).unwrap();
    let parsed = check_correct_cert_v3_json(&json);
    assert!(parsed.accepted, "strict JSON roundtrip rejected: {:?}", parsed.error);
    let lean = certify_correct_v3_with_lean(cert, Some(&lean_root()));
    assert!(lean.accepted, "Lean rejected: {:?}\nstderr:\n{}\nsource:\n{}", lean.error, lean.stderr, lean.lean_source);
    assert!(lean.forbidden_axioms.is_empty());
    for ax in &lean.axioms {
        assert!(V3_ALLOWED_AXIOMS.contains(&ax.as_str()), "axiom {ax}");
    }
    assert!(lean.lean_source.contains("theorem XorOtp_correct"));
}

#[test]
fn correct_mod_add_otp_symenc_certifies_rust_and_lean() {
    let ir = compile("tests/phase11_wave7/add_mod_otp_symenc.oven");
    let outcomes = synthesize_correct_v3_for_ir(&ir);
    assert_eq!(outcomes.len(), 1);
    let (_, res) = &outcomes[0];
    let out = res.as_ref().expect("lowering must succeed");
    assert!(out.rust_accepted, "rust check failed: {:?}", out.failure_reason);
    let proof_kind = out.certificate.as_ref().unwrap().proof.kind_label();
    assert_eq!(proof_kind, "add_mod_list_scalar_key");
    let lean = certify_correct_v3_with_lean(out.certificate.as_ref().unwrap(), Some(&lean_root()));
    assert!(lean.accepted, "Lean rejected: {:?}\nstderr:\n{}", lean.error, lean.stderr);
    for ax in &lean.axioms {
        assert!(V3_ALLOWED_AXIOMS.contains(&ax.as_str()), "axiom {ax}");
    }
}

#[test]
fn small_domain_shift_certifies_by_exhaustion_rust_and_lean() {
    let ir = compile("tests/phase11_wave7/small_domain_shift.oven");
    let outcomes = synthesize_correct_v3_for_ir(&ir);
    assert_eq!(outcomes.len(), 1);
    let (_, res) = &outcomes[0];
    let out = res.as_ref().expect("lowering must succeed");
    assert!(out.rust_accepted, "rust check failed: {:?}", out.failure_reason);
    let cert = out.certificate.as_ref().unwrap();
    assert_eq!(cert.proof.kind_label(), "exhaustive");
    let lean = certify_correct_v3_with_lean(cert, Some(&lean_root()));
    assert!(lean.accepted, "Lean rejected: {:?}\nstderr:\n{}\nsource:\n{}", lean.error, lean.stderr, lean.lean_source);
    for ax in &lean.axioms {
        assert!(V3_ALLOWED_AXIOMS.contains(&ax.as_str()), "axiom {ax}");
    }
}

#[test]
fn wrong_decrypt_mutants_rejected_by_rust_and_lean() {
    for rel in [
        "tests/phase11_wave7/wrong_decrypt_xor.oven",
        "tests/phase11_wave7/wrong_decrypt_small.oven",
        "tests/phase11_wave7/wrong_decrypt_l3_only.oven",
    ] {
        let ir = compile(rel);
        let outcomes = synthesize_correct_v3_for_ir(&ir);
        assert_eq!(outcomes.len(), 1, "{rel}");
        let (_, res) = &outcomes[0];
        let out = res.as_ref().expect("mutant lowering must succeed");
        assert!(!out.rust_accepted, "{rel}: mutant wrongly accepted by Rust certcheck");
        let cert = out.certificate.as_ref().expect("mutant cert present");
        // Strict JSON must reject too.
        let json = serde_json::to_string_pretty(cert).unwrap();
        assert!(!check_correct_cert_v3_json(&json).accepted, "{rel}: JSON accepted mutant");
        // Live Lean kernel must reject the lowered mutant certificate too.
        let lean = certify_correct_v3_with_lean(cert, Some(&lean_root()));
        assert!(!lean.accepted, "{rel}: mutant wrongly accepted by live Lean!\nsource:\n{}", lean.lean_source);
        assert!(lean.error.is_some());
        // Tampering the honest-looking core digest must also reject.
        let mut tampered = cert.clone();
        tampered.core_blake3 = "0".repeat(64);
        assert!(!check_correct_cert_v3(&tampered).accepted);
    }
}

#[test]
fn strict_json_rejects_unknown_fields_and_duplicate_keys() {
    let ir = compile("tests/phase11_wave7/xor_otp_symenc.oven");
    let scheme = ir.schemes.iter().find(|s| s.name == "XorOtp").unwrap();
    let out = synthesize_correct_v3_for_scheme(&ir, scheme).unwrap();
    let cert = out.certificate.unwrap();
    let json = serde_json::to_string(&cert).unwrap();
    assert!(check_correct_cert_v3_json(&json).accepted);
    // Unknown field
    let bad = json.replacen("{", "{\"unknown_field\":1,", 1);
    assert!(!check_correct_cert_v3_json(&bad).accepted);
    // Duplicate key (shallow splice of core_blake3)
    let dup = json.replacen("\"schema_version\":3,", "\"schema_version\":3,\"schema_version\":3,", 1);
    let res = check_correct_cert_v3_json(&dup);
    assert!(!res.accepted);
    // Ensure sanitizer gives valid theorem id
    assert_eq!(sanitize_lean_ident("XorOtp_correct"), "XorOtp_correct");
    let _ = CExpr::Err;
    let _: Option<ProofCertificateV3Correct> = None;
}
