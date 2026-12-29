//! Phase 11 Step 7 (Wave 7) — end-to-end CLI tests for L3 scheme correctness
//! (`<Scheme>_correct`) certificates and the fail-closed `E_L3_ADMIT_FORBIDDEN` gate.

use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn fixture(name: &str) -> PathBuf {
    repo_root().join("tests/phase11_wave7").join(name)
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_wave7_e2e_{}_{}_{}",
        std::process::id(),
        nanos,
        tag
    ));
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON ({e})\nstatus={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn diag_codes(j: &Value) -> Vec<String> {
    j["diagnostics"]
        .as_array()
        .map(|ds| {
            ds.iter()
                .filter_map(|d| d["code"].as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}

#[test]
fn l3_xor_otp_bakes_emits_cert_and_verifies_with_source_and_lean() {
    let dir = make_temp_dir("xor_otp");
    let _guard = DirGuard(dir.clone());
    let src = fixture("xor_otp_symenc.oven");
    let cert_path = dir.join("xor_otp.correctness.cert.json");
    let lean_dir = dir.join("lean");

    let bake = run_oven(&[
        "bake",
        src.to_str().unwrap(),
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--export-lean",
        lean_dir.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        bake.status.code(),
        Some(0),
        "bake failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bake.stdout),
        String::from_utf8_lossy(&bake.stderr)
    );
    let bj = parse_json(&bake);
    assert_eq!(bj["ok"], true);
    // Step 4 claims semantics: `scheme S is SymEnc` alone is not a security claim;
    // the correctness gate still runs and records the discharged obligation.
    assert_eq!(bj["verdict"], "NoClaims");
    assert_eq!(bj["level"], "L3");
    let entries = bj["scheme_correctness"]
        .as_array()
        .expect("scheme_correctness array");
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0]["accepted"], true);
    assert_eq!(entries[0]["scheme"], "XorOtp");
    assert_eq!(entries[0]["theorem"], "XorOtp_correct");
    assert_eq!(entries[0]["proof_kind"], "xor_zip_key");
    let digest = entries[0]["core_blake3"]
        .as_str()
        .expect("core_blake3")
        .to_string();
    assert_eq!(digest.len(), 64);
    assert!(
        entries[0]["proved_statement"]
            .as_str()
            .unwrap_or("")
            .contains("XorOtp_correct"),
        "expected obligation in proved_statement: {}",
        entries[0]
    );
    assert!(
        !diag_codes(&bj).iter().any(|c| c == "E_L3_ADMIT_FORBIDDEN"),
        "honest scheme must not emit E_L3_ADMIT_FORBIDDEN: {}",
        bj["diagnostics"]
    );

    // Emitted correctness certificate (schema_version 3, kind = correctness).
    assert!(cert_path.is_file(), "emitted correctness certificate missing");
    let cert: Value =
        serde_json::from_str(&fs::read_to_string(&cert_path).unwrap()).expect("cert JSON");
    assert_eq!(cert["schema_version"], 3);
    assert_eq!(cert["kind"], "correctness");
    assert_eq!(cert["theorem_name"], "XorOtp_correct");
    assert_eq!(cert["scheme_name"], "XorOtp");
    assert_eq!(cert["scheme_kind"], "SymEnc");
    assert_eq!(cert["core_blake3"], digest);
    assert_eq!(cert["proof"], "XorZipKey");

    // Exported Lean module contains the `<Scheme>_correct` theorem obligation.
    let lean_file = lean_dir.join("xor_otp_symenc.v3.lean");
    assert!(lean_file.is_file(), "exported Lean file missing: {}", lean_file.display());
    let lean_src = fs::read_to_string(&lean_file).unwrap();
    assert!(lean_src.contains("import ProofOven.Kernel.CoreV3Correct"));
    assert!(lean_src.contains("theorem XorOtp_correct : CorrectObligation XorOtp_correct_core"));
    assert!(lean_src.contains("checkProof_sound"));
    assert!(lean_src.contains("#print axioms XorOtp_correct"));

    // Offline verify-cert --source --both (Rust proofoven-certcheck + live Lean 4).
    let vc = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        src.to_str().unwrap(),
        "--both",
        "--format",
        "json",
    ]);
    assert_eq!(
        vc.status.code(),
        Some(0),
        "verify-cert --both failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&vc.stdout),
        String::from_utf8_lossy(&vc.stderr)
    );
    let vcj = parse_json(&vc);
    assert_eq!(vcj["ok"], true);
    assert_eq!(vcj["accepted"], true);
    assert_eq!(vcj["kind"], "correctness");
    assert_eq!(vcj["source_matched"], true);
    assert_eq!(vcj["rust_ok"], true);
    assert_eq!(vcj["lean_ok"], true);
    assert_eq!(vcj["agreed"], true);
    assert_eq!(vcj["core_blake3"], digest);
    assert_eq!(
        vcj["forbidden_axioms"].as_array().map(|a| a.len()),
        Some(0)
    );
    for ax in vcj["axioms"].as_array().expect("axioms array") {
        let s = ax.as_str().unwrap();
        assert!(
            matches!(s, "propext" | "Quot.sound"),
            "unexpected axiom `{s}` in correctness certificate"
        );
    }

    // Tampered certificate digest must be rejected (exit 3).
    let mut tampered = cert.clone();
    tampered["core_blake3"] = Value::String("0".repeat(64));
    let bad_cert = dir.join("tampered.cert.json");
    fs::write(&bad_cert, serde_json::to_string_pretty(&tampered).unwrap()).unwrap();
    let bad_out = run_oven(&[
        "verify-cert",
        bad_cert.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bad_out.status.code(), Some(3));
    let bj_bad = parse_json(&bad_out);
    assert_eq!(bj_bad["ok"], false);
    assert_eq!(bj_bad["accepted"], false);

    // Unknown field / strict JSON rejection.
    let json = serde_json::to_string(&cert).unwrap();
    let unknown = json.replacen("{", "{\"unexpected\":1,", 1);
    let bad_json = dir.join("unknown.cert.json");
    fs::write(&bad_json, unknown).unwrap();
    let unk_out = run_oven(&["verify-cert", bad_json.to_str().unwrap(), "--format", "json"]);
    assert_eq!(unk_out.status.code(), Some(3));

    // Tampered source must fail source binding (E_CERT_SOURCE_MISMATCH, exit 3).
    let src_text = fs::read_to_string(&src).unwrap();
    let tampered_src = src_text.replacen(
        "return bytes([ ct[i] xor key[i] | i in 0..|ct| ])",
        "return bytes([ (ct[i] xor key[i]) xor 1 | i in 0..|ct| ])",
        1,
    );
    assert_ne!(src_text, tampered_src);
    let bad_src = dir.join("tampered_source.oven");
    fs::write(&bad_src, tampered_src).unwrap();
    let bad_src_out = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        bad_src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bad_src_out.status.code(), Some(3));
    let bsj = parse_json(&bad_src_out);
    assert_eq!(bsj["ok"], false);
    assert_eq!(bsj["accepted"], false);
    assert_eq!(bsj["source_matched"], false);
    assert_eq!(bsj["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
}

#[test]
fn l3_add_mod_otp_certifies_alternative_subtraction_form_by_algebraic_proof() {
    let src = fixture("add_mod_otp_symenc.oven");
    let out = run_oven(&["bake", src.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "add-mod OTP bake failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["verdict"], "NoClaims");
    let entries = j["scheme_correctness"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0]["accepted"], true);
    assert_eq!(entries[0]["theorem"], "AddOtp_correct");
    assert_eq!(entries[0]["proof_kind"], "add_mod_list_scalar_key");
    assert!(!diag_codes(&j).iter().any(|c| c == "E_L3_ADMIT_FORBIDDEN"));
}

#[test]
fn l3_small_domain_exhaustion_cipher_certifies() {
    let src = fixture("small_domain_shift_l3_unclaimed.oven");
    let out = run_oven(&["bake", src.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "small-domain bake failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["level"], "L3");
    let entries = j["scheme_correctness"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0]["accepted"], true);
    assert_eq!(entries[0]["theorem"], "SmallShiftInferred_correct");
    assert_eq!(entries[0]["proof_kind"], "exhaustive");
    assert!(!diag_codes(&j).iter().any(|c| c == "E_L3_ADMIT_FORBIDDEN"));
}

#[test]
fn l3_wrong_decrypt_is_rejected_with_e_l3_admit_forbidden() {
    // L3-only wrong decrypt (auto_test suppressed, large keyspace): must fail closed
    // under the new correctness gate as Underbaked with E_L3_ADMIT_FORBIDDEN.
    let src = fixture("wrong_decrypt_l3_only.oven");
    let out = run_oven(&["bake", src.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "wrong decrypt must be Underbaked (exit 3):\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], false);
    assert_eq!(j["verdict"], "Underbaked");
    assert_ne!(j["verdict"], "Baked");
    assert_ne!(j["verdict"], "Proofed");
    let codes = diag_codes(&j);
    assert!(
        codes.iter().any(|c| c == "E_L3_ADMIT_FORBIDDEN"),
        "expected E_L3_ADMIT_FORBIDDEN, got {codes:?}"
    );
    let entries = j["scheme_correctness"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0]["accepted"], false);
    assert_eq!(entries[0]["theorem"], "BadXorOtp_correct");

    // `verify-artifact` applies the same L3 correctness gate (fail closed).
    let va = run_oven(&[
        "verify-artifact",
        src.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(va.status.code(), Some(0));
    let vaj = parse_json(&va);
    assert_eq!(vaj["ok"], false);
    assert_eq!(vaj["verdict"], "Underbaked");
    assert_eq!(vaj["badge_tier"], "Failed");
    assert!(
        vaj["files"][0]["details"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| {
                d.as_str()
                    .is_some_and(|s| s.contains("E_L3_ADMIT_FORBIDDEN"))
            })),
        "expected E_L3_ADMIT_FORBIDDEN in verify-artifact details: {vaj}"
    );

    // Wrong decrypt also caught by the existing L1 auto-test remains rejected and
    // additionally records the L3 correctness gate failure.
    let src2 = fixture("wrong_decrypt_xor.oven");
    let out2 = run_oven(&["bake", src2.to_str().unwrap(), "--format", "json"]);
    assert_ne!(out2.status.code(), Some(0));
    let j2 = parse_json(&out2);
    assert_ne!(j2["verdict"], "Proofed");
    assert_ne!(j2["verdict"], "Baked");
    let codes2 = diag_codes(&j2);
    assert!(
        codes2.iter().any(|c| c == "E_L3_ADMIT_FORBIDDEN"),
        "expected L3 gate diagnostic on L1-caught wrong decrypt, got {codes2:?}"
    );
    assert!(
        codes2.iter().any(|c| c == "E_SCHEME_ROUNDTRIP_FAILED"),
        "expected existing roundtrip diagnostic, got {codes2:?}"
    );
}

#[test]
fn l2_scheme_correctness_gate_is_unchanged() {
    let src = fixture("l2_xor_otp_symenc.oven");
    let out = run_oven(&["bake", src.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "L2 draw must remain unchanged:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["level"], "L2");
    assert_eq!(j["ok"], true);
    // Under Step 4 claims semantics a contract-only scheme has no security claim.
    assert_eq!(j["verdict"], "NoClaims");
    // No L3 correctness certificate/gate at L2.
    let entries = j["scheme_correctness"].as_array().expect("scheme_correctness");
    assert!(entries.is_empty(), "L2 must not gate on L3 correctness: {entries:?}");
    assert!(
        !diag_codes(&j).iter().any(|c| c == "E_L3_ADMIT_FORBIDDEN"),
        "L2 must not emit E_L3_ADMIT_FORBIDDEN: {}",
        j["diagnostics"]
    );
}
