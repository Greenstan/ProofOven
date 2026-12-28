//! Phase 7 CLI integration tests for:
//! - `oven bake --certify-rust` (sub-millisecond, zero Lean required)
//! - `oven bake --certify-both` (1-to-1 differential parity between Rust and live Lean 4)
//! - `oven bake --emit-cert <path.json>`
//! - `oven verify-cert <cert.json> [--both] [--json]` (positive, tampered, and malformed JSON)

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_phase7_certcheck_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .current_dir(repo_root())
        .output()
        .expect("failed to execute oven CLI")
}

fn parse_json(out: &Output) -> serde_json::Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\nexit={:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

#[test]
fn bake_certify_rust_verifies_l3_without_lean_install() {
    let empty_home = temp_dir("no_lean_home");
    let out = Command::new(env!("CARGO_BIN_EXE_oven"))
        .args([
            "bake",
            "tests/phase06/p65_paradigms/even_mansour_hcoeff.oven",
            "--certify-rust",
            "--format",
            "json",
        ])
        .current_dir(repo_root())
        .env("PATH", "")
        .env("HOME", &empty_home)
        .output()
        .expect("failed to execute oven");

    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["verdict"], "Baked");
    assert_eq!(j["level"], "L3");
    assert!(j["lean_cert"].is_null(), "--certify-rust must not invoke Lean");
    let rust_certs = j["rust_certs"].as_array().expect("rust_certs array");
    assert_eq!(rust_certs.len(), 1);
    assert_eq!(rust_certs[0]["accepted"], true);
}

#[test]
fn bake_certify_both_and_emit_cert_then_verify_cert_positive_and_tampered() {
    let dir = temp_dir("both_and_verify");
    let cert_path = dir.join("kzg_agm.cert.json");
    let cert_str = cert_path.to_str().unwrap();

    // 1) `oven bake --certify-both --emit-cert <path.json>`
    let out = run_oven(&[
        "bake",
        "tests/phase06/p65_paradigms/kzg_eval_agm.oven",
        "--certify-both",
        "--emit-cert",
        cert_str,
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["verdict"], "Baked");
    let diffs = j["differential_certs"]
        .as_array()
        .expect("differential_certs");
    assert_eq!(diffs.len(), 1);
    assert_eq!(diffs[0]["rust_ok"], true);
    assert_eq!(diffs[0]["lean_ok"], true);
    assert_eq!(diffs[0]["agreed"], true);
    assert!(cert_path.is_file(), "emitted cert JSON must exist on disk");

    // 2) `oven verify-cert <cert.json> --json` (pure-Rust)
    let v_rust = run_oven(&["verify-cert", cert_str, "--json"]);
    assert_eq!(
        v_rust.status.code(),
        Some(0),
        "stdout:\n{}",
        String::from_utf8_lossy(&v_rust.stdout)
    );
    let vj = parse_json(&v_rust);
    assert_eq!(vj["ok"], true);
    assert_eq!(vj["accepted"], true);
    assert_eq!(vj["both"], false);
    assert!(vj["cert_blake3"].as_str().unwrap().len() == 64);

    // 3) `oven verify-cert <cert.json> --both --json` (pure-Rust + live Lean 4 parity)
    let v_both = run_oven(&["verify-cert", cert_str, "--both", "--json"]);
    assert_eq!(
        v_both.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&v_both.stdout),
        String::from_utf8_lossy(&v_both.stderr)
    );
    let vbj = parse_json(&v_both);
    assert_eq!(vbj["ok"], true);
    assert_eq!(vbj["accepted"], true);
    assert_eq!(vbj["both"], true);
    assert_eq!(vbj["rust_ok"], true);
    assert_eq!(vbj["lean_ok"], true);
    assert_eq!(vbj["agreed"], true);
    assert_eq!(vbj["parity_status"], "PARITY_OK");

    // 4) Tamper the emitted JSON certificate: inject forbidden `sorryAx` and reseal pure digest
    let raw_cert = std::fs::read_to_string(&cert_path).unwrap();
    let mut cert: proofoven_certcheck::ProofCertificateV1 =
        serde_json::from_str(&raw_cert).expect("emitted JSON must parse as ProofCertificateV1");
    cert.axioms.push("sorryAx".to_string());
    cert.seal_pure_digest();
    let tampered_path = dir.join("tampered_sorry.cert.json");
    std::fs::write(&tampered_path, serde_json::to_string_pretty(&cert).unwrap()).unwrap();
    let tampered_str = tampered_path.to_str().unwrap();

    // 4a) `oven verify-cert <tampered.json> --json` MUST reject with exit code 1
    let t_rust = run_oven(&["verify-cert", tampered_str, "--json"]);
    assert_ne!(t_rust.status.code(), Some(0));
    let trj = parse_json(&t_rust);
    assert_eq!(trj["ok"], false);
    assert_eq!(trj["accepted"], false);
    assert_eq!(trj["diagnostic_code"], "E_CERT_FORBIDDEN_AXIOM");

    // 4b) `oven verify-cert <tampered.json> --both --json` MUST reject in BOTH with 100% parity!
    let t_both = run_oven(&["verify-cert", tampered_str, "--both", "--json"]);
    assert_ne!(t_both.status.code(), Some(0));
    let tbj = parse_json(&t_both);
    assert_eq!(tbj["ok"], false);
    assert_eq!(tbj["accepted"], false);
    assert_eq!(tbj["rust_ok"], false);
    assert_eq!(tbj["lean_ok"], false);
    assert_eq!(tbj["agreed"], true);
    assert_eq!(tbj["parity_status"], "PARITY_OK");

    // 5) Malformed JSON MUST be rejected cleanly with `E_CERT_MALFORMED_JSON`
    let malformed_path = dir.join("malformed.cert.json");
    std::fs::write(&malformed_path, "{broken json").unwrap();
    let mal = run_oven(&["verify-cert", malformed_path.to_str().unwrap(), "--json"]);
    assert_ne!(mal.status.code(), Some(0));
    let mj = parse_json(&mal);
    assert_eq!(mj["ok"], false);
    assert_eq!(mj["accepted"], false);
    assert_eq!(mj["diagnostic_code"], "E_CERT_MALFORMED_JSON");
}

#[test]
fn verify_cert_source_binding_accepts_matching_and_rejects_tampered_source_or_weakened_claim() {
    let dir = temp_dir("source_binding");
    let src_rel = "tests/phase06/p65_paradigms/kzg_eval_agm.oven";
    let cert_path = dir.join("kzg_agm_bound.cert.json");
    let cert_str = cert_path.to_str().unwrap();

    // 1) Emit canonical ProofCertificateV1 for kzg_eval_agm.oven
    let emit_out = run_oven(&[
        "bake",
        src_rel,
        "--certify-rust",
        "--emit-cert",
        cert_str,
        "--format",
        "json",
    ]);
    assert_eq!(
        emit_out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emit_out.stdout),
        String::from_utf8_lossy(&emit_out.stderr)
    );

    // 2) Matching `.oven` + `.json` MUST PASS (both pure-Rust and `--both`)
    let ok_rust = run_oven(&["verify-cert", cert_str, "--source", src_rel, "--json"]);
    assert_eq!(
        ok_rust.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_rust.stdout),
        String::from_utf8_lossy(&ok_rust.stderr)
    );
    let ok_j = parse_json(&ok_rust);
    assert_eq!(ok_j["ok"], true);
    assert_eq!(ok_j["accepted"], true);
    assert_eq!(ok_j["source_bound"], true);
    assert_eq!(ok_j["source_matched"], true);

    let ok_both = run_oven(&[
        "verify-cert",
        cert_str,
        "--source",
        src_rel,
        "--both",
        "--json",
    ]);
    assert_eq!(
        ok_both.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_both.stdout),
        String::from_utf8_lossy(&ok_both.stderr)
    );
    let ok_bj = parse_json(&ok_both);
    assert_eq!(ok_bj["ok"], true);
    assert_eq!(ok_bj["source_matched"], true);
    assert_eq!(ok_bj["agreed"], true);

    // 3) Modified `.oven` source file MUST be rejected with `E_CERT_SOURCE_MISMATCH`
    let orig_src = std::fs::read_to_string(repo_root().join(src_rel)).unwrap();
    let modified_src = orig_src.replace("deg = 16", "deg = 32");
    assert_ne!(orig_src, modified_src);
    let modified_oven_path = dir.join("kzg_eval_agm_modified.oven");
    std::fs::write(&modified_oven_path, &modified_src).unwrap();

    let mod_out = run_oven(&[
        "verify-cert",
        cert_str,
        "--source",
        modified_oven_path.to_str().unwrap(),
        "--json",
    ]);
    assert_ne!(mod_out.status.code(), Some(0));
    let mod_j = parse_json(&mod_out);
    assert_eq!(mod_j["ok"], false);
    assert_eq!(mod_j["accepted"], false);
    assert_eq!(mod_j["source_bound"], true);
    assert_eq!(mod_j["source_matched"], false);
    assert_eq!(mod_j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 4) Weakened theorem claim in certificate (same typed_ir_blake3, resealed pure digest,
    //    passes standalone `verify-cert`, but claims a looser bound + extra assumption!)
    //    MUST be rejected by `--source` with `E_CERT_SOURCE_MISMATCH`!
    let raw_cert = std::fs::read_to_string(&cert_path).unwrap();
    let mut weakened_bound_cert: proofoven_certcheck::ProofCertificateV1 =
        serde_json::from_str(&raw_cert).unwrap();
    weakened_bound_cert.claimed_bound.const_part =
        proofoven_certcheck::NonNegRat::from_u64_ratio(1, 2).unwrap();
    weakened_bound_cert.seal_pure_digest();
    let weakened_bound_path = dir.join("weakened_bound.cert.json");
    std::fs::write(
        &weakened_bound_path,
        serde_json::to_string_pretty(&weakened_bound_cert).unwrap(),
    )
    .unwrap();

    // Without `--source`, the resealed certificate is internally valid on its own:
    let standalone = run_oven(&[
        "verify-cert",
        weakened_bound_path.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(standalone.status.code(), Some(0));
    // With `--source`, pre-checker boundary lock catches the weakened bound!
    let weak_bound_out = run_oven(&[
        "verify-cert",
        weakened_bound_path.to_str().unwrap(),
        "--source",
        src_rel,
        "--json",
    ]);
    assert_ne!(weak_bound_out.status.code(), Some(0));
    let wb_j = parse_json(&weak_bound_out);
    assert_eq!(wb_j["ok"], false);
    assert_eq!(wb_j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 5) Weakened assumption list (cert injects an undeclared extra assumption & reseals)
    let mut weakened_assump_cert: proofoven_certcheck::ProofCertificateV1 =
        serde_json::from_str(&raw_cert).unwrap();
    weakened_assump_cert
        .declared_assumptions
        .push("StrongExtraAssump".to_string());
    weakened_assump_cert.seal_pure_digest();
    let weakened_assump_path = dir.join("weakened_assump.cert.json");
    std::fs::write(
        &weakened_assump_path,
        serde_json::to_string_pretty(&weakened_assump_cert).unwrap(),
    )
    .unwrap();
    let weak_assump_out = run_oven(&[
        "verify-cert",
        weakened_assump_path.to_str().unwrap(),
        "--source",
        src_rel,
        "--json",
    ]);
    assert_ne!(weak_assump_out.status.code(), Some(0));
    let wa_j = parse_json(&weak_assump_out);
    assert_eq!(wa_j["ok"], false);
    assert_eq!(wa_j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 6) Different theorem name in certificate (resealed) MUST fail with `E_CERT_SOURCE_MISMATCH`
    let mut wrong_thm_cert: proofoven_certcheck::ProofCertificateV1 =
        serde_json::from_str(&raw_cert).unwrap();
    wrong_thm_cert.theorem_name = "different_trivial_theorem".to_string();
    wrong_thm_cert.seal_pure_digest();
    let wrong_thm_path = dir.join("wrong_thm.cert.json");
    std::fs::write(
        &wrong_thm_path,
        serde_json::to_string_pretty(&wrong_thm_cert).unwrap(),
    )
    .unwrap();
    let wrong_thm_out = run_oven(&[
        "verify-cert",
        wrong_thm_path.to_str().unwrap(),
        "--source",
        src_rel,
        "--json",
    ]);
    assert_ne!(wrong_thm_out.status.code(), Some(0));
    let wt_j = parse_json(&wrong_thm_out);
    assert_eq!(wt_j["ok"], false);
    assert_eq!(wt_j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
}

#[test]
fn bake_honest_receipt_labels_distinguish_rust_lean_and_dual_backends() {
    let spec = "tests/phase06/p65_paradigms/even_mansour_hcoeff.oven";

    // 1) `--certify-rust` -> `Rust-Checked (proofoven-certcheck)`
    let rust_plain = run_oven(&["bake", spec, "--certify-rust", "--format", "plain"]);
    assert_eq!(rust_plain.status.code(), Some(0));
    let rust_txt = String::from_utf8_lossy(&rust_plain.stdout);
    assert!(
        rust_txt.contains("Rust-Checked (proofoven-certcheck)"),
        "expected honest Rust-Checked receipt label, got:\n{rust_txt}"
    );
    assert!(!rust_txt.contains("Dual-Certified (Rust + Lean 4)"));

    let rust_json = run_oven(&["bake", spec, "--certify-rust", "--format", "json"]);
    assert_eq!(rust_json.status.code(), Some(0));
    assert_eq!(
        parse_json(&rust_json)["certification_backend"],
        "Rust-Checked (proofoven-certcheck)"
    );

    // 2) `--certify-lean` -> `Lean-Certified (Lean 4)`
    let lean_plain = run_oven(&["bake", spec, "--certify-lean", "--format", "plain"]);
    assert_eq!(lean_plain.status.code(), Some(0));
    let lean_txt = String::from_utf8_lossy(&lean_plain.stdout);
    assert!(
        lean_txt.contains("Lean-Certified (Lean 4)"),
        "expected honest Lean-Certified receipt label, got:\n{lean_txt}"
    );
    assert!(!lean_txt.contains("Rust-Checked (proofoven-certcheck)"));

    let lean_json = run_oven(&["bake", spec, "--certify-lean", "--format", "json"]);
    assert_eq!(lean_json.status.code(), Some(0));
    assert_eq!(
        parse_json(&lean_json)["certification_backend"],
        "Lean-Certified (Lean 4)"
    );

    // 3) `--certify-both` -> `Dual-Certified (Rust + Lean 4)`
    let both_plain = run_oven(&["bake", spec, "--certify-both", "--format", "plain"]);
    assert_eq!(both_plain.status.code(), Some(0));
    let both_txt = String::from_utf8_lossy(&both_plain.stdout);
    assert!(
        both_txt.contains("Dual-Certified (Rust + Lean 4)"),
        "expected honest Dual-Certified receipt label, got:\n{both_txt}"
    );

    let both_json = run_oven(&["bake", spec, "--certify-both", "--format", "json"]);
    assert_eq!(both_json.status.code(), Some(0));
    assert_eq!(
        parse_json(&both_json)["certification_backend"],
        "Dual-Certified (Rust + Lean 4)"
    );
}
