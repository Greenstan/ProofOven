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
