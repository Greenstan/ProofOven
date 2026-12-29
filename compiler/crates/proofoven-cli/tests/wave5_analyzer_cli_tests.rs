#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 4 CLI e2e tests for scheme-kind-aware analyzers,
//! infoflow hiding, and the Byte[n] AES-wrapper auto-correctness fix.

use serde_json::Value;
use std::path::PathBuf;
use std::process::{Command, Output};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn fixture(name: &str) -> String {
    repo_root()
        .join("tests/phase11_wave5/analyzers")
        .join(name)
        .to_string_lossy()
        .into_owned()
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
        .map(|arr| {
            arr.iter()
                .filter_map(|d| d["code"].as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}

#[test]
fn user_symenc_without_mac_warns_in_bake_json() {
    let file = fixture("symenc_no_mac.oven");
    let out = run_oven(&["bake", &file, "--format", "json"]);
    let j = parse_json(&out);
    assert!(
        diag_codes(&j).iter().any(|c| c == "W_AN_ENC_WITHOUT_MAC"),
        "expected W_AN_ENC_WITHOUT_MAC for user SymEnc scheme, diagnostics: {}",
        j["diagnostics"]
    );
}

#[test]
fn user_aead_and_mac_schemes_clear_w_an_enc_without_mac() {
    for name in ["aead_clears_warning.oven", "mac_clears_warning.oven"] {
        let file = fixture(name);
        let out = run_oven(&["bake", &file, "--format", "json"]);
        let j = parse_json(&out);
        assert!(
            !diag_codes(&j).iter().any(|c| c == "W_AN_ENC_WITHOUT_MAC"),
            "{name}: user AEAD/MAC scheme must clear W_AN_ENC_WITHOUT_MAC, diagnostics: {}",
            j["diagnostics"]
        );
    }
}

#[test]
fn user_scheme_ciphertext_hides_secret_but_raw_secret_leaks() {
    let hidden = fixture("infoflow_hidden.oven");
    let out_hidden = run_oven(&["bake", &hidden, "--format", "json"]);
    let j_hidden = parse_json(&out_hidden);
    assert!(
        !diag_codes(&j_hidden)
            .iter()
            .any(|c| c == "E_INFOFLOW_SECRET_LEAK"),
        "user-scheme ciphertext send must not raise E_INFOFLOW_SECRET_LEAK: {}",
        j_hidden["diagnostics"]
    );

    let leak = fixture("infoflow_raw_leak.oven");
    let out_leak = run_oven(&["bake", &leak, "--format", "json"]);
    let j_leak = parse_json(&out_leak);
    assert!(
        diag_codes(&j_leak)
            .iter()
            .any(|c| c == "E_INFOFLOW_SECRET_LEAK"),
        "sending a raw secret must still raise E_INFOFLOW_SECRET_LEAK: {}",
        j_leak["diagnostics"]
    );
}

#[test]
fn aes_symenc_wrapper_passes_oven_test_and_does_not_burn_in_bake() {
    let file = fixture("aes_symenc_wrapper.oven");

    let test_out = run_oven(&["test", &file, "--format", "json"]);
    assert_eq!(
        test_out.status.code(),
        Some(0),
        "oven test must pass on correct AES SymEnc wrapper\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    let j_test = parse_json(&test_out);
    assert_eq!(j_test["ok"], true, "test JSON: {j_test}");
    assert_eq!(j_test["failed"], 0, "test JSON: {j_test}");
    let results = j_test["results"].as_array().expect("results array");
    let auto = results
        .iter()
        .find(|r| r["outcome"]["name"] == "AESWrapper: SymEnc correctness (auto)")
        .unwrap_or_else(|| panic!("missing AESWrapper auto property: {j_test}"));
    assert_eq!(
        auto["outcome"]["passed"], true,
        "AESWrapper auto property must pass: {auto}"
    );

    let bake_out = run_oven(&["bake", &file, "--format", "json"]);
    assert_ne!(
        bake_out.status.code(),
        Some(5),
        "correct AES wrapper must not burn in oven bake\nstdout:\n{}",
        String::from_utf8_lossy(&bake_out.stdout)
    );
    let j_bake = parse_json(&bake_out);
    assert_ne!(j_bake["verdict"], "Burnt", "bake JSON: {j_bake}");
    assert!(
        !diag_codes(&j_bake)
            .iter()
            .any(|c| c == "E_SCHEME_ROUNDTRIP_FAILED"),
        "correct AES wrapper must not emit E_SCHEME_ROUNDTRIP_FAILED: {}",
        j_bake["diagnostics"]
    );
}
