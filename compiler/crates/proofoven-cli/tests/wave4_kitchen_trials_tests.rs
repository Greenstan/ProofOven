#![forbid(unsafe_code)]

//! Wave 4 Stage B CLI Tests:
//! 1. `ProofOven.kitchen` `[exec]\nproperty_trials = 17` precedence (`TOOL-01`):
//!    `@auto_test(trials = 9)` > `kitchen.exec.property_trials` (17) > default (256).
//! 2. L1+ `oven bake` falsifier integration: broken `scheme BadShift is SymEnc:` with
//!    off-by-one `decrypt` burns with `E_SCHEME_ROUNDTRIP_FAILED` (`🔥 BURNT`, exit 5).

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_wave4_stageb_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_oven_in(cwd: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("failed to execute oven CLI")
}

fn parse_json(out: &Output) -> Value {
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
fn kitchen_property_trials_precedence_with_auto_test_override() {
    let dir = temp_dir("kitchen_trials");
    let _guard = DirGuard(dir.clone());

    fs::write(
        dir.join("ProofOven.kitchen"),
        r#"[project]
name = "trials_demo"
version = "0.1.0"

[exec]
property_trials = 17
"#,
    )
    .expect("write ProofOven.kitchen");

    let oven_file = dir.join("schemes.oven");
    fs::write(
        &oven_file,
        r#"level L1

scheme DefaultFromKitchen is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    return m xor k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct xor k

@auto_test(trials = 9)
scheme OverrideByAttr is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    return m xor k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct xor k
"#,
    )
    .expect("write schemes.oven");

    let out = run_oven_in(&dir, &["test", oven_file.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "oven test must exit 0\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["passed"], 2);
    assert_eq!(j["failed"], 0);
    let results = j["results"].as_array().expect("results array");
    assert_eq!(results.len(), 2);

    let r_kitchen = results
        .iter()
        .find(|r| r["outcome"]["name"] == "DefaultFromKitchen: SymEnc correctness (auto)")
        .expect("DefaultFromKitchen outcome");
    assert_eq!(
        r_kitchen["outcome"]["trials"], 17,
        "kitchen.exec.property_trials = 17 must apply: {r_kitchen}"
    );

    let r_override = results
        .iter()
        .find(|r| r["outcome"]["name"] == "OverrideByAttr: SymEnc correctness (auto)")
        .expect("OverrideByAttr outcome");
    assert_eq!(
        r_override["outcome"]["trials"], 9,
        "@auto_test(trials = 9) must override kitchen.exec.property_trials: {r_override}"
    );

    // Also verify default 256 when a workspace has no property_trials configured
    let bare_dir = temp_dir("default_256");
    let _bare_guard = DirGuard(bare_dir.clone());
    let bare_file = bare_dir.join("default_trials.oven");
    fs::write(
        &bare_file,
        r#"level L1

scheme DefaultTrials is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    return m xor k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct xor k
"#,
    )
    .expect("write default_trials.oven");

    let bare_out = run_oven_in(
        &bare_dir,
        &["test", bare_file.to_str().unwrap(), "--format", "json"],
    );
    assert_eq!(bare_out.status.code(), Some(0));
    let bare_j = parse_json(&bare_out);
    let bare_res = bare_j["results"].as_array().expect("results");
    assert_eq!(bare_res.len(), 1);
    assert_eq!(
        bare_res[0]["outcome"]["trials"], 256,
        "default property trials without kitchen override must be 256: {bare_j}"
    );
}

#[test]
fn bake_on_broken_badshift_burns_with_e_scheme_roundtrip_failed_exit_5() {
    let dir = temp_dir("bake_badshift");
    let _guard = DirGuard(dir.clone());
    let bad_file = dir.join("bad_shift.oven");
    fs::write(
        &bad_file,
        r#"level L1

scheme BadShift is SymEnc:
  fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return [ c + k | c in pt ]
  fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
    return [ c - k + 1 | c in ct ]
"#,
    )
    .expect("write bad_shift.oven");

    // 1. JSON mode: exit 5, verdict Burnt, E_SCHEME_ROUNDTRIP_FAILED with seed + counterexample
    let j_out = run_oven_in(&dir, &["bake", bad_file.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        j_out.status.code(),
        Some(5),
        "broken BadShift must exit 5 (Burnt)\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&j_out.stdout),
        String::from_utf8_lossy(&j_out.stderr)
    );
    let j = parse_json(&j_out);
    assert_eq!(j["ok"], false);
    assert_eq!(j["verdict"], "Burnt");
    let diags = j["diagnostics"].as_array().expect("diagnostics array");
    let rt_diag = diags
        .iter()
        .find(|d| d["code"] == "E_SCHEME_ROUNDTRIP_FAILED")
        .unwrap_or_else(|| panic!("expected E_SCHEME_ROUNDTRIP_FAILED in diagnostics: {j}"));
    let msg = rt_diag["message"].as_str().unwrap_or("");
    assert!(
        msg.contains("--seed 0x") && msg.contains("ct = ") && msg.contains("out = "),
        "E_SCHEME_ROUNDTRIP_FAILED must include seed + concrete bound counterexample: {msg}"
    );

    // 2. Plain mode: shows 🔥 BURNT and E_SCHEME_ROUNDTRIP_FAILED
    let plain_out = run_oven_in(
        &dir,
        &["bake", bad_file.to_str().unwrap(), "--format", "plain"],
    );
    assert_eq!(plain_out.status.code(), Some(5));
    let plain = String::from_utf8_lossy(&plain_out.stdout);
    assert!(
        plain.contains("BURNT"),
        "expected 🔥 BURNT in plain bake output:\n{plain}"
    );
    assert!(
        plain.contains("E_SCHEME_ROUNDTRIP_FAILED"),
        "expected E_SCHEME_ROUNDTRIP_FAILED in plain bake output:\n{plain}"
    );
}
