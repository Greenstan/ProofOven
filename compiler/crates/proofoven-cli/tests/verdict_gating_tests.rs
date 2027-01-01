//! `✓ BAKED` is reserved for an L3 `oven bake` run with a verified Lean 4
//! certificate. Uncertified bakes report `◌ PROOFED`, and non-certifying
//! commands (`check`, `lint`, `estimate`) report a plain status instead.

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

/// The starter fixture: runnable L1 file with a functionality, a protocol,
/// an inline test, and a proved trivial theorem so `bake` reports `Proofed`
/// and `estimate` reports `MeetsTarget` under Spec 17 R2-UX-02 / RT-EST-02.
const L1_STARTER: &str = r#"level L1

functionality F_test:
  parties: A, B
  on input(A, Msg(x)):
    deliver(B, Msg(x))

protocol test:
  round 1:
    A -> B: x
    B: output x

game G0:
  return 0

theorem starter_equiv
  claim: G0 === G0
  bound: 0
proof:
  G0 ~> G0 by egg

test "test sanity":
  assert(1 + 1 == 2)
"#;

fn starter_file() -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_verdict_gating_{}_{}",
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("starter.oven");
    std::fs::write(&path, L1_STARTER).unwrap();
    path
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .output()
        .expect("failed to run oven")
}

fn json(out: &Output) -> serde_json::Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e}):\n{}",
            String::from_utf8_lossy(&out.stdout)
        )
    })
}

fn plain(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn bake_l1_reports_proofed_not_baked() {
    let file = starter_file();
    let f = file.to_str().unwrap();

    let out = run_oven(&["bake", f, "--format", "json"]);
    assert_eq!(out.status.code(), Some(0));
    let j = json(&out);
    assert_eq!(j["verdict"], "Proofed");
    assert_eq!(j["level"], "L1");
    assert!(j["uncertified_reason"].is_string());

    let out = run_oven(&["bake", f, "--format", "plain"]);
    assert_eq!(out.status.code(), Some(0));
    let text = plain(&out);
    assert!(text.contains("◌ PROOFED"), "stdout: {text}");
    assert!(!text.contains("BAKED"), "uncertified bake must not say BAKED:\n{text}");
}

#[test]
fn bake_proofed_fails_under_strict() {
    let file = starter_file();
    let out = run_oven(&["bake", file.to_str().unwrap(), "--strict", "--format", "json"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(json(&out)["verdict"], "Proofed");
}

#[test]
fn bake_l3_without_lean_is_not_baked() {
    let file = starter_file();
    let out = run_oven(&[
        "bake",
        file.to_str().unwrap(),
        "--level",
        "L3",
        "--no-lean",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(0));
    let j = json(&out);
    assert_eq!(j["verdict"], "Proofed");
    assert_eq!(j["level"], "L3");
    assert!(j["uncertified_reason"].is_string());
}

#[test]
fn check_and_lint_report_ok_status_not_a_bake_verdict() {
    let file = starter_file();
    let f = file.to_str().unwrap();
    for cmd in ["check", "lint"] {
        let out = run_oven(&[cmd, f, "--format", "json"]);
        assert_eq!(out.status.code(), Some(0), "{cmd}");
        let j = json(&out);
        assert_eq!(j["status"], "Ok", "{cmd}");
        assert!(j["verdict"].is_null(), "{cmd}: clean result must have null verdict");

        let out = run_oven(&[cmd, f, "--format", "plain"]);
        assert_eq!(out.status.code(), Some(0), "{cmd}");
        let text = plain(&out);
        assert!(text.contains("✓ OK"), "{cmd} stdout: {text}");
        assert!(!text.contains("BAKED"), "{cmd} must not say BAKED:\n{text}");
    }
}

#[test]
fn estimate_reports_meets_target_not_baked() {
    let file = starter_file();
    let f = file.to_str().unwrap();

    let out = run_oven(&["estimate", f, "--format", "json"]);
    assert_eq!(out.status.code(), Some(0));
    let j = json(&out);
    assert_eq!(j["status"], "MeetsTarget");
    assert!(j["verdict"].is_null());

    let out = run_oven(&["estimate", f, "--format", "plain"]);
    let text = plain(&out);
    assert!(text.contains("✓ MEETS TARGET"), "stdout: {text}");
    assert!(!text.contains("BAKED"), "estimate must not say BAKED:\n{text}");
}

/// A missing Lean 4 toolchain when `--certify-lean` is explicitly requested is an
/// environment problem, not evidence that the protocol is broken: the bake must stay
/// uncertified (`Proofed`), not `Burnt`. Meanwhile, default `oven bake` uses pure-Rust
/// `proofoven-certcheck` and certifies cleanly even with no Lean installation.
#[test]
fn missing_lean_toolchain_leaves_bake_uncertified_not_burnt() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let empty_home = std::env::temp_dir().join(format!(
        "oven_no_lean_home_{}_{}",
        std::process::id(),
        TMP_COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&empty_home).unwrap();
    let run = |extra: &[&str]| {
        let mut args = vec![
            "bake",
            "tests/phase09/elgamal_ddh_verified_reduction.oven",
            "--format",
            "json",
        ];
        args.extend_from_slice(extra);
        Command::new(env!("CARGO_BIN_EXE_oven"))
            .args(&args)
            .current_dir(&repo_root)
            .env("PATH", "")
            .env("HOME", &empty_home)
            .output()
            .expect("failed to run oven")
    };

    // Default `oven bake` (no --certify-lean) structurally checks cleanly via pure-Rust `proofoven-certcheck`
    // even when Lean is absent from PATH.
    // Wave 1' (Spec 15 F1): V1/V2 structural checks return Proofed / Uncertified until V3 semantic certs land.
    let def_out = run(&[]);
    assert_eq!(def_out.status.code(), Some(0), "stdout: {}", plain(&def_out));
    let def_j = json(&def_out);
    assert_eq!(def_j["level"], "L3");
    assert_eq!(def_j["verdict"], "Proofed");
    assert_eq!(def_j["v3_semantic_certified"], false);
    assert_eq!(def_j["certification_backend"], "Uncertified");
    assert!(
        def_j["rust_certs"]
            .as_array()
            .is_some_and(|a| !a.is_empty() && a.iter().all(|c| c["accepted"] == true)),
        "expected accepted rust_certs in {def_j}"
    );

    // Explicit `--certify-lean` with missing Lean toolchain stays Proofed (not Burnt).
    let out = run(&["--certify-lean"]);
    assert_eq!(out.status.code(), Some(0), "stdout: {}", plain(&out));
    let j = json(&out);
    assert_eq!(j["level"], "L3");
    assert_eq!(j["verdict"], "Proofed");
    let diags = j["diagnostics"].as_array().expect("diagnostics");
    let bridge = diags
        .iter()
        .find(|d| d["code"] == "E_LEAN_BRIDGE_ERROR")
        .expect("missing-toolchain diagnostic must still be reported");
    assert_eq!(bridge["severity"], "Warning");

    // CI that requires Lean certification still fails, but not as BURNT (5).
    assert_eq!(run(&["--certify-lean", "--strict"]).status.code(), Some(2));
}
