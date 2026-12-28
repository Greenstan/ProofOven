use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn make_temp_file(label: &str, contents: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_wave2_cli_chk06_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{label}.oven"));
    std::fs::write(&path, contents).unwrap();
    path
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

// ============================================================================
// 1. CHK-06 / G01: `oven test` and `oven roast` reject hard static Raw errors
// ============================================================================

#[test]
fn chk06_test_and_roast_reject_linear_qubit_cloning() {
    let src = r#"
level L1
fn bad_clone():
  q = qalloc(1)
  pair = (q, q)
  return pair

test "trivial":
  assert(1 + 1 == 2)
"#;
    let file = make_temp_file("linear_clone", src);
    let fstr = file.to_str().unwrap();

    // `oven test --format json` must exit 1 and report E_TYPE_LINEAR_USE_AFTER_MOVE
    let test_out = run_oven(&["test", fstr, "--format", "json"]);
    assert_eq!(
        test_out.status.code(),
        Some(1),
        "oven test must reject E_TYPE_LINEAR_USE_AFTER_MOVE\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    let test_json: serde_json::Value =
        serde_json::from_slice(&test_out.stdout).expect("valid JSON from oven test");
    assert_eq!(test_json["ok"], false);
    assert!(
        test_json["diagnostics"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|d| d["code"] == "E_TYPE_LINEAR_USE_AFTER_MOVE")),
        "expected E_TYPE_LINEAR_USE_AFTER_MOVE in test JSON: {test_json}"
    );

    // `oven roast --format json` must exit 1 and report E_TYPE_LINEAR_USE_AFTER_MOVE
    let roast_out = run_oven(&["roast", fstr, "--format", "json"]);
    assert_eq!(
        roast_out.status.code(),
        Some(1),
        "oven roast must reject E_TYPE_LINEAR_USE_AFTER_MOVE\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&roast_out.stdout),
        String::from_utf8_lossy(&roast_out.stderr)
    );
    let roast_json: serde_json::Value =
        serde_json::from_slice(&roast_out.stdout).expect("valid JSON from oven roast");
    assert_eq!(roast_json["ok"], false);
    assert_eq!(roast_json["verdict"], "Raw");
    assert!(
        roast_json["diagnostics"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|d| d["code"] == "E_TYPE_LINEAR_USE_AFTER_MOVE")),
        "expected E_TYPE_LINEAR_USE_AFTER_MOVE in roast JSON: {roast_json}"
    );
}

#[test]
fn chk06_test_and_roast_reject_unknown_attribute() {
    let src = r#"
level L1
@totally_unknown_attr
fn add_one(x: Int) -> Int:
  return x + 1

test "add_one works":
  assert(add_one(41) == 42)
"#;
    let file = make_temp_file("unknown_attr", src);
    let fstr = file.to_str().unwrap();

    let test_out = run_oven(&["test", fstr, "--format", "plain"]);
    assert_eq!(
        test_out.status.code(),
        Some(1),
        "oven test must reject E_UNKNOWN_ATTR\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    let combined_test = format!(
        "{}\n{}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(
        combined_test.contains("E_UNKNOWN_ATTR"),
        "expected E_UNKNOWN_ATTR in oven test output:\n{combined_test}"
    );

    let roast_out = run_oven(&["roast", fstr, "--format", "plain"]);
    assert_eq!(
        roast_out.status.code(),
        Some(1),
        "oven roast must reject E_UNKNOWN_ATTR\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&roast_out.stdout),
        String::from_utf8_lossy(&roast_out.stderr)
    );
    let combined_roast = format!(
        "{}\n{}",
        String::from_utf8_lossy(&roast_out.stdout),
        String::from_utf8_lossy(&roast_out.stderr)
    );
    assert!(
        combined_roast.contains("E_UNKNOWN_ATTR"),
        "expected E_UNKNOWN_ATTR in oven roast output:\n{combined_roast}"
    );
}

#[test]
fn chk06_test_and_roast_reject_type_mismatch_secret_branch_and_invalid_threat() {
    let src_tm = r#"
level L1
fn bad_ret(x: Int) -> Bool:
  return x + 1

test "bad_ret":
  assert(true)
"#;
    let file_tm = make_temp_file("type_mismatch", src_tm);
    let fstr_tm = file_tm.to_str().unwrap();

    let test_tm = run_oven(&["test", fstr_tm, "--format", "json"]);
    assert_eq!(
        test_tm.status.code(),
        Some(1),
        "oven test must reject E_TYPE_MISMATCH\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&test_tm.stdout),
        String::from_utf8_lossy(&test_tm.stderr)
    );
    let j_tm: serde_json::Value = serde_json::from_slice(&test_tm.stdout).unwrap();
    assert!(
        j_tm["diagnostics"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|d| d["code"] == "E_TYPE_MISMATCH")),
        "expected E_TYPE_MISMATCH in oven test JSON: {j_tm}"
    );

    let roast_tm = run_oven(&["roast", fstr_tm, "--format", "json"]);
    assert_eq!(roast_tm.status.code(), Some(1));
    let j_rtm: serde_json::Value = serde_json::from_slice(&roast_tm.stdout).unwrap();
    assert!(
        j_rtm["diagnostics"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|d| d["code"] == "E_TYPE_MISMATCH")),
        "expected E_TYPE_MISMATCH in oven roast JSON: {j_rtm}"
    );

    let src_ct = r#"
level L1
@constant_time
fn leaky(sk: Int) -> Int:
  if sk == 0:
    return 1
  return 2

test "leaky":
  assert(leaky(0) == 1)
"#;
    let file_ct = make_temp_file("secret_branch", src_ct);
    let fstr_ct = file_ct.to_str().unwrap();

    let test_ct = run_oven(&["test", fstr_ct, "--format", "json"]);
    assert_eq!(test_ct.status.code(), Some(1));
    let j_ct: serde_json::Value = serde_json::from_slice(&test_ct.stdout).unwrap();
    assert!(
        j_ct["diagnostics"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|d| d["code"] == "E_TYPE_SECRET_BRANCH")),
        "expected E_TYPE_SECRET_BRANCH: {j_ct}"
    );

    let roast_ct = run_oven(&["roast", fstr_ct, "--format", "json"]);
    assert_eq!(roast_ct.status.code(), Some(1));

    let src_threat = r#"
level L1
protocol BadThreat
  threat malicous stattic (1-of-2, PTT)
:
  round 1:
    A -> B: 1

test "still rejected":
  assert(true)
"#;
    let file_th = make_temp_file("invalid_threat", src_threat);
    let fstr_th = file_th.to_str().unwrap();

    let test_th = run_oven(&["test", fstr_th, "--format", "json"]);
    assert_eq!(test_th.status.code(), Some(1));
    let j_th: serde_json::Value = serde_json::from_slice(&test_th.stdout).unwrap();
    assert!(
        j_th["diagnostics"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|d| d["code"] == "E_THREAT_INVALID")),
        "expected E_THREAT_INVALID: {j_th}"
    );

    let roast_th = run_oven(&["roast", fstr_th, "--format", "json"]);
    assert_eq!(roast_th.status.code(), Some(1));
}

// ============================================================================
// 2. CHK-06 / G01: `oven test` still executes tests with warnings or L3 admits
// ============================================================================

#[test]
fn chk06_test_still_runs_with_broken_primitive_warnings_and_l3_admits() {
    let src_legacy = r#"
level L1
import std.legacy.AES_ECB

test "legacy AES_ECB deterministic blocks":
  blk = Hex("3243f6a8885a308d313198a2e0370734")
  key = Hex("2b7e151628aed2a6abf7158809cf4f3c")
  ct1 = AES_ECB.encrypt(blk, key)
  ct2 = AES_ECB.encrypt(blk || blk, key)
  assert(ct2 == (ct1 || ct1))
"#;
    let file_legacy = make_temp_file("legacy_warn_ok", src_legacy);
    let out_legacy = run_oven(&["test", file_legacy.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out_legacy.status.code(),
        Some(0),
        "oven test must still pass on files with W_BROKEN_PRIMITIVE warnings:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_legacy.stdout),
        String::from_utf8_lossy(&out_legacy.stderr)
    );
    let j_legacy: serde_json::Value = serde_json::from_slice(&out_legacy.stdout).unwrap();
    assert_eq!(j_legacy["ok"], true);
    assert_eq!(j_legacy["passed"], 1);

    let src_admit = r#"
level L3
fn dbl(x: Int) -> Int:
  return x + x

game G0:
  x <-$ Z_q
  return x

game G1:
  x <-$ Z_q
  return x

theorem open_admit_l3
  claim: G0 ~=_c G1
  bound: 0
proof:
  G0 ~> G1 by admit

test "functional test in L3 admit spec":
  assert(dbl(21) == 42)
"#;
    let file_admit = make_temp_file("l3_admit_ok", src_admit);
    let out_admit = run_oven(&["test", file_admit.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out_admit.status.code(),
        Some(0),
        "oven test must still run unit tests inside L3 specs with open `by admit`:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out_admit.stdout),
        String::from_utf8_lossy(&out_admit.stderr)
    );
    let j_admit: serde_json::Value = serde_json::from_slice(&out_admit.stdout).unwrap();
    assert_eq!(j_admit["ok"], true);
    assert_eq!(j_admit["passed"], 1);
}
