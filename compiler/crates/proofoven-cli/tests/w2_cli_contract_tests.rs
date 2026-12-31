//! Wave W2 CLI & Cryptanalysis Contract Tests:
//! - R2-CMP-05: `--format json estimate` ok == (exit_code == 0) + `--format sarif estimate` full diagnostics
//! - R2-CMP-06: `oven compile` JSON & plain verdict contract on Severity::Error / Burnt diagnostics
//! - R5-VRD-05 & AUD-TEST-1: `oven test` inconclusive exit code (2, ok: false) & no masking of subsequent failures
//! - AUD-CLI-2: `oven eval` Stage 1 static check parity (`E_SYN_AMBIGUOUS_XOR`, etc.)
//! - DEEP-AUX-08: `run_l1_falsifier` honest default verdict (never `OvenVerdict::Baked`)
//! - R2-CMP-03: `ProofOven.kitchen` hardening (reject `target_bits = 0`, honor `[project] level`, reject unknown keys)
//! - R3-BRG-09 & R5-VRD-06: `ForbidPatterns` AST matching (no JSON field false fires + `test`/`theorem`/`lemma`/`impl`/`const`) & `oven check` plugin validation

use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::{run_l1_falsifier, run_l1_falsifier_with_options, AttackOptions};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_syntax::parse;
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_w2_cli_contract_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven_in(cwd: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

// ---------------------------------------------------------------------------
// 1. R2-CMP-05: `--format json estimate` & `--format sarif estimate`
// ---------------------------------------------------------------------------

#[test]
fn r2_cmp_05_json_and_sarif_estimate_contract() {
    let root = repo_root();
    let w2_13 = root.join(
        "specs/17-verified-reliability/oracles/fixtures/w2/w2_13_json_estimate_ok_underbaked.oven",
    );
    assert!(w2_13.is_file(), "fixture missing: {}", w2_13.display());

    // JSON estimate on w2_13 with --target-bits 0 must emit ok: false, exit_code: 3, verdict: Underbaked
    let out = run_oven_in(
        &root,
        &[
            "--format",
            "json",
            "estimate",
            "--target-bits",
            "0",
            w2_13.to_str().unwrap(),
        ],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(3),
        "w2_13 must exit 3 (Underbaked):\nstdout: {stdout}\nstderr: {stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["ok"], Value::Bool(false), "ok must be false: {json}");
    assert_eq!(json["exit_code"], Value::from(3), "exit_code must be 3: {json}");
    assert_eq!(json["verdict"], Value::String("Underbaked".to_string()));

    // SARIF estimate on w2_13 must emit results for non-info diagnostics (not just target_bits!)
    let sarif_out = run_oven_in(
        &root,
        &[
            "--format",
            "sarif",
            "estimate",
            "--target-bits",
            "0",
            w2_13.to_str().unwrap(),
        ],
    );
    assert_eq!(sarif_out.status.code(), Some(3));
    let sarif: Value = serde_json::from_slice(&sarif_out.stdout).expect("valid SARIF JSON");
    assert_eq!(sarif["version"], "2.1.0");
    let results = sarif["runs"][0]["results"]
        .as_array()
        .expect("SARIF results array");
    assert!(
        results
            .iter()
            .any(|r| r["ruleId"] == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "SARIF estimate must include E_PROVER_UNKNOWN_ASSUMPTION even when target_bits=0: {sarif}"
    );

    // 0-bit Shor-broken scheme (`rsa-1024 --quantum --target-bits 0`) must NEVER meet target
    let rsa_q = run_oven_in(
        &root,
        &[
            "--format",
            "json",
            "estimate",
            "--scheme",
            "rsa-1024",
            "--quantum",
            "--target-bits",
            "0",
        ],
    );
    assert_eq!(rsa_q.status.code(), Some(4), "0-bit quantum RSA must exit 4");
    let rsa_json: Value = serde_json::from_slice(&rsa_q.stdout).expect("valid JSON");
    assert_eq!(rsa_json["ok"], Value::Bool(false));
    assert_eq!(rsa_json["exit_code"], Value::from(4));
    assert_eq!(rsa_json["estimate"]["meets_target"], Value::Bool(false));

    // Family estimate failing target must also satisfy ok == (exit_code == 0)
    let fam_weak = run_oven_in(
        &root,
        &[
            "--format",
            "json",
            "estimate",
            "--family",
            "ml-kem",
            "--target-bits",
            "999",
        ],
    );
    assert_eq!(fam_weak.status.code(), Some(4));
    let fam_json: Value = serde_json::from_slice(&fam_weak.stdout).expect("valid JSON");
    assert_eq!(fam_json["ok"], Value::Bool(false));
    assert_eq!(fam_json["exit_code"], Value::from(4));
}

// ---------------------------------------------------------------------------
// 2. R2-CMP-06: `oven compile` JSON & plain verdict contract
// ---------------------------------------------------------------------------

#[test]
fn r2_cmp_06_compile_verdict_and_exit_code_contract() {
    let root = repo_root();
    let w2_14 = root.join(
        "specs/17-verified-reliability/oracles/fixtures/w2/w2_14_json_compile_ok_burnt.oven",
    );
    assert!(w2_14.is_file(), "fixture missing: {}", w2_14.display());

    // JSON compile on Burnt error diagnostic must emit ok: false, verdict: Burnt, rc=5
    let out = run_oven_in(
        &root,
        &["--format", "json", "compile", w2_14.to_str().unwrap()],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(5),
        "w2_14 must exit 5 (Burnt):\nstdout: {stdout}\nstderr: {stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["ok"], Value::Bool(false), "ok must be false: {json}");
    assert_eq!(json["verdict"], Value::String("Burnt".to_string()));
    assert_eq!(json["exit_code"], Value::from(5));

    // Plain compile must NEVER print `✓ COMPILED` on Burnt error diagnostics
    let plain = run_oven_in(
        &root,
        &["--format", "plain", "compile", w2_14.to_str().unwrap()],
    );
    let plain_out = String::from_utf8_lossy(&plain.stdout);
    assert_eq!(plain.status.code(), Some(5));
    assert!(
        !plain_out.contains("✓ COMPILED"),
        "plain compile must not print ✓ COMPILED on errors:\n{plain_out}"
    );
    assert!(
        plain_out.contains("FAILED"),
        "plain compile must print FAILED:\n{plain_out}"
    );

    // Other Severity::Error (Raw) must emit ok: false, verdict: Raw, rc=1
    let dir = temp_dir("compile_raw");
    let bad = dir.join("ambig_xor.oven");
    fs::write(
        &bad,
        "level L1\nfn f(a: Bits(8), k: Bits(8)) -> Bits(8):\n  a ^ k\n",
    )
    .unwrap();
    let raw_out = run_oven_in(&dir, &["--format", "json", "compile", bad.to_str().unwrap()]);
    assert_eq!(raw_out.status.code(), Some(1));
    let raw_json: Value = serde_json::from_slice(&raw_out.stdout).expect("valid JSON");
    assert_eq!(raw_json["ok"], Value::Bool(false));
    assert_eq!(raw_json["verdict"], Value::String("Raw".to_string()));
    assert_eq!(raw_json["exit_code"], Value::from(1));
    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 3. R5-VRD-05 & AUD-TEST-1: `oven test` inconclusive & failure masking
// ---------------------------------------------------------------------------

#[test]
fn r5_vrd_05_and_aud_test_1_inconclusive_exit_and_no_failure_masking() {
    let dir = temp_dir("test_inconclusive");

    // Pure inconclusive statistical test must exit 2 with ok: false
    let inconc_file = dir.join("inconclusive_only.oven");
    fs::write(
        &inconc_file,
        r#"level L1
test "fair_coin_inconclusive":
  p = Pr[(<-$ uniform(0..2)) == 0]
  assert(p < 0.5)
"#,
    )
    .unwrap();
    let out = run_oven_in(
        &dir,
        &["--format", "json", "test", inconc_file.to_str().unwrap()],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(2),
        "inconclusive test must exit 2 (non-zero):\nstdout: {stdout}\nstderr: {stderr}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["ok"], Value::Bool(false), "ok must be false: {json}");
    assert_eq!(json["exit_code"], Value::from(2));
    assert_eq!(json["inconclusive"], Value::from(1));
    assert_eq!(json["failed"], Value::from(0));

    // AUD-TEST-1: Mixed test with inconclusive assertion followed by definite `assert(1 == 2)`
    // must report FAILED (rc=1, failed=1, inconclusive=0), NEVER masked as inconclusive!
    let mixed_file = dir.join("inconclusive_then_fail.oven");
    fs::write(
        &mixed_file,
        r#"level L1
test "inconclusive_must_not_mask_fail":
  p = Pr[(<-$ uniform(0..2)) == 0]
  assert(p < 0.5)
  assert(1 == 2)
"#,
    )
    .unwrap();
    let mixed_out = run_oven_in(
        &dir,
        &["--format", "json", "test", mixed_file.to_str().unwrap()],
    );
    let mixed_stdout = String::from_utf8_lossy(&mixed_out.stdout);
    let mixed_stderr = String::from_utf8_lossy(&mixed_out.stderr);
    assert_eq!(
        mixed_out.status.code(),
        Some(1),
        "mixed inconclusive + assert(1 == 2) must exit 1 (failed):\nstdout: {mixed_stdout}\nstderr: {mixed_stderr}"
    );
    let mixed_json: Value = serde_json::from_str(&mixed_stdout).expect("valid JSON");
    assert_eq!(mixed_json["ok"], Value::Bool(false));
    assert_eq!(mixed_json["failed"], Value::from(1), "{mixed_json}");
    assert_eq!(mixed_json["inconclusive"], Value::from(0), "{mixed_json}");

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 4. AUD-CLI-2: `oven eval` Stage 1 static check consistency
// ---------------------------------------------------------------------------

#[test]
fn aud_cli_2_eval_rejects_ambiguous_xor_like_check() {
    let dir = temp_dir("eval_stage1");
    let bad = dir.join("ambig_xor.oven");
    fs::write(
        &bad,
        r#"level L1
fn bad_xor(a: Bits(8), k: Bits(8)) -> Bits(8):
  a ^ k
"#,
    )
    .unwrap();

    // `oven check` rejects with E_SYN_AMBIGUOUS_XOR
    let chk = run_oven_in(&dir, &["--format", "json", "check", bad.to_str().unwrap()]);
    assert_eq!(chk.status.code(), Some(1));

    // `oven eval` on the same file must ALSO fail closed with rc=1 and E_SYN_AMBIGUOUS_XOR
    let ev = run_oven_in(
        &dir,
        &[
            "--format",
            "json",
            "eval",
            bad.to_str().unwrap(),
            "bad_xor(hex\"01\", hex\"02\")",
        ],
    );
    let ev_stdout = String::from_utf8_lossy(&ev.stdout);
    assert_eq!(
        ev.status.code(),
        Some(1),
        "oven eval must reject E_SYN_AMBIGUOUS_XOR:\n{ev_stdout}"
    );
    let ev_json: Value = serde_json::from_str(&ev_stdout).expect("valid JSON");
    assert_eq!(ev_json["ok"], Value::Bool(false));
    assert!(
        ev_json["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_SYN_AMBIGUOUS_XOR")),
        "expected E_SYN_AMBIGUOUS_XOR in eval JSON: {ev_json}"
    );

    // Valid standalone eval expressions still succeed with rc=0
    let ok_ev = run_oven_in(&dir, &["eval", "1 + 2 * 3"]);
    assert!(
        ok_ev.status.success(),
        "valid eval failed: {}",
        String::from_utf8_lossy(&ok_ev.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok_ev.stdout).trim(), "7");

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 5. DEEP-AUX-08: `run_l1_falsifier` honest default verdict
// ---------------------------------------------------------------------------

#[test]
fn deep_aux_08_l1_falsifier_never_defaults_to_baked() {
    // 0 claims / pure helper -> NoClaims (never Baked)
    let no_claims_src = r#"
level L1
fn add_one(x: Z) -> Z:
  x + 1
"#;
    let compiled_nc = lower_and_check(parse(no_claims_src).unwrap());
    let rep_nc = run_l1_falsifier(&compiled_nc.ir);
    assert_eq!(rep_nc.verdict, OvenVerdict::NoClaims);
    assert_ne!(rep_nc.verdict, OvenVerdict::Baked);

    // Theorem present with 0 attacks found -> Underbaked (bounded search cannot prove security!)
    let thm_src = r#"
level L2
game Real:
  x <-$ Bits(128)
  return x
game Ideal:
  x <-$ Bits(128)
  return x
theorem T
  claim: Real === Ideal
  bound: 0
proof:
  Real ~> Ideal by canonicalize
"#;
    let compiled_thm = lower_and_check(parse(thm_src).unwrap());
    let rep_thm = run_l1_falsifier(&compiled_thm.ir);
    assert_eq!(rep_thm.verdict, OvenVerdict::Underbaked);
    assert_ne!(rep_thm.verdict, OvenVerdict::Baked);

    // W_ATTACK_INCONCLUSIVE -> Underbaked (never Baked or NoClaims)
    let slow_src = r#"
level L1
fn very_slow_enc(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  acc = 0
  for i in 0..300000:
    acc = (acc + 1) % 2
  [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]
"#;
    let compiled_slow = lower_and_check(parse(slow_src).unwrap());
    let rep_slow = run_l1_falsifier_with_options(&compiled_slow.ir, AttackOptions::with_seed(7));
    assert!(
        rep_slow
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"
                && d.verdict_impact == OvenVerdict::Underbaked),
        "expected W_ATTACK_INCONCLUSIVE with Underbaked impact: {:?}",
        rep_slow.diagnostics
    );
    assert_eq!(rep_slow.verdict, OvenVerdict::Underbaked);
    assert_ne!(rep_slow.verdict, OvenVerdict::Baked);
}

// ---------------------------------------------------------------------------
// 6. R2-CMP-03: `ProofOven.kitchen` hardening
// ---------------------------------------------------------------------------

#[test]
fn r2_cmp_03_kitchen_manifest_hardening() {
    let dir = temp_dir("kitchen_hardening");
    let main_oven = dir.join("main.oven");
    fs::write(
        &main_oven,
        r#"level L1
fn id(x: Z) -> Z:
  x
theorem open_thm
  claim: id(1) == 1
proof:
  by admit
"#,
    )
    .unwrap();

    // (a) Reject `[security] target_bits = 0`
    let zero_kitchen = dir.join("zero.kitchen");
    fs::write(
        &zero_kitchen,
        "[project]\nname = \"z\"\nentry = \"main.oven\"\n[security]\ntarget_bits = 0\n",
    )
    .unwrap();
    let zero_out = run_oven_in(
        &dir,
        &[
            "--manifest",
            zero_kitchen.to_str().unwrap(),
            "--format",
            "json",
            "estimate",
            "--scheme",
            "rsa-1024",
            "--quantum",
        ],
    );
    assert_ne!(
        zero_out.status.code(),
        Some(0),
        "target_bits = 0 in ProofOven.kitchen must be rejected"
    );

    // (b) Honor `[project] level = "L3"` even when `--profile` is NOT passed
    let l3_kitchen = dir.join("l3.kitchen");
    fs::write(
        &l3_kitchen,
        "[project]\nname = \"l3proj\"\nlevel = \"L3\"\nentry = \"main.oven\"\n",
    )
    .unwrap();
    let l3_out = run_oven_in(
        &dir,
        &[
            "--manifest",
            l3_kitchen.to_str().unwrap(),
            "--format",
            "json",
            "bake",
            "--no-lean",
        ],
    );
    let l3_stdout = String::from_utf8_lossy(&l3_out.stdout);
    let l3_stderr = String::from_utf8_lossy(&l3_out.stderr);
    assert_eq!(
        l3_out.status.code(),
        Some(3),
        "[project] level = L3 must be enforced without --profile:\nstdout: {l3_stdout}\nstderr: {l3_stderr}"
    );
    let l3_json: Value = serde_json::from_str(&l3_stdout).expect("valid JSON");
    assert_eq!(l3_json["level"], "L3");
    assert!(
        l3_json["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_L3_ADMIT_FORBIDDEN")),
        "expected E_L3_ADMIT_FORBIDDEN when [project] level = L3: {l3_json}"
    );

    // (c) Reject unknown / typo keys in ProofOven.kitchen
    let typo_kitchen = dir.join("typo.kitchen");
    fs::write(
        &typo_kitchen,
        "[project]\nname = \"t\"\nentry = \"main.oven\"\n[security]\ntarget_bitz = 128\n",
    )
    .unwrap();
    let typo_out = run_oven_in(
        &dir,
        &[
            "--manifest",
            typo_kitchen.to_str().unwrap(),
            "--format",
            "json",
            "check",
        ],
    );
    assert_ne!(
        typo_out.status.code(),
        Some(0),
        "unknown key `target_bitz` in ProofOven.kitchen must be rejected"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 7. R3-BRG-09 & R5-VRD-06: Plugin `ForbidPatterns` AST matching + `oven check` validation
// ---------------------------------------------------------------------------

#[test]
fn r3_brg_09_forbid_patterns_no_json_false_fires_and_covers_all_decls() {
    // Must NOT false-fire on serde JSON field names (`span`, `node`, `ident`, `binary`, `callee`)
    let clean_src = r#"
level L1
fn clean_add(x: Z, y: Z) -> Z:
  return x + y

detector JsonFieldTrap on SymIR:
  code = "E_JSON_TRAP"
  severity = "error"
  forbid = ["span", "node", "ident", "binary", "callee"]
"#;
    let ast = parse(clean_src).unwrap();
    let compiled = lower_and_check(ast.clone());
    let mut reg = DetectorRegistry::new();
    assert_eq!(reg.load_oven_plugins(&ast), 1);
    let rep = reg.run_filtered(&ast, &compiled.ir, None, Some("JsonFieldTrap"));
    assert!(
        rep.findings.is_empty(),
        "ForbidPatterns must NEVER false-fire on JSON metadata names: {:?}",
        rep.findings
    );

    // Must catch MD5 inside `test`, `theorem`, `lemma`, `impl`, and `const`
    let md5_src = r#"
level L2

const LEGACY_HASH = "MD5"

impl LegacyHash for MyType:
  fn hash_it(x: Bytes) -> Bytes:
    return MD5(x)

lemma md5_lemma
  assuming MD5_CR(G)
  claim: 1 == 1
proof:
  by canonicalize

theorem md5_theorem
  assuming MD5_CR(G)
  claim: 1 == 1
proof:
  by canonicalize

test "uses_md5":
  h = MD5(hex"00")
  assert(h == h)

detector BanMd5 on all:
  code = "E_BAN_MD5"
  severity = "error"
  forbid = ["MD5"]
"#;
    let ast2 = parse(md5_src).unwrap();
    let compiled2 = lower_and_check(ast2.clone());
    let mut reg2 = DetectorRegistry::new();
    assert_eq!(reg2.load_oven_plugins(&ast2), 1);
    let rep2 = reg2.run_filtered(&ast2, &compiled2.ir, None, Some("BanMd5"));
    let targets: Vec<&str> = rep2.findings.iter().map(|f| f.target.as_str()).collect();
    for expected in ["LEGACY_HASH", "LegacyHash", "md5_lemma", "md5_theorem", "uses_md5"] {
        assert!(
            targets.contains(&expected),
            "expected BanMd5 to catch `{expected}`, got targets: {targets:?}"
        );
    }
}

#[test]
fn r5_vrd_06_oven_check_validates_plugin_schema() {
    let dir = temp_dir("check_plugin_schema");
    let bad_plugin = dir.join("bad_plugin.oven");
    fs::write(
        &bad_plugin,
        r#"level L1
detector BadSchema on NotARealLayer:
  unknown_key = 42
  severity = "super_critical"
"#,
    )
    .unwrap();

    let out = run_oven_in(
        &dir,
        &["--format", "json", "check", bad_plugin.to_str().unwrap()],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(1),
        "oven check must fail on invalid plugin schema:\n{stdout}"
    );
    let json: Value = serde_json::from_str(&stdout).expect("valid JSON");
    assert_eq!(json["ok"], Value::Bool(false));
    assert!(
        json["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PLUGIN_INVALID_SCHEMA")),
        "expected E_PLUGIN_INVALID_SCHEMA from `oven check`: {json}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rt_est_01_and_02_estimate_folds_all_errors_and_no_estimates_status() {
    let dir = temp_dir("rt_est_01_02");
    let burnt_src = dir.join("est_burnt_proof.oven");
    fs::write(
        &burnt_src,
        r#"level L2
game Real_OTP:
  k <-$ Bits(128)
  return m xor k
game Ideal_OTP:
  u <-$ Bits(128)
  return u
theorem otp_nonzero_bound
  claim: Real_OTP === Ideal_OTP
  bound: 2^-128
proof:
  Real_OTP ~> Ideal_OTP by egg | loss: 0
"#,
    )
    .unwrap();
    let out = run_oven_in(&dir, &["--format", "json", "estimate", burnt_src.to_str().unwrap()]);
    assert_ne!(out.status.code(), Some(0), "estimate must fail on Burnt proof");
    let j: Value = serde_json::from_slice(&out.stdout).expect("valid json");
    assert_eq!(j["ok"], false, "estimate must not emit ok:true on Burnt proof: {j}");
    assert_ne!(j["status"], "MeetsTarget", "estimate must not emit MeetsTarget on Burnt proof: {j}");

    let empty_src = dir.join("est_empty.oven");
    fs::write(
        &empty_src,
        r#"level L1
fn id(x: Int) -> Int:
  return x
"#,
    )
    .unwrap();
    let out2 = run_oven_in(&dir, &["--format", "json", "estimate", empty_src.to_str().unwrap()]);
    let j2: Value = serde_json::from_slice(&out2.stdout).expect("valid json");
    assert_eq!(j2["status"], "NoEstimates", "empty estimate must emit NoEstimates: {j2}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rt_test_01_and_02_nested_inconclusive_and_single_json_parse_error() {
    let dir = temp_dir("rt_test_01_02");
    let nested = dir.join("nested_inc_fail.oven");
    fs::write(
        &nested,
        r#"level L1
test "nested_inc_then_fail":
  if true:
    p = Pr[ (<-$ Bits(1)) == 0 ]
    assert(p < 0.5)
    assert(1 == 2)
"#,
    )
    .unwrap();
    let out = run_oven_in(&dir, &["--format", "json", "test", nested.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1), "definite assert(1==2) after nested inconclusive must exit 1");
    let j: Value = serde_json::from_slice(&out.stdout).expect("valid json");
    assert_eq!(j["ok"], false);
    assert!(j["failed"].as_u64().unwrap_or(0) >= 1, "expected failed >= 1: {j}");

    let bad_parse = dir.join("bad_parse.oven");
    fs::write(&bad_parse, "level L1\nfn broken(:\n").unwrap();
    let out2 = run_oven_in(&dir, &["--format", "json", "test", bad_parse.to_str().unwrap()]);
    assert_eq!(out2.status.code(), Some(1));
    let j2: Value = serde_json::from_slice(&out2.stdout)
        .expect("oven test --format json MUST emit exactly one JSON document on parse error");
    assert_eq!(j2["ok"], false);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn hw_w2_compile_null_verdict_attack_inconclusive_and_sarif_contracts() {
    let root = repo_root();

    // RT-W14-01: Clean static compile must emit verdict: null, status: "Ok".
    let cmp_out = run_oven_in(
        &root,
        &[
            "compile",
            "--format",
            "json",
            "examples/01_using_primitives.oven",
        ],
    );
    assert_eq!(cmp_out.status.code(), Some(0));
    let cmp_json: Value = serde_json::from_slice(&cmp_out.stdout).expect("valid json");
    assert_eq!(cmp_json["ok"], true);
    assert_eq!(cmp_json["status"], "Ok");
    assert!(cmp_json["verdict"].is_null(), "compile must not award Baked: {cmp_json}");

    // RT-W14-02: attack and attack --pillar sym must exit 2 on W_ATTACK_INCONCLUSIVE.
    let dir = temp_dir("hw_w2_inconc_attack");
    let inc = dir.join("inconc_fn.oven");
    fs::write(
        &inc,
        "level L2\nfn f(a: Int, k: Int) -> Int:\n  return a ^ k\n",
    )
    .unwrap();
    let atk = run_oven_in(&dir, &["attack", "--format", "json", inc.to_str().unwrap()]);
    assert_eq!(atk.status.code(), Some(2));
    let aj: Value = serde_json::from_slice(&atk.stdout).expect("valid json");
    assert_eq!(aj["ok"], false, "{aj}");
    assert_eq!(aj["exit_code"], 2, "{aj}");

    let atk_sym = run_oven_in(
        &dir,
        &[
            "attack",
            "--pillar",
            "sym",
            "--format",
            "plain",
            inc.to_str().unwrap(),
        ],
    );
    assert_eq!(atk_sym.status.code(), Some(2));
    let sym_plain = String::from_utf8_lossy(&atk_sym.stdout);
    assert!(
        !sym_plain.contains("NO ATTACK FOUND WITHIN MODEL"),
        "attack --pillar sym must preserve inconclusive status:\n{sym_plain}"
    );
    assert!(sym_plain.contains("INCONCLUSIVE"), "{sym_plain}");

    // RT-W14-21: test --format sarif and verify-cert --format sarif emit valid SARIF 2.1.0.
    let tst = run_oven_in(
        &root,
        &[
            "test",
            "--format",
            "sarif",
            "examples/01_using_primitives.oven",
        ],
    );
    assert_eq!(tst.status.code(), Some(0));
    let tsj: Value = serde_json::from_slice(&tst.stdout).expect("valid SARIF json");
    assert_eq!(tsj["version"], "2.1.0", "{tsj}");

    let bad_cert = dir.join("bad_cert.json");
    fs::write(&bad_cert, "{broken").unwrap();
    let vc = run_oven_in(
        &dir,
        &["verify-cert", bad_cert.to_str().unwrap(), "--format", "sarif"],
    );
    assert_eq!(vc.status.code(), Some(1));
    let vcj: Value = serde_json::from_slice(&vc.stdout).expect("valid SARIF json");
    assert_eq!(vcj["version"], "2.1.0", "{vcj}");
    assert_eq!(vcj["runs"][0]["results"][0]["level"], "error", "{vcj}");

    let _ = fs::remove_dir_all(&dir);
}
