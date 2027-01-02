//! Wave W2 Peripheral `CRITICAL` fail-closed guardrail tests:
//! - `S17-A-05`: `proofoven-wasm` `bake_l2` & `bake_and_certify_rust` fail closed on Stage 1
//!   errors (including `Burnt`/`BurntWeak`) and run Stage 2 L1 falsification attacks.
//! - `R2-SEC-01`: `cook --to rust --certify` sanitizes untrusted paths/stems/comments so
//!   malicious filenames containing `-/ axiom evil : False /-` or newlines cannot inject
//!   top-level Lean 4 code into `<stem>.cert.lean`.
//! - `DEEP-AUX-06`: `cook --to rust --certify` never falsely prints `✓ CERTIFIED` or
//!   `Lean 4 translation cert: VERIFIED`, never claims verified without live Lean 4, and
//!   labels structural digest certificates honestly.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "po_w2_guardrails_{}_{}_{}_{}",
        std::process::id(),
        nanos,
        seq,
        tag
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven_in(cwd: &std::path::Path, args: &[&str]) -> Output {
    let bin = env!("CARGO_BIN_EXE_oven");
    Command::new(bin)
        .current_dir(cwd)
        .env("NO_COLOR", "1")
        .args(args)
        .output()
        .expect("execute oven binary")
}

fn run_oven(args: &[&str]) -> Output {
    run_oven_in(&repo_root(), args)
}

const SIMPLE_PURE_OVEN: &str = r#"fn add_pair(a: Int, b: Int) -> Int:
  return a + b

print(add_pair(20, 22))
"#;

// ===========================================================================
// 1. R2-SEC-01 — Lean 4 Code Injection Prevention in `cook --to rust --certify`
// ===========================================================================

#[test]
fn r2_sec_01_emit_rust_codegen_cert_lean_neutralizes_comment_and_string_breakouts() {
    let malicious_path =
        "/tmp/dir -/ axiom evil : False /-\naxiom evil2 : False\r-/-\u{2028}axiom evil3 : False\x00\"\\";
    let digest = "a".repeat(64);
    let (mod_name, cert_lean) = proofoven_cli::cook::emit_rust_codegen_cert_lean(
        "end",
        malicious_path,
        &digest,
        &digest,
        &digest,
        true,
        true,
        &["add_pair".to_string()],
    );

    assert_eq!(
        mod_name, "ProofOven.Cert.RustCodegen.po_end",
        "Lean keyword stem must be sanitized"
    );

    // Every header line before `import ProofOven.Kernel.Cert` must be a single-line `--`
    // comment containing NO `/-`, NO `-/`, and NO unescaped newlines/control chars.
    let mut saw_import = false;
    for line in cert_lean.lines() {
        if line.starts_with("import ProofOven.Kernel.Cert") {
            saw_import = true;
            break;
        }
        assert!(
            line.starts_with("--"),
            "expected single-line `--` header comment, got: {line:?}"
        );
        assert!(
            !line.contains("-/") && !line.contains("/-"),
            "header comment must never contain `-/` or `/-`: {line:?}"
        );
    }
    assert!(saw_import, "expected `import ProofOven.Kernel.Cert` line");

    // No top-level Lean line may start with `axiom` (injected command).
    for line in cert_lean.lines() {
        let trimmed = line.trim_start();
        assert!(
            !trimmed.starts_with("axiom "),
            "injected top-level `axiom` found in emitted .cert.lean: {line:?}"
        );
    }

    // String literal must properly escape quotes, backslashes, newlines, and control bytes.
    assert!(
        cert_lean.contains("\\naxiom evil2 : False\\r"),
        "newlines in sourcePath string literal must be escaped:\n{cert_lean}"
    );
    assert!(
        cert_lean.contains("\\x00\\\"\\\\"),
        "control chars, quotes, and backslashes in sourcePath must be escaped:\n{cert_lean}"
    );
}

#[test]
fn r2_sec_01_malicious_filename_cannot_inject_lean_code_live() {
    let dir = temp_dir("r2_sec_01_live");
    // Valid POSIX path containing literal `-/ axiom evil : False /-` across path separators:
    //   <dir>/dir -/ axiom evil : False /-demo.oven
    let nested_dir = dir.join("dir -").join(" axiom evil : False ");
    fs::create_dir_all(&nested_dir).expect("create nested malicious dir");
    let malicious_file = nested_dir.join("-demo.oven");
    fs::write(&malicious_file, SIMPLE_PURE_OVEN).expect("write malicious .oven");

    let path_str = malicious_file.to_string_lossy().into_owned();
    assert!(
        path_str.contains("-/ axiom evil : False /-"),
        "test setup must contain the exact injection payload in the path: {path_str}"
    );

    let out_dir = dir.join("out");
    let out = run_oven(&[
        "cook",
        &path_str,
        "--to",
        "rust",
        "--certify",
        "--verify",
        "--format",
        "json",
        "--out",
        out_dir.to_str().unwrap(),
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "sanitized malicious filename must compile & pass live Lean 4 cleanly:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["ok"], true);
    assert_eq!(json["cert"]["lean_verified"], true);
    assert_eq!(json["cert"]["axiom_audit_clean"], true);
    let axioms = json["cert"]["axioms_used"]
        .as_array()
        .expect("axioms_used array");
    assert!(
        !axioms.iter().any(|a| a.as_str() == Some("evil")),
        "injected `evil` axiom must never appear in Lean axioms: {axioms:?}"
    );

    let cert_path = out_dir.join("-demo.cert.lean");
    let cert_text = fs::read_to_string(&cert_path).expect("read .cert.lean");
    for line in cert_text.lines() {
        let trimmed = line.trim_start();
        assert!(
            !trimmed.starts_with("axiom "),
            "emitted .cert.lean must not contain injected top-level `axiom`: {line:?}"
        );
    }
    let header: String = cert_text
        .lines()
        .take_while(|l| !l.starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !header.contains("-/") && !header.contains("/-"),
        "header comments must not contain block comment tokens:\n{header}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 2. DEEP-AUX-06 — Honest Labeling & No False `✓ CERTIFIED` Without Live Lean
// ===========================================================================

#[test]
fn deep_aux_06_cook_certify_without_verify_never_claims_certified_or_verified() {
    let dir = temp_dir("deep_aux_06_no_verify");
    let oven_path = dir.join("pure_add.oven");
    let out_plain = dir.join("out_plain");
    let out_json = dir.join("out_json");
    fs::write(&oven_path, SIMPLE_PURE_OVEN).expect("write .oven");

    // Plain output without `--verify`: must NEVER claim `✓ CERTIFIED` or `Lean 4 translation cert: VERIFIED`.
    let plain = run_oven(&[
        "--format",
        "plain",
        "cook",
        oven_path.to_str().unwrap(),
        "--to",
        "rust",
        "--certify",
        "--out",
        out_plain.to_str().unwrap(),
    ]);
    assert_eq!(
        plain.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&plain.stdout),
        String::from_utf8_lossy(&plain.stderr)
    );
    let plain_stdout = String::from_utf8_lossy(&plain.stdout);
    assert!(
        !plain_stdout.contains("✓ CERTIFIED"),
        "cook --to rust --certify without --verify must NEVER print `✓ CERTIFIED`:\n{plain_stdout}"
    );
    assert!(
        !plain_stdout.contains("Lean 4 translation cert: VERIFIED"),
        "cook --to rust --certify must NEVER print `Lean 4 translation cert: VERIFIED`:\n{plain_stdout}"
    );
    assert!(
        plain_stdout.contains("UNVERIFIED")
            && plain_stdout.contains("NOT full Rust semantic translation equivalence"),
        "plain output must honestly state unverified receipt & scope:\n{plain_stdout}"
    );

    // JSON output without `--verify`: `lean_verified` MUST be `false`.
    let js_out = run_oven(&[
        "cook",
        oven_path.to_str().unwrap(),
        "--to",
        "rust",
        "--certify",
        "--format",
        "json",
        "--out",
        out_json.to_str().unwrap(),
    ]);
    assert_eq!(js_out.status.code(), Some(0));
    let json: serde_json::Value = serde_json::from_slice(&js_out.stdout).expect("valid JSON");
    assert_eq!(json["ok"], true);
    assert_eq!(json["cert"]["lean_verified"], false);
    assert_eq!(json["cert"]["lean_status"], "unverified_structural_only");
    assert_eq!(json["cert"]["semantic_translation_verified"], false);
    assert_eq!(json["cert"]["scope"], "structural_digest_metadata_only");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn deep_aux_06_cook_certify_with_verify_labels_structural_digest_scope_honestly() {
    let dir = temp_dir("deep_aux_06_with_verify");
    let oven_path = dir.join("pure_add.oven");
    let out_plain = dir.join("out_plain");
    let out_json = dir.join("out_json");
    fs::write(&oven_path, SIMPLE_PURE_OVEN).expect("write .oven");

    // Plain output WITH `--verify`: live Lean 4 runs, but output MUST still label scope honestly
    // and NEVER print `✓ CERTIFIED` or `Lean 4 translation cert: VERIFIED`.
    let plain = run_oven(&[
        "--format",
        "plain",
        "cook",
        oven_path.to_str().unwrap(),
        "--to",
        "rust",
        "--certify",
        "--verify",
        "--out",
        out_plain.to_str().unwrap(),
    ]);
    assert_eq!(
        plain.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&plain.stdout),
        String::from_utf8_lossy(&plain.stderr)
    );
    let plain_stdout = String::from_utf8_lossy(&plain.stdout);
    assert!(
        !plain_stdout.contains("✓ CERTIFIED"),
        "structural digest cert must NEVER print `✓ CERTIFIED`:\n{plain_stdout}"
    );
    assert!(
        !plain_stdout.contains("Lean 4 translation cert: VERIFIED"),
        "structural digest cert must NEVER print `Lean 4 translation cert: VERIFIED`:\n{plain_stdout}"
    );
    assert!(
        plain_stdout.contains(
            "Structural digest certificate verified (NOT full Rust semantic translation equivalence)"
        ),
        "plain output must state honest structural digest scope:\n{plain_stdout}"
    );

    // JSON output WITH `--verify`: `lean_verified: true`, `semantic_translation_verified: false`.
    let js_out = run_oven(&[
        "cook",
        oven_path.to_str().unwrap(),
        "--to",
        "rust",
        "--certify",
        "--verify",
        "--format",
        "json",
        "--out",
        out_json.to_str().unwrap(),
    ]);
    assert_eq!(js_out.status.code(), Some(0));
    let json: serde_json::Value = serde_json::from_slice(&js_out.stdout).expect("valid JSON");
    assert_eq!(json["ok"], true);
    assert_eq!(json["cert"]["lean_verified"], true);
    assert_eq!(json["cert"]["lean_status"], "verified");
    assert_eq!(json["cert"]["axiom_audit_clean"], true);
    assert_eq!(json["cert"]["semantic_translation_verified"], false);
    assert_eq!(json["cert"]["scope"], "structural_digest_metadata_only");
    assert!(
        json["cert"]["scope_note"]
            .as_str()
            .is_some_and(|s| s.contains("NOT full Rust semantic translation equivalence")),
        "expected honest scope_note in JSON: {json}"
    );

    // Fail-closed check: `--certify --verify` without `lake` on PATH / $HOME/.elan/bin MUST exit 5!
    let isolated_cwd = temp_dir("deep_aux_06_no_lake");
    let out_no_lean = isolated_cwd.join("out");
    let fail_out = Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(&isolated_cwd)
        .env("NO_COLOR", "1")
        .env("PATH", "")
        .env("HOME", &isolated_cwd)
        .args([
            "--format",
            "plain",
            "cook",
            oven_path.to_str().unwrap(),
            "--to",
            "rust",
            "--certify",
            "--verify",
            "--out",
            out_no_lean.to_str().unwrap(),
        ])
        .output()
        .expect("execute oven binary without lake");
    assert_eq!(
        fail_out.status.code(),
        Some(5),
        "--certify --verify must fail closed (exit 5) when Lean 4 toolchain is unavailable:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&fail_out.stdout),
        String::from_utf8_lossy(&fail_out.stderr)
    );
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&fail_out.stdout),
        String::from_utf8_lossy(&fail_out.stderr)
    );
    assert!(!combined.contains("✓ CERTIFIED"));
    assert!(!combined.contains("Lean 4 translation cert: VERIFIED"));

    let _ = fs::remove_dir_all(&isolated_cwd);
    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 3. S17-A-05 — WASM `bake_l2` & `bake_and_certify_rust` Fail-Closed Guardrail
// ===========================================================================

#[test]
fn s17_a_05_wasm_bake_entrypoints_fail_closed_on_stage1_and_stage2() {
    // Stage 1 Burnt (`E_TYPE_NONCE_REUSE`): both `bake_l2` and `bake_and_certify_rust` must burn.
    let ttp_src = r#"
level L2
fn ttp(m1: Bits(128), m2: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  return (c1, c2)
"#;
    let l2: serde_json::Value =
        serde_json::from_str(&proofoven_wasm::bake_l2(ttp_src, 128.0, false)).expect("valid JSON");
    assert_eq!(l2["ok"], false, "bake_l2 failed open on Stage 1 Burnt: {l2}");
    assert_eq!(l2["verdict"], "Burnt");
    assert!(l2["lean_code"].is_null());

    let rust: serde_json::Value =
        serde_json::from_str(&proofoven_wasm::bake_and_certify_rust(ttp_src, false))
            .expect("valid JSON");
    assert_eq!(
        rust["ok"], false,
        "bake_and_certify_rust failed open on Stage 1 Burnt: {rust}"
    );
    assert_eq!(rust["verdict"], "Burnt");
    assert_eq!(rust["certified_rust"], false);

    // Stage 2 L1 falsification (`BRK-22` on 8-bit cipher, 0 Stage 1 errors):
    // `bake_l2` must run Stage 2 and burn!
    let weak_cipher = r#"
level L2
fn enc8(k: Byte, m: Byte) -> Byte:
  return ((m xor k) + 165) % 256
"#;
    let chk: serde_json::Value =
        serde_json::from_str(&proofoven_wasm::check(weak_cipher)).expect("valid JSON");
    assert_eq!(
        chk["ok"], true,
        "fixture must pass Stage 1 cleanly so Stage 2 is exercised: {chk}"
    );
    let l2_atk: serde_json::Value =
        serde_json::from_str(&proofoven_wasm::bake_l2(weak_cipher, 128.0, false))
            .expect("valid JSON");
    assert_eq!(
        l2_atk["ok"], false,
        "bake_l2 failed open by skipping Stage 2 falsifier: {l2_atk}"
    );
    assert_eq!(l2_atk["verdict"], "Burnt");
    assert!(l2_atk["lean_code"].is_null());
    assert!(
        l2_atk["report"]["attack_witnesses"]
            .as_array()
            .is_some_and(|ws| !ws.is_empty()),
        "expected concrete Stage 2 attack witness in bake_l2 report: {l2_atk}"
    );

    // Stage 1 ill-typed / undefined identifier: must fail closed (`ok: false`, not `Proofed`).
    let bad_type = r#"
level L2
fn bad(x: Int) -> Int:
  return missing_ident + x
"#;
    let l2_raw: serde_json::Value =
        serde_json::from_str(&proofoven_wasm::bake_l2(bad_type, 128.0, false)).expect("valid JSON");
    assert_eq!(l2_raw["ok"], false);
    assert_ne!(l2_raw["verdict"], "Proofed");
    assert_ne!(l2_raw["verdict"], "Baked");
    assert!(l2_raw["lean_code"].is_null());
}
