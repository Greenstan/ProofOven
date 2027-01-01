#![forbid(unsafe_code)]
//! Wave C4-T4c regression tests for:
//! - `D-4 LOW #4`: `oven verify-cert <unbound-v1-reduction.json> --both` text card
//!   reports `E_CERT_SOURCE_MISMATCH` (exit 3) rather than `E_CERTCHECK_LEAN_DIVERGENCE`.
//! - `D-4 MEDIUM #8`: parity across `oven bake`, `oven verify-artifact`, and
//!   `proofoven_pipeline::run_pure_verification_pipeline` on infoflow leak,
//!   under-constrained `zk_tx`, and uncovered protocol fixtures.

use proofoven_cryptanalysis::AttackOptions;
use proofoven_pipeline::{run_pure_verification_pipeline, PurePipelineConfig};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const DETERMINISTIC_SEED: u64 = 0x5049_5045_4C49_4E45;
static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_gw5_c4_{tag}_{}_{}_{}",
        std::process::id(),
        nanos,
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_spec(dir: &Path, name: &str, content: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, content).expect("write .oven fixture");
    path
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .env("NO_COLOR", "1")
        .args(args)
        .output()
        .expect("execute oven binary")
}

fn parse_json(out: &Output, ctx: &str) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
        panic!(
            "{ctx}: invalid JSON ({e})\nexit={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn bake_has_diag_code(json: &Value, code: &str) -> bool {
    json["diagnostics"]
        .as_array()
        .is_some_and(|ds| ds.iter().any(|d| d["code"].as_str() == Some(code)))
}

fn is_failing_verdict(verdict: &str) -> bool {
    matches!(verdict, "Burnt" | "BurntWeak" | "Underbaked" | "Raw")
}

fn artifact_details(json: &Value) -> Vec<&str> {
    json["files"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|f| f["details"].as_array().into_iter().flatten())
        .filter_map(Value::as_str)
        .collect()
}

#[test]
fn d4_low4_unbound_v1_reduction_both_text_card_reports_source_mismatch() {
    let dir = make_temp_dir("d4_low4");
    let _guard = DirGuard(dir.clone());
    let cert_path = dir.join("elgamal_ddh_unbound.cert.json");
    let cert_str = cert_path.to_str().expect("utf8 cert path");

    let emit_out = run_oven(&[
        "bake",
        "tests/phase09/elgamal_ddh_verified_reduction.oven",
        "--certify-rust",
        "--emit-cert",
        cert_str,
        "--format",
        "json",
    ]);
    assert_eq!(
        emit_out.status.code(),
        Some(0),
        "emit-cert bake failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emit_out.stdout),
        String::from_utf8_lossy(&emit_out.stderr)
    );
    assert!(cert_path.is_file(), "emitted V1 reduction cert must exist");

    // Text mode (NO `--format json`) with `--both` on an unbound V1 Reduction cert.
    let verify_out = run_oven(&["verify-cert", cert_str, "--both"]);
    let stdout = String::from_utf8_lossy(&verify_out.stdout);
    let stderr = String::from_utf8_lossy(&verify_out.stderr);
    assert_eq!(
        verify_out.status.code(),
        Some(3),
        "expected exit code 3 for unbound V1 Reduction with --both\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let header_line = stdout.lines().next().unwrap_or_default();
    let verdict_line = stdout
        .lines()
        .find(|l| l.contains("Verdict"))
        .unwrap_or_default();
    assert!(
        header_line.contains("E_CERT_SOURCE_MISMATCH")
            && !header_line.contains("E_CERTCHECK_LEAN_DIVERGENCE"),
        "expected card header badge E_CERT_SOURCE_MISMATCH (not E_CERTCHECK_LEAN_DIVERGENCE):\n{stdout}"
    );
    assert!(
        verdict_line.contains("✗ REJECTED (E_CERT_SOURCE_MISMATCH)")
            && !verdict_line.contains("E_CERTCHECK_LEAN_DIVERGENCE"),
        "expected Verdict line E_CERT_SOURCE_MISMATCH (not E_CERTCHECK_LEAN_DIVERGENCE):\n{stdout}"
    );
    assert!(
        stdout.contains("V1 certificate contains Reduction hop(s)"),
        "expected Reason line explaining unbound V1 Reduction:\n{stdout}"
    );
}

#[test]
fn d4_medium8_pipeline_bake_artifact_parity() {
    let dir = make_temp_dir("d4_medium8");
    let _guard = DirGuard(dir.clone());

    let pure_cfg = PurePipelineConfig {
        strict: false,
        attack_opts: AttackOptions::with_seed(DETERMINISTIC_SEED),
        ..PurePipelineConfig::default()
    };

    let fixtures = [
        (
            "secret_leak.oven",
            r#"
level L1
protocol LeakDemo():
  parties: Alice, Bob
  round 1:
    Alice:
      sk <-$ uniform(Bits(128))
    Alice -> Bob: sk
"#,
            "E_INFOFLOW_SECRET_LEAK",
        ),
        (
            "under_constrained_zk.oven",
            r#"
level L2
zk_tx UnderConstrained(pub_y: Field)
  private: (w1: Field, w2: Field)
  require:
    pub_y == w1 + w2
"#,
            "E_ZK_UNCONSTRAINED_WITNESS",
        ),
        (
            "uncovered_proto.oven",
            r#"
level L1
protocol UnprovedProto()
  threat semi-honest (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      m = 1
    Alice -> Bob: m
"#,
            "E_PROVER_EMPTY_PROOF",
        ),
    ];

    for (name, src, expected_code) in fixtures {
        let pure = run_pure_verification_pipeline(src, &pure_cfg)
            .unwrap_or_else(|e| panic!("{name}: pure pipeline failed to parse: {e}"));
        let pure_has_code = match expected_code {
            "E_INFOFLOW_SECRET_LEAK" => pure.infoflow_diags.iter().any(|d| d.code == expected_code),
            "E_ZK_UNCONSTRAINED_WITNESS" => pure
                .analysis
                .diagnostics
                .iter()
                .any(|d| d.code == expected_code),
            "E_PROVER_EMPTY_PROOF" => {
                pure.uncovered_underbaked
                    && pure.uncovered_diags.iter().any(|d| d.code == expected_code)
            }
            other => panic!("unexpected diagnostic code fixture key: {other}"),
        };
        assert!(
            pure_has_code,
            "{name}: pure pipeline missing `{expected_code}`\ninfoflow={:?}\nanalysis={:?}\nuncovered={:?}",
            pure.infoflow_diags, pure.analysis.diagnostics, pure.uncovered_diags
        );

        let path = write_spec(&dir, name, src);
        let fstr = path.to_str().expect("utf8 fixture path");

        let bake_out = run_oven(&["bake", "--no-lean", "--format", "json", fstr]);
        let bake_json = parse_json(&bake_out, &format!("{name} bake"));
        let bake_verdict = bake_json["verdict"].as_str().unwrap_or("");
        assert_ne!(
            bake_out.status.code(),
            Some(0),
            "{name}: bake must fail closed\n{bake_json}"
        );
        assert!(
            is_failing_verdict(bake_verdict),
            "{name}: bake verdict `{bake_verdict}` must be failing\n{bake_json}"
        );
        assert!(
            bake_has_diag_code(&bake_json, expected_code),
            "{name}: bake missing `{expected_code}`\n{bake_json}"
        );

        let va_out = run_oven(&["verify-artifact", "--no-lean", "--format", "json", fstr]);
        let va_json = parse_json(&va_out, &format!("{name} verify-artifact"));
        let va_verdict = va_json["verdict"].as_str().unwrap_or("");
        assert_ne!(
            va_out.status.code(),
            Some(0),
            "{name}: verify-artifact must fail closed\n{va_json}"
        );
        assert_eq!(
            va_json["ok"], false,
            "{name}: verify-artifact must report ok=false\n{va_json}"
        );
        assert!(
            is_failing_verdict(va_verdict),
            "{name}: verify-artifact verdict `{va_verdict}` must be failing\n{va_json}"
        );
        let details = artifact_details(&va_json);
        let va_matches = if expected_code == "E_ZK_UNCONSTRAINED_WITNESS" {
            va_json["attack_witnesses"].as_u64().unwrap_or(0) >= 1
                && details.iter().any(|d| {
                    d.contains("E_ZK_UNCONSTRAINED_WITNESS")
                        || d.contains("ZK-AC4-UNDERCONSTRAINED")
                })
        } else {
            details.iter().any(|d| d.contains(expected_code))
        };
        assert!(
            va_matches,
            "{name}: verify-artifact missing `{expected_code}` evidence in details={details:?}\n{va_json}"
        );
    }
}
