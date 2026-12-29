//! Phase 9 Proof Rigor & Verified Reduction End-to-End CLI Tests.
//!
//! Verifies:
//! 1. `tests/phase09/elgamal_ddh_verified_reduction.oven` with `--certify-both --strict --emit-cert`
//!    -> exit 0, `✓ BAKED`, JSON contains BOTH `real_endpoint_trace` & `ideal_endpoint_trace`,
//!    and `oven verify-cert <cert.json> --source <file> --both` exits 0.
//! 2. `tests/phase09/prf_ind_cpa_verified_reduction.oven` with `--certify-both --strict`
//!    -> exit 0, `✓ BAKED`.
//! 3. Broken reduction (wrong real/ideal endpoint wiring) -> exit 5 (`Burnt`, `E_PROVER_REDUCTION_ENDPOINT_MISMATCH`).
//! 4. Opaque reduction at L3 `--strict` -> exit 3 (`Underbaked`, `E_PROVER_OPAQUE_REDUCTION`).
//! 5. Unbound claim game at L3 `--strict` -> exit 3 (`Underbaked`, `E_PROVER_UNBOUND_GAME`).
//! 6. `benchmarks/v2/correctness_suite/cases/weak/c02_p192_weak.oven` -> exit 4 (`BurntWeak`, `PollardRho/GGM(P-192)`).
//! 7. `oven mutate --suite soundness --format json` -> 22/22 killed (100%).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_proof_rigor_cli_{tag}_{}_{}",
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

fn run_oven(cwd: &Path, args: &[&str]) -> Output {
    let path_env = {
        let home = std::env::var("HOME").unwrap_or_default();
        let orig = std::env::var("PATH").unwrap_or_default();
        format!("{home}/.elan/bin:{home}/.cargo/bin:{orig}")
    };
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .current_dir(cwd)
        .env("PATH", path_env)
        .output()
        .expect("failed to execute oven")
}

fn parse_json(out: &Output) -> serde_json::Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e}):\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

#[test]
fn elgamal_ddh_verified_reduction_dual_certifies_and_verify_cert_both_passes() {
    let root = repo_root();
    let dir = temp_dir("elgamal_ddh");
    let _guard = DirGuard(dir.clone());
    let cert_path = dir.join("elgamal_cert.json");

    // 1. Plain output check:
    // Wave 1' (Spec 15 F1): clean L3 without V3 semantic cert returns `◌ PROOFED` (exit 2 under `--strict`),
    // while still running Dual-Certified Stage 4 and emitting the full reduction certificate.
    let plain_out = run_oven(
        &root,
        &[
            "bake",
            "tests/phase09/elgamal_ddh_verified_reduction.oven",
            "--certify-both",
            "--strict",
            "--emit-cert",
            cert_path.to_str().unwrap(),
            "--format",
            "plain",
        ],
    );
    let plain_stdout = String::from_utf8_lossy(&plain_out.stdout);
    let plain_stderr = String::from_utf8_lossy(&plain_out.stderr);
    assert_eq!(
        plain_out.status.code(),
        Some(2),
        "expected exit 2 (Proofed under --strict per Spec 15 F1) for ElGamal verified reduction:\nstdout:\n{plain_stdout}\nstderr:\n{plain_stderr}"
    );
    assert!(
        plain_stdout.contains("◌ PROOFED"),
        "expected ◌ PROOFED in plain output (Spec 15 F1):\n{plain_stdout}"
    );
    assert!(
        plain_stdout.contains("Dual-Certified (Rust + Lean 4)"),
        "expected Dual-Certified (Rust + Lean 4) in output:\n{plain_stdout}"
    );

    // 2. Emitted certificate JSON contains BOTH `real_endpoint_trace` and `ideal_endpoint_trace`
    let cert_text = fs::read_to_string(&cert_path).expect("read emitted cert.json");
    assert!(
        cert_text.contains("\"real_endpoint_trace\""),
        "emitted cert.json missing real_endpoint_trace:\n{cert_text}"
    );
    assert!(
        cert_text.contains("\"ideal_endpoint_trace\""),
        "emitted cert.json missing ideal_endpoint_trace:\n{cert_text}"
    );
    let cert_json: serde_json::Value =
        serde_json::from_str(&cert_text).expect("valid cert JSON");
    let red = &cert_json["hops"][0]["evidence"];
    assert_eq!(red["kind"], "reduction", "expected reduction hop evidence: {red}");
    assert!(
        red["real_endpoint_trace"].is_object() && red["ideal_endpoint_trace"].is_object(),
        "expected both endpoint traces as JSON objects: {red}"
    );

    // 3. `oven verify-cert <cert.json> --source <file> --both` exits 0
    let vc_out = run_oven(
        &root,
        &[
            "verify-cert",
            cert_path.to_str().unwrap(),
            "--source",
            "tests/phase09/elgamal_ddh_verified_reduction.oven",
            "--both",
            "--format", "json",
        ],
    );
    assert_eq!(
        vc_out.status.code(),
        Some(0),
        "verify-cert --both failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&vc_out.stdout),
        String::from_utf8_lossy(&vc_out.stderr)
    );
    let vc_json = parse_json(&vc_out);
    assert_eq!(vc_json["ok"], true);
}

#[test]
fn prf_ind_cpa_verified_reduction_dual_certifies_strict() {
    let root = repo_root();
    let out = run_oven(
        &root,
        &[
            "bake",
            "tests/phase09/prf_ind_cpa_verified_reduction.oven",
            "--certify-both",
            "--strict",
            "--format",
            "plain",
        ],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    // Wave 1' (Spec 15 F1): clean L3 without V3 semantic cert returns `◌ PROOFED` (exit 2 under `--strict`).
    assert_eq!(
        out.status.code(),
        Some(2),
        "expected exit 2 (Proofed under --strict per Spec 15 F1) for PRF verified reduction:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("◌ PROOFED"),
        "expected ◌ PROOFED in plain output (Spec 15 F1):\n{stdout}"
    );
    assert!(
        stdout.contains("Dual-Certified (Rust + Lean 4)"),
        "expected Dual-Certified (Rust + Lean 4) in output:\n{stdout}"
    );
}

#[test]
fn broken_reduction_wiring_burns_with_endpoint_mismatch() {
    let root = repo_root();
    let dir = temp_dir("broken_red");
    let _guard = DirGuard(dir.clone());
    let path = dir.join("broken_red.oven");
    let src = r#"level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^(a + b)
  return (pk, c1, c2)

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^c
  return (pk, c1, c2)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  c2 = m * z
  return (pk, c1, c2)

theorem elgamal_broken
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#;
    fs::write(&path, src).unwrap();

    let out = run_oven(
        &root,
        &["bake", path.to_str().unwrap(), "--strict", "--format", "json"],
    );
    assert_eq!(
        out.status.code(),
        Some(5),
        "expected exit 5 (Burnt) for broken reduction:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Burnt");
    assert!(
        j["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "E_PROVER_REDUCTION_ENDPOINT_MISMATCH"),
        "expected E_PROVER_REDUCTION_ENDPOINT_MISMATCH in diagnostics: {j}"
    );
}

#[test]
fn opaque_reduction_at_l3_strict_exits_3_underbaked() {
    let root = repo_root();
    let dir = temp_dir("opaque_red");
    let _guard = DirGuard(dir.clone());
    let path = dir.join("opaque_red.oven");
    let src = r#"level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^(a * b)
  return (pk, c1, c2)

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^c
  return (pk, c1, c2)

theorem elgamal_opaque
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_Undeclared | loss: Adv(DDH(G))
"#;
    fs::write(&path, src).unwrap();

    let out = run_oven(
        &root,
        &["bake", path.to_str().unwrap(), "--strict", "--format", "json"],
    );
    assert_eq!(
        out.status.code(),
        Some(3),
        "expected exit 3 (Underbaked) for opaque reduction at L3 --strict:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked");
    assert!(
        j["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "E_PROVER_OPAQUE_REDUCTION"),
        "expected E_PROVER_OPAQUE_REDUCTION in diagnostics: {j}"
    );
}

#[test]
fn unbound_claim_game_at_l3_strict_exits_3_underbaked() {
    let root = repo_root();
    let dir = temp_dir("unbound_game");
    let _guard = DirGuard(dir.clone());
    let path = dir.join("unbound_game.oven");
    let src = r#"level L3
theorem unbound_claim_thm
  assuming DDH(G)
  claim: Ghost_Real ~=_c Ghost_Ideal
  bound: Adv(DDH(G))
proof:
  Ghost_Real ~> Ghost_Ideal by reduce DDH(G) using Red_Ghost | loss: Adv(DDH(G))
"#;
    fs::write(&path, src).unwrap();

    let out = run_oven(
        &root,
        &["bake", path.to_str().unwrap(), "--strict", "--format", "json"],
    );
    assert_eq!(
        out.status.code(),
        Some(3),
        "expected exit 3 (Underbaked) for unbound claim game at L3 --strict:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked");
    assert!(
        j["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "E_PROVER_UNBOUND_GAME"),
        "expected E_PROVER_UNBOUND_GAME in diagnostics: {j}"
    );
}

#[test]
fn p192_weak_curve_exits_4_burnt_weak_with_pollard_rho_p192_estimator() {
    let root = repo_root();
    let out = run_oven(
        &root,
        &[
            "bake",
            "benchmarks/v2/correctness_suite/cases/weak/c02_p192_weak.oven",
            "--format",
            "json",
        ],
    );
    assert_eq!(
        out.status.code(),
        Some(4),
        "expected exit 4 (BurntWeak) for c02_p192_weak.oven:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "BurntWeak");
    let est_text = serde_json::to_string(&j).unwrap();
    assert!(
        est_text.contains("PollardRho/GGM(P-192)"),
        "expected estimator containing PollardRho/GGM(P-192), got:\n{j}"
    );
}

#[test]
fn soundness_mutant_suite_kills_all_22_mutants() {
    let root = repo_root();
    let out = run_oven(
        &root,
        &[
            "mutate",
            "--suite",
            "soundness",
            "--require-kill-rate",
            "100.0",
            "--format",
            "json",
        ],
    );
    assert_eq!(
        out.status.code(),
        Some(0),
        "oven mutate failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["total"], 22);
    assert_eq!(j["killed"], 22);
    assert_eq!(j["survived"], 0);
    assert!((j["kill_rate"].as_f64().unwrap() - 100.0).abs() < 1e-6);
}
