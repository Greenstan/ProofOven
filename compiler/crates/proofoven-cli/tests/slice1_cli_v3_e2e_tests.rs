use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn canonical_elgamal_fixture() -> PathBuf {
    repo_root().join("tests/phase11_slice1/elgamal_ind_cpa_v3.oven")
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_slice1_e2e_{}_{}_{}",
        std::process::id(),
        nanos,
        tag
    ));
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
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

fn write_temp_file(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, content).expect("write temp file");
    p
}

#[test]
fn slice1_bake_elgamal_v3_certify_both_emit_cert_under_5s() {
    let dir = make_temp_dir("bake_v3");
    let _guard = DirGuard(dir.clone());
    let fixture = canonical_elgamal_fixture();
    assert!(
        fixture.is_file(),
        "canonical fixture missing: {}",
        fixture.display()
    );
    let fixture_src = fs::read_to_string(&fixture).expect("read fixture");
    assert!(
        fixture_src.is_ascii(),
        "canonical Slice 1 fixture must be 100% keyboard ASCII"
    );
    assert!(
        fixture_src.lines().count() <= 40,
        "canonical Slice 1 fixture must be <= 40 lines, got {}",
        fixture_src.lines().count()
    );

    let cert_path = dir.join("elgamal_v3.cert.json");
    let t0 = Instant::now();
    let out = run_oven(&[
        "bake",
        fixture.to_str().unwrap(),
        "--certify-both",
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let wall_ms = t0.elapsed().as_millis();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);

    assert_eq!(
        out.status.code(),
        Some(0),
        "oven bake --certify-both must exit 0\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        wall_ms < 5_000,
        "oven bake --certify-both (including live Lean 4) must finish in < 5000 ms, took {wall_ms} ms"
    );
    assert!(
        stdout.contains("✓ BAKED"),
        "expected ✓ BAKED in plain output:\n{stdout}"
    );
    assert!(
        stdout.contains("∀A. Adv_IND_CPA(MyElGamal, A) ≤ Adv_DDH(G, R(A))"),
        "expected Spec 15 §3.4 Proved statement in output:\n{stdout}"
    );
    assert!(
        stdout.contains("ProofOven.Kernel.CoreV3"),
        "expected Trusted base Lean 4 kernel in output:\n{stdout}"
    );
    assert!(
        stdout.contains("P256"),
        "expected trusted instance P256 in output:\n{stdout}"
    );
    assert!(
        stdout.contains("128 bits classical"),
        "expected '128 bits classical' in output:\n{stdout}"
    );
    assert!(
        stdout.contains("Gaps") && stdout.contains("none"),
        "expected 'Gaps ... none' in output:\n{stdout}"
    );

    assert!(cert_path.is_file(), "emitted V3 cert file must exist");
    let cert_json: Value =
        serde_json::from_str(&fs::read_to_string(&cert_path).unwrap()).expect("valid cert JSON");
    assert_eq!(cert_json["schema_version"], 3);
    let core_b3 = cert_json["core_blake3"].as_str().expect("core_blake3");
    assert_eq!(core_b3.len(), 64);

    // JSON output mode check (without `--certify-both`, pure-Rust V3 pre-filter downgrades to `Proofed`)
    let j_out = run_oven(&[
        "bake",
        fixture.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(j_out.status.code(), Some(0));
    let j = parse_json(&j_out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["verdict"], "Proofed");
    assert_eq!(j["certification_backend"], "Uncertified");
    assert_eq!(j["v3_semantic_certified"], true);
    assert_eq!(j["cert_schema_version"], 3);
    let verdicts = j["v3_verdicts"].as_array().expect("v3_verdicts array");
    assert_eq!(verdicts.len(), 1);
    assert_eq!(verdicts[0]["gaps"], "none");
    assert_eq!(verdicts[0]["concrete_bits"], "128 bits classical");
    assert_eq!(verdicts[0]["core_blake3"], core_b3);

    eprintln!(
        "[slice1_bake_elgamal_v3] wall_ms={wall_ms} ms | core_blake3={core_b3}"
    );
}

#[test]
fn slice1_bake_elgamal_v3_quantum_fails_with_zero_bits() {
    let fixture = canonical_elgamal_fixture();
    let out = run_oven(&[
        "bake",
        fixture.to_str().unwrap(),
        "--quantum",
        "--format",
        "json",
    ]);
    assert_ne!(
        out.status.code(),
        Some(0),
        "DDH on P-256 under --quantum MUST fail"
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], false);
    assert_eq!(j["verdict"], "Burnt");
    assert_eq!(j["v3_semantic_certified"], false);
    let diags = j["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diags
            .iter()
            .any(|d| d["code"] == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "expected E_ADEQ_QUANTUM_BROKEN_ASSUMP, got: {diags:?}"
    );
    let comp = j["complexity"].as_array().expect("complexity array");
    assert!(
        !comp.is_empty() && comp[0]["overall_provable_bits"].as_f64().unwrap_or(99.0) <= 1e-6,
        "expected 0 quantum bits, got: {comp:?}"
    );
}

#[test]
fn slice1_verify_cert_v3_source_both_accepts_and_catches_tampering() {
    let dir = make_temp_dir("verify_cert_v3");
    let _guard = DirGuard(dir.clone());
    let fixture = canonical_elgamal_fixture();
    let cert_path = dir.join("elgamal_v3.cert.json");

    let bake_out = run_oven(&[
        "bake",
        fixture.to_str().unwrap(),
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(bake_out.status.code(), Some(0));

    // 1. Valid cert + untouched source + --both (Rust + live Lean 4) -> PASS (exit 0)
    let vc_out = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        fixture.to_str().unwrap(),
        "--both",
        "--format", "json",
    ]);
    assert_eq!(
        vc_out.status.code(),
        Some(0),
        "verify-cert --source --both must pass\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&vc_out.stdout),
        String::from_utf8_lossy(&vc_out.stderr)
    );
    let vc_j = parse_json(&vc_out);
    assert_eq!(vc_j["ok"], true);
    assert_eq!(vc_j["accepted"], true);
    assert_eq!(vc_j["schema_version"], 3);
    assert_eq!(vc_j["source_matched"], true);
    assert_eq!(vc_j["rust_ok"], true);
    assert_eq!(vc_j["lean_ok"], true);
    assert_eq!(vc_j["agreed"], true);
    assert_eq!(
        vc_j["forbidden_axioms"].as_array().map(|a| a.len()),
        Some(0),
        "expected 0 forbidden axioms, got: {vc_j}"
    );
    for ax in vc_j["axioms"].as_array().expect("axioms array") {
        let s = ax.as_str().unwrap();
        assert!(
            matches!(s, "propext" | "Quot.sound"),
            "unexpected axiom `{s}` in V3 security_theorem"
        );
    }

    // 2. Tampered source -> REJECTED with E_CERT_SOURCE_MISMATCH (core digest mismatch)
    let orig_src = fs::read_to_string(&fixture).unwrap();
    let tampered_src = orig_src.replace(
        "return (G.g ^ r, m * pk ^ r)",
        "return (G.g ^ r, m)",
    );
    assert_ne!(orig_src, tampered_src);
    let tampered_file = write_temp_file(&dir, "tampered_elgamal.oven", &tampered_src);

    let bad_src_out = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        tampered_file.to_str().unwrap(),
        "--format", "json",
    ]);
    assert_ne!(
        bad_src_out.status.code(),
        Some(0),
        "verify-cert MUST reject tampered --source"
    );
    let bad_j = parse_json(&bad_src_out);
    assert_eq!(bad_j["ok"], false);
    assert_eq!(bad_j["accepted"], false);
    assert_eq!(bad_j["source_matched"], false);
    assert_eq!(bad_j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 3. Tampered certificate JSON (altered core_blake3) -> REJECTED
    let mut cert_val: Value =
        serde_json::from_str(&fs::read_to_string(&cert_path).unwrap()).unwrap();
    cert_val["core_blake3"] = Value::String("0".repeat(64));
    let tampered_cert = write_temp_file(
        &dir,
        "tampered_cert.json",
        &serde_json::to_string_pretty(&cert_val).unwrap(),
    );
    let bad_cert_out = run_oven(&["verify-cert", tampered_cert.to_str().unwrap(), "--format", "json"]);
    assert_ne!(bad_cert_out.status.code(), Some(0));
    let bad_cert_j = parse_json(&bad_cert_out);
    assert_eq!(bad_cert_j["ok"], false);
    assert_eq!(bad_cert_j["accepted"], false);
}

#[test]
fn slice1_verify_artifact_v3_awards_gold_certified_and_emit_certs_roundtrip() {
    let dir = make_temp_dir("verify_artifact_v3");
    let _guard = DirGuard(dir.clone());
    let fixture = canonical_elgamal_fixture();
    let certs_dir = dir.join("certs");
    let badge_svg = dir.join("elgamal_v3.badge.svg");

    let out = run_oven(&[
        "verify-artifact",
        fixture.to_str().unwrap(),
        "--certify-both",
        "--emit-certs",
        certs_dir.to_str().unwrap(),
        "--out-badge",
        badge_svg.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify-artifact --certify-both must exit 0\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    assert_eq!(
        j["badge_tier"], "Gold / Certified",
        "V3-certified L3 file must award Gold / Certified, got: {j}"
    );
    assert_eq!(j["verdict"], "Baked");
    assert_eq!(j["cert_backend"], "Dual-Certified (Rust + Lean 4)");
    assert_eq!(j["files"][0]["v3_semantic_certified"], true);

    let svg = fs::read_to_string(&badge_svg).expect("badge svg written");
    assert!(
        svg.contains("L3 Certified"),
        "Gold badge SVG must say L3 Certified:\n{svg}"
    );

    // Offline verify-cert round-trip on the emitted V3 certificate
    let emitted = certs_dir.join("elgamal_ind_cpa_v3.cert.json");
    assert!(emitted.is_file(), "expected {}", emitted.display());
    let vc_out = run_oven(&[
        "verify-cert",
        emitted.to_str().unwrap(),
        "--source",
        fixture.to_str().unwrap(),
        "--format", "json",
    ]);
    assert_eq!(vc_out.status.code(), Some(0));
    let vc_j = parse_json(&vc_out);
    assert_eq!(vc_j["ok"], true);
    assert_eq!(vc_j["schema_version"], 3);
    assert_eq!(vc_j["source_matched"], true);
}

#[test]
fn slice1_mutate_source_kills_all_six_mutants() {
    let fixture = canonical_elgamal_fixture();

    // Plain mode
    let plain_out = run_oven(&[
        "mutate",
        "--source",
        fixture.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let plain_text = String::from_utf8_lossy(&plain_out.stdout);
    assert_eq!(
        plain_out.status.code(),
        Some(0),
        "oven mutate --source must exit 0 (100% kill rate)\nstdout:\n{plain_text}\nstderr:\n{}",
        String::from_utf8_lossy(&plain_out.stderr)
    );
    assert!(
        plain_text.contains("Killed: 6 / 6 (100.0%)"),
        "expected 'Killed: 6 / 6 (100.0%)' in output:\n{plain_text}"
    );
    for id in [
        "SRC-MUT-01",
        "SRC-MUT-02",
        "SRC-MUT-03",
        "SRC-MUT-04",
        "SRC-MUT-05",
        "SRC-MUT-06",
    ] {
        assert!(
            plain_text.contains(id),
            "expected mutant {id} in plain output:\n{plain_text}"
        );
    }

    // JSON mode
    let json_out = run_oven(&[
        "mutate",
        "--source",
        fixture.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(json_out.status.code(), Some(0));
    let j = parse_json(&json_out);
    assert_eq!(j["ok"], true);
    assert_eq!(j["mode"], "source");
    assert_eq!(j["baseline_verdict"], "Proofed");
    assert_eq!(j["total"], 6);
    assert_eq!(j["killed"], 6);
    assert_eq!(j["survived"], 0);
    assert_eq!(j["kill_rate"], 100.0);
    let results = j["results"].as_array().expect("results array");
    assert_eq!(results.len(), 6);
    for r in results {
        assert_eq!(r["killed"], true, "mutant survived: {r}");
        assert_ne!(r["observed_verdict"], "Baked", "mutant baked: {r}");
        assert_ne!(r["observed_verdict"], "Proofed", "mutant proofed: {r}");
    }
}

#[test]
fn slice1_bake_mask_dropped_elgamal_fails_underbaked_with_advantage_curve() {
    let dir = make_temp_dir("mask_drop");
    let _guard = DirGuard(dir.clone());
    let orig_src = fs::read_to_string(canonical_elgamal_fixture()).unwrap();
    let broken_src = orig_src.replace(
        "return (G.g ^ r, m * pk ^ r)",
        "return (G.g ^ r, m)",
    );
    assert_ne!(orig_src, broken_src);
    let broken_file = write_temp_file(&dir, "elgamal_mask_dropped.oven", &broken_src);

    // Plain mode
    let out = run_oven(&[
        "bake",
        broken_file.to_str().unwrap(),
        "--format",
        "plain",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(3),
        "mask-dropped ElGamal MUST exit 3 (Underbaked)\nstdout:\n{stdout}"
    );
    assert!(
        stdout.contains("◔ UNDERBAKED"),
        "expected ◔ UNDERBAKED in output:\n{stdout}"
    );
    assert!(
        !stdout.contains("✓ BAKED"),
        "broken ElGamal MUST NEVER print ✓ BAKED:\n{stdout}"
    );
    assert!(
        !stdout.contains("◌ PROOFED"),
        "broken ElGamal MUST NEVER downgrade to ◌ PROOFED:\n{stdout}"
    );
    assert!(
        stdout.contains("0.500") && stdout.contains("MaskDropDistinguisher"),
        "expected small-instance advantage curve (MaskDropDistinguisher, 0.500) in output:\n{stdout}"
    );

    // JSON mode
    let j_out = run_oven(&[
        "bake",
        broken_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(j_out.status.code(), Some(3));
    let j = parse_json(&j_out);
    assert_eq!(j["ok"], false);
    assert_eq!(j["verdict"], "Underbaked");
    assert_eq!(j["v3_semantic_certified"], false);
    let outcomes = j["v3_outcomes"].as_array().expect("v3_outcomes");
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0]["advantage_curve"]["non_shrinking_attack"], true);
}

#[test]
fn slice1_run_must_fail_script_still_passes_9_of_9_with_zero_baked() {
    let script = repo_root()
        .join("specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh");
    let out = Command::new("bash")
        .current_dir(repo_root())
        .arg(&script)
        .arg(oven_bin())
        .output()
        .expect("run run_must_fail.sh");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "run_must_fail.sh MUST exit 0\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("WRONG"),
        "run_must_fail.sh reported WRONG:\n{stdout}"
    );
    assert!(
        !stdout.contains("✓ BAKED"),
        "run_must_fail.sh reported ✓ BAKED:\n{stdout}"
    );
    let ok_count = stdout
        .lines()
        .filter(|l| l.split_whitespace().nth(1) == Some("ok"))
        .count();
    assert_eq!(
        ok_count, 9,
        "expected 9/9 ok fixtures from run_must_fail.sh, got {ok_count}:\n{stdout}"
    );
}
