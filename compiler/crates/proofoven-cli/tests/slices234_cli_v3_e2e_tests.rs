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

fn fixture_path(name: &str) -> PathBuf {
    repo_root().join("tests/phase11_slices234").join(name)
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_slices234_e2e_{}_{}_{}",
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

struct SliceFixtureSpec {
    file: &'static str,
    expected_kind: &'static str,
    digest_field: &'static str,
    tamper_from: &'static str,
    tamper_to: &'static str,
}

const SLICE234_FIXTURES: &[SliceFixtureSpec] = &[
    SliceFixtureSpec {
        file: "prf_mac_euf_cma_v3.oven",
        expected_kind: "euf_cma",
        digest_field: "core_blake3",
        tamper_from: "return F(k, m)",
        tamper_to: "return 0",
    },
    SliceFixtureSpec {
        file: "otp_f_smt_sim_v3.oven",
        expected_kind: "simulation",
        digest_field: "sim_blake3",
        tamper_from: "(msg + pad) % 257",
        tamper_to: "msg",
    },
    SliceFixtureSpec {
        file: "shamir_2of3_sim_v3.oven",
        expected_kind: "simulation",
        digest_field: "sim_blake3",
        tamper_from: "(secret + r * 2) % 17",
        tamper_to: "secret",
    },
    SliceFixtureSpec {
        file: "hybrid_pke_kem_dem_v3.oven",
        expected_kind: "hybrid_kem_dem",
        digest_field: "core_blake3",
        tamper_from: "D.encrypt(ss, m)",
        tamper_to: "D.encrypt(0, m)",
    },
];

fn assert_axioms_clean(axioms: &Value) {
    let arr = axioms.as_array().expect("axioms must be JSON array");
    for ax in arr {
        let s = ax.as_str().expect("axiom string");
        assert!(
            matches!(s, "propext" | "Quot.sound"),
            "unexpected forbidden axiom `{s}` in V3 security theorem"
        );
    }
}

fn run_full_e2e_pipeline_for_fixture(spec: &SliceFixtureSpec) {
    let tag = spec.file.trim_end_matches(".oven");
    let dir = make_temp_dir(tag);
    let _guard = DirGuard(dir.clone());
    let fixture = fixture_path(spec.file);
    assert!(
        fixture.is_file(),
        "canonical fixture missing: {}",
        fixture.display()
    );

    // 1. `oven bake <file> --certify-both --emit-cert <tmp.cert.json> --format json`
    let cert_path = dir.join(format!("{tag}.cert.json"));
    let t0 = Instant::now();
    let bake_out = run_oven(&[
        "bake",
        fixture.to_str().unwrap(),
        "--certify-both",
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    let bake_ms = t0.elapsed().as_millis();
    assert_eq!(
        bake_out.status.code(),
        Some(0),
        "[{}] oven bake --certify-both must exit 0\nstdout:\n{}\nstderr:\n{}",
        spec.file,
        String::from_utf8_lossy(&bake_out.stdout),
        String::from_utf8_lossy(&bake_out.stderr)
    );
    assert!(
        bake_ms < 5_000,
        "[{}] oven bake --certify-both must finish in < 5000 ms, took {bake_ms} ms",
        spec.file
    );

    let bake_j = parse_json(&bake_out);
    assert_eq!(bake_j["ok"], true, "[{}] bake ok", spec.file);
    assert_eq!(bake_j["verdict"], "Baked", "[{}] bake verdict", spec.file);
    assert_eq!(
        bake_j["v3_semantic_certified"], true,
        "[{}] v3_semantic_certified",
        spec.file
    );
    assert_eq!(
        bake_j["cert_schema_version"], 3,
        "[{}] cert_schema_version",
        spec.file
    );
    assert_eq!(
        bake_j["lean_cert"]["verified"], true,
        "[{}] lean_cert.verified",
        spec.file
    );
    assert_eq!(
        bake_j["lean_cert"]["axiom_audit_clean"], true,
        "[{}] lean_cert.axiom_audit_clean",
        spec.file
    );
    assert_axioms_clean(&bake_j["lean_cert"]["axioms_used"]);

    assert!(
        cert_path.is_file(),
        "[{}] emitted cert file must exist",
        spec.file
    );
    let cert_json: Value =
        serde_json::from_str(&fs::read_to_string(&cert_path).unwrap()).expect("valid cert JSON");
    assert_eq!(cert_json["schema_version"], 3);
    assert_eq!(cert_json["kind"], spec.expected_kind);
    let cert_digest = cert_json[spec.digest_field]
        .as_str()
        .expect("certificate digest string");
    assert_eq!(cert_digest.len(), 64);

    // 2. `oven verify-cert <tmp.cert.json> --source <file> --both --format json`
    let vc_out = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        fixture.to_str().unwrap(),
        "--both",
        "--format",
        "json",
    ]);
    assert_eq!(
        vc_out.status.code(),
        Some(0),
        "[{}] verify-cert --source --both must exit 0\nstdout:\n{}\nstderr:\n{}",
        spec.file,
        String::from_utf8_lossy(&vc_out.stdout),
        String::from_utf8_lossy(&vc_out.stderr)
    );
    let vc_j = parse_json(&vc_out);
    assert_eq!(vc_j["ok"], true, "[{}] verify-cert ok", spec.file);
    assert_eq!(vc_j["accepted"], true, "[{}] verify-cert accepted", spec.file);
    assert_eq!(vc_j["schema_version"], 3);
    assert_eq!(vc_j["kind"], spec.expected_kind);
    assert_eq!(vc_j["source_matched"], true);
    assert_eq!(vc_j["rust_ok"], true);
    assert_eq!(vc_j["lean_ok"], true);
    assert_eq!(vc_j["agreed"], true);
    assert_eq!(vc_j["core_blake3"], cert_digest);
    assert_eq!(
        vc_j["forbidden_axioms"].as_array().map(|a| a.len()),
        Some(0),
        "[{}] expected 0 forbidden axioms: {vc_j}",
        spec.file
    );
    assert_axioms_clean(&vc_j["axioms"]);

    // 3a. Tamper copied source file -> verify-cert MUST reject with exit 3 & E_CERT_SOURCE_MISMATCH
    let orig_src = fs::read_to_string(&fixture).unwrap();
    let tampered_src = orig_src.replacen(spec.tamper_from, spec.tamper_to, 1);
    assert_ne!(
        orig_src, tampered_src,
        "[{}] tamper pattern `{}` did not match",
        spec.file, spec.tamper_from
    );
    let tampered_file = write_temp_file(&dir, &format!("tampered_{}", spec.file), &tampered_src);

    let bad_src_out = run_oven(&[
        "verify-cert",
        cert_path.to_str().unwrap(),
        "--source",
        tampered_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        bad_src_out.status.code(),
        Some(3),
        "[{}] verify-cert MUST exit 3 on tampered source\nstdout:\n{}\nstderr:\n{}",
        spec.file,
        String::from_utf8_lossy(&bad_src_out.stdout),
        String::from_utf8_lossy(&bad_src_out.stderr)
    );
    let bad_src_j = parse_json(&bad_src_out);
    assert_eq!(bad_src_j["ok"], false);
    assert_eq!(bad_src_j["accepted"], false);
    assert_eq!(bad_src_j["source_matched"], false);
    assert_eq!(bad_src_j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");

    // 3b. Tamper 1 byte in certificate digest -> verify-cert MUST reject with exit 3
    let mut tampered_cert_val = cert_json.clone();
    tampered_cert_val[spec.digest_field] = Value::String("0".repeat(64));
    let tampered_cert_path = write_temp_file(
        &dir,
        &format!("tampered_{tag}.cert.json"),
        &serde_json::to_string_pretty(&tampered_cert_val).unwrap(),
    );
    let bad_cert_out = run_oven(&[
        "verify-cert",
        tampered_cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        bad_cert_out.status.code(),
        Some(3),
        "[{}] verify-cert MUST exit 3 on tampered digest",
        spec.file
    );
    let bad_cert_j = parse_json(&bad_cert_out);
    assert_eq!(bad_cert_j["ok"], false);
    assert_eq!(bad_cert_j["accepted"], false);

    // 4a. `oven verify-artifact <file> --certify-both --format json` -> exit 0, Gold / Certified
    let va_out = run_oven(&[
        "verify-artifact",
        fixture.to_str().unwrap(),
        "--certify-both",
        "--format",
        "json",
    ]);
    assert_eq!(
        va_out.status.code(),
        Some(0),
        "[{}] verify-artifact --certify-both must exit 0\nstdout:\n{}\nstderr:\n{}",
        spec.file,
        String::from_utf8_lossy(&va_out.stdout),
        String::from_utf8_lossy(&va_out.stderr)
    );
    let va_j = parse_json(&va_out);
    assert_eq!(va_j["ok"], true);
    assert_eq!(va_j["badge_tier"], "Gold / Certified");
    assert_eq!(va_j["verdict"], "Baked");
    assert_eq!(va_j["v3_semantic_certified"], true);
    assert_eq!(va_j["cert_backend"], "Dual-Certified (Rust + Lean 4)");

    // 4b. `oven verify-artifact <tampered_file> --format json` -> Failed (non-zero)
    let va_bad = run_oven(&[
        "verify-artifact",
        tampered_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(
        va_bad.status.code(),
        Some(0),
        "[{}] verify-artifact MUST fail on tampered file",
        spec.file
    );
    let va_bad_j = parse_json(&va_bad);
    assert_eq!(va_bad_j["ok"], false);
    assert_eq!(va_bad_j["badge_tier"], "Failed");

    // 5. `oven mutate --source <file> --format json` -> exit 0, total >= 4, 100% kill rate
    let mut_out = run_oven(&[
        "mutate",
        "--source",
        fixture.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        mut_out.status.code(),
        Some(0),
        "[{}] oven mutate --source must exit 0 (100% kill rate)\nstdout:\n{}\nstderr:\n{}",
        spec.file,
        String::from_utf8_lossy(&mut_out.stdout),
        String::from_utf8_lossy(&mut_out.stderr)
    );
    let mut_j = parse_json(&mut_out);
    assert_eq!(mut_j["ok"], true, "[{}] mutate ok", spec.file);
    assert_eq!(mut_j["mode"], "source");
    assert_eq!(mut_j["baseline_verdict"], "Proofed");
    let total = mut_j["total"].as_u64().expect("total");
    let killed = mut_j["killed"].as_u64().expect("killed");
    let survived = mut_j["survived"].as_u64().expect("survived");
    assert!(
        total >= 4,
        "[{}] expected >= 4 source mutants, got {total}: {mut_j}",
        spec.file
    );
    assert_eq!(
        killed, total,
        "[{}] expected 100% kill rate ({killed}/{total}): {mut_j}",
        spec.file
    );
    assert_eq!(survived, 0);

    eprintln!(
        "[slices234_e2e:{}] bake_ms={}ms | kind={} | digest={} | mutants={}/{} (100%)",
        spec.file,
        bake_ms,
        spec.expected_kind,
        &cert_digest[..12],
        killed,
        total
    );
}

#[test]
fn slice2_prf_mac_euf_cma_v3_cli_e2e() {
    run_full_e2e_pipeline_for_fixture(&SLICE234_FIXTURES[0]);
}

#[test]
fn slice3a_otp_f_smt_sim_v3_cli_e2e() {
    run_full_e2e_pipeline_for_fixture(&SLICE234_FIXTURES[1]);
}

#[test]
fn slice3b_shamir_2of3_sim_v3_cli_e2e() {
    run_full_e2e_pipeline_for_fixture(&SLICE234_FIXTURES[2]);
}

#[test]
fn slice4_hybrid_pke_kem_dem_v3_cli_e2e() {
    run_full_e2e_pipeline_for_fixture(&SLICE234_FIXTURES[3]);
}

#[test]
fn slices234_bake_plain_output_no_lean_keeps_rust_check_and_no_certify_downgrades() {
    for spec in SLICE234_FIXTURES {
        let fixture = fixture_path(spec.file);
        // Plain output without `--certify-both` / `--certify-lean` runs the Rust V3 pre-filter
        // only and therefore downgrades to `◌ PROOFED` (Spec 17 minimal-TCB contract: `✓ BAKED`
        // requires live Lean 4 verification).
        let plain_out = run_oven(&["bake", fixture.to_str().unwrap(), "--format", "plain"]);
        let plain_stdout = String::from_utf8_lossy(&plain_out.stdout);
        assert_eq!(
            plain_out.status.code(),
            Some(0),
            "[{}] plain bake must exit 0\nstdout:\n{plain_stdout}\nstderr:\n{}",
            spec.file,
            String::from_utf8_lossy(&plain_out.stderr)
        );
        assert!(
            plain_stdout.contains("◌ PROOFED"),
            "[{}] expected ◌ PROOFED in plain output without live Lean 4:\n{plain_stdout}",
            spec.file
        );

        // `--no-lean` skips ONLY Lean: the pure-Rust V3 pre-filter still runs and
        // returns `Proofed` (`v3_semantic_certified: true`, `certification_backend: "Uncertified"`).
        let no_lean_out = run_oven(&[
            "bake",
            fixture.to_str().unwrap(),
            "--no-lean",
            "--format",
            "json",
        ]);
        assert_eq!(
            no_lean_out.status.code(),
            Some(0),
            "[{}] --no-lean must still pass the Rust V3 pre-filter:\nstdout:\n{}\nstderr:\n{}",
            spec.file,
            String::from_utf8_lossy(&no_lean_out.stdout),
            String::from_utf8_lossy(&no_lean_out.stderr)
        );
        let nl_j = parse_json(&no_lean_out);
        assert_eq!(
            nl_j["verdict"], "Proofed",
            "[{}] --no-lean must downgrade to Proofed without live Lean 4, got: {nl_j}",
            spec.file
        );
        assert_eq!(nl_j["certification_backend"], "Uncertified", "[{}]", spec.file);
        assert!(
            nl_j["uncertified_reason"]
                .as_str()
                .is_some_and(|s| s.contains("live Lean 4")),
            "[{}] expected uncertified_reason mentioning live Lean 4, got: {nl_j}",
            spec.file
        );
        assert_eq!(nl_j["v3_semantic_certified"], true, "[{}]", spec.file);
        assert!(nl_j["lean_cert"].is_null(), "[{}] --no-lean must not invoke Lean", spec.file);

        // S17-A-06: `--no-certify` skips Stage 4 entirely; V3-deferred hops cannot be certified
        // as `◌ PROOFED` without V3 certification and must downgrade to `Underbaked`.
        let no_cert_out = run_oven(&[
            "bake",
            fixture.to_str().unwrap(),
            "--no-certify",
            "--format",
            "json",
        ]);
        let nc_j = parse_json(&no_cert_out);
        assert_eq!(
            nc_j["verdict"], "Underbaked",
            "[{}] --no-certify must downgrade V3-deferred theorem to Underbaked (S17-A-06), got: {nc_j}",
            spec.file
        );
        assert_eq!(nc_j["v3_semantic_certified"], false, "[{}]", spec.file);
        assert_eq!(nc_j["certification_backend"], "Uncertified", "[{}]", spec.file);
        assert!(
            nc_j["uncertified_reason"]
                .as_str()
                .is_some_and(|r| r.contains("--no-certify"))
                || nc_j["diagnostics"].as_array().is_some_and(|ds| {
                    ds.iter().any(|d| {
                        d["code"] == "E_PROVER_UNCHECKED_TACTIC"
                            && d["message"].as_str().is_some_and(|m| m.contains("--no-certify"))
                    })
                }),
            "[{}] expected --no-certify reason: {nc_j}",
            spec.file
        );
    }
}

#[test]
fn slices234_run_must_fail_script_9_of_9_ok() {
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
    let ok_lines = stdout
        .lines()
        .filter(|l| l.contains(" ok "))
        .count();
    assert_eq!(
        ok_lines, 9,
        "expected 9/9 ok in run_must_fail.sh, got {ok_lines}:\n{stdout}"
    );
}
