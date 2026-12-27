use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn run_oven(args: &[&str]) -> std::process::Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

fn write_temp_oven(tag: &str, content: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("proofoven_phase3b_cli_tests");
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join(format!("{tag}_{}.oven", std::process::id()));
    fs::write(&path, content).expect("write temp .oven file");
    path
}

#[test]
fn attack_pillar_zk_catches_under_constrained_vs_clean_zk_tx() {
    let leaky = write_temp_oven(
        "leaky_zk",
        r#"
zk_tx LeakyTransfer(root: Field, nullifier: Field, recipient: Field)
  private: (sk: Field, amount: Field, unused_salt: Field)
  require:
    nullifier == Poseidon2(sk, amount + 1)
"#,
    );
    let out_leaky = run_oven(&[
        "attack",
        leaky.to_str().unwrap(),
        "--pillar",
        "zk",
        "--format",
        "json",
    ]);
    let stdout_leaky = String::from_utf8_lossy(&out_leaky.stdout);
    assert!(
        !out_leaky.status.success(),
        "under-constrained zk_tx should fail audit; stdout={stdout_leaky}"
    );
    let json_leaky: Value = serde_json::from_str(&stdout_leaky)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout_leaky}"));
    let findings = json_leaky["plugin_audit"]["findings"]
        .as_array()
        .expect("plugin_audit.findings array");
    assert!(
        findings
            .iter()
            .any(|f| f["code"] == "E_ZK_UNCONSTRAINED_WITNESS"),
        "expected E_ZK_UNCONSTRAINED_WITNESS in findings: {findings:?}"
    );
    assert!(
        json_leaky["plugin_audit"]["epistemic_horizon"]["verdict_label"]
            .as_str()
            .is_some()
    );

    let clean = write_temp_oven(
        "clean_zk",
        r#"
zk_tx SafeShieldedTransfer(root: Field, nullifier: Field, new_commit: Field, recipient: Field)
  private: (sk: Field, amount: Field, path: MerklePath)
  require:
    merkle_verify(root, commit(sk, amount), path)
    nullifier == Poseidon2(sk, amount)
    new_commit == commit(amount - 1, recipient)
    0 <= amount
    amount < 1000000
"#,
    );
    let out_clean = run_oven(&[
        "attack",
        clean.to_str().unwrap(),
        "--pillar",
        "zk",
        "--format",
        "json",
    ]);
    let stdout_clean = String::from_utf8_lossy(&out_clean.stdout);
    assert!(
        out_clean.status.success(),
        "clean zk_tx should pass audit; stderr={}\nstdout={stdout_clean}",
        String::from_utf8_lossy(&out_clean.stderr)
    );
    let json_clean: Value = serde_json::from_str(&stdout_clean)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout_clean}"));
    let clean_findings = json_clean["plugin_audit"]["findings"]
        .as_array()
        .expect("plugin_audit.findings array");
    assert!(
        clean_findings.is_empty(),
        "expected 0 findings on clean zk_tx, got: {clean_findings:?}"
    );
}

#[test]
fn attack_pillar_ros_catches_concurrent_schnorr_ros() {
    let ros_file = write_temp_oven(
        "concurrent_schnorr_ros",
        r#"
@max_concurrency(256)
protocol ConcurrentSchnorrID:
  threat concurrent_ros
  P: r <-$ Z_q
     A = g^r
  P -> V: A
  V: c <-$ Z_q
  V -> P: c
  P: z = r + c * sk
  P -> V: z
  V: verify g^z == A * pk^c else abort("bad_schnorr")
"#,
    );
    let out = run_oven(&[
        "attack",
        ros_file.to_str().unwrap(),
        "--pillar",
        "ros",
        "--format",
        "json",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success(),
        "concurrent Schnorr ROS should be caught; stdout={stdout}"
    );
    let json: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout}"));
    let findings = json["plugin_audit"]["findings"]
        .as_array()
        .expect("plugin_audit.findings array");
    assert!(
        findings
            .iter()
            .any(|f| f["code"] == "E_PROTO_CONCURRENT_ROS"),
        "expected E_PROTO_CONCURRENT_ROS, got: {findings:?}"
    );
}

#[test]
fn attack_plugin_runs_user_defined_oven_detector() {
    let plugin_file = write_temp_oven(
        "custom_oven_detector",
        r#"
secparam lambda = 80

protocol NoVerifyProto:
  state: x = 0
  P -> V: x

detector WeakSecParamCheck on ProtoIR:
  code = "E_POLICY_WEAK_SECPARAM"
  severity = "error"
  min_secparam = 128
  require_verify = true
  repair_hint = "Use >= 128-bit security parameter and add verify checks."
"#,
    );
    let out = run_oven(&[
        "attack",
        plugin_file.to_str().unwrap(),
        "--plugin",
        "WeakSecParamCheck",
        "--format",
        "json",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success(),
        "custom detector should emit findings; stdout={stdout}"
    );
    let json: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout}"));
    let executed = json["plugin_audit"]["executed_strategies"]
        .as_array()
        .expect("executed_strategies array");
    assert_eq!(executed.len(), 1);
    assert_eq!(executed[0], "WeakSecParamCheck");
    let findings = json["plugin_audit"]["findings"]
        .as_array()
        .expect("plugin_audit.findings array");
    assert!(
        findings
            .iter()
            .any(|f| f["code"] == "E_POLICY_WEAK_SECPARAM"),
        "expected E_POLICY_WEAK_SECPARAM, got: {findings:?}"
    );
}

#[test]
fn attack_pillar_bv_passes_pure_rust_solver_qfbv_and_lrat() {
    let out = run_oven(&["attack", "--pillar", "bv", "--format", "json"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "BV self-check should succeed; stderr={}\nstdout={stdout}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout}"));
    let bv = &json["bv_audit"];
    assert_eq!(bv["unsat_verified"], true);
    assert_eq!(bv["sat_verified"], true);
    assert!(
        bv["lrat_steps"].as_u64().unwrap_or(0) > 0,
        "expected positive LRAT step count, got: {bv}"
    );
    let x = bv["sat_model_x"].as_u64().expect("sat_model_x");
    let y = bv["sat_model_y"].as_u64().expect("sat_model_y");
    assert_eq!((x.wrapping_add(y)) & 0xff, 42);
    assert_eq!((x ^ y) & 0xff, 20);
}

#[test]
fn bake_synthesize_sim_for_ipsica_benchmark() {
    let out = run_oven(&[
        "bake",
        "benchmarks/i-psi-ca/ipsica_e.oven",
        "--synthesize-sim",
        "--no-lean",
        "--format",
        "json",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "oven bake --synthesize-sim failed; stderr={}\nstdout={stdout}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout}"));
    let sims = json["synthesized_simulators"]
        .as_array()
        .expect("synthesized_simulators array");
    assert!(
        !sims.is_empty(),
        "expected at least one synthesized simulator for ipsica_e.oven"
    );
    let first = &sims[0];
    assert_eq!(first["synthesized"], true);
    let code = first["oven_code"].as_str().expect("oven_code string");
    assert!(
        code.contains("simulator "),
        "expected synthesized `.oven` simulator code, got:\n{code}"
    );
    assert!(json["infoflow"].is_object(), "expected infoflow pre-pass report");
}

#[test]
fn workers_status_json_reports_engines_toolchains_and_packs() {
    let out = run_oven(&["workers", "status", "--format", "json"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "oven workers status failed; stderr={}\nstdout={stdout}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout}"));
    assert_eq!(json["ok"], true);
    assert_eq!(json["action"], "status");

    let engines = json["in_process_engines"]
        .as_array()
        .expect("in_process_engines array");
    for expected in [
        "proofoven-solver",
        "proofoven-estimators",
        "proofoven-lattice",
        "egg",
    ] {
        assert!(
            engines.iter().any(|e| e["name"] == expected && e["status"] == "active"),
            "missing active in-process engine `{expected}` in {engines:?}"
        );
    }

    let toolchains = json["external_toolchains"]
        .as_array()
        .expect("external_toolchains array");
    for expected in ["lean", "z3", "tectonic"] {
        assert!(
            toolchains.iter().any(|t| t["name"] == expected),
            "missing external toolchain `{expected}` in {toolchains:?}"
        );
    }

    let packs = json["tier2_packs"].as_array().expect("tier2_packs array");
    for expected in [
        "@pack/smt",
        "@pack/verify-rust",
        "@pack/groebner",
        "@pack/sieving",
        "@pack/lean",
    ] {
        assert!(
            packs.iter().any(|p| p["name"] == expected),
            "missing Tier 2 pack `{expected}` in {packs:?}"
        );
    }
}
