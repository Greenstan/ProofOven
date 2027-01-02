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

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir()
        .join("proofoven_phase3_5_targeted_cli_tests")
        .join(format!("{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_file(dir: &std::path::Path, name: &str, content: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, content).expect("write temp file");
    path
}

fn parse_json(out: &std::process::Output, label: &str) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("{label}: invalid JSON: {e}\n{stdout}"))
}

fn weak_rsa_target_json() -> String {
    // N = 1000003 * 1500007, phi = (p-1)(q-1), d = 5, e = d^-1 mod phi.
    let target = serde_json::json!({
        "kind": "rsa_key",
        "label": "weak_wiener",
        "n": "0x15d3fa711f5",
        "e": "0x8bb3005e85",
        "p": "0xf4243",
        "q": "0x16e367"
    });
    target.to_string()
}

fn strong_rsa_target_json() -> String {
    // 2048-bit odd modulus with no supplied private material; outside trial
    // division / Fermat / Wiener / Coppersmith-without-hint budget.
    let n = (num_bigint::BigInt::from(1u8) << 2047usize)
        + num_bigint::BigInt::from(12345u32);
    let target = serde_json::json!({
        "kind": "rsa_key",
        "label": "strong_dummy",
        "n": format!("0x{:x}", n | num_bigint::BigInt::from(1u32)),
        "e": "0x10001"
    });
    target.to_string()
}

#[test]
fn attack_target_json_breaks_weak_rsa_and_reports_horizon_for_strong() {
    let dir = temp_dir("rsa_json");
    let weak = write_file(&dir, "weak.json", &weak_rsa_target_json());
    let out = run_oven(&["attack", weak.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "weak attack");
    assert_eq!(json["target_source_kind"], "target_json");
    let report = &json["concrete_audit"];
    assert_eq!(report["verdict"], "Burnt");
    assert_eq!(report["horizon"]["verdict_label"], "ATTACK FOUND & RE-EXECUTED WITHIN MODEL");
    let witnesses = report["witnesses"].as_array().expect("witnesses");
    assert!(witnesses.iter().any(|w| {
        w["attack_id"] == "BRK-RSA-WIENER" && w["reexecuted_verified"] == true
    }));

    let strong = write_file(&dir, "strong.json", &strong_rsa_target_json());
    let out = run_oven(&["attack", strong.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(0), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "strong attack");
    let report = &json["concrete_audit"];
    // FAM-31 / Opus:RT-4-6: 2048-bit public RSA exceeds the 256-bit deterministic factoring cap.
    assert_eq!(report["verdict"], "Underbaked");
    assert_eq!(report["horizon"]["verdict_label"], "INCONCLUSIVE (CHECKS SKIPPED)");
    assert_eq!(report["witnesses"].as_array().unwrap().len(), 0);

    // Plain output must carry the bounded inconclusive label and never claim security.
    let out = run_oven(&["attack", strong.to_str().unwrap(), "--format", "plain"]);
    assert_eq!(out.status.code(), Some(0));
    let plain = String::from_utf8_lossy(&out.stdout);
    assert!(plain.contains("INCONCLUSIVE (CHECKS SKIPPED)"), "plain={plain}");
    assert!(!plain.to_ascii_lowercase().contains("is secure"), "plain={plain}");
}

#[test]
fn attack_sarif_and_crt_inconsistency_witness() {
    let dir = temp_dir("crt_sarif");
    let bad_crt = serde_json::json!({
        "kind": "rsa_key",
        "label": "bad_crt",
        "n": "0x9c6d0d5b", // 10007 * 10009 = 100160063 = 0x5f87383f; intentionally mismatched below too
        "e": "0x10001",
        "p": "0x2717",
        "q": "0x2719",
        "d": "0x3039"
    });
    // Use an actual n = p*q so the CRT witness is exercised, with bogus d.
    let p: u64 = 10007;
    let q: u64 = 10009;
    let mut bad_crt = bad_crt;
    bad_crt["n"] = Value::String(format!("0x{:x}", p * q));
    let path = write_file(&dir, "bad_crt.json", &bad_crt.to_string());

    let out = run_oven(&["attack", path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "crt attack");
    let witnesses = json["concrete_audit"]["witnesses"].as_array().expect("witnesses");
    assert!(witnesses.iter().any(|w| w["attack_id"] == "BRK-RSA-CRT" && w["reexecuted_verified"] == true));

    let weak = write_file(&dir, "weak.json", &weak_rsa_target_json());
    let out = run_oven(&["attack", weak.to_str().unwrap(), "--format", "sarif"]);
    assert_eq!(out.status.code(), Some(5));
    let sarif = parse_json(&out, "sarif");
    let results = sarif["runs"][0]["results"].as_array().expect("sarif results");
    assert!(results.iter().any(|r| r["ruleId"] == "BRK-RSA-WIENER"));
}

#[test]
fn attack_oven_target_selector_scenario_and_auto_target_json() {
    let dir = temp_dir("oven_selector");
    let oven = write_file(
        &dir,
        "keys.oven",
        r#"level L1

rsa_target = { kind: "rsa_key", n: 0x15d3fa711f5, e: 0x8bb3005e85 }

protocol LeakProto:
  round 1:
    P: sig = { r: 555555551, s: 1059713535, z: 11111111 }
       log("sig", sig)
       output sig

scenario "leak" for LeakProto [seed = 0x1234]:
  parties: P honest
  step round 1
  expect: no_abort
"#,
    );
    let out = run_oven(&["attack", oven.to_str().unwrap(), "--target", "rsa_target", "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "oven target");
    assert_eq!(json["target_source_kind"], "oven_selector");
    assert_eq!(json["concrete_audit"]["targets"][0]["target_kind"], "rsa_key");
    assert_eq!(json["concrete_audit"]["targets"][0]["target_name"], "rsa_target");

    let out = run_oven(&[
        "attack",
        oven.to_str().unwrap(),
        "--target",
        "leak",
        "--param",
        "curve_order_q=2147483659",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(4), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "oven scenario small order");
    assert_eq!(json["concrete_audit"]["targets"][0]["target_kind"], "ecdsa_hnp");
    assert!(
        json["concrete_audit"]["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "W_KEY_EC_SMALL")),
        "expected W_KEY_EC_SMALL for 32-bit curve order: {json}"
    );

    let out = run_oven(&[
        "attack",
        oven.to_str().unwrap(),
        "--target",
        "leak",
        "--param",
        "curve_order_q=115792089210356248762697446949407573529996955224135760342422259061068512044369",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(0), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "oven scenario p256 order");
    assert_eq!(json["concrete_audit"]["targets"][0]["target_kind"], "ecdsa_hnp");

    // Auto-detect `target.json` next to the `.oven` file.
    write_file(&dir, "target.json", &weak_rsa_target_json());
    let out = run_oven(&["attack", oven.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "auto target.json");
    assert_eq!(json["target_source_kind"], "target_json");
    assert_eq!(json["concrete_audit"]["targets"][0]["target_name"], "weak_wiener");
}

#[test]
fn attack_from_trace_v2_and_legacy_v1_extracts_ecdsa_reuse() {
    let dir = temp_dir("trace");
    let trace_v2 = write_file(
        &dir,
        "reuse.oventrace.jsonl",
        concat!(
            "{\"record\":\"meta\",\"version\":2,\"file\":\"reuse.oven\",\"seed\":\"0x1\",\"events\":2,\"party_views\":0}\n",
            "{\"record\":\"event\",\"version\":2,\"step\":0,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"sig_a {r: 555555551, s: 1059713535, z: 11111111}\"}\n",
            "{\"record\":\"event\",\"version\":2,\"step\":1,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"sig_b {r: 555555551, s: 749510159, z: 22222222}\"}\n"
        ),
    );
    let out = run_oven(&[
        "attack",
        "--from-trace",
        trace_v2.to_str().unwrap(),
        "--param",
        "curve_order_q=2147483659",
        "--format",
        "json",
    ]);
    // Unknown 32-bit curve without public_key refuses unverified KeyRecovery (anti-FP hardening).
    assert_eq!(out.status.code(), Some(4), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "trace v2");
    assert_eq!(json["target_source_kind"], "trace");
    assert_eq!(json["trace_meta"]["version"], 2);
    let diags = json["concrete_audit"]["diagnostics"].as_array().expect("diagnostics");
    assert!(diags.iter().any(|d| d["code"] == "W_KEY_EC_UNVERIFIED"));
    assert!(diags.iter().any(|d| d["code"] == "W_KEY_EC_SMALL"));
    assert!(json["concrete_audit"]["witnesses"].as_array().expect("witnesses").is_empty());

    // Legacy v1 raw TraceEvent lines remain readable.
    let trace_v1 = write_file(
        &dir,
        "legacy.jsonl",
        concat!(
            "{\"step\":0,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"sig_a {r: 555555551, s: 1059713535, z: 11111111}\"}\n",
            "{\"step\":1,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"sig_b {r: 555555551, s: 749510159, z: 22222222}\"}\n"
        ),
    );
    let out = run_oven(&[
        "attack",
        "--from-trace",
        trace_v1.to_str().unwrap(),
        "--param",
        "curve_order_q=2147483659",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(4), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "trace v1");
    let diags = json["concrete_audit"]["diagnostics"].as_array().expect("diagnostics");
    assert!(diags.iter().any(|d| d["code"] == "W_KEY_EC_UNVERIFIED"));
    assert!(diags.iter().any(|d| d["code"] == "W_KEY_EC_SMALL"));
}

#[test]
fn attack_select_key_deterministic_and_policy_wording() {
    let dir = temp_dir("select_key");
    let weak: Value = serde_json::from_str(&weak_rsa_target_json()).unwrap();
    let strong: Value = serde_json::from_str(&strong_rsa_target_json()).unwrap();
    let doc = serde_json::json!({
        "candidates": [
            { "id": "weak", "target": weak },
            { "id": "strong", "target": strong }
        ]
    });
    let path = write_file(&dir, "candidates.json", &doc.to_string());
    let out = run_oven(&[
        "attack",
        path.to_str().unwrap(),
        "--select-key",
        "--format",
        "json",
    ]);
    // The candidate pool contains a verified break, so the audit exits 5 even
    // though the strongest eligible key is deterministically selected.
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "selection");
    let sel = &json["concrete_audit"]["selection"];
    assert_eq!(sel["selected"], "strong");
    assert_eq!(sel["selected_target_kind"], "RSA");
    assert_eq!(sel["eligible"], serde_json::json!(["strong"]));
    let rejected = sel["rejected"].as_array().expect("rejected");
    assert!(rejected.iter().any(|r| r["id"] == "weak"));
    let rationale = sel["rationale"].as_str().unwrap_or("");
    assert!(rationale.contains("Accepted within policy and model only"), "{rationale}");
    assert!(!rationale.to_ascii_lowercase().contains("is secure"), "{rationale}");

    // Selecting from strong-only candidates succeeds with exit 0.
    let strong_only = serde_json::json!({
        "candidates": [{ "id": "strong_only", "target": strong }]
    });
    let path = write_file(&dir, "strong_only.json", &strong_only.to_string());
    let out = run_oven(&[
        "attack",
        path.to_str().unwrap(),
        "--select-key",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(0), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "strong selection");
    assert_eq!(json["concrete_audit"]["selection"]["selected"], "strong_only");
}

#[test]
fn attack_param_overrides_are_strict() {
    let dir = temp_dir("params");
    // DLP with g=2,h=2^13 mod 1019; default policy searches small order.
    let target = serde_json::json!({
        "kind": "discrete_log",
        "label": "dlp",
        "g": "2",
        "h": "0x1e1b", // 2^13 mod 1019 = 8192 mod 1019 = 40 = 0x28; replaced below
        "p": "1019",
        "order_bound": 1019
    });
    let mut target = target;
    let h = num_bigint::BigInt::from(2u8).modpow(
        &num_bigint::BigInt::from(13u8),
        &num_bigint::BigInt::from(1019u32),
    );
    target["h"] = Value::String(format!("0x{:x}", h));
    let path = write_file(&dir, "dlp.json", &target.to_string());
    let out = run_oven(&["attack", path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "dlp");
    assert!(json["concrete_audit"]["witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .any(|w| w["attack_id"] == "BRK-DLP-SMALL" && w["reexecuted_verified"] == true));

    let out = run_oven(&[
        "attack",
        path.to_str().unwrap(),
        "--param",
        "not_a_key=1",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(1));
    let json = parse_json(&out, "bad param");
    assert!(json["error"].as_str().unwrap_or("").contains("unknown --param"));

    let out = run_oven(&["attack", path.to_str().unwrap(), "--param", "badformat", "--format", "json"]);
    assert_eq!(out.status.code(), Some(1));
}

#[test]
fn attack_trace_nested_sample_maps_are_extracted() {
    let dir = temp_dir("trace_nested");
    let trace = write_file(
        &dir,
        "nested.oventrace.jsonl",
        concat!(
            "{\"record\":\"meta\",\"version\":2,\"file\":\"nested.oven\",\"seed\":\"0x1\",\"events\":1,\"party_views\":0}\n",
            "{\"record\":\"event\",\"version\":2,\"step\":0,\"round\":1,\"party\":\"P\",\"kind\":\"log\",\"detail\":\"bundle {outer: {curve_order_q: 2147483659, samples: [{r: 555555551, s: 1059713535, z: 11111111}, {r: 555555551, s: 749510159, z: 22222222}]}}\"}\n"
        ),
    );
    let out = run_oven(&[
        "attack",
        "--from-trace",
        trace.to_str().unwrap(),
        "--param",
        "curve_order_q=2147483659",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(4), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "nested trace");
    let diags = json["concrete_audit"]["diagnostics"].as_array().expect("diagnostics");
    assert!(diags.iter().any(|d| d["code"] == "W_KEY_EC_UNVERIFIED"));
    assert!(diags.iter().any(|d| d["code"] == "W_KEY_EC_SMALL"));
    assert!(json["concrete_audit"]["witnesses"].as_array().expect("witnesses").is_empty());
}

#[test]
fn attack_trace_rsa_crt_fields_and_partial_hint_are_extracted() {
    use num_bigint::BigInt;
    let dir = temp_dir("trace_rsa_crt");
    let p = BigInt::parse_bytes(b"40000000000000000000000000000007", 16).unwrap();
    let q = BigInt::parse_bytes(b"c00000000000000000000000000003043", 16).unwrap();
    let n = &p * &q;
    let detail = format!(
        "rsa {{n: 0x{:x}, e: 65537, d: 1, dp: 1, dq: 1, qinv: 1, partial_p_msb: {{bits: 80, value: 0x80000000000000000000, p_bits: 127}}}}",
        n
    );
    let line = serde_json::json!({
        "record": "event",
        "version": 2,
        "step": 0,
        "round": 1,
        "party": "P",
        "kind": "log",
        "detail": detail,
    });
    let trace = write_file(&dir, "rsa.oventrace.jsonl", &format!("{line}\n"));
    let out = run_oven(&[
        "attack",
        "--from-trace",
        trace.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "trace rsa");
    let witnesses = json["concrete_audit"]["witnesses"].as_array().expect("witnesses");
    assert!(witnesses.iter().any(|w| w["attack_id"] == "BRK-RSA-CRT"));
    assert!(witnesses.iter().any(|w| w["attack_id"] == "BRK-RSA-COPPERSMITH"));
}

#[test]
fn attack_key_file_pem_and_openssh_targets() {
    let dir = temp_dir("keyfile");
    let pem = write_file(
        &dir,
        "rsa.pem",
        "-----BEGIN RSA PUBLIC KEY-----\nMAsCBAX4Uj8CAwEAAQ==\n-----END RSA PUBLIC KEY-----\n",
    );
    let out = run_oven(&["attack", pem.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "pem key");
    assert_eq!(json["target_source_kind"], "key_file");
    assert_eq!(json["concrete_audit"]["targets"][0]["target_kind"], "rsa_key");
    assert!(json["concrete_audit"]["witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .any(|w| w["attack_id"] == "BRK-RSA-GCD" && w["reexecuted_verified"] == true));

    let ssh = write_file(
        &dir,
        "rsa.pub",
        "ssh-rsa AAAAB3NzaC1yc2EAAAADAQABAAAABAX4Uj8= test@host\n",
    );
    let out = run_oven(&["attack", ssh.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "ssh key");
    assert_eq!(json["concrete_audit"]["targets"][0]["target_kind"], "rsa_key");
}

#[test]
fn attack_franklin_reiter_bellcore_and_param_overrides_end_to_end() {
    let dir = temp_dir("rsa_new_attacks");

    let fr = serde_json::json!({
        "kind": "rsa_key",
        "label": "fr_related",
        "n": "0x15d3fa711f5",
        "e": "0x3",
        "c": "0x58ca7f5174",
        "related_c": "0x59895cee0b",
        "related_delta": "0x7"
    });
    let fr_path = write_file(&dir, "fr.json", &fr.to_string());
    let out = run_oven(&["attack", fr_path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "franklin-reiter");
    let witnesses = json["concrete_audit"]["witnesses"].as_array().unwrap();
    assert!(witnesses.iter().any(|w| {
        w["attack_id"] == "BRK-RSA-FRANKLIN-REITER" && w["reexecuted_verified"] == true
    }));

    // Same target with related ciphertext supplied through --param.
    let fr_base = serde_json::json!({
        "kind": "rsa_key",
        "label": "fr_params",
        "n": "0x15d3fa711f5",
        "e": "0x3",
        "c": "0x58ca7f5174"
    });
    let fr_params_path = write_file(&dir, "fr_params.json", &fr_base.to_string());
    let out = run_oven(&[
        "attack",
        fr_params_path.to_str().unwrap(),
        "--param",
        "related_c=0x59895cee0b",
        "--param",
        "related_delta=0x7",
        "--format",
        "sarif",
    ]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let sarif = parse_json(&out, "fr param sarif");
    assert!(sarif["runs"][0]["results"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["ruleId"] == "BRK-RSA-FRANKLIN-REITER"));

    let bellcore = serde_json::json!({
        "kind": "rsa_key",
        "label": "bellcore_fault",
        "n": "0x5f8523f",
        "e": "0x10001",
        "message": "0x12d687",
        "faulty_signature": "0x370d881"
    });
    let bell_path = write_file(&dir, "bellcore.json", &bellcore.to_string());
    let out = run_oven(&["attack", bell_path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(5), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "bellcore");
    assert!(json["concrete_audit"]["witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .any(|w| w["attack_id"] == "BRK-RSA-BELLCORE" && w["reexecuted_verified"] == true));

    // Negative: a large random modulus with unrelated relation fields must stay exit 0.
    let n = (num_bigint::BigInt::from(1u8) << 2047usize)
        + num_bigint::BigInt::from(12345u32);
    let clean = serde_json::json!({
        "kind": "rsa_key",
        "label": "clean_noise",
        "n": format!("0x{:x}", n | num_bigint::BigInt::from(1u32)),
        "e": "0x10001",
        "c": "0x12345",
        "related_c": "0x6789a",
        "related_delta": "0x1"
    });
    let clean_path = write_file(&dir, "clean.json", &clean.to_string());
    let out = run_oven(&["attack", clean_path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(0), "stdout={}", String::from_utf8_lossy(&out.stdout));
    let json = parse_json(&out, "clean");
    let witnesses = json["concrete_audit"]["witnesses"].as_array().unwrap();
    assert!(witnesses.is_empty(), "witnesses={witnesses:?}");
    // FAM-31 / Opus:RT-4-6: 2048-bit public RSA exceeds the 256-bit deterministic factoring cap.
    assert_eq!(json["concrete_audit"]["horizon"]["verdict_label"], "INCONCLUSIVE (CHECKS SKIPPED)");
}
