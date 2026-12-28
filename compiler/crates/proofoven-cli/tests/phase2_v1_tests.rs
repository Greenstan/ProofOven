use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn make_temp_dir(label: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_phase2_v1_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_oven(args: &[&str]) -> std::process::Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

#[test]
fn bake_l3_live_lean4_certifies_psi_ca_and_otp_as_baked() {
    let tmp = make_temp_dir("bake_l3");
    let export_dir = tmp.join("lean_export");
    let otp_file = tmp.join("otp_l3.oven");
    std::fs::write(
        &otp_file,
        r#"level L3
game Real_OTP:
  k <-$ BitVec
  c = k xor m
  return c

game Ideal_Uniform:
  u <-$ BitVec
  return u

theorem otp_perfect_secrecy
  claim: Real_OTP ~= Ideal_Uniform
  bound: 0
proof:
  Real_OTP ~> Ideal_Uniform by egg (rw_otp_mask_elim, otp_perfect)
"#,
    )
    .unwrap();

    // 1. Flagship PSI-CA at L3:
    // Wave 1' (Spec 15 F3): psi_ca.oven uses unchecked tactics (stat_tvd, hinted egg, realizes),
    // so it fails closed at L3 as Underbaked (exit 3) with E_PROVER_UNCHECKED_TACTIC.
    let psi_ca_out = run_oven(&[
        "bake",
        "benchmarks/psi/psi_ca.oven",
        "--certify-lean",
        "--format",
        "json",
    ]);
    assert_eq!(
        psi_ca_out.status.code(),
        Some(3),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi_ca_out.stdout),
        String::from_utf8_lossy(&psi_ca_out.stderr)
    );
    let psi_ca_json: serde_json::Value =
        serde_json::from_slice(&psi_ca_out.stdout).expect("valid JSON");
    assert_eq!(psi_ca_json["verdict"], "Underbaked");
    assert!(
        psi_ca_json["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
        "expected E_PROVER_UNCHECKED_TACTIC on psi_ca.oven: {psi_ca_json}"
    );

    // 2. OTP hinted-egg L3 theorem:
    // Wave 1' (Spec 15 F3): hinted `by egg (rw_otp_mask_elim, otp_perfect)` fails closed as Underbaked (exit 3).
    let otp_out = run_oven(&[
        "bake",
        otp_file.to_str().unwrap(),
        "--certify-lean",
        "--format",
        "json",
    ]);
    assert_eq!(
        otp_out.status.code(),
        Some(3),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&otp_out.stdout),
        String::from_utf8_lossy(&otp_out.stderr)
    );
    let otp_json: serde_json::Value = serde_json::from_slice(&otp_out.stdout).expect("valid JSON");
    assert_eq!(otp_json["verdict"], "Underbaked");
    assert!(
        otp_json["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
        "expected E_PROVER_UNCHECKED_TACTIC on hinted egg OTP: {otp_json}"
    );

    // 3. Verified-reduction L3 theorem with live Lean 4 certification (--certify-lean --export-lean):
    // Wave 1' (Spec 15 F1): structurally checked via live Lean 4 -> Proofed (exit 0), Baked reserved for V3.
    let eg_out = run_oven(&[
        "bake",
        "tests/phase09/elgamal_ddh_verified_reduction.oven",
        "--certify-lean",
        "--export-lean",
        export_dir.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        eg_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&eg_out.stdout),
        String::from_utf8_lossy(&eg_out.stderr)
    );
    let eg_json: serde_json::Value = serde_json::from_slice(&eg_out.stdout).expect("valid JSON");
    assert_eq!(eg_json["verdict"], "Proofed");
    assert_eq!(eg_json["v3_semantic_certified"], false);
    assert_eq!(eg_json["lean_cert"]["verified"], true);
    assert_eq!(eg_json["lean_cert"]["axiom_audit_clean"], true);
    assert!(export_dir.join("elgamal_ddh_verified_reduction.lean").is_file());

    // Verify human-readable rich output shows ◌ PROOFED badge and live Lean 4 verification line
    let eg_plain = run_oven(&[
        "bake",
        "tests/phase09/elgamal_ddh_verified_reduction.oven",
        "--certify-lean",
        "--format",
        "plain",
    ]);
    assert_eq!(eg_plain.status.code(), Some(0));
    let plain_stdout = String::from_utf8_lossy(&eg_plain.stdout);
    assert!(plain_stdout.contains("PROOFED"), "stdout: {plain_stdout}");
    assert!(
        plain_stdout.contains("Live Lean 4 kernel verified"),
        "stdout: {plain_stdout}"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn bake_flags_rsa1024_and_ristretto_tightness_collapse_as_burnt_weak() {
    let tmp = make_temp_dir("burnt_weak");
    let rsa_file = tmp.join("rsa1024.oven");
    std::fs::write(
        &rsa_file,
        r#"level L2
theorem weak_rsa
  assuming RSA(1024)
  claim: Real ~= Ideal
  bound: Adv(RSA(1024))
proof:
  Real ~> Ideal by reduce RSA(1024) using Red_RSA | loss: Adv(RSA(1024))

refine weak_rsa:
  target: classical 128 bits
  params: modulus = RSA-1024
"#,
    )
    .unwrap();

    let rsa_out = run_oven(&["bake", rsa_file.to_str().unwrap(), "--format", "plain"]);
    assert_eq!(
        rsa_out.status.code(),
        Some(4),
        "expected exit 4 (BURNT WEAK), stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&rsa_out.stdout),
        String::from_utf8_lossy(&rsa_out.stderr)
    );
    let rsa_stdout = String::from_utf8_lossy(&rsa_out.stdout);
    assert!(rsa_stdout.contains("BURNT (WEAK)"), "stdout: {rsa_stdout}");
    assert!(rsa_stdout.contains("3072"), "expected RSA-3072 fix suggestion: {rsa_stdout}");

    let ristretto_file = tmp.join("ristretto_collapse.oven");
    std::fs::write(
        &ristretto_file,
        r#"level L2
lemma step_ddh
  assuming DDH(G)
  claim: H0 ~= H1
  bound: Adv(DDH(G))
proof:
  H0 ~> H1 by reduce DDH(G) using Red_S | loss: Adv(DDH(G))

theorem collapse_ristretto
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: delta * Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using step_ddh | loss: delta * Adv(DDH(G))

refine collapse_ristretto:
  profile: delta = 1024, metric = br-fixed
  target: classical 128 bits
  params: G = Ristretto255
"#,
    )
    .unwrap();

    let rist_out = run_oven(&["bake", ristretto_file.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        rist_out.status.code(),
        Some(4),
        "expected exit 4 (BURNT WEAK), stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&rist_out.stdout),
        String::from_utf8_lossy(&rist_out.stderr)
    );
    let rist_json: serde_json::Value = serde_json::from_slice(&rist_out.stdout).unwrap();
    assert_eq!(rist_json["verdict"], "BurntWeak");
    assert_eq!(rist_json["exit_code"], 4);

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn estimate_reports_br_fixed_vs_mw_workfactor_and_param_fixes() {
    let tmp = make_temp_dir("estimate");
    let spec_file = tmp.join("decision_hybrid.oven");
    std::fs::write(
        &spec_file,
        r#"level L2
lemma step_ddh
  assuming DDH(G)
  claim: H0 ~= H1
  bound: Adv(DDH(G))
proof:
  H0 ~> H1 by reduce DDH(G) using Red_S | loss: Adv(DDH(G))

theorem ddh_hybrid
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: delta * Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using step_ddh | loss: delta * Adv(DDH(G))

refine ddh_hybrid:
  profile: delta = 1024
  params: G = Curve.P384
"#,
    )
    .unwrap();

    let br_out = run_oven(&[
        "estimate",
        spec_file.to_str().unwrap(),
        "--target-bits",
        "128",
        "--metric",
        "br-fixed",
        "--format",
        "json",
    ]);
    assert_eq!(br_out.status.code(), Some(0));
    let br_json: serde_json::Value = serde_json::from_slice(&br_out.stdout).unwrap();
    let br_prov = br_json["estimates"][0]["overall_provable_bits"].as_f64().unwrap();
    let br_gap = br_json["estimates"][0]["tightness_gap_bits"].as_f64().unwrap();
    assert!((br_prov - 182.0).abs() <= 0.2, "br_prov={br_prov}");
    assert!((br_gap - 10.0).abs() <= 0.2, "br_gap={br_gap}");

    let mw_out = run_oven(&[
        "estimate",
        spec_file.to_str().unwrap(),
        "--target-bits",
        "128",
        "--metric",
        "mw-workfactor",
        "--format",
        "json",
    ]);
    assert_eq!(mw_out.status.code(), Some(0));
    let mw_json: serde_json::Value = serde_json::from_slice(&mw_out.stdout).unwrap();
    let mw_prov = mw_json["estimates"][0]["overall_provable_bits"].as_f64().unwrap();
    let mw_gap = mw_json["estimates"][0]["tightness_gap_bits"].as_f64().unwrap();
    assert!((mw_prov - 172.0).abs() <= 0.2, "mw_prov={mw_prov}");
    assert!((mw_gap - 20.0).abs() <= 0.2, "mw_gap={mw_gap}");

    // Target higher than provable -> exit 4 + param fix suggestions
    let q_out = run_oven(&[
        "estimate",
        spec_file.to_str().unwrap(),
        "--target-bits",
        "128",
        "--quantum",
        "--format",
        "json",
    ]);
    assert_eq!(q_out.status.code(), Some(4));
    let q_json: serde_json::Value = serde_json::from_slice(&q_out.stdout).unwrap();
    assert_eq!(q_json["verdict"], "BurntWeak");
    let fixes = q_json["estimates"][0]["param_fix_suggestions"]
        .as_array()
        .unwrap();
    assert!(!fixes.is_empty(), "expected parameter fix suggestions under --quantum");

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn mutate_soundness_achieves_100_percent_kill_rate_across_20_mutants() {
    let out = run_oven(&[
        "mutate",
        "--suite",
        "soundness",
        "--require-kill-rate",
        "100.0",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["ok"], true);
    assert_eq!(json["total"], 22);
    assert_eq!(json["killed"], 22);
    assert_eq!(json["survived"], 0);
    let rate = json["kill_rate"].as_f64().unwrap();
    assert!((rate - 100.0).abs() < 1e-6, "kill_rate={rate}");
}

#[test]
fn audit_axioms_verifies_152_rule_bijection_and_zero_sorry_live() {
    let out = run_oven(&["audit-axioms", "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["ok"], true);
    assert_eq!(json["total_rewrite_rules"], 152);
    assert_eq!(json["matched_rewrite_rules"], 152);
    assert_eq!(json["report"]["bijection_ok"], true);
    assert_eq!(json["report"]["passed"], true);
    assert_eq!(json["report"]["forbidden_axioms"].as_array().unwrap().len(), 0);
}

#[test]
fn cook_to_bin_builds_and_executes_standalone_native_binary() {
    let tmp = make_temp_dir("cook_bin");
    let bin_path = tmp.join("caesar_native");

    let build_out = run_oven(&[
        "cook",
        "tests/phase01/algorithms/caesar.oven",
        "--to",
        "bin",
        "--entry",
        "caesar_enc",
        "--out",
        bin_path.to_str().unwrap(),
    ]);
    assert_eq!(
        build_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    assert!(bin_path.is_file(), "expected compiled binary at {}", bin_path.display());

    // Execute standalone native binary from an unrelated directory (/tmp)
    let run_out = Command::new(&bin_path)
        .current_dir(&tmp)
        .args(["--eval", r#"Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3))"#])
        .output()
        .expect("failed to execute cooked native binary");
    assert!(
        run_out.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(
        stdout.contains("KHOOR"),
        "expected KHOOR from standalone binary, got: {stdout:?}"
    );

    // Also verify `--format json` on the standalone binary
    let json_run = Command::new(&bin_path)
        .current_dir(&tmp)
        .args([
            "--eval",
            r#"Alpha26.decode(caesar_enc(Alpha26("XYZ"), 3))"#,
            "--format",
            "json",
        ])
        .output()
        .expect("failed to run cooked binary in JSON mode");
    assert!(json_run.status.success());
    let val: serde_json::Value = serde_json::from_slice(&json_run.stdout).unwrap();
    assert_eq!(val["ok"], true);
    assert!(val["value"].as_str().unwrap().contains("ABC"));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn cook_to_lean_emits_valid_lean4_certificate() {
    let tmp = make_temp_dir("cook_lean");
    let lean_dir = tmp.join("lean_out");

    // Wave 1' (Spec 15 F3): psi_ca.oven has unchecked tactics (admit-equivalent at L3),
    // so Lean `isStrictL3Valid` MUST reject it under `--verify`.
    let psi_out = run_oven(&[
        "cook",
        "benchmarks/psi/psi_ca.oven",
        "--to",
        "lean",
        "--out",
        lean_dir.to_str().unwrap(),
        "--verify",
        "--format",
        "json",
    ]);
    assert_ne!(
        psi_out.status.code(),
        Some(0),
        "psi_ca.oven with F3 unchecked tactics must fail Lean strict L3 verify:\n{}",
        String::from_utf8_lossy(&psi_out.stdout)
    );
    let psi_json: serde_json::Value = serde_json::from_slice(&psi_out.stdout).unwrap();
    assert_eq!(psi_json["ok"], false);

    // Verified-reduction L3 spec emits a valid Lean 4 certificate that passes `--verify`.
    let out = run_oven(&[
        "cook",
        "tests/phase09/elgamal_ddh_verified_reduction.oven",
        "--to",
        "lean",
        "--out",
        lean_dir.to_str().unwrap(),
        "--verify",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(json["ok"], true);
    assert_eq!(json["verified"], true);

    let cert_file = lean_dir.join("elgamal_ddh_verified_reduction.lean");
    assert!(cert_file.is_file());
    let cert_text = std::fs::read_to_string(&cert_file).unwrap();
    assert!(cert_text.contains("ProofCertificateV1 String"));
    assert!(cert_text.contains("isStrictL3Valid = true := by decide"));

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn format_sarif_outputs_valid_sarif_2_1_0() {
    for (subcmd, target, expect_nonzero, expect_results) in [
        ("bake", "tests/phase01/algorithms/caesar.oven", false, true),
        ("attack", "tests/phase01/algorithms/caesar.oven", true, true),
        ("check", "tests/phase01/algorithms/aes128.oven", false, false),
        ("lint", "tests/phase01/algorithms/aes128.oven", false, false),
    ] {
        let out = run_oven(&[subcmd, target, "--format", "sarif"]);
        if expect_nonzero {
            assert!(!out.status.success(), "{subcmd} should fail on {target}");
        } else {
            assert!(out.status.success(), "{subcmd} should pass on {target}");
        }
        let sarif: serde_json::Value = serde_json::from_slice(&out.stdout)
            .unwrap_or_else(|e| panic!("{subcmd} --format sarif invalid JSON: {e}\n{}", String::from_utf8_lossy(&out.stdout)));
        assert_eq!(sarif["version"], "2.1.0");
        assert!(sarif["$schema"].as_str().unwrap().contains("sarif-schema-2.1.0"));
        let runs = sarif["runs"].as_array().unwrap();
        assert_eq!(runs.len(), 1);
        assert_eq!(runs[0]["tool"]["driver"]["name"], "ProofOven");
        if expect_results {
            assert!(!runs[0]["results"].as_array().unwrap().is_empty());
        }
    }
}

#[test]
fn completions_bash_and_lsp_codelens_work() {
    // 1. Shell completions
    let comp = run_oven(&["completions", "bash"]);
    assert!(
        comp.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&comp.stderr)
    );
    let comp_out = String::from_utf8_lossy(&comp.stdout);
    assert!(comp_out.contains("_oven()"), "bash completion: {comp_out}");
    assert!(comp_out.contains("estimate"), "completion missing estimate");
    assert!(comp_out.contains("mutate"), "completion missing mutate");
    assert!(comp_out.contains("audit-axioms"), "completion missing audit-axioms");

    // 2. LSP codeLens capability & textDocument/codeLens response
    let doc_src = r#"level L2
lemma step_one
  claim: H0 ~= H1
  bound: 0
proof:
  by egg (otp_perfect)

theorem main_thm
  claim: Real ~= Ideal
  bound: 0
proof:
  by egg (otp_perfect)
"#;
    let mut child = Command::new(oven_bin())
        .args(["lsp", "--stdio"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to spawn oven lsp");

    let mut stdin = child.stdin.take().unwrap();
    let msgs = [
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "capabilities": {} }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": "file:///tmp/codelens.oven",
                    "languageId": "proofoven",
                    "version": 1,
                    "text": doc_src
                }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/codeLens",
            "params": {
                "textDocument": { "uri": "file:///tmp/codelens.oven" }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "shutdown",
            "params": null
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "method": "exit"
        }),
    ];
    for m in &msgs {
        let body = serde_json::to_string(m).unwrap();
        write!(stdin, "Content-Length: {}\r\n\r\n{}", body.len(), body).unwrap();
    }
    stdin.flush().unwrap();
    drop(stdin);

    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);

    let mut parsed_msgs = Vec::new();
    let mut rest = stdout.as_ref();
    while let Some(header_end) = rest.find("\r\n\r\n") {
        let header = &rest[..header_end];
        let len: usize = header
            .lines()
            .find_map(|l| l.strip_prefix("Content-Length: "))
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        let body_start = header_end + 4;
        parsed_msgs.push(serde_json::from_str::<serde_json::Value>(&rest[body_start..body_start + len]).unwrap());
        rest = &rest[body_start + len..];
    }

    let init = parsed_msgs.iter().find(|m| m["id"] == 1).unwrap();
    assert_eq!(init["result"]["capabilities"]["codeLensProvider"]["resolveProvider"], false);

    let lens_resp = parsed_msgs.iter().find(|m| m["id"] == 2).unwrap();
    let lenses = lens_resp["result"].as_array().unwrap();
    assert_eq!(lenses.len(), 2, "expected 2 code lenses, got {lenses:?}");
    assert_eq!(lenses[0]["command"]["title"], "▶ Bake Theorem (step_one)");
    assert_eq!(lenses[1]["command"]["title"], "▶ Bake Theorem (main_thm)");
}
