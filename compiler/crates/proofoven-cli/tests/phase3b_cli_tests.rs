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
type MerklePath = Field

fn merkle_verify(root: Field, leaf: Field, path: MerklePath) -> Bool:
  return root == Poseidon2(leaf, path)

fn commit(a: Field, b: Field) -> Field:
  return Poseidon2(a, b)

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
fn bake_synthesize_sim_for_psi_ca_benchmark() {
    let out = run_oven(&[
        "bake",
        "benchmarks/psi/psi_ca.oven",
        "--synthesize-sim",
        "--no-lean",
        "--format",
        "json",
    ]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    // Wave 1' (Spec 15 F3): psi_ca.oven uses unchecked tactics (Underbaked / exit 3 at L3),
    // while `--synthesize-sim` still runs and emits synthesized simulator candidates.
    assert_eq!(
        out.status.code(),
        Some(3),
        "oven bake --synthesize-sim expected F3 exit 3 (Underbaked); stderr={}\nstdout={stdout}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON: {e}\n{stdout}"));
    assert_eq!(json["verdict"], "Underbaked");
    assert!(
        json["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
        "expected E_PROVER_UNCHECKED_TACTIC in {json}"
    );
    let sims = json["synthesized_simulators"]
        .as_array()
        .expect("synthesized_simulators array");
    assert!(
        !sims.is_empty(),
        "expected at least one synthesized simulator for psi_ca.oven"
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

#[test]
fn legacy_and_classical_primitives_all_flagged_and_broken_end_to_end() {
    // -------------------------------------------------------------------------
    // 1. `oven check` lint matrix for ALL 10 std.legacy.* & std.classical.* primitives
    // -------------------------------------------------------------------------
    let broken_cases: &[(&str, &str, &str)] = &[
        ("MD5", "import std.legacy.MD5", "MD5(x)"),
        ("SHA1", "import std.legacy.SHA1", "SHA1(x)"),
        ("DES", "import std.legacy.DES", "DES.encrypt(x, k)"),
        ("RC4", "import std.legacy.RC4", "RC4.encrypt(k, x)"),
        ("AES_ECB", "import std.legacy.AES_ECB", "AES_ECB.encrypt(x, k)"),
        (
            "TextbookRSA",
            "import std.legacy.TextbookRSA",
            "TextbookRSA.encrypt(x, e, n)",
        ),
        (
            "Caesar",
            "import std.classical.Caesar",
            "Caesar.encrypt(x, 3)",
        ),
        (
            "Vigenere",
            "import std.classical.Vigenere",
            "Vigenere.encrypt(x, k)",
        ),
    ];

    for (name, import_stmt, expr) in broken_cases {
        let src = format!(
            "level L1\n{import_stmt}\n\nfn use_{name}(x, k, e, n):\n  return {expr}\n"
        );
        let path = write_temp_oven(&format!("check_broken_{name}"), &src);
        let out = run_oven(&["check", path.to_str().unwrap(), "--format", "json"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let json: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("check broken {name} invalid JSON: {e}\n{stdout}"));
        let diags = json["diagnostics"].as_array().expect("diagnostics array");
        assert!(
            diags.iter().any(|d| {
                d["code"] == "W_BROKEN_PRIMITIVE"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains(name))
            }),
            "expected W_BROKEN_PRIMITIVE for `{name}`, got: {diags:?}"
        );
    }

    let legacy_cases: &[(&str, &str, &str)] = &[
        (
            "TripleDES",
            "import std.legacy.TripleDES",
            "TripleDES.encrypt(x, k)",
        ),
        (
            "AES_CBC_NoMAC",
            "import std.legacy.AES_CBC_NoMAC",
            "AES_CBC_NoMAC.encrypt(x, k, iv)",
        ),
    ];

    for (name, import_stmt, expr) in legacy_cases {
        let src = format!(
            "level L1\n{import_stmt}\n\nfn use_{name}(x, k, iv):\n  return {expr}\n"
        );
        let path = write_temp_oven(&format!("check_legacy_{name}"), &src);
        let out = run_oven(&["check", path.to_str().unwrap(), "--format", "json"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let json: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("check legacy {name} invalid JSON: {e}\n{stdout}"));
        let diags = json["diagnostics"].as_array().expect("diagnostics array");
        assert!(
            diags.iter().any(|d| {
                d["code"] == "W_LEGACY_PRIMITIVE"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains(name))
            }),
            "expected W_LEGACY_PRIMITIVE for `{name}`, got: {diags:?}"
        );
    }

    // `@allow(legacy_primitive)` cleanly suppresses both W_BROKEN_PRIMITIVE & W_LEGACY_PRIMITIVE
    let allowed_path = write_temp_oven(
        "check_allow_legacy",
        r#"@allow(legacy_primitive)
level L1
import std.classical.{Caesar, Vigenere}
import std.legacy.{MD5, SHA1, DES, TripleDES, RC4, AES_ECB, AES_CBC_NoMAC, TextbookRSA}

fn allowed_demo(x, k, iv, e, n):
  a = MD5(x)
  b = SHA1(x)
  c = DES.encrypt(x, k)
  d = TripleDES.encrypt(x, k)
  r = RC4.encrypt(k, x)
  p = AES_ECB.encrypt(x, k)
  q = AES_CBC_NoMAC.encrypt(x, k, iv)
  t = TextbookRSA.encrypt(x, e, n)
  u = Caesar.encrypt(x, 3)
  v = Vigenere.encrypt(x, k)
  return (a, b, c, d, r, p, q, t, u, v)
"#,
    );
    let allow_check = run_oven(&["check", allowed_path.to_str().unwrap(), "--format", "json"]);
    assert!(
        allow_check.status.success(),
        "@allow(legacy_primitive) check should succeed; stdout={}",
        String::from_utf8_lossy(&allow_check.stdout)
    );
    let allow_json: Value = serde_json::from_slice(&allow_check.stdout).expect("valid JSON");
    let allow_diags = allow_json["diagnostics"].as_array().expect("diagnostics");
    assert!(
        !allow_diags
            .iter()
            .any(|d| d["code"] == "W_BROKEN_PRIMITIVE" || d["code"] == "W_LEGACY_PRIMITIVE"),
        "@allow(legacy_primitive) must suppress legacy/broken lint warnings, got: {allow_diags:?}"
    );
    let allow_lint = run_oven(&[
        "lint",
        allowed_path.to_str().unwrap(),
        "--deny-warnings",
        "--format",
        "json",
    ]);
    assert!(
        allow_lint.status.success(),
        "oven lint --deny-warnings must pass with @allow(legacy_primitive); stdout={}",
        String::from_utf8_lossy(&allow_lint.stdout)
    );

    // -------------------------------------------------------------------------
    // 2. `oven bake` exit code matrix: exit 5 (BURNT) vs exit 4 (BURNT WEAK)
    // -------------------------------------------------------------------------
    let bake_burnt_cases: &[(&str, &str, &str)] = &[
        ("MD5", "import std.legacy.MD5", "MD5(x)"),
        ("SHA1", "import std.legacy.SHA1", "SHA1(x)"),
        ("DES", "import std.legacy.DES", "DES.encrypt(x, k)"),
        ("RC4", "import std.legacy.RC4", "RC4.encrypt(k, x)"),
        ("AES_ECB", "import std.legacy.AES_ECB", "AES_ECB.encrypt(x, k)"),
        (
            "TextbookRSA",
            "import std.legacy.TextbookRSA",
            "TextbookRSA.encrypt(x, e, n)",
        ),
        (
            "Caesar",
            "import std.classical.Caesar",
            "Caesar.encrypt(x, 3)",
        ),
        (
            "Vigenere",
            "import std.classical.Vigenere",
            "Vigenere.encrypt(x, k)",
        ),
    ];

    for (name, import_stmt, expr) in bake_burnt_cases {
        let src = format!(
            "level L1\n{import_stmt}\n\nprotocol Broken_{name}_Proto\n  threat active adversary (PPT)\n:\n  round 1:\n    A: c = {expr}\n    A -> B: c\n    B: output c\n"
        );
        let path = write_temp_oven(&format!("bake_burnt_{name}"), &src);
        let out = run_oven(&[
            "bake",
            path.to_str().unwrap(),
            "--no-lean",
            "--format",
            "plain",
        ]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(5),
            "expected exit 5 (BURNT) for protocol using `{name}`, got {:?}\nstdout:\n{stdout}",
            out.status.code()
        );
        assert!(
            stdout.contains("BURNT"),
            "expected BURNT verdict for `{name}`, stdout:\n{stdout}"
        );
    }

    for (name, import_stmt, expr) in legacy_cases {
        let src = format!(
            "level L1\n{import_stmt}\n\nprotocol Weak_{name}_Proto\n  threat active adversary (PPT)\n:\n  round 1:\n    A: c = {expr}\n    A -> B: c\n    B: output c\n"
        );
        let path = write_temp_oven(&format!("bake_weak_{name}"), &src);
        let out = run_oven(&[
            "bake",
            path.to_str().unwrap(),
            "--no-lean",
            "--format",
            "plain",
        ]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(4),
            "expected exit 4 (BURNT WEAK) for protocol using `{name}`, got {:?}\nstdout:\n{stdout}",
            out.status.code()
        );
        assert!(
            stdout.contains("BURNT (WEAK)"),
            "expected BURNT (WEAK) verdict for `{name}`, stdout:\n{stdout}"
        );
    }

    // -------------------------------------------------------------------------
    // 3. Runnable concrete break checks:
    //    (a) AES_ECB identical-block ciphertext equality (`oven attack` + `oven test`)
    //    (b) TextbookRSA homomorphic malleability + Hastad/Wiener (`oven test` + `oven attack --pillar nt`)
    //    (c) Caesar & Vigenere `oven attack` key recovery (`BRK-19` & `BRK-20`)
    // -------------------------------------------------------------------------

    // (a) AES_ECB: `oven attack` BRK-ECB distinguisher
    let ecb_attack_file = write_temp_oven(
        "attack_aes_ecb",
        r#"@allow(legacy_primitive)
level L1
import std.legacy.AES_ECB

fn aes_ecb_encrypt(pt, key):
  return AES_ECB.encrypt(pt, key)
"#,
    );
    let ecb_atk = run_oven(&[
        "attack",
        ecb_attack_file.to_str().unwrap(),
        "--pillar",
        "proto",
        "--format",
        "json",
    ]);
    assert_eq!(
        ecb_atk.status.code(),
        Some(5),
        "oven attack must break AES_ECB with exit 5; stdout={}",
        String::from_utf8_lossy(&ecb_atk.stdout)
    );
    let ecb_json: Value = serde_json::from_slice(&ecb_atk.stdout).expect("valid JSON");
    let ecb_wits = ecb_json["report"]["witnesses"]
        .as_array()
        .expect("report.witnesses");
    assert!(
        ecb_wits
            .iter()
            .any(|w| w["attack_id"] == "BRK-ECB" && w["reexecuted_verified"] == true),
        "expected verified BRK-ECB witness, got: {ecb_wits:?}"
    );

    // (a) + (b) Concrete runnable `oven test` demonstrating AES_ECB identical-block leakage
    //           AND TextbookRSA homomorphic malleability + small-e unpadded cube-root break
    let concrete_breaks_file = write_temp_oven(
        "concrete_ecb_and_rsa_breaks",
        r#"@allow(legacy_primitive)
level L1
import std.legacy.{AES_ECB, TextbookRSA}

test "AES_ECB identical blocks leak ciphertext equality":
  blk = Hex("3243f6a8885a308d313198a2e0370734")
  key = Hex("2b7e151628aed2a6abf7158809cf4f3c")
  ct_single = AES_ECB.encrypt(blk, key)
  ct_double = AES_ECB.encrypt(blk || blk, key)
  assert(ct_double == (ct_single || ct_single), "ECB leaks identical plaintext blocks")

test "TextbookRSA homomorphic malleability and small-e cube root":
  // N = 10007 * 10009 = 100160063, e = 3
  n = 100160063
  e = 3
  m1 = 42
  m2 = 99
  c1 = TextbookRSA.encrypt(m1, e, n)
  c2 = TextbookRSA.encrypt(m2, e, n)
  c_prod = (c1 * c2) % n
  c_m1m2 = TextbookRSA.encrypt((m1 * m2) % n, e, n)
  assert(c_prod == c_m1m2, "TextbookRSA is multiplicatively homomorphic")
  // Small-e break: m^3 < n means no modular wraparound at all
  small_m = 17
  assert(TextbookRSA.encrypt(small_m, 3, n) == 4913)
"#,
    );
    let concrete_out = run_oven(&["test", concrete_breaks_file.to_str().unwrap()]);
    assert!(
        concrete_out.status.success(),
        "concrete AES_ECB & TextbookRSA break tests failed;\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&concrete_out.stdout),
        String::from_utf8_lossy(&concrete_out.stderr)
    );

    // (b) `oven attack --pillar nt`: Hastad e=3 CRT broadcast & Wiener small-d checks active
    let nt_out = run_oven(&["attack", "--pillar", "nt", "--format", "json"]);
    assert!(
        nt_out.status.success(),
        "oven attack --pillar nt failed; stderr={}",
        String::from_utf8_lossy(&nt_out.stderr)
    );
    let nt_json: Value = serde_json::from_slice(&nt_out.stdout).expect("valid JSON");
    assert_eq!(nt_json["number_theory"]["wiener_detector_active"], true);
    assert_eq!(nt_json["number_theory"]["hastad_detector_active"], true);

    // (c) Caesar `oven attack` key recovery (`BRK-19`)
    let caesar_atk_file = write_temp_oven(
        "attack_caesar_brk19",
        r#"level L1

fn caesar_encrypt(pt, k):
  return [ (pt[i] + 7) % 26 | i in 0..len(pt) ]
"#,
    );
    let caesar_out = run_oven(&[
        "attack",
        caesar_atk_file.to_str().unwrap(),
        "--pillar",
        "proto",
        "--format",
        "json",
    ]);
    assert_eq!(
        caesar_out.status.code(),
        Some(5),
        "expected exit 5 (BURNT) for Caesar attack; stdout={}",
        String::from_utf8_lossy(&caesar_out.stdout)
    );
    let caesar_json: Value = serde_json::from_slice(&caesar_out.stdout).expect("valid JSON");
    let caesar_wits = caesar_json["report"]["witnesses"]
        .as_array()
        .expect("report.witnesses");
    assert!(
        caesar_wits.iter().any(|w| {
            w["attack_id"] == "BRK-19"
                && w["reexecuted_verified"] == true
                && w["recovered_secret"]
                    .as_str()
                    .is_some_and(|s| s.contains('7'))
        }),
        "expected verified BRK-19 Caesar shift=7 recovery, got: {caesar_wits:?}"
    );

    // (c) Vigenere `oven attack` key recovery (`BRK-20`)
    let vig_atk_file = write_temp_oven(
        "attack_vigenere_brk20",
        r#"level L1

fn vigenere_encrypt(pt, key):
  return [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]
"#,
    );
    let vig_out = run_oven(&[
        "attack",
        vig_atk_file.to_str().unwrap(),
        "--pillar",
        "proto",
        "--format",
        "json",
    ]);
    assert_eq!(
        vig_out.status.code(),
        Some(5),
        "expected exit 5 (BURNT) for Vigenere attack; stdout={}",
        String::from_utf8_lossy(&vig_out.stdout)
    );
    let vig_json: Value = serde_json::from_slice(&vig_out.stdout).expect("valid JSON");
    let vig_wits = vig_json["report"]["witnesses"]
        .as_array()
        .expect("report.witnesses");
    assert!(
        vig_wits.iter().any(|w| {
            w["attack_id"] == "BRK-20"
                && w["reexecuted_verified"] == true
                && w["recovered_secret"]
                    .as_str()
                    .is_some_and(|s| !s.is_empty())
        }),
        "expected verified BRK-20 Vigenere key recovery, got: {vig_wits:?}"
    );
}
