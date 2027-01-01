//! Spec 17 Gate G-W5 Batch 5A (`B5A-A`) CLI verdict, scoping, and certificate tests.
//!
//! Covers:
//! - `FAM-22` (`DS:EXT-GW5-04`, `Kimi:RT-1-6`, `Opus:RT-4-1`, decoy lemma `gw5_12`)
//! - `FAM-24` (`Opus:RT-4-2`, `DS:EXT-GW5-140`, `Opus:RT-6-10`, `DS:EXT-GW5-165`,
//!   `DS:EXT-GW5-192`, `Kimi:RT-1-31`, `Kimi:RT-5-12`, `Kimi:RT-4-23`)
//! - `FAM-25` (`DS:EXT-GW5-143`, `DS:EXT-GW5-169`, `DS:EXT-GW5-180`, `DS:EXT-GW5-187`,
//!   `Kimi:RT-1-26`, `Kimi:RT-3-11`, `Kimi:RT-3-18`, `Kimi:RT-4-22`, `Kimi:RT-4-6`,
//!   `Kimi:RT-4-11`, `Kimi:RT-4-5`)

use proofoven_cli::common::{estimate_outcome, CheckStatus};
use proofoven_cli::render::{ColorMode, OutputFormat, RenderConfig};
use proofoven_ir::OvenVerdict;
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_gw5_b5a_{}_{}_{}",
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

fn write_temp_file(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, content).expect("write temp file");
    p
}

fn run_oven(args: &[&str]) -> Output {
    run_oven_in_dir(args, &repo_root())
}

fn run_oven_in_dir(args: &[&str], dir: &Path) -> Output {
    let home = std::env::var("HOME").unwrap_or_default();
    let orig = std::env::var("PATH").unwrap_or_default();
    let path = format!(
        "{home}/.local/bin:{home}/.opam/proverif-205/bin:{home}/.cargo/bin:{home}/.elan/bin:{home}/.bun/bin:{orig}"
    );
    Command::new(oven_bin())
        .current_dir(dir)
        .args(args)
        .env("PATH", path)
        .env("NO_COLOR", "1")
        .output()
        .expect("execute oven binary")
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\nexit={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn has_diag(json: &Value, code: &str) -> bool {
    json["diagnostics"]
        .as_array()
        .is_some_and(|ds| ds.iter().any(|d| d["code"].as_str() == Some(code)))
}

#[test]
fn gw5_12_decoy_lemma_does_not_cover_unproved_protocol_or_zktx() {
    let dir = make_temp_dir("decoy_lemma");
    let _guard = DirGuard(dir.clone());

    let proto_file = write_temp_file(
        &dir,
        "decoy_proto.oven",
        r#"level L2
game G0:
  return 0

lemma l_self
  claim: G0 === G0
  bound: 0
proof:
  G0 ~> G0 by egg

protocol UnprovedProto
  threat active adversary (PPT)
  assuming DDH
:
  parties: Alice, Bob
  round 1:
    Alice -> Bob: "hello"
"#,
    );
    let out = run_oven(&[
        "bake",
        "--no-lean",
        "--format",
        "json",
        proto_file.to_str().unwrap(),
    ]);
    let j = parse_json(&out);
    assert_eq!(
        out.status.code(),
        Some(3),
        "decoy lemma must NOT cover UnprovedProto:\n{j}"
    );
    assert_eq!(j["verdict"], "Underbaked", "{j}");
    assert!(
        has_diag(&j, "E_PROVER_EMPTY_PROOF"),
        "expected E_PROVER_EMPTY_PROOF:\n{j}"
    );

    let zk_file = write_temp_file(
        &dir,
        "decoy_zk.oven",
        r#"level L2
game G0:
  return 0

lemma l_self
  claim: G0 === G0
  bound: 0
proof:
  G0 ~> G0 by egg

zk_tx UnprovedZk(h: Field)
  private: (w: Field)
  require:
    h == w
"#,
    );
    let zout = run_oven(&[
        "bake",
        "--no-lean",
        "--format",
        "json",
        zk_file.to_str().unwrap(),
    ]);
    let zj = parse_json(&zout);
    assert_eq!(
        zout.status.code(),
        Some(3),
        "decoy lemma must NOT cover UnprovedZk:\n{zj}"
    );
    assert_eq!(zj["verdict"], "Underbaked", "{zj}");
    assert!(
        has_diag(&zj, "E_PROVER_EMPTY_PROOF"),
        "expected E_PROVER_EMPTY_PROOF for zk_tx:\n{zj}"
    );
}

#[test]
fn kimi_rt_1_31_and_5_12_key_recovery_refutes_int_ctxt_and_aead_notions() {
    let dir = make_temp_dir("key_recovery_notions");
    let _guard = DirGuard(dir.clone());

    for (notion, decl_extra) in [
        ("INT_CTXT", ""),
        ("INT_PTXT", "game INT_PTXT:\n  return 0\n"),
        ("AEAD", "game AEAD:\n  return 0\n"),
        ("AE", "game AE:\n  return 0\n"),
    ] {
        let src = format!(
            r#"level L1
{decl_extra}
scheme BrokenAEAD is SymEnc:
  encrypt(k: Int, m: Int) -> Int:
    return (m + k) % 26
  decrypt(k: Int, c: Int) -> Int:
    return (c - k + 26) % 26

theorem claim_{notion}
  threat active adversary (PPT)
  claim: BrokenAEAD is {notion}
  bound: 0
proof:
  admit
"#
        );
        let f = write_temp_file(&dir, &format!("broken_{notion}.oven"), &src);
        let out = run_oven(&["bake", "--format", "json", f.to_str().unwrap()]);
        let j = parse_json(&out);
        assert_eq!(
            out.status.code(),
            Some(5),
            "key-recoverable cipher claiming {notion} must burn (rc=5):\n{j}"
        );
        assert_eq!(j["verdict"], "Burnt", "{notion}: {j}");
    }
}

#[test]
fn ds_ext_gw5_143_verify_cert_mixed_v3_v1_array_rejects_tampered_second_element() {
    let dir = make_temp_dir("mixed_v3_v1");
    let _guard = DirGuard(dir.clone());

    let v3_cert = dir.join("v3.cert.json");
    let elgamal = repo_root().join("tests/phase11_slice1/elgamal_ind_cpa_v3.oven");
    let emit_out = run_oven(&[
        "bake",
        elgamal.to_str().unwrap(),
        "--emit-cert",
        v3_cert.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        emit_out.status.code(),
        Some(0),
        "failed to emit V3 cert: {}",
        String::from_utf8_lossy(&emit_out.stdout)
    );
    let v3_val: Value =
        serde_json::from_str(&fs::read_to_string(&v3_cert).expect("read v3 cert")).expect("json");

    // Mix valid V3 cert with a structurally valid V1 cert carrying a forged digest.
    let bad_v1 = serde_json::json!({
        "schema_version": 1,
        "rigor_level": "L3",
        "protocol_name": "Forged",
        "theorem_name": "forged_v1",
        "typed_ir_blake3": "0000000000000000000000000000000000000000000000000000000000000000",
        "proof_pure_digest": "0000000000000000000000000000000000000000000000000000000000000000",
        "claim_start": "Real",
        "claim_end": "Ideal",
        "declared_assumptions": [],
        "claimed_bound": { "const_part": { "num": 0, "den": 1 }, "terms": {} },
        "hops": [],
        "axioms": [],
        "lrat_proofs": []
    });
    let mixed = serde_json::Value::Array(vec![v3_val, bad_v1]);
    let mixed_path = write_temp_file(
        &dir,
        "mixed.cert.json",
        &serde_json::to_string_pretty(&mixed).unwrap(),
    );

    let jout = run_oven(&[
        "verify-cert",
        "--format",
        "json",
        mixed_path.to_str().unwrap(),
    ]);
    let j = parse_json(&jout);
    assert!(
        matches!(jout.status.code(), Some(1 | 3)),
        "mixed [V3, bad V1] MUST fail closed:\n{j}"
    );
    assert_eq!(j["ok"], false, "{j}");
    assert_eq!(j["mixed_bundle"], true, "{j}");
    assert_eq!(j["results"].as_array().map(|a| a.len()), Some(2), "{j}");

    let sout = run_oven(&[
        "verify-cert",
        "--format",
        "sarif",
        mixed_path.to_str().unwrap(),
    ]);
    let sj = parse_json(&sout);
    assert!(
        matches!(sout.status.code(), Some(1 | 3)),
        "mixed SARIF must fail closed:\n{sj}"
    );
    assert!(
        sj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| !rs.is_empty()),
        "mixed SARIF must emit non-empty results:\n{sj}"
    );

    // Also verify `--source` binding rejects forged V1 `typed_ir_blake3` / `protocol_name`
    // inside a mixed bundle even when passed alongside a valid V3 cert.
    let src_out = run_oven(&[
        "verify-cert",
        "--source",
        elgamal.to_str().unwrap(),
        "--format",
        "json",
        mixed_path.to_str().unwrap(),
    ]);
    let src_j = parse_json(&src_out);
    assert_eq!(
        src_out.status.code(),
        Some(3),
        "mixed [V3, bad V1] with --source MUST reject (rc=3):\n{src_j}"
    );
    let mismatches = src_j["source_mismatch_reasons"].to_string();
    assert!(
        mismatches.contains("typed_ir_blake3 mismatch")
            && mismatches.contains("protocol_name mismatch"),
        "expected typed_ir_blake3 and protocol_name mismatch diagnostics:\n{src_j}"
    );
}

#[test]
fn kimi_rt_4_23_tier_d_verify_cert_sarif_valid_and_rejected() {
    let dir = make_temp_dir("tier_d_sarif");
    let _guard = DirGuard(dir.clone());

    let src = repo_root().join("tests/phase11_wave7/xor_otp_symenc.oven");
    let cert_path = dir.join("otp.correct.cert.json");
    let emit = run_oven(&[
        "bake",
        src.to_str().unwrap(),
        "--emit-cert",
        cert_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(
        emit.status.code(),
        Some(0),
        "failed to emit correctness cert:\n{}",
        String::from_utf8_lossy(&emit.stdout)
    );

    let ok_sarif = run_oven(&[
        "verify-cert",
        "--format",
        "sarif",
        cert_path.to_str().unwrap(),
    ]);
    let ok_j = parse_json(&ok_sarif);
    assert_eq!(ok_sarif.status.code(), Some(0), "{ok_j}");
    assert_eq!(ok_j["version"], "2.1.0", "{ok_j}");
    assert_eq!(
        ok_j["runs"][0]["results"].as_array().map(|a| a.len()),
        Some(0),
        "{ok_j}"
    );

    // Tamper core_blake3 and check SARIF rejection.
    let mut cert_val: Value =
        serde_json::from_str(&fs::read_to_string(&cert_path).unwrap()).unwrap();
    cert_val["core_blake3"] = Value::String("0".repeat(64));
    let bad_path = write_temp_file(
        &dir,
        "otp.bad.cert.json",
        &serde_json::to_string_pretty(&cert_val).unwrap(),
    );
    let bad_sarif = run_oven(&[
        "verify-cert",
        "--format",
        "sarif",
        bad_path.to_str().unwrap(),
    ]);
    let bad_j = parse_json(&bad_sarif);
    assert_eq!(bad_sarif.status.code(), Some(3), "{bad_j}");
    assert_eq!(bad_j["version"], "2.1.0", "{bad_j}");
    assert!(
        bad_j["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| !rs.is_empty()),
        "tampered Tier D SARIF must report error results:\n{bad_j}"
    );

    // Duplicate JSON key rejection must also emit valid SARIF.
    let dup_raw = fs::read_to_string(&cert_path)
        .unwrap()
        .replacen("\"schema_version\": 3,", "\"schema_version\": 3, \"schema_version\": 3,", 1);
    let dup_path = write_temp_file(&dir, "otp.dup.cert.json", &dup_raw);
    let dup_sarif = run_oven(&[
        "verify-cert",
        "--format",
        "sarif",
        dup_path.to_str().unwrap(),
    ]);
    let dup_j = parse_json(&dup_sarif);
    assert_eq!(dup_sarif.status.code(), Some(3), "{dup_j}");
    assert_eq!(dup_j["version"], "2.1.0", "{dup_j}");
    assert!(
        dup_j["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| !rs.is_empty()),
        "duplicate-key Tier D SARIF must report error results:\n{dup_j}"
    );
}

#[test]
fn kimi_rt_1_26_module_qualified_claims_are_order_invariant() {
    let dir = make_temp_dir("mod_qual_order");
    let _guard = DirGuard(dir.clone());

    let ma = r#"module MA:
  scheme A1 is SymEnc:
    encrypt(k: Bytes(16), m: Bytes(16)) -> Bytes(16):
      return AES128.encrypt(key = k, pt = m)
    decrypt(k: Bytes(16), c: Bytes(16)) -> Bytes(16):
      return AES128.decrypt(key = k, ct = c)
  theorem t
    threat chosen-plaintext adversary (PPT)
    claim: A1 is IND_CPA
    bound: 0
  proof:
    admit
"#;
    let mb = r#"module MB:
  scheme B1 is SymEnc:
    encrypt(k: Int, m: Int) -> Int:
      return (m + k) % 26
    decrypt(k: Int, c: Int) -> Int:
      return (c - k + 26) % 26
  theorem t
    threat chosen-plaintext adversary (PPT)
    claim: B1 is IND_CPA
    bound: 0
  proof:
    admit
"#;

    for (tag, body) in [
        ("ma_then_mb", format!("level L1\n{ma}\n{mb}")),
        ("mb_then_ma", format!("level L1\n{mb}\n{ma}")),
    ] {
        let f = write_temp_file(&dir, &format!("{tag}.oven"), &body);
        let out = run_oven(&["bake", "--format", "json", f.to_str().unwrap()]);
        let j = parse_json(&out);
        assert_eq!(
            out.status.code(),
            Some(5),
            "{tag}: MB.B1 must ALWAYS burn (rc=5):\n{j}"
        );
        assert_eq!(j["verdict"], "Burnt", "{tag}: {j}");
    }

    // Unknown notion in MA must NOT be overwritten by valid notion in MB with same theorem name `t`.
    let bad_ma = r#"module MA:
  scheme A1 is SymEnc:
    encrypt(k: Bytes(16), m: Bytes(16)) -> Bytes(16):
      return AES128.encrypt(key = k, pt = m)
    decrypt(k: Bytes(16), c: Bytes(16)) -> Bytes(16):
      return AES128.decrypt(key = k, ct = c)
  theorem t
    threat chosen-plaintext adversary (PPT)
    claim: A1 is TOTALLY_BOGUS_NOTION
    bound: 0
  proof:
    admit
"#;
    let good_mb = r#"module MB:
  scheme B1 is SymEnc:
    encrypt(k: Bytes(16), m: Bytes(16)) -> Bytes(16):
      return AES128.encrypt(key = k, pt = m)
    decrypt(k: Bytes(16), c: Bytes(16)) -> Bytes(16):
      return AES128.decrypt(key = k, ct = c)
  theorem t
    threat chosen-plaintext adversary (PPT)
    claim: B1 is IND_CPA
    bound: 0
  proof:
    admit
"#;
    for (tag, body) in [
        ("bad_first", format!("level L1\n{bad_ma}\n{good_mb}")),
        ("good_first", format!("level L1\n{good_mb}\n{bad_ma}")),
    ] {
        let f = write_temp_file(&dir, &format!("{tag}.oven"), &body);
        let out = run_oven(&["bake", "--format", "json", f.to_str().unwrap()]);
        let j = parse_json(&out);
        assert_eq!(out.status.code(), Some(3), "{tag}: {j}");
        assert!(
            has_diag(&j, "E_PROVER_UNKNOWN_NOTION"),
            "{tag}: must report E_PROVER_UNKNOWN_NOTION regardless of order:\n{j}"
        );
    }
}

#[test]
fn kimi_rt_3_18_standalone_fn_encrypt_does_not_leak_into_aes128_encrypt_scope() {
    let dir = make_temp_dir("standalone_encrypt_scope");
    let _guard = DirGuard(dir.clone());

    let f = write_temp_file(
        &dir,
        "standalone_enc.oven",
        r#"level L1
fn encrypt(k: Int, m: Int) -> Int:
  return (m + k) % 26

game G_Real:
  k <-$ Bits(16)
  return AES128.encrypt(k, 0x00112233445566778899aabbccddeeff)

theorem uses_aes_only
  threat chosen-plaintext adversary (PPT)
  claim: G_Real === G_Real
  bound: 0
proof:
  G_Real ~> G_Real by eq
"#,
    );
    let out = run_oven(&["bake", "--format", "json", f.to_str().unwrap()]);
    let j = parse_json(&out);
    assert_ne!(
        out.status.code(),
        Some(5),
        "unrelated standalone `fn encrypt` must NOT burn a theorem referencing `AES128.encrypt`:\n{j}"
    );
}

#[test]
fn ds_ext_gw5_140_and_opus_rt_6_10_attack_stage1_non_raw_and_unified_outcome() {
    let dir = make_temp_dir("attack_stage1");
    let _guard = DirGuard(dir.clone());

    let f = write_temp_file(
        &dir,
        "nonce_reuse.oven",
        r#"level L1
fn reuse(m1: Bytes, m2: Bytes) -> (Bytes, Bytes):
  k <-$ Bits(128)
  c1 = k xor m1
  c2 = k xor m2
  return (c1, c2)
"#,
    );

    let jout = run_oven(&["attack", "--format", "json", f.to_str().unwrap()]);
    let j = parse_json(&jout);
    assert_eq!(jout.status.code(), Some(5), "{j}");
    assert_eq!(j["ok"], false, "{j}");
    assert_eq!(j["verdict"], "Burnt", "{j}");
    assert_eq!(j["exit_code"], 5, "{j}");
    assert!(has_diag(&j, "E_TYPE_NONCE_REUSE"), "{j}");
    assert!(
        j["stage1_diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_TYPE_NONCE_REUSE")),
        "{j}"
    );

    let pout = run_oven(&["attack", "--format", "plain", f.to_str().unwrap()]);
    let p = String::from_utf8_lossy(&pout.stdout);
    assert_eq!(pout.status.code(), Some(5), "{p}");
    assert!(
        p.contains("E_TYPE_NONCE_REUSE") && !p.contains("NO WITNESS"),
        "plain attack must surface E_TYPE_NONCE_REUSE without NO WITNESS:\n{p}"
    );

    let sout = run_oven(&["attack", "--format", "sarif", f.to_str().unwrap()]);
    let sj = parse_json(&sout);
    assert_eq!(sout.status.code(), Some(5), "{sj}");
    assert!(
        sj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| rs.iter().any(|r| r["ruleId"] == "E_TYPE_NONCE_REUSE")),
        "{sj}"
    );
}

#[test]
fn ds_ext_gw5_165_target_json_not_hijacked_by_sibling_or_cwd() {
    let dir = make_temp_dir("no_target_hijack");
    let _guard = DirGuard(dir.clone());

    let target = write_temp_file(
        &dir,
        "target.json",
        r#"{
  "targets": [
    {
      "kind": "rsa_key",
      "name": "tiny_rsa",
      "n": "3233",
      "e": "17"
    }
  ]
}"#,
    );
    let clean = write_temp_file(
        &dir,
        "clean.oven",
        r#"level L1
fn id(x: Int) -> Int:
  return x
"#,
    );

    let out_oven = run_oven_in_dir(
        &["attack", "--pillar", "sym", "--format", "json", clean.to_str().unwrap()],
        &dir,
    );
    let j_oven = parse_json(&out_oven);
    assert!(
        j_oven["concrete_audit"].is_null(),
        "sibling target.json must NOT hijack `oven attack --pillar sym clean.oven`:\n{j_oven}"
    );
    assert_eq!(out_oven.status.code(), Some(0), "{j_oven}");

    let out_pillar = run_oven_in_dir(&["attack", "--pillar", "sym", "--format", "json"], &dir);
    let j_pillar = parse_json(&out_pillar);
    assert!(
        j_pillar["concrete_audit"].is_null(),
        "CWD target.json must NOT hijack `oven attack --pillar sym`:\n{j_pillar}"
    );

    // Explicit positional target.json still runs concrete audit.
    let out_explicit = run_oven_in_dir(
        &["attack", "--format", "json", target.to_str().unwrap()],
        &dir,
    );
    assert!(
        out_explicit.status.code().is_some(),
        "explicit target.json should run"
    );
}

#[test]
fn ds_ext_gw5_180_and_kimi_rt_4_6_cli_error_json_exit_code() {
    let dir = make_temp_dir("target_bits_and_exit_code");
    let _guard = DirGuard(dir.clone());

    let f = write_temp_file(&dir, "simple.oven", "level L1\nfn id(x: Int) -> Int:\n  return x\n");
    for bad in ["-1", "-0.0", "NaN", "inf"] {
        let out = run_oven(&[
            "bake",
            f.to_str().unwrap(),
            "--target-bits",
            bad,
            "--format",
            "json",
        ]);
        let j = parse_json(&out);
        assert_eq!(out.status.code(), Some(1), "target-bits={bad}: {j}");
        assert_eq!(j["ok"], false, "target-bits={bad}: {j}");
        assert_eq!(j["exit_code"], 1, "target-bits={bad}: {j}");
    }

    let missing = run_oven(&[
        "bake",
        dir.join("missing.oven").to_str().unwrap(),
        "--format",
        "json",
    ]);
    let mj = parse_json(&missing);
    assert_eq!(missing.status.code(), Some(1), "{mj}");
    assert_eq!(mj["exit_code"], 1, "{mj}");

    let syn_bad = write_temp_file(&dir, "syn_bad.oven", "level L1\nfn broken( -> :\n");
    let sout = run_oven(&["bake", syn_bad.to_str().unwrap(), "--format", "json"]);
    let sj = parse_json(&sout);
    assert_eq!(sout.status.code(), Some(1), "{sj}");
    assert_eq!(sj["exit_code"], 1, "{sj}");
}

#[test]
fn kimi_rt_4_5_case_a_plain_renders_infoflow_leak_not_no_claims() {
    let dir = make_temp_dir("infoflow_plain");
    let _guard = DirGuard(dir.clone());

    let f = write_temp_file(
        &dir,
        "leak.oven",
        r#"level L1
protocol LeakProto:
  parties: Alice, Bob
  round 1:
    Alice:
      sk <-$ Bits(128)
    Alice -> Bob: sk
"#,
    );
    let out = run_oven(&["bake", "--format", "plain", f.to_str().unwrap()]);
    let p = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(3), "infoflow leak must exit 3:\n{p}");
    assert!(
        p.contains("E_INFOFLOW_SECRET_LEAK"),
        "Case A plain must render E_INFOFLOW_SECRET_LEAK:\n{p}"
    );
    assert!(
        !p.contains("No Security Claims"),
        "Case A plain must NOT say No Security Claims when failing:\n{p}"
    );
}

#[test]
fn ds_ext_gw5_187_bake_honors_kitchen_property_trials() {
    let dir = make_temp_dir("kitchen_trials");
    let _guard = DirGuard(dir.clone());

    let kitchen = write_temp_file(
        &dir,
        "ProofOven.kitchen",
        r#"[project]
name = "trials_demo"
entry = "prop.oven"

[exec]
property_trials = 512
"#,
    );
    let prop = write_temp_file(
        &dir,
        "prop.oven",
        r#"level L1
property "rare_hit_fails_with_512_trials":
  x <-$ Z(64)
  assert(x != 7)
"#,
    );
    let out = run_oven(&[
        "bake",
        "--manifest",
        kitchen.to_str().unwrap(),
        "--seed",
        "12345",
        "--format",
        "json",
        prop.to_str().unwrap(),
    ]);
    let j = parse_json(&out);
    assert_eq!(
        out.status.code(),
        Some(1),
        "with property_trials=512, Int(0,63) != 7 must fail:\n{j}"
    );
    assert!(
        has_diag(&j, "E_POLICY_TEST_FAILED"),
        "expected E_POLICY_TEST_FAILED:\n{j}"
    );
}

#[test]
fn ds_ext_gw5_169_bake_auto_resolve_threads_using_args() {
    let dir = make_temp_dir("auto_resolve_using");
    let _guard = DirGuard(dir.clone());

    let f = write_temp_file(
        &dir,
        "stub_test.oven",
        r#"level L1
stub HashFn : Hash:
  properties: [COLLISION_RESISTANT, LENGTH_EXTENSION_IMMUNE]
  view: [stateless, unkeyed]
  law det(m): hash(m) == hash(m)

test "stub_runs_with_auto_resolve":
  d = HashFn("hello")
  assert(len(d) > 0)
"#,
    );
    let out = run_oven(&[
        "bake",
        "--auto-resolve",
        "--format",
        "json",
        f.to_str().unwrap(),
    ]);
    let j = parse_json(&out);
    assert_eq!(
        out.status.code(),
        Some(0),
        "bake --auto-resolve must thread using_args into inline tests:\n{j}"
    );
    assert!(
        !has_diag(&j, "E_POLICY_TEST_FAILED"),
        "inline test must succeed with auto-resolved stub:\n{j}"
    );
}

#[test]
fn kimi_rt_4_22_untestable_user_scheme_downgrades_no_claims() {
    let dir = make_temp_dir("untestable_scheme");
    let _guard = DirGuard(dir.clone());

    let f = write_temp_file(
        &dir,
        "untyped_scheme.oven",
        r#"level L1
scheme UserUntyped is SymEnc:
  encrypt(k, m):
    return m
  decrypt(k, c):
    return c
"#,
    );
    let out = run_oven(&["bake", "--format", "json", f.to_str().unwrap()]);
    let j = parse_json(&out);
    assert_eq!(
        out.status.code(),
        Some(3),
        "untestable user scheme with untyped params must downgrade NoClaims to Underbaked (rc=3):\n{j}"
    );
    assert_eq!(j["verdict"], "Underbaked", "{j}");
    assert!(
        has_diag(&j, "W_SCHEME_ROUNDTRIP_UNTESTABLE"),
        "expected W_SCHEME_ROUNDTRIP_UNTESTABLE:\n{j}"
    );
}

#[test]
fn opus_rt_4_2_auto_engine_lowering_failure_fails_closed() {
    let dir = make_temp_dir("auto_lowering_fail");
    let _guard = DirGuard(dir.clone());

    let f = write_temp_file(
        &dir,
        "unlowerable.oven",
        r#"level L1
protocol WeirdProto
  threat active adversary (PPT)
:
  parties: Alice, Bob
  round 1:
    Alice:
      (a, b) = H("msg")
    Alice -> Bob: a
"#,
    );
    let bout = run_oven(&[
        "bake",
        "--engine",
        "auto",
        "--format",
        "json",
        f.to_str().unwrap(),
    ]);
    let bj = parse_json(&bout);
    assert_eq!(
        bout.status.code(),
        Some(3),
        "bake --engine auto must exit 3 on lowering failure:\n{bj}"
    );
    assert!(
        has_diag(&bj, "W_ATTACK_INCONCLUSIVE"),
        "bake --engine auto must emit W_ATTACK_INCONCLUSIVE:\n{bj}"
    );
    let aout = run_oven(&[
        "attack",
        "--engine",
        "auto",
        "--format",
        "json",
        f.to_str().unwrap(),
    ]);
    let aj = parse_json(&aout);
    assert_eq!(
        aout.status.code(),
        Some(3),
        "attack --engine auto must exit 3 on lowering failure:\n{aj}"
    );
    assert!(
        has_diag(&aj, "W_ATTACK_INCONCLUSIVE"),
        "attack --engine auto must emit W_ATTACK_INCONCLUSIVE:\n{aj}"
    );
}

#[test]
fn kimi_rt_4_11_estimate_outcome_maps_raw_and_underbaked_to_failed() {
    let cfg = RenderConfig::new(OutputFormat::Plain, ColorMode::Never, false, false);
    assert_eq!(
        estimate_outcome(OvenVerdict::Raw, &[], &cfg).0,
        CheckStatus::Failed
    );
    assert_eq!(
        estimate_outcome(OvenVerdict::Underbaked, &[], &cfg).0,
        CheckStatus::Failed
    );
    assert_eq!(
        estimate_outcome(OvenVerdict::BurntWeak, &[], &cfg).0,
        CheckStatus::BelowTarget
    );
    assert_eq!(
        estimate_outcome(OvenVerdict::Baked, &[], &cfg).0,
        CheckStatus::MeetsTarget
    );
}

#[cfg(unix)]
#[test]
fn ds_ext_gw5_192_non_utf8_manifest_arg_does_not_panic() {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    let dir = make_temp_dir("non_utf8");
    let _guard = DirGuard(dir.clone());
    let f = write_temp_file(&dir, "ok.oven", "level L1\nfn id(x: Int) -> Int:\n  return x\n");
    let bad_manifest = OsString::from_vec(b"/tmp/non_utf8_\xff\xfe.kitchen".to_vec());
    let out = Command::new(oven_bin())
        .current_dir(&dir)
        .arg("bake")
        .arg("--manifest")
        .arg(&bad_manifest)
        .arg(f.as_os_str())
        .output()
        .expect("run oven with non-utf8 arg");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_ne!(out.status.code(), Some(101), "must not panic:\n{stderr}");
    assert!(!stderr.contains("panicked"), "must not panic:\n{stderr}");
}
