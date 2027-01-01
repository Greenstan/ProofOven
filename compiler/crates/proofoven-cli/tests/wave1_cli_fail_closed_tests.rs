use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

fn write_temp_oven(tag: &str, content: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("proofoven_wave1_cli_fail_closed_tests");
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join(format!("{tag}_{}.oven", std::process::id()));
    fs::write(&path, content).expect("write temp .oven file");
    path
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

const CLEAN_L3_THEOREM: &str = r#"level L3
import std.assump.DDH

module CleanElGamal(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  game G0:
    a <-$ Z_q
    b <-$ Z_q
    pk = a * G
    c1 = b * G
    c2 = m_val * G + b * pk
    return (pk, c1, c2)

  game G1:
    a <-$ Z_q
    b <-$ Z_q
    pk = a * G
    c1 = b * G
    c2 = m_val * G + (a * b) * G
    return (pk, c1, c2)

  game G2:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = a * G
    c1 = b * G
    c2 = m_val * G + c * G
    return (pk, c1, c2)

  reduction Red_DDH(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m_val * G + z
    return (pk, c1, c2)

  theorem clean_cpa_ddh
    assuming DDH(G)
    threat   chosen-plaintext adversary (PPT)
    claim:   G0 ~= G2
    bound:   Adv(DDH(G))
  proof:
    G0
      ~> G1 by egg                         | loss: 0
      ~> G2 by reduce DDH(G) using Red_DDH | loss: Adv(DDH(G))

  refine clean_cpa_ddh:
    profile: delta = 1, metric = br-fixed
    target:  classical 128 bits
    params:  G = P256
"#;

const CLEAN_L3_V2_THEOREM: &str = r#"level L3

module AlphaV2(secparam lambda = 128):
  game G0:
    k <-$ Bits(128)
    return k

  game G1:
    r <-$ Bits(128)
    return r

  theorem alpha_v2
    threat unbounded passive
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;

// ---------------------------------------------------------------------------
// 1. Spec 15 F1: Reserve `✓ BAKED` and `Gold / Certified` strictly for V3
// ---------------------------------------------------------------------------

#[test]
fn f1_clean_l3_theorem_downgrades_to_proofed_never_baked() {
    let file = write_temp_oven("f1_clean_l3", CLEAN_L3_THEOREM);
    let f = file.to_str().unwrap();
    let v2_file = write_temp_oven("f1_clean_l3_v2", CLEAN_L3_V2_THEOREM);
    let f_v2 = v2_file.to_str().unwrap();

    // Default bake, --certify-rust, and --cert-v2 (with accepted V1/V2 cert!) must all return
    // Proofed (NEVER Baked).
    for extra in [
        vec!["bake", f, "--format", "json"],
        vec!["bake", f, "--certify-rust", "--format", "json"],
        vec!["bake", f_v2, "--cert-v2", "--format", "json"],
    ] {
        let out = run_oven(&extra);
        assert_eq!(
            out.status.code(),
            Some(0),
            "clean L3 Proofed run should exit 0 without --strict for {extra:?}\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        assert_eq!(
            j["verdict"], "Proofed",
            "Spec 15 F1: {extra:?} must NEVER return Baked; got {j}"
        );
        assert_eq!(j["v3_semantic_certified"], false);
        let rust_certs = j["rust_certs"].as_array().expect("rust_certs array");
        assert!(
            !rust_certs.is_empty() && rust_certs.iter().all(|c| c["accepted"] == true),
            "expected structurally accepted V1/V2 cert before F1 gate for {extra:?}, got: {rust_certs:?}"
        );
        let reason = j["uncertified_reason"]
            .as_str()
            .expect("uncertified_reason must explain F1 downgrade");
        assert!(
            reason.contains("structurally checked") && reason.contains("V3 semantic"),
            "unexpected uncertified_reason for {extra:?}: {reason}"
        );
        // Linkage note for free-standing games must be surfaced in JSON output.
        let linkage = j["linkage_note"]
            .as_str()
            .expect("linkage_note must be present for free-standing game theorem");
        assert!(
            linkage.contains("free-standing") || linkage.contains("not linked"),
            "unexpected linkage_note: {linkage}"
        );
    }

    // Plain output + --strict must NEVER print `✓ BAKED` and must exit 2 (Proofed under --strict).
    let strict_out = run_oven(&["bake", f, "--strict", "--format", "plain"]);
    assert_eq!(
        strict_out.status.code(),
        Some(2),
        "Proofed under --strict must exit 2; stdout={}",
        String::from_utf8_lossy(&strict_out.stdout)
    );
    let strict_text = String::from_utf8_lossy(&strict_out.stdout);
    assert!(
        strict_text.contains("◌ PROOFED"),
        "expected ◌ PROOFED in plain output:\n{strict_text}"
    );
    assert!(
        strict_text.contains("Linkage:"),
        "expected Linkage note in plain output:\n{strict_text}"
    );
    assert!(
        !strict_text.contains("✓ BAKED"),
        "Spec 15 F1: plain output must NEVER contain `✓ BAKED`:\n{strict_text}"
    );
}

#[test]
fn f1_verify_artifact_never_awards_gold_certified_for_v1_or_v2() {
    let file = write_temp_oven("f1_artifact_l3", CLEAN_L3_THEOREM);
    let f = file.to_str().unwrap();
    let v2_file = write_temp_oven("f1_artifact_l3_v2", CLEAN_L3_V2_THEOREM);
    let f_v2 = v2_file.to_str().unwrap();
    let svg_path = file.with_extension("badge.svg");

    for extra in [
        vec![
            "verify-artifact",
            f,
            "--format",
            "json",
            "--out-badge",
            svg_path.to_str().unwrap(),
        ],
        vec!["verify-artifact", f_v2, "--cert-v2", "--format", "json"],
    ] {
        let out = run_oven(&extra);
        assert_eq!(
            out.status.code(),
            Some(0),
            "clean L3 verify-artifact should exit 0 for {extra:?}\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], true);
        assert_eq!(j["certificates_verified"], 1);
        assert_eq!(j["certificates_failed"], 0);
        assert_eq!(
            j["badge_tier"], "Silver / Functional",
            "Spec 15 F1: verify-artifact must NOT award Gold / Certified; got {j}"
        );
        assert_ne!(j["badge_tier"], "Gold / Certified");
        let label = j["badge_label"].as_str().unwrap_or("");
        assert!(
            label.contains("Structurally Checked (V3 Pending)"),
            "expected 'Structurally Checked (V3 Pending)' in badge_label, got: {label}"
        );
        assert!(
            !label.contains("L3 Certified"),
            "badge_label must NEVER say 'L3 Certified' under F1, got: {label}"
        );
    }

    let svg = fs::read_to_string(&svg_path).expect("badge svg must be written");
    assert!(
        svg.contains("Structurally Checked (V3 Pending)"),
        "SVG badge must state Structurally Checked (V3 Pending):\n{svg}"
    );
    assert!(
        !svg.contains("L3 Certified"),
        "SVG badge must NEVER claim 'L3 Certified' under F1:\n{svg}"
    );

    // Broken / failing file must still receive `Failed` badge tier.
    let bad_file = write_temp_oven(
        "f1_artifact_bad",
        r#"level L3
theorem broken_admit
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by admit("unfinished") | loss: 0
"#,
    );
    let bad_out = run_oven(&[
        "verify-artifact",
        bad_file.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_ne!(bad_out.status.code(), Some(0));
    let bad_j = parse_json(&bad_out);
    assert_eq!(bad_j["ok"], false);
    assert_eq!(bad_j["badge_tier"], "Failed");
}

#[test]
fn f1_run_must_fail_script_exits_zero_with_zero_baked() {
    let script = repo_root().join("specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh");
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
        "run_must_fail.sh must exit 0 (zero ✓ BAKED verdicts)\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("WRONG"),
        "run_must_fail.sh flagged a WRONG fixture:\n{stdout}"
    );
}

// ---------------------------------------------------------------------------
// 2. Spec 15 F6: `--level Lk` enforces the FULL rule set of `Lk`
// ---------------------------------------------------------------------------

#[test]
fn f6_level_l3_on_l0_file_enforces_l3_admit_forbidden() {
    let l0_admit = write_temp_oven(
        "f6_l0_with_admit",
        r#"level L0

module DraftMod(secparam lambda = 128):
  game G0:
    return 0
  game G1:
    return 1

  theorem draft_thm
    threat chosen-plaintext adversary (PPT)
    claim: G0 ~= G1
    bound: 0
  proof:
    G0 ~> G1 by admit("gap") | loss: 0
"#,
    );
    let f = l0_admit.to_str().unwrap();

    // Baking at native L0 (outside repo `ProofOven.kitchen`, which sets `[project] level = "L1"`) allows admit (ParBaked).
    let l0_out = Command::new(oven_bin())
        .current_dir(l0_admit.parent().expect("temp parent dir"))
        .args(["bake", f, "--format", "json"])
        .output()
        .expect("failed to execute oven binary");
    let l0_j = parse_json(&l0_out);
    assert_eq!(l0_j["level"], "L0");
    assert_ne!(l0_j["verdict"], "Underbaked");

    // Baking with `--level L3` must enforce the FULL L3 rule set -> E_L3_ADMIT_FORBIDDEN (Underbaked).
    let l3_out = run_oven(&["bake", f, "--level", "L3", "--format", "json"]);
    assert_eq!(
        l3_out.status.code(),
        Some(3),
        "expected exit 3 (Underbaked) for L0 admit baked with --level L3; stdout={}",
        String::from_utf8_lossy(&l3_out.stdout)
    );
    let l3_j = parse_json(&l3_out);
    assert_eq!(l3_j["level"], "L3");
    assert_eq!(l3_j["verdict"], "Underbaked");
    let diags = l3_j["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        diags.iter().any(|d| d["code"] == "E_L3_ADMIT_FORBIDDEN"),
        "expected E_L3_ADMIT_FORBIDDEN in diagnostics, got: {diags:?}"
    );

    // Conversely, `--level L0` must NEVER lower an L3 file's level.
    let l3_admit = write_temp_oven(
        "f6_l3_no_downgrade",
        r#"level L3

module StrictMod(secparam lambda = 128):
  game G0:
    return 0
  game G1:
    return 1

  theorem strict_thm
    threat chosen-plaintext adversary (PPT)
    claim: G0 ~= G1
    bound: 0
  proof:
    G0 ~> G1 by admit("gap") | loss: 0
"#,
    );
    let no_down = run_oven(&[
        "bake",
        l3_admit.to_str().unwrap(),
        "--level",
        "L0",
        "--format",
        "json",
    ]);
    assert_eq!(no_down.status.code(), Some(3));
    let nd_j = parse_json(&no_down);
    assert_eq!(nd_j["level"], "L3");
    assert_eq!(nd_j["verdict"], "Underbaked");
}

// ---------------------------------------------------------------------------
// 3. TOOL-02: Plugin schema validation, severity honoring, honest static labeling
// ---------------------------------------------------------------------------

#[test]
fn tool02_invalid_plugin_schemas_emit_e_plugin_invalid_schema() {
    let cases = [
        (
            "unknown_key",
            r#"level L1
detector BadKey on ProtoIR:
  code = "E_POLICY_TEST"
  severity = "error"
  unknown_key = 42
"#,
        ),
        (
            "invalid_severity_enum",
            r#"level L1
detector BadSevEnum on ProtoIR:
  code = "E_POLICY_TEST"
  severity = "fatal"
  require_verify = true
"#,
        ),
        (
            "invalid_severity_type",
            r#"level L1
detector BadSevType on ProtoIR:
  severity = 123
  require_verify = true
"#,
        ),
        (
            "invalid_bool_type",
            r#"level L1
detector BadBool on ProtoIR:
  severity = "error"
  require_verify = "yes"
"#,
        ),
        (
            "invalid_int_type",
            r#"level L1
detector BadInt on ProtoIR:
  severity = "error"
  min_secparam = "128"
"#,
        ),
        (
            "bogus_layer",
            r#"level L1
attack_model BadLayer on totally_bogus_layer:
  severity = "error"
  forbid = ["SHA1"]
"#,
        ),
        (
            "empty_layer",
            r#"level L1
detector MissingLayer:
  code = "E_DET_BARE"
  min_secparam = 128
"#,
        ),
    ];

    for (tag, src) in cases {
        let f = write_temp_oven(&format!("tool02_{tag}"), src);
        let fp = f.to_str().unwrap();

        // Must fail in `oven attack` with exit 1 (`Raw`) and `E_PLUGIN_INVALID_SCHEMA`.
        let atk = run_oven(&["attack", fp, "--format", "json"]);
        assert_eq!(
            atk.status.code(),
            Some(1),
            "case `{tag}` must exit 1 (Raw) in `oven attack`; stdout={}",
            String::from_utf8_lossy(&atk.stdout)
        );
        let j = parse_json(&atk);
        assert_eq!(j["verdict"], "Raw", "case `{tag}` verdict");
        let diags = j["diagnostics"].as_array().expect("diagnostics array");
        assert!(
            diags.iter().any(|d| d["code"] == "E_PLUGIN_INVALID_SCHEMA"),
            "case `{tag}` expected E_PLUGIN_INVALID_SCHEMA, got: {diags:?}"
        );

        // Must also fail in `oven bake` with exit 1 (`Raw`) and `E_PLUGIN_INVALID_SCHEMA`.
        let bk = run_oven(&["bake", fp, "--format", "json"]);
        assert_eq!(
            bk.status.code(),
            Some(1),
            "case `{tag}` must exit 1 (Raw) in `oven bake`; stdout={}",
            String::from_utf8_lossy(&bk.stdout)
        );
        let bj = parse_json(&bk);
        assert_eq!(bj["verdict"], "Raw", "case `{tag}` bake verdict");
        let bdiags = bj["diagnostics"].as_array().expect("bake diagnostics array");
        assert!(
            bdiags.iter().any(|d| d["code"] == "E_PLUGIN_INVALID_SCHEMA"),
            "case `{tag}` expected E_PLUGIN_INVALID_SCHEMA in bake, got: {bdiags:?}"
        );
    }
}

#[test]
fn tool02_warning_severity_exits_zero_and_static_forbid_is_honestly_labeled() {
    // 1. severity = "warning" must report finding but exit 0 (NOT 5).
    let warn_file = write_temp_oven(
        "tool02_warn_plugin",
        r#"level L1

protocol UnverifiedProto:
  state: x = 0
  A -> B: x

detector WarnVerify on ProtoIR:
  code = "W_POLICY_VERIFY"
  severity = "warning"
  require_verify = true
"#,
    );
    let w_out = run_oven(&[
        "attack",
        warn_file.to_str().unwrap(),
        "--plugin",
        "WarnVerify",
        "--format",
        "json",
    ]);
    assert_eq!(
        w_out.status.code(),
        Some(0),
        "warning-only plugin must exit 0 (not 5); stdout={}",
        String::from_utf8_lossy(&w_out.stdout)
    );
    let wj = parse_json(&w_out);
    assert_eq!(wj["ok"], true);
    let w_findings = wj["plugin_audit"]["findings"]
        .as_array()
        .expect("findings array");
    assert_eq!(w_findings.len(), 1);
    assert_eq!(w_findings[0]["code"], "W_POLICY_VERIFY");
    assert_eq!(w_findings[0]["severity"], "warning");
    assert_eq!(w_findings[0]["reexecuted_verified"], false);
    assert_ne!(
        wj["plugin_audit"]["epistemic_horizon"]["verdict_label"],
        "ATTACK FOUND & RE-EXECUTED WITHIN MODEL"
    );

    // 2. Static `forbid` rule with severity = "error" exits 5, MUST set reexecuted_verified == false,
    //    and MUST NEVER print "ATTACK FOUND & RE-EXECUTED WITHIN MODEL".
    let forbid_file = write_temp_oven(
        "tool02_static_forbid",
        r#"level L1

fn legacy_enc(k, pt):
  return ECB_encrypt(k, pt)

attack_model NoEcbStatic on SymIR:
  code = "E_ATK_STATIC_ECB"
  severity = "error"
  forbid = ["ECB_encrypt"]
  repair_hint = "Use AES-GCM instead."
"#,
    );
    let f_json_out = run_oven(&[
        "attack",
        forbid_file.to_str().unwrap(),
        "--plugin",
        "NoEcbStatic",
        "--format",
        "json",
    ]);
    assert_eq!(f_json_out.status.code(), Some(5));
    let fj = parse_json(&f_json_out);
    let f_findings = fj["plugin_audit"]["findings"]
        .as_array()
        .expect("findings array");
    assert_eq!(f_findings.len(), 1);
    assert_eq!(f_findings[0]["code"], "E_ATK_STATIC_ECB");
    assert_eq!(
        f_findings[0]["reexecuted_verified"], false,
        "static `forbid` rule MUST set reexecuted_verified == false"
    );
    let label = fj["plugin_audit"]["epistemic_horizon"]["verdict_label"]
        .as_str()
        .unwrap_or("");
    assert!(
        !label.contains("ATTACK FOUND & RE-EXECUTED WITHIN MODEL"),
        "static forbid rule must NEVER claim RE-EXECUTED: {label}"
    );

    let f_plain_out = run_oven(&[
        "attack",
        forbid_file.to_str().unwrap(),
        "--plugin",
        "NoEcbStatic",
        "--format",
        "plain",
    ]);
    assert_eq!(f_plain_out.status.code(), Some(5));
    let plain_text = String::from_utf8_lossy(&f_plain_out.stdout);
    assert!(
        !plain_text.contains("ATTACK FOUND & RE-EXECUTED WITHIN MODEL"),
        "plain output for static forbid must NEVER print RE-EXECUTED:\n{plain_text}"
    );
}

// ---------------------------------------------------------------------------
// 4. TOOL-03: Stop auditing hardcoded toy AES/RSA/BV probes on unrelated files
// ---------------------------------------------------------------------------

#[test]
fn tool03_empty_file_does_not_fabricate_aes_nt_or_bv_probes() {
    let empty = write_temp_oven("tool03_empty", "level L1\nconst A = 1\n");
    let ep = empty.to_str().unwrap();

    // --pillar sym on empty file: NO AES S-box, 0 witnesses, explicit horizon note.
    let sym_out = run_oven(&["attack", ep, "--pillar", "sym", "--format", "json"]);
    assert_eq!(sym_out.status.code(), Some(0));
    let sym_j = parse_json(&sym_out);
    assert!(
        sym_j["symmetric"].is_null(),
        "empty file must NOT fabricate AES symmetric probe: {sym_j}"
    );
    assert!(
        sym_j["report"]["witnesses"]
            .as_array()
            .is_none_or(|w| w.is_empty()),
        "empty file must have 0 witnesses: {sym_j}"
    );
    let sym_notes = sym_j["horizon_notes"].as_array().expect("horizon_notes");
    assert!(
        sym_notes
            .iter()
            .any(|n| n.as_str().unwrap_or("").contains("no concrete sym targets")),
        "expected explicit sym horizon note, got: {sym_notes:?}"
    );

    // --pillar sym --certify-lrat on empty file: NO fabricated AES LRAT.
    let lrat_out = run_oven(&[
        "attack",
        ep,
        "--pillar",
        "sym",
        "--certify-lrat",
        "--format",
        "json",
    ]);
    assert_eq!(lrat_out.status.code(), Some(0));
    let lrat_j = parse_json(&lrat_out);
    assert!(
        lrat_j["symmetric"].is_null(),
        "empty file with --certify-lrat must NOT fabricate AES LRAT: {lrat_j}"
    );
    let lrat_notes = lrat_j["horizon_notes"].as_array().expect("horizon_notes");
    assert!(
        lrat_notes
            .iter()
            .any(|n| n.as_str().unwrap_or("").contains("no sbox declarations")),
        "expected note about missing sbox declarations, got: {lrat_notes:?}"
    );

    // --pillar nt on empty file: NO hardcoded N=90581 / m=42 / p=1019 probe.
    let nt_out = run_oven(&["attack", ep, "--pillar", "nt", "--format", "json"]);
    assert_eq!(nt_out.status.code(), Some(0));
    let nt_j = parse_json(&nt_out);
    assert!(
        nt_j["number_theory"].is_null(),
        "empty file must NOT fabricate hardcoded NT probe (N=90581): {nt_j}"
    );
    assert!(nt_j["concrete_audit"].is_null());
    let nt_notes = nt_j["horizon_notes"].as_array().expect("horizon_notes");
    assert!(
        nt_notes
            .iter()
            .any(|n| n.as_str().unwrap_or("").contains("no concrete nt targets")),
        "expected explicit nt horizon note, got: {nt_notes:?}"
    );

    // --pillar bv on empty file: NO hardcoded `(x xor y) xor y != x` probe.
    let bv_out = run_oven(&["attack", ep, "--pillar", "bv", "--format", "json"]);
    assert_eq!(bv_out.status.code(), Some(0));
    let bv_j = parse_json(&bv_out);
    assert!(
        bv_j["bv_audit"].is_null(),
        "empty file must NOT fabricate hardcoded BV probe: {bv_j}"
    );
    let bv_notes = bv_j["horizon_notes"].as_array().expect("horizon_notes");
    assert!(
        bv_notes
            .iter()
            .any(|n| n.as_str().unwrap_or("").contains("no concrete bv targets")),
        "expected explicit bv horizon note, got: {bv_notes:?}"
    );
}

#[test]
fn tool03_caesar_pillar_sym_finds_brk19_without_fabricating_aes() {
    let caesar_path = repo_root().join("tests/phase01/algorithms/caesar.oven");
    let out = run_oven(&[
        "attack",
        caesar_path.to_str().unwrap(),
        "--pillar",
        "sym",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(5),
        "caesar.oven --pillar sym must exit 5 (BURNT); stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    assert!(
        j["symmetric"].is_null(),
        "caesar.oven --pillar sym must NOT fabricate AES S-box output: {j}"
    );
    let witnesses = j["report"]["witnesses"]
        .as_array()
        .expect("report.witnesses array must be present for caesar.oven --pillar sym");
    assert!(
        witnesses
            .iter()
            .any(|w| w["attack_id"] == "BRK-19" && w["reexecuted_verified"] == true),
        "expected verified BRK-19 witness for caesar.oven --pillar sym, got: {witnesses:?}"
    );
}
