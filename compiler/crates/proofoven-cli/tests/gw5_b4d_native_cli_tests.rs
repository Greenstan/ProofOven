//! Spec 17 Gate G-W5 Batch 4 (B4-D) CLI integration tests:
//! - `Opus:RT-6-7`, `DS:EXT-GW5-51`, `Kimi:RT-1-12`:
//!   - `--engine native` folds `native_reports` `AttackFound` into concrete `AttackWitness`
//!     + `E_CA_ATTACK_VERIFIED` (`[EXPERIMENTAL-NATIVE-MSR]`), exiting `5` (`BURNT`) across
//!     plain/JSON/SARIF for both `attack` and `bake`.
//!   - `--engine native` folds `native_reports` `BudgetExhausted` (deep hash chain `H^13`)
//!     into `W_ATTACK_INCONCLUSIVE`, exiting `2` (`INCONCLUSIVE`) in `attack` (plain/JSON/SARIF)
//!     and `3` (`Underbaked`) in `bake` (never `rc=0 ok:true NO ATTACK FOUND` or `Proofed`).
//!   - `--engine native` `Verified` is explicitly labelled `[EXPERIMENTAL]` in plain/JSON/SARIF
//!     and never claims Tamarin/ProVerif `PROVED`.
//! - `Kimi:RT-6-12`:
//!   - Empty `PATH`/`HOME` with explicit `--engine tamarin|proverif|both` on non-protocol files
//!     (`C05_ecb_mode.oven` or inline cipher) exits `3` with `E_ENGINE_UNAVAILABLE` in both
//!     `attack` and `bake` (never silently returning native `BRK-23` or `NoClaims` `ok:true`).
//!   - Empty `PATH`/`HOME` with default `--engine auto` on `G05_nslpk_fixed_standing.oven`
//!     exits `3` with `E_ENGINE_UNAVAILABLE` (not `rc=2` `INCONCLUSIVE`).
//! - `Kimi:RT-4-5`:
//!   - Case A plain `oven bake` on a leaking protocol with no theorem exits `3`, renders a
//!     `Diagnostics` section with `E_INFOFLOW_SECRET_LEAK`, and uses truthful status/title
//!     (never `"No Security Claims"` or `"No security claims found to bake"`).

use serde_json::Value;
use std::fs;
use std::path::PathBuf;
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
        .unwrap()
        .as_nanos();
    let p = std::env::temp_dir().join(format!(
        "proofoven_gw5_b4d_{tag}_{}_{}",
        std::process::id(),
        nanos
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
        .expect("failed to execute oven")
}

fn run_oven_no_path(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", "")
        .env("HOME", "/nonexistent-po-b4d-home")
        .args(args)
        .output()
        .expect("failed to execute oven with empty PATH/HOME")
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
        panic!(
            "invalid JSON stdout ({e})\nstatus={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

#[test]
fn opus_rt67_native_engine_leaking_protocol_exits_5_all_formats() {
    let dir = make_temp_dir("native_leak");
    let _guard = DirGuard(dir.clone());
    let file = dir.join("native_leak.oven");
    fs::write(
        &file,
        r#"level L1
protocol NativePlainLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      s <-$ Bits(128)
    Alice -> Bob: s
"#,
    )
    .unwrap();
    let f = file.to_str().unwrap();

    // `oven attack --engine native` across plain / JSON / SARIF -> rc=5 BURNT.
    let atk_plain = run_oven(&["attack", "--engine", "native", "--format", "plain", f]);
    let ap = String::from_utf8_lossy(&atk_plain.stdout);
    assert_eq!(
        atk_plain.status.code(),
        Some(5),
        "attack --engine native on leaking proto expected rc=5\nstdout:\n{ap}\nstderr:\n{}",
        String::from_utf8_lossy(&atk_plain.stderr)
    );
    assert!(
        ap.contains("EXPERIMENTAL-NATIVE-MSR")
            && ap.contains("SYM-NATIVE-MSR-")
            && ap.contains("E_CA_ATTACK_VERIFIED"),
        "plain attack output must label native MSR attack:\n{ap}"
    );
    assert!(
        !ap.contains("NO ATTACK FOUND") && !ap.contains("SYMBOLIC PROVED"),
        "plain attack output must not claim clean/proved:\n{ap}"
    );

    let atk_json = run_oven(&["attack", "--engine", "native", "--format", "json", f]);
    assert_eq!(atk_json.status.code(), Some(5));
    let aj = parse_json(&atk_json);
    assert_eq!(aj["ok"], false, "{aj}");
    assert_eq!(aj["exit_code"], 5, "{aj}");
    assert_eq!(aj["verdict"], "Burnt", "{aj}");
    assert_eq!(aj["symbolic_engines"]["engine_requested"], "native", "{aj}");
    assert!(
        aj["report"]["witnesses"].as_array().is_some_and(|ws| {
            ws.iter().any(|w| {
                w["attack_id"]
                    .as_str()
                    .is_some_and(|id| id.starts_with("SYM-NATIVE-MSR-"))
                    && w["reexecuted_verified"] == false
                    && w["summary"]
                        .as_str()
                        .is_some_and(|s| s.contains("[EXPERIMENTAL-NATIVE-MSR]"))
            })
        }),
        "JSON attack missing [EXPERIMENTAL-NATIVE-MSR] witness (with reexecuted_verified=false): {aj}"
    );
    assert!(
        aj["report"]["diagnostics"].as_array().is_some_and(|ds| {
            ds.iter().any(|d| {
                d["code"] == "E_CA_ATTACK_VERIFIED"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("[EXPERIMENTAL-NATIVE-MSR]"))
            })
        }),
        "JSON attack missing E_CA_ATTACK_VERIFIED: {aj}"
    );

    let atk_sarif = run_oven(&["attack", "--engine", "native", "--format", "sarif", f]);
    assert_eq!(atk_sarif.status.code(), Some(5));
    let asj = parse_json(&atk_sarif);
    assert!(
        asj["runs"][0]["results"].as_array().is_some_and(|rs| {
            rs.iter().any(|r| {
                r["ruleId"] == "E_CA_ATTACK_VERIFIED"
                    && r["message"]["text"]
                        .as_str()
                        .is_some_and(|t| t.contains("[EXPERIMENTAL-NATIVE-MSR]"))
            })
        }),
        "SARIF attack missing E_CA_ATTACK_VERIFIED: {asj}"
    );

    // `oven bake --no-lean --engine native` across plain / JSON / SARIF -> rc=5 BURNT.
    let bk_plain = run_oven(&[
        "bake", "--no-lean", "--engine", "native", "--format", "plain", f,
    ]);
    let bp = String::from_utf8_lossy(&bk_plain.stdout);
    assert_eq!(
        bk_plain.status.code(),
        Some(5),
        "bake --engine native on leaking proto expected rc=5\nstdout:\n{bp}"
    );
    assert!(
        bp.contains("EXPERIMENTAL-NATIVE-MSR") && bp.contains("E_CA_ATTACK_VERIFIED"),
        "plain bake missing [EXPERIMENTAL-NATIVE-MSR] defect:\n{bp}"
    );
    assert!(
        !bp.contains("PROOFED") && !bp.contains("NO ATTACK FOUND"),
        "plain bake must not claim PROOFED/clean:\n{bp}"
    );

    let bk_json = run_oven(&[
        "bake", "--no-lean", "--engine", "native", "--format", "json", f,
    ]);
    assert_eq!(bk_json.status.code(), Some(5));
    let bj = parse_json(&bk_json);
    assert_eq!(bj["ok"], false, "{bj}");
    assert_eq!(bj["exit_code"], 5, "{bj}");
    assert_eq!(bj["verdict"], "Burnt", "{bj}");
    assert!(
        bj["diagnostics"].as_array().is_some_and(|ds| {
            ds.iter().any(|d| {
                d["code"] == "E_CA_ATTACK_VERIFIED"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("[EXPERIMENTAL-NATIVE-MSR]"))
            })
        }),
        "JSON bake missing E_CA_ATTACK_VERIFIED: {bj}"
    );

    let bk_sarif = run_oven(&[
        "bake", "--no-lean", "--engine", "native", "--format", "sarif", f,
    ]);
    assert_eq!(bk_sarif.status.code(), Some(5));
    let bsj = parse_json(&bk_sarif);
    assert!(
        bsj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| rs.iter().any(|r| r["ruleId"] == "E_CA_ATTACK_VERIFIED")),
        "SARIF bake missing E_CA_ATTACK_VERIFIED: {bsj}"
    );
}

#[test]
fn ds_ext_gw5_51_native_engine_budget_exhausted_h13_inconclusive() {
    let dir = make_temp_dir("native_h13");
    let _guard = DirGuard(dir.clone());
    let file = dir.join("deep_hash_chain_13.oven");
    fs::write(
        &file,
        r#"level L1
protocol DeepHashChain13
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k <-$ Bits(128)
      h1 = H(k)
      h2 = H(h1)
      h3 = H(h2)
      h4 = H(h3)
      h5 = H(h4)
      h6 = H(h5)
      h7 = H(h6)
      h8 = H(h7)
      h9 = H(h8)
      h10 = H(h9)
      h11 = H(h10)
      h12 = H(h11)
      h13 = H(h12)
      s <-$ Bits(128)
      c = AEAD_Enc(h13, s)
    Alice -> Bob: (k, c)
"#,
    )
    .unwrap();
    let f = file.to_str().unwrap();

    let atk_json = run_oven(&["attack", "--engine", "native", "--format", "json", f]);
    let aj = parse_json(&atk_json);
    assert_eq!(
        atk_json.status.code(),
        Some(2),
        "attack --engine native on H^13 expected rc=2 (INCONCLUSIVE), got {:?}\njson:\n{aj}",
        atk_json.status.code()
    );
    assert_eq!(aj["ok"], false, "{aj}");
    assert_eq!(aj["exit_code"], 2, "{aj}");
    assert_eq!(aj["verdict"], "Underbaked", "{aj}");
    assert!(
        aj["report"]["diagnostics"].as_array().is_some_and(|ds| {
            ds.iter().any(|d| {
                d["code"] == "W_ATTACK_INCONCLUSIVE"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("[EXPERIMENTAL-NATIVE-MSR]"))
            })
        }),
        "JSON attack missing native W_ATTACK_INCONCLUSIVE: {aj}"
    );
    assert!(
        aj["report"]["horizon"]["verdict_label"]
            .as_str()
            .is_some_and(|s| s.contains("INCONCLUSIVE")),
        "horizon.verdict_label must reflect INCONCLUSIVE: {aj}"
    );

    let atk_plain = run_oven(&["attack", "--engine", "native", "--format", "plain", f]);
    let ap = String::from_utf8_lossy(&atk_plain.stdout);
    assert_eq!(atk_plain.status.code(), Some(2), "{ap}");
    assert!(
        ap.contains("INCONCLUSIVE")
            && ap.contains("W_ATTACK_INCONCLUSIVE")
            && ap.contains("EXPERIMENTAL-NATIVE-MSR")
            && !ap.contains("NO ATTACK FOUND"),
        "plain attack on H^13 must report INCONCLUSIVE:\n{ap}"
    );

    let atk_sarif = run_oven(&["attack", "--engine", "native", "--format", "sarif", f]);
    assert_eq!(atk_sarif.status.code(), Some(2));
    let asj = parse_json(&atk_sarif);
    assert!(
        asj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| rs.iter().any(|r| r["ruleId"] == "W_ATTACK_INCONCLUSIVE")),
        "SARIF attack on H^13 missing W_ATTACK_INCONCLUSIVE: {asj}"
    );

    let bk_json = run_oven(&[
        "bake", "--no-lean", "--engine", "native", "--format", "json", f,
    ]);
    let bj = parse_json(&bk_json);
    assert_eq!(
        bk_json.status.code(),
        Some(3),
        "bake --engine native on H^13 must exit 3 (Underbaked), got {:?}\njson:\n{bj}",
        bk_json.status.code()
    );
    assert_eq!(bj["ok"], false, "{bj}");
    assert_eq!(bj["verdict"], "Underbaked", "{bj}");
    assert!(
        bj["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "W_ATTACK_INCONCLUSIVE")),
        "JSON bake on H^13 missing W_ATTACK_INCONCLUSIVE: {bj}"
    );
}

#[test]
fn native_engine_verified_protocol_labelled_experimental_never_proved() {
    let dir = make_temp_dir("native_verified");
    let _guard = DirGuard(dir.clone());
    let file = dir.join("native_enc_only.oven");
    fs::write(
        &file,
        r#"level L1
protocol EncOnlyProto
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k <-$ Bits(128)
      s <-$ Bits(128)
      c = AEAD_Enc(k, s)
    Alice -> Bob: c
"#,
    )
    .unwrap();
    let f = file.to_str().unwrap();

    let atk_json = run_oven(&["attack", "--engine", "native", "--format", "json", f]);
    let aj = parse_json(&atk_json);
    assert_ne!(
        atk_json.status.code(),
        Some(5),
        "EncOnlyProto should not BURNT under native MSR: {aj}"
    );
    let rep = &aj["symbolic_engines"]["native_reports"][0];
    assert_eq!(rep["trust_level"], "EXPERIMENTAL", "{rep}");
    if rep["overall_verdict"].get("Verified").is_some() {
        assert!(
            aj["report"]["diagnostics"].as_array().is_some_and(|ds| {
                ds.iter().any(|d| {
                    d["code"] == "N_NATIVE_MSR_EXPERIMENTAL_VERIFIED"
                        && d["severity"] == "Note"
                        && d["message"]
                            .as_str()
                            .is_some_and(|m| m.contains("[EXPERIMENTAL]"))
                })
            }),
            "JSON native Verified must carry [EXPERIMENTAL] note: {aj}"
        );

        let atk_plain = run_oven(&["attack", "--engine", "native", "--format", "plain", f]);
        let ap = String::from_utf8_lossy(&atk_plain.stdout);
        assert!(
            ap.contains("[EXPERIMENTAL]")
                && !ap.contains("SYMBOLIC PROVED")
                && !ap.contains("PROVED by tamarin")
                && !ap.contains("PROVED by proverif"),
            "plain native Verified must be labelled [EXPERIMENTAL] and never PROVED:\n{ap}"
        );

        let atk_sarif = run_oven(&["attack", "--engine", "native", "--format", "sarif", f]);
        let asj = parse_json(&atk_sarif);
        assert!(
            asj["runs"][0]["results"].as_array().is_some_and(|rs| {
                rs.iter().any(|r| {
                    r["ruleId"] == "N_NATIVE_MSR_EXPERIMENTAL_VERIFIED"
                        && r["level"] == "note"
                        && r["message"]["text"]
                            .as_str()
                            .is_some_and(|t| t.contains("[EXPERIMENTAL]"))
                })
            }),
            "SARIF native Verified must carry [EXPERIMENTAL] note: {asj}"
        );
    }
}

#[test]
fn kimi_rt_6_12_explicit_missing_engine_on_non_protocol_exits_3() {
    let c05 = "specs/17-verified-reliability/corpus/C_structural/C05_ecb_mode.oven";
    let dir = make_temp_dir("rt612_nonproto");
    let _guard = DirGuard(dir.clone());
    let inline = dir.join("inline_cipher.oven");
    fs::write(
        &inline,
        r#"level L1
fn mix(x: Bits(64), k: Bits(64)) -> Bits(64):
  return x xor k
"#,
    )
    .unwrap();
    let inline_f = inline.to_str().unwrap();

    // C05 has no protocol and triggers native ECB findings — explicit missing `--engine tamarin`
    // MUST still exit 3 with E_ENGINE_UNAVAILABLE (never masked by native BRK-23 exit 5).
    for (label, target, engine) in [
        ("c05_tamarin", c05, "tamarin"),
        ("inline_tamarin", inline_f, "tamarin"),
        ("inline_proverif", inline_f, "proverif"),
        ("inline_both", inline_f, "both"),
    ] {
        let atk_json = run_oven_no_path(&["attack", "--engine", engine, "--format", "json", target]);
        let aj = parse_json(&atk_json);
        assert_eq!(
            atk_json.status.code(),
            Some(3),
            "{label} attack expected rc=3, got {:?}\njson:\n{aj}",
            atk_json.status.code()
        );
        assert_eq!(aj["ok"], false, "{label}: {aj}");
        assert_eq!(aj["exit_code"], 3, "{label}: {aj}");
        assert_eq!(aj["verdict"], "ENGINE-UNAVAILABLE", "{label}: {aj}");
        assert!(
            aj["report"]["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_ENGINE_UNAVAILABLE")),
            "{label} attack JSON missing E_ENGINE_UNAVAILABLE: {aj}"
        );
        assert!(
            aj["symbolic_engines"]["native_reports"]
                .as_array()
                .is_none_or(|a| a.is_empty()),
            "{label} must not fall back to native MSR: {aj}"
        );

        let bk_json = run_oven_no_path(&[
            "bake", "--no-lean", "--engine", engine, "--format", "json", target,
        ]);
        let bj = parse_json(&bk_json);
        assert_eq!(
            bk_json.status.code(),
            Some(3),
            "{label} bake expected rc=3, got {:?}\njson:\n{bj}",
            bk_json.status.code()
        );
        assert_eq!(bj["ok"], false, "{label}: {bj}");
        assert_eq!(bj["exit_code"], 3, "{label}: {bj}");
        assert!(
            bj["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_ENGINE_UNAVAILABLE")),
            "{label} bake JSON missing E_ENGINE_UNAVAILABLE: {bj}"
        );
    }

    let atk_plain = run_oven_no_path(&["attack", "--engine", "tamarin", "--format", "plain", c05]);
    let ap = String::from_utf8_lossy(&atk_plain.stdout);
    assert_eq!(atk_plain.status.code(), Some(3), "{ap}");
    assert!(
        ap.contains("ENGINE UNAVAILABLE") && ap.contains("E_ENGINE_UNAVAILABLE"),
        "plain attack on C05 with missing tamarin must show ENGINE UNAVAILABLE:\n{ap}"
    );

    let atk_sarif = run_oven_no_path(&["attack", "--engine", "tamarin", "--format", "sarif", c05]);
    assert_eq!(atk_sarif.status.code(), Some(3));
    let asj = parse_json(&atk_sarif);
    assert!(
        asj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| rs.iter().any(|r| r["ruleId"] == "E_ENGINE_UNAVAILABLE")),
        "SARIF attack on C05 missing E_ENGINE_UNAVAILABLE: {asj}"
    );

    let bk_plain = run_oven_no_path(&[
        "bake", "--no-lean", "--engine", "tamarin", "--format", "plain", c05,
    ]);
    let bp = String::from_utf8_lossy(&bk_plain.stdout);
    assert_eq!(bk_plain.status.code(), Some(3), "{bp}");
    assert!(
        bp.contains("ENGINE UNAVAILABLE")
            && bp.contains("E_ENGINE_UNAVAILABLE")
            && !bp.contains("No Security Claims"),
        "plain bake on C05 with missing tamarin must show ENGINE UNAVAILABLE:\n{bp}"
    );

    let bk_sarif = run_oven_no_path(&[
        "bake", "--no-lean", "--engine", "tamarin", "--format", "sarif", c05,
    ]);
    assert_eq!(bk_sarif.status.code(), Some(3));
    let bsj = parse_json(&bk_sarif);
    assert!(
        bsj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| rs.iter().any(|r| r["ruleId"] == "E_ENGINE_UNAVAILABLE")),
        "SARIF bake on C05 missing E_ENGINE_UNAVAILABLE: {bsj}"
    );
}

#[test]
fn kimi_rt_6_12_auto_missing_engine_on_g05_exits_3() {
    let g05 = "specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven";

    let atk_json = run_oven_no_path(&["attack", "--format", "json", g05]);
    let aj = parse_json(&atk_json);
    assert_eq!(
        atk_json.status.code(),
        Some(3),
        "auto attack on G05 with missing tools must exit 3 (not 2 INCONCLUSIVE), got {:?}\njson:\n{aj}",
        atk_json.status.code()
    );
    assert_eq!(aj["ok"], false, "{aj}");
    assert_eq!(aj["exit_code"], 3, "{aj}");
    assert_eq!(aj["verdict"], "ENGINE-UNAVAILABLE", "{aj}");
    assert_eq!(aj["symbolic_engines"]["unavailable"], true, "{aj}");
    assert_eq!(
        aj["report"]["horizon"]["verdict_label"], "ENGINE UNAVAILABLE",
        "{aj}"
    );
    assert!(
        aj["report"]["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_ENGINE_UNAVAILABLE")),
        "auto attack JSON on G05 missing E_ENGINE_UNAVAILABLE: {aj}"
    );

    let atk_plain = run_oven_no_path(&["attack", "--format", "plain", g05]);
    let ap = String::from_utf8_lossy(&atk_plain.stdout);
    assert_eq!(atk_plain.status.code(), Some(3), "{ap}");
    assert!(
        ap.contains("ENGINE UNAVAILABLE") && ap.contains("E_ENGINE_UNAVAILABLE"),
        "auto attack plain on G05 must show ENGINE UNAVAILABLE:\n{ap}"
    );

    let atk_sarif = run_oven_no_path(&["attack", "--format", "sarif", g05]);
    assert_eq!(atk_sarif.status.code(), Some(3));
    let asj = parse_json(&atk_sarif);
    assert!(
        asj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| rs.iter().any(|r| r["ruleId"] == "E_ENGINE_UNAVAILABLE")),
        "auto attack SARIF on G05 missing E_ENGINE_UNAVAILABLE: {asj}"
    );
}

#[test]
fn kimi_rt_6_12_auto_bake_missing_engine_on_g05_exits_3() {
    let g05 = "specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven";

    let bk_json = run_oven_no_path(&["bake", "--format", "json", g05]);
    let bj = parse_json(&bk_json);
    assert_eq!(
        bk_json.status.code(),
        Some(3),
        "auto bake on G05 with missing tools must exit 3, got {:?}\njson:\n{bj}",
        bk_json.status.code()
    );
    assert_eq!(bj["ok"], false, "{bj}");
    assert_eq!(bj["exit_code"], 3, "{bj}");
    assert_eq!(bj["verdict"], "Underbaked", "{bj}");
    assert_eq!(bj["symbolic_engines"]["unavailable"], true, "{bj}");
    assert_eq!(
        bj["report"]["horizon"]["verdict_label"], "ENGINE UNAVAILABLE",
        "{bj}"
    );
    assert!(
        bj["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_ENGINE_UNAVAILABLE")),
        "auto bake JSON on G05 missing E_ENGINE_UNAVAILABLE: {bj}"
    );

    let bk_plain = run_oven_no_path(&["bake", "--format", "plain", g05]);
    let bp = String::from_utf8_lossy(&bk_plain.stdout);
    assert_eq!(bk_plain.status.code(), Some(3), "{bp}");
    assert!(
        bp.contains("ENGINE UNAVAILABLE") && bp.contains("E_ENGINE_UNAVAILABLE"),
        "auto bake plain on G05 must show ENGINE UNAVAILABLE:\n{bp}"
    );

    let bk_sarif = run_oven_no_path(&["bake", "--format", "sarif", g05]);
    assert_eq!(bk_sarif.status.code(), Some(3));
    let bsj = parse_json(&bk_sarif);
    assert!(
        bsj["runs"][0]["results"]
            .as_array()
            .is_some_and(|rs| rs.iter().any(|r| r["ruleId"] == "E_ENGINE_UNAVAILABLE")),
        "auto bake SARIF on G05 missing E_ENGINE_UNAVAILABLE: {bsj}"
    );
}

#[test]
fn native_engine_headerless_leaking_protocol_bake_exits_5() {
    let dir = make_temp_dir("native_headerless_leak");
    let _guard = DirGuard(dir.clone());
    let file = dir.join("headerless_native_leak.oven");
    fs::write(
        &file,
        r#"level L1

protocol HeaderlessNativeLeak
  parties: Alice, Bob
:
  round 1:
    Alice:
      s <-$ Bits(128)
    Alice -> Bob: s
"#,
    )
    .unwrap();
    let f = file.to_str().unwrap();

    let bk_json = run_oven(&[
        "bake", "--no-lean", "--engine", "native", "--format", "json", f,
    ]);
    let bj = parse_json(&bk_json);
    assert_eq!(
        bk_json.status.code(),
        Some(5),
        "headerless leaking protocol under bake --engine native must exit 5, got {:?}\njson:\n{bj}",
        bk_json.status.code()
    );
    assert_eq!(bj["ok"], false, "{bj}");
    assert_eq!(bj["exit_code"], 5, "{bj}");
    assert_eq!(bj["verdict"], "Burnt", "{bj}");
    assert!(
        bj["report"]["witnesses"].as_array().is_some_and(|ws| {
            ws.iter().any(|w| {
                w["attack_id"]
                    .as_str()
                    .is_some_and(|id| id.starts_with("SYM-NATIVE-MSR-"))
                    && w["reexecuted_verified"] == false
                    && w["summary"]
                        .as_str()
                        .is_some_and(|s| s.contains("[EXPERIMENTAL-NATIVE-MSR]"))
            })
        }),
        "headerless native bake JSON missing SYM-NATIVE-MSR-* witness (reexecuted_verified=false): {bj}"
    );
    assert!(
        bj["diagnostics"].as_array().is_some_and(|ds| {
            ds.iter().any(|d| {
                d["code"] == "E_CA_ATTACK_VERIFIED"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("[EXPERIMENTAL-NATIVE-MSR]"))
            }) && !ds
                .iter()
                .any(|d| d["code"] == "W_UNCLAIMED_ATTACK_FOUND" || d["code"] == "W_BAKE_NO_CLAIMS")
        }),
        "headerless native bake JSON must keep E_CA_ATTACK_VERIFIED and not strip to W_UNCLAIMED_ATTACK_FOUND: {bj}"
    );

    let bk_plain = run_oven(&[
        "bake", "--no-lean", "--engine", "native", "--format", "plain", f,
    ]);
    let bp = String::from_utf8_lossy(&bk_plain.stdout);
    assert_eq!(bk_plain.status.code(), Some(5), "{bp}");
    assert!(
        bp.contains("EXPERIMENTAL-NATIVE-MSR")
            && bp.contains("E_CA_ATTACK_VERIFIED")
            && !bp.contains("W_UNCLAIMED_ATTACK_FOUND")
            && !bp.contains("No Security Claims"),
        "headerless native bake plain must report E_CA_ATTACK_VERIFIED without stripping:\n{bp}"
    );

    let bk_sarif = run_oven(&[
        "bake", "--no-lean", "--engine", "native", "--format", "sarif", f,
    ]);
    assert_eq!(bk_sarif.status.code(), Some(5));
    let bsj = parse_json(&bk_sarif);
    assert!(
        bsj["runs"][0]["results"].as_array().is_some_and(|rs| {
            rs.iter().any(|r| r["ruleId"] == "E_CA_ATTACK_VERIFIED")
                && !rs
                    .iter()
                    .any(|r| r["ruleId"] == "W_UNCLAIMED_ATTACK_FOUND")
        }),
        "headerless native bake SARIF must keep E_CA_ATTACK_VERIFIED without stripping: {bsj}"
    );
}

#[test]
fn kimi_rt_4_5_case_a_plain_renders_infoflow_error_truthfully() {
    let dir = make_temp_dir("rt45_case_a");
    let _guard = DirGuard(dir.clone());
    let file = dir.join("headerless_leak.oven");
    fs::write(
        &file,
        r#"level L2

protocol HeaderlessSecretLeak
  parties: Alice, Bob
:
  round 1:
    Alice:
      sk <-$ Bits(128)
    Alice -> Bob: sk
"#,
    )
    .unwrap();
    let f = file.to_str().unwrap();

    let plain = run_oven(&["bake", "--no-lean", "--format", "plain", f]);
    let p = String::from_utf8_lossy(&plain.stdout);
    assert_eq!(
        plain.status.code(),
        Some(3),
        "Case A bake with E_INFOFLOW_SECRET_LEAK must exit 3\nstdout:\n{p}\nstderr:\n{}",
        String::from_utf8_lossy(&plain.stderr)
    );
    assert!(
        p.contains("Diagnostics") && p.contains("E_INFOFLOW_SECRET_LEAK"),
        "Case A plain must render Diagnostics section with E_INFOFLOW_SECRET_LEAK:\n{p}"
    );
    assert!(
        p.contains("Blocked by information-flow secret leak(s).")
            && p.contains("ProofOven Bake — Information-Flow Leak"),
        "Case A plain must use truthful status and title:\n{p}"
    );
    assert!(
        !p.contains("No Security Claims") && !p.contains("No security claims found to bake"),
        "Case A plain must NEVER print No Security Claims when exiting 3:\n{p}"
    );

    let json_out = run_oven(&["bake", "--no-lean", "--format", "json", f]);
    assert_eq!(json_out.status.code(), Some(3));
    let j = parse_json(&json_out);
    assert_eq!(j["ok"], false, "{j}");
    assert_eq!(j["verdict"], "Underbaked", "{j}");
    assert_eq!(j["stage"], "infoflow", "{j}");
    assert!(
        j["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_INFOFLOW_SECRET_LEAK")),
        "Case A JSON missing E_INFOFLOW_SECRET_LEAK: {j}"
    );
}
