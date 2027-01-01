//! Spec 17 Gate G-W5 Batch 3 (B3-F) CLI integration tests:
//! - `DS:EXT-GW5-137`: module-nested protocols run through symbolic engines (single & multi-protocol).
//! - `DS:EXT-GW5-07`: default `oven attack` (`--engine auto`) surfaces `W_ATTACK_INCONCLUSIVE` / exit `2`
//!   on symbolic `Unknown` for protocols with `threat`/`realizes`, without changing exit `0` for
//!   headerless or `Proved` protocols.
//! - `Opus:RT-3-1`, `Kimi:RT-4-2`: exit `6` (`ENGINE-DISAGREEMENT` / `REPLAY-FAILED`) parity across
//!   `bake` and `attack` (plain & JSON); never `🔥 BURNT (0 verified witness(es))` or `◔ UNDERBAKED`.
//! - `Kimi:RT-4-3`: symbolic `Unknown` in `bake` emits `W_ATTACK_INCONCLUSIVE` with engine notes
//!   rather than misleading `E_PROVER_EMPTY_PROOF`.
//! - `Kimi:RT-4-4`: `ModelIllformed` in `attack` exits `1` (`Raw`) consistently across exit code,
//!   header (`MODEL ILLFORMED`), JSON verdict (`"Raw"`), and plain diagnostics.
//! - `Opus:RT-6-1`, `Opus:RT-6-5`: `format_symbolic_engine_lines` cites only proving engine(s) in
//!   `via ...` and never fabricates `"2.05"` when `proverif_report.version` is `None`.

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
        .unwrap()
        .as_nanos();
    let p = std::env::temp_dir().join(format!(
        "proofoven_gw5_b3f_{tag}_{}_{}",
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

fn has_tool(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .map(|_| true)
        .unwrap_or(false)
        || Command::new("which")
            .arg(name)
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
}

#[cfg(unix)]
fn write_executable_shim(dir: &Path, name: &str, script: &str) {
    use std::os::unix::fs::PermissionsExt;
    let p = dir.join(name);
    fs::write(&p, script).expect("write shim");
    let mut perms = fs::metadata(&p).expect("stat shim").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&p, perms).expect("chmod shim");
}

#[cfg(unix)]
fn write_unknown_tamarin_shim(dir: &Path) {
    write_executable_shim(
        dir,
        "tamarin-prover",
        r#"#!/bin/sh
case "$1" in
  --version)
    echo "tamarin-prover 1.12.0"
    exit 0
    ;;
esac
last=""
for a in "$@"; do last="$a"; done
echo "summary of summaries:"
echo ""
echo "analyzed: ${last}"
echo ""
echo ""
while IFS= read -r line; do
  case "$line" in
    lemma\ *)
      rest="${line#lemma }"
      name="${rest%%[ :]*}"
      case "$line" in
        *exists-trace*)
          echo "  ${name} (exists-trace): verified (2 steps)"
          ;;
        *)
          echo "  ${name} (all-traces): analysis incomplete (12 steps)"
          ;;
      esac
      ;;
  esac
done < "$last"
echo ""
exit 0
"#,
    );
}

#[cfg(unix)]
fn write_unknown_proverif_shim(dir: &Path) {
    write_executable_shim(
        dir,
        "proverif",
        r#"#!/bin/sh
case "$1" in
  -help|--version|-h)
    echo "Proverif 2.05."
    exit 0
    ;;
esac
last=""
for a in "$@"; do last="$a"; done
echo "Verification summary:"
echo ""
while IFS= read -r line; do
  case "$line" in
    query\ *)
      rest="${line#query }"
      rest="${rest%.}"
      rest="${rest%;}"
      case "$rest" in
        *\;*) body="${rest#*; }" ;;
        *) body="$rest" ;;
      esac
      echo "RESULT ${body} cannot be proved."
      ;;
  esac
done < "$last"
echo ""
exit 0
"#,
    );
}

#[cfg(unix)]
fn write_proved_proverif_shim(dir: &Path, report_version: bool) {
    let ver_line = if report_version {
        r#"echo "Proverif 2.05.""#
    } else {
        r#"echo "Proverif custom build.""#
    };
    let script = format!(
        r#"#!/bin/sh
case "$1" in
  -help|--version|-h)
    {ver_line}
    exit 0
    ;;
esac
last=""
for a in "$@"; do last="$a"; done
echo "Verification summary:"
echo ""
while IFS= read -r line; do
  case "$line" in
    query\ *)
      rest="${{line#query }}"
      rest="${{rest%.}}"
      rest="${{rest%;}}"
      case "$rest" in
        *\;*) body="${{rest#*; }}" ;;
        *) body="$rest" ;;
      esac
      case "$body" in
        *attacker\(*) echo "Query ${{body}} is true." ;;
        inj-event\(*) echo "Query ${{body}} is true." ;;
        event\(*==\>*RevLtk\(*) echo "Query ${{body}} is false." ;;
        event\(*) echo "Query not ${{body}} is false." ;;
        *) echo "Query ${{body}} is true." ;;
      esac
      ;;
  esac
done < "$last"
echo ""
exit 0
"#
    );
    write_executable_shim(dir, "proverif", &script);
}

#[test]
fn ds_ext_gw5_137_module_nested_protocol_runs_symbolic_engines() {
    if !has_tool("tamarin-prover") || !has_tool("proverif") {
        return;
    }
    let dir = make_temp_dir("ext_137");
    let _guard = DirGuard(dir.clone());

    let single = dir.join("module_proto.oven");
    fs::write(
        &single,
        r#"level L1
module M:
  protocol ModLeak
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

    for args in [
        vec!["attack", "--format", "json", single.to_str().unwrap()],
        vec![
            "attack",
            "--engine",
            "both",
            "--format",
            "json",
            single.to_str().unwrap(),
        ],
        vec![
            "bake",
            "--no-lean",
            "--format",
            "json",
            single.to_str().unwrap(),
        ],
    ] {
        let out = Command::new(oven_bin())
            .current_dir(repo_root())
            .args(&args)
            .output()
            .expect("run oven on module-nested protocol");
        assert_eq!(
            out.status.code(),
            Some(5),
            "{args:?} expected rc=5 on module-nested ModLeak, got {:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        let results = j["symbolic_engines"]["results"]
            .as_array()
            .expect("symbolic_engines.results array");
        assert!(
            results
                .iter()
                .any(|r| r["protocol_name"] == "ModLeak" && r["verdict"] == "BURNT"),
            "{args:?} expected ModLeak BURNT in symbolic_engines.results: {results:?}"
        );
    }

    // Multi-protocol module: sibling clean protocol must NOT mask or bleed into ModLeak.
    let multi = dir.join("module_multi_proto.oven");
    fs::write(
        &multi,
        r#"level L1
module M:
  protocol CleanInMod
    threat malicious static (1-of-2, PPT)
    parties: Alice, Bob
  :
    round 1:
      Alice:
        k <-$ Bits(128)
        m <-$ Bits(128)
        c = AEAD_Enc(k, m, "hdr")
      Alice -> Bob: c

  protocol LeakInMod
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
    let multi_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["attack", "--format", "json", multi.to_str().unwrap()])
        .output()
        .expect("run oven attack on multi-protocol module");
    assert_eq!(
        multi_out.status.code(),
        Some(5),
        "multi-protocol module expected rc=5:\n{}",
        String::from_utf8_lossy(&multi_out.stdout)
    );
    let mj = parse_json(&multi_out);
    let mres = mj["symbolic_engines"]["results"]
        .as_array()
        .expect("multi symbolic results");
    assert_eq!(mres.len(), 2, "expected 2 isolated protocol results: {mres:?}");
    assert!(
        mres.iter()
            .any(|r| r["protocol_name"] == "LeakInMod" && r["verdict"] == "BURNT"),
        "expected LeakInMod BURNT: {mres:?}"
    );
    assert!(
        mres.iter()
            .any(|r| r["protocol_name"] == "CleanInMod" && r["verdict"] != "BURNT"),
        "expected CleanInMod not BURNT: {mres:?}"
    );
}

#[cfg(unix)]
#[test]
fn ds_ext_gw5_07_and_kimi_rt_4_3_symbolic_unknown_handling() {
    let dir = make_temp_dir("ext_07_rt43");
    let _guard = DirGuard(dir.clone());
    let bin_dir = dir.join("mockbin");
    fs::create_dir_all(&bin_dir).unwrap();
    write_unknown_tamarin_shim(&bin_dir);
    write_unknown_proverif_shim(&bin_dir);
    let path_env = bin_dir.to_string_lossy().to_string();

    let with_threat = dir.join("with_threat.oven");
    fs::write(
        &with_threat,
        r#"level L1
protocol ThreatProto
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
"#,
    )
    .unwrap();

    // Default `oven attack` (auto engine) must surface W_ATTACK_INCONCLUSIVE and exit 2.
    let atk_json = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args(["attack", "--format", "json", with_threat.to_str().unwrap()])
        .output()
        .expect("run attack json");
    assert_eq!(
        atk_json.status.code(),
        Some(2),
        "default auto attack on Unknown+threat must exit 2\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&atk_json.stdout),
        String::from_utf8_lossy(&atk_json.stderr)
    );
    let aj = parse_json(&atk_json);
    assert_eq!(aj["ok"], false, "{aj}");
    assert_eq!(aj["exit_code"], 2, "{aj}");
    assert_eq!(aj["verdict"], "Underbaked", "{aj}");
    assert!(
        aj["report"]["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "W_ATTACK_INCONCLUSIVE")),
        "expected W_ATTACK_INCONCLUSIVE in JSON report.diagnostics: {aj}"
    );

    let atk_plain = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args(["attack", "--format", "plain", with_threat.to_str().unwrap()])
        .output()
        .expect("run attack plain");
    let ap = String::from_utf8_lossy(&atk_plain.stdout);
    assert_eq!(atk_plain.status.code(), Some(2), "{ap}");
    assert!(
        ap.contains("INCONCLUSIVE") && !ap.contains("NO ATTACK FOUND"),
        "plain auto attack must report INCONCLUSIVE:\n{ap}"
    );
    assert!(
        ap.contains("W_ATTACK_INCONCLUSIVE"),
        "plain auto attack must show W_ATTACK_INCONCLUSIVE:\n{ap}"
    );

    // Kimi:RT-4-3: `bake` on Unknown emits W_ATTACK_INCONCLUSIVE rather than E_PROVER_EMPTY_PROOF.
    let bake_json = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args([
            "bake",
            "--no-lean",
            "--format",
            "json",
            with_threat.to_str().unwrap(),
        ])
        .output()
        .expect("run bake json");
    assert_eq!(
        bake_json.status.code(),
        Some(3),
        "bake on Unknown must exit 3 (Underbaked)\nstdout:\n{}",
        String::from_utf8_lossy(&bake_json.stdout)
    );
    let bj = parse_json(&bake_json);
    assert_eq!(bj["verdict"], "Underbaked", "{bj}");
    let bdiags = bj["diagnostics"].as_array().expect("bake diagnostics");
    assert!(
        bdiags.iter().any(|d| {
            d["code"] == "W_ATTACK_INCONCLUSIVE"
                && d["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("UNKNOWN") || m.contains("incomplete"))
        }),
        "expected symbolic W_ATTACK_INCONCLUSIVE with notes: {bdiags:?}"
    );
    assert!(
        !bdiags.iter().any(|d| d["code"] == "E_PROVER_EMPTY_PROOF"),
        "must not emit misleading E_PROVER_EMPTY_PROOF on symbolic Unknown: {bdiags:?}"
    );

    // Headerless protocol under default `auto` must NOT turn Unknown into exit 2.
    let no_hdr = dir.join("no_header.oven");
    fs::write(
        &no_hdr,
        r#"level L1
protocol HeaderlessProto
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
"#,
    )
    .unwrap();
    let nh_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args(["attack", "--format", "json", no_hdr.to_str().unwrap()])
        .output()
        .expect("run attack on headerless proto");
    assert_eq!(
        nh_out.status.code(),
        Some(0),
        "headerless protocol must NOT become exit 2 on auto Unknown:\n{}",
        String::from_utf8_lossy(&nh_out.stdout)
    );

    // Proved protocol under default `auto` must stay exit 0.
    let proved_dir = dir.join("provedbin");
    fs::create_dir_all(&proved_dir).unwrap();
    write_unknown_tamarin_shim(&proved_dir);
    write_proved_proverif_shim(&proved_dir, true);
    let proved_path = proved_dir.to_string_lossy().to_string();
    let g05 = "specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven";
    let p_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &proved_path)
        .env("HOME", "/nonexistent-b3f-home")
        .args(["attack", "--format", "json", g05])
        .output()
        .expect("run attack on proved proto");
    assert_eq!(
        p_out.status.code(),
        Some(0),
        "proved protocol must stay exit 0:\n{}",
        String::from_utf8_lossy(&p_out.stdout)
    );
}

#[cfg(unix)]
#[test]
fn opus_rt_3_1_and_kimi_rt_4_2_exit6_banner_and_json_parity() {
    let dir = make_temp_dir("exit6_parity");
    let _guard = DirGuard(dir.clone());
    let bin_dir = dir.join("mockbin");
    fs::create_dir_all(&bin_dir).unwrap();

    // Tamarin shim reporting falsified `all-traces` lemma on G05 -> replay fails -> exit 6.
    write_executable_shim(
        &bin_dir,
        "tamarin-prover",
        r#"#!/bin/sh
case "$1" in
  --version)
    echo "tamarin-prover 1.12.0"
    exit 0
    ;;
esac
last=""
for a in "$@"; do last="$a"; done
echo "summary of summaries:"
echo ""
echo "analyzed: ${last}"
echo ""
echo ""
while IFS= read -r line; do
  case "$line" in
    lemma\ *)
      rest="${line#lemma }"
      name="${rest%%[ :]*}"
      case "$line" in
        *exists-trace*)
          echo "  ${name} (exists-trace): verified (2 steps)"
          ;;
        *)
          echo "  ${name} (all-traces): falsified - found trace (3 steps)"
          ;;
      esac
      ;;
  esac
done < "$last"
echo ""
exit 0
"#,
    );
    write_proved_proverif_shim(&bin_dir, true);
    let path_env = bin_dir.to_string_lossy().to_string();
    let g05 = "specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven";

    // ReplayFailed via `--engine tamarin`.
    let bake_rf_plain = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args([
            "bake",
            "--no-lean",
            "--engine",
            "tamarin",
            "--format",
            "plain",
            g05,
        ])
        .output()
        .unwrap();
    let brp = String::from_utf8_lossy(&bake_rf_plain.stdout);
    assert_eq!(bake_rf_plain.status.code(), Some(6), "{brp}");
    assert!(
        brp.contains("REPLAY-FAILED")
            && !brp.contains("BURNT (0 verified witness(es))")
            && !brp.contains("🔥 BURNT"),
        "bake exit 6 ReplayFailed must not show BURNT (0 verified witness(es)):\n{brp}"
    );

    let bake_rf_json = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args([
            "bake",
            "--no-lean",
            "--engine",
            "tamarin",
            "--format",
            "json",
            g05,
        ])
        .output()
        .unwrap();
    assert_eq!(bake_rf_json.status.code(), Some(6));
    let brj = parse_json(&bake_rf_json);
    assert_eq!(brj["verdict"], "REPLAY-FAILED", "{brj}");
    assert_eq!(brj["stage"], "symbolic_engines", "{brj}");

    let atk_rf_plain = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args(["attack", "--engine", "tamarin", "--format", "plain", g05])
        .output()
        .unwrap();
    let arp = String::from_utf8_lossy(&atk_rf_plain.stdout);
    assert_eq!(atk_rf_plain.status.code(), Some(6), "{arp}");
    assert!(
        arp.contains("REPLAY-FAILED") && !arp.contains("UNDERBAKED"),
        "attack exit 6 ReplayFailed must show REPLAY-FAILED, never UNDERBAKED:\n{arp}"
    );

    let atk_rf_json = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args(["attack", "--engine", "tamarin", "--format", "json", g05])
        .output()
        .unwrap();
    assert_eq!(atk_rf_json.status.code(), Some(6));
    let arj = parse_json(&atk_rf_json);
    assert_eq!(arj["verdict"], "REPLAY-FAILED", "{arj}");
    assert_eq!(arj["report"]["verdict"], "REPLAY-FAILED", "{arj}");

    // EngineDisagreement via `--engine both`: real Tamarin replays a genuine attack on a
    // plaintext-secret protocol while mock ProVerif falsely claims `Proved`.
    if has_tool("tamarin-prover") {
        let dis_dir = dir.join("disbin");
        fs::create_dir_all(&dis_dir).unwrap();
        write_proved_proverif_shim(&dis_dir, true);
        let parent_path = std::env::var("PATH").unwrap_or_default();
        let dis_path = format!("{}:{parent_path}", dis_dir.to_string_lossy());
        let plain_leak = dir.join("plain_leak.oven");
        fs::write(
            &plain_leak,
            r#"level L1
protocol PlainLeak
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

        let bake_ed_plain = Command::new(oven_bin())
            .current_dir(repo_root())
            .env("PATH", &dis_path)
            .args([
                "bake",
                "--no-lean",
                "--engine",
                "both",
                "--format",
                "plain",
                plain_leak.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        let bedp = String::from_utf8_lossy(&bake_ed_plain.stdout);
        assert_eq!(bake_ed_plain.status.code(), Some(6), "{bedp}");
        assert!(
            bedp.contains("ENGINE-DISAGREEMENT")
                && !bedp.contains("BURNT (0 verified witness(es))")
                && !bedp.contains("🔥 BURNT"),
            "bake exit 6 EngineDisagreement must not show BURNT (0 verified witness(es)):\n{bedp}"
        );

        let atk_ed_plain = Command::new(oven_bin())
            .current_dir(repo_root())
            .env("PATH", &dis_path)
            .args([
                "attack",
                "--engine",
                "both",
                "--format",
                "plain",
                plain_leak.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        let aedp = String::from_utf8_lossy(&atk_ed_plain.stdout);
        assert_eq!(atk_ed_plain.status.code(), Some(6), "{aedp}");
        assert!(
            aedp.contains("ENGINE-DISAGREEMENT") && !aedp.contains("UNDERBAKED"),
            "attack exit 6 EngineDisagreement must show ENGINE-DISAGREEMENT, never UNDERBAKED:\n{aedp}"
        );

        let atk_ed_json = Command::new(oven_bin())
            .current_dir(repo_root())
            .env("PATH", &dis_path)
            .args([
                "attack",
                "--engine",
                "both",
                "--format",
                "json",
                plain_leak.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_eq!(atk_ed_json.status.code(), Some(6));
        let aedj = parse_json(&atk_ed_json);
        assert_eq!(aedj["verdict"], "ENGINE-DISAGREEMENT", "{aedj}");
        assert_eq!(aedj["report"]["verdict"], "ENGINE-DISAGREEMENT", "{aedj}");
    }
}

#[test]
fn kimi_rt_4_4_attack_model_illformed_exits_1_raw_all_formats() {
    if !has_tool("tamarin-prover") {
        return;
    }
    let fix = "specs/17-verified-reliability/oracles/fixtures/w2/w2_04_stage1_nonce_reuse_leaks.oven";

    let plain = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["attack", "--engine", "tamarin", "--format", "plain", fix])
        .output()
        .unwrap();
    let p = String::from_utf8_lossy(&plain.stdout);
    assert_eq!(
        plain.status.code(),
        Some(1),
        "ModelIllformed in attack must exit 1 (Raw), got {:?}\n{p}",
        plain.status.code()
    );
    assert!(
        p.contains("MODEL ILLFORMED") && p.contains("E_TYPE_NONCE_REUSE"),
        "plain output must show MODEL ILLFORMED and Stage 1 error code:\n{p}"
    );

    let json_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["attack", "--engine", "tamarin", "--format", "json", fix])
        .output()
        .unwrap();
    assert_eq!(json_out.status.code(), Some(1));
    let j = parse_json(&json_out);
    assert_eq!(j["exit_code"], 1, "{j}");
    assert_eq!(j["verdict"], "Raw", "{j}");
    assert_eq!(j["report"]["verdict"], "Raw", "{j}");
    assert!(
        j["stage1_diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_TYPE_NONCE_REUSE")),
        "expected E_TYPE_NONCE_REUSE in stage1_diagnostics: {j}"
    );

    let sarif_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["attack", "--engine", "tamarin", "--format", "sarif", fix])
        .output()
        .unwrap();
    assert_eq!(sarif_out.status.code(), Some(1));
}

#[cfg(unix)]
#[test]
fn opus_rt_6_1_and_6_5_only_proving_engine_and_no_fake_205() {
    let dir = make_temp_dir("rt61_rt65");
    let _guard = DirGuard(dir.clone());
    let bin_dir = dir.join("mockbin");
    fs::create_dir_all(&bin_dir).unwrap();
    write_unknown_tamarin_shim(&bin_dir);
    write_proved_proverif_shim(&bin_dir, false);
    let path_env = bin_dir.to_string_lossy().to_string();

    let w5_04 =
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_04_r2ux08_senc_false_fire.oven";
    let plain = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args([
            "bake",
            "--no-lean",
            "--engine",
            "both",
            "--format",
            "plain",
            w5_04,
        ])
        .output()
        .unwrap();
    let p = String::from_utf8_lossy(&plain.stdout);
    let json_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-b3f-home")
        .args([
            "bake",
            "--no-lean",
            "--engine",
            "both",
            "--format",
            "json",
            w5_04,
        ])
        .output()
        .unwrap();
    let j = parse_json(&json_out);
    let res = &j["symbolic_engines"]["results"][0];
    if res["verdict"] == "PROVED" {
        assert!(
            p.contains("via proverif (unknown)") && !p.contains("via tamarin"),
            "PROVED line must cite only proving proverif (unknown), not Unknown tamarin:\n{p}"
        );
    }
    if res["proverif_report"]["version"].is_null() {
        assert!(
            !p.contains("proverif (2.05"),
            "must never fabricate proverif version 2.05 when version is None:\n{p}"
        );
    }
}

#[cfg(unix)]
#[test]
fn m8_module_nested_protocol_preserves_module_fn_scope() {
    let dir = make_temp_dir("m8_mod_fn_scope");
    let _guard = DirGuard(dir.clone());
    let bin_dir = dir.join("mockbin");
    fs::create_dir_all(&bin_dir).unwrap();
    write_unknown_tamarin_shim(&bin_dir);
    write_unknown_proverif_shim(&bin_dir);
    let path_env = bin_dir.to_string_lossy().to_string();

    let src = dir.join("module_fn_proto.oven");
    fs::write(
        &src,
        r#"level L1
module M:
  fn wrap(x: Bits(128)) -> Bytes:
    return SHA256(x)

  protocol ModWrap
    threat malicious static (1-of-2, PPT)
    parties: Alice, Bob
  :
    round 1:
      Alice:
        s <-$ Bits(128)
        w = wrap(s)
      Alice -> Bob: w
"#,
    )
    .unwrap();

    for args in [
        vec!["attack", "--format", "json", src.to_str().unwrap()],
        vec![
            "attack",
            "--engine",
            "both",
            "--format",
            "json",
            src.to_str().unwrap(),
        ],
    ] {
        let out = Command::new(oven_bin())
            .current_dir(repo_root())
            .env("PATH", &path_env)
            .env("HOME", "/nonexistent-b3f-home")
            .args(&args)
            .output()
            .expect("run oven attack on module-nested protocol using module fn");
        assert_eq!(
            out.status.code(),
            Some(2),
            "{args:?} expected rc=2 (UNKNOWN, not MODEL-ILLFORMED/Unsupported), got {:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        let results = j["symbolic_engines"]["results"]
            .as_array()
            .expect("symbolic_engines.results array");
        assert_eq!(results.len(), 1, "{args:?} expected 1 result: {results:?}");
        let res = &results[0];
        assert_eq!(res["protocol_name"], "ModWrap", "{res}");
        assert_eq!(
            res["fragment"]["fragment"], "shared_subterm",
            "{args:?} expected wrap(s) to inline into shared_subterm (not unsupported): {res}"
        );
        assert_eq!(
            res["verdict"], "UNKNOWN",
            "{args:?} expected UNKNOWN (not MODEL-ILLFORMED): {res}"
        );
    }
}
