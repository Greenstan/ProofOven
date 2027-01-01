//! Wave W5 CLI tests for unified `EngineRegistry`, `--engine`/`--shadow` flags,
//! live Tamarin `1.12.0` + ProVerif `2.05` verification with independent replay,
//! explicit `EngineUnavailable` fail-closed exit code `3` (zero silent fallback),
//! and `InfoFlowFinding` non-zero source spans (`S17-A-03` / `R2-UX-08`).

use serde_json::Value;
use std::path::PathBuf;
use std::process::{Command, Output};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven")
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let trimmed = stdout.trim();
    serde_json::from_str(trimmed).unwrap_or_else(|e| {
        panic!(
            "invalid JSON stdout ({e}):\n--- stdout ---\n{stdout}\n--- stderr ---\n{}",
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

#[test]
fn workers_status_exposes_unified_engine_registry() {
    let out = run_oven(&["workers", "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    let reg = j["engine_registry"]
        .as_array()
        .expect("engine_registry array");
    for id in ["tamarin", "proverif", "native-symbolic-msr", "native-trace-equiv"] {
        assert!(
            reg.iter().any(|e| e["id"].as_str() == Some(id)),
            "missing `{id}` in engine_registry: {reg:?}"
        );
    }
    if has_tool("tamarin-prover") {
        let tam = reg
            .iter()
            .find(|e| e["id"].as_str() == Some("tamarin"))
            .unwrap();
        assert_eq!(tam["availability"]["status"].as_str(), Some("available"), "{tam:?}");
    }
    if has_tool("proverif") {
        let pv = reg
            .iter()
            .find(|e| e["id"].as_str() == Some("proverif"))
            .unwrap();
        assert_eq!(pv["availability"]["status"].as_str(), Some("available"), "{pv:?}");
    }

    let plain = run_oven(&["workers", "--format", "plain"]);
    assert_eq!(plain.status.code(), Some(0));
    let text = String::from_utf8_lossy(&plain.stdout);
    assert!(
        text.contains("Engine Registry (Unified)")
            && text.contains("tamarin")
            && text.contains("proverif"),
        "missing unified registry table in plain output:\n{text}"
    );
}

#[test]
fn attack_engine_flags_c11_and_g05() {
    if !has_tool("tamarin-prover") || !has_tool("proverif") {
        return;
    }
    let c11 = "specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven";
    let g05 = "specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven";

    for mode in ["auto", "tamarin", "proverif", "both"] {
        let out = run_oven(&["attack", "--engine", mode, "--format", "json", c11]);
        assert_eq!(
            out.status.code(),
            Some(5),
            "C11 --engine {mode} expected rc=5, got {:?}\nstdout: {}\nstderr: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        let sym = &j["symbolic_engines"];
        assert!(sym.is_object(), "missing symbolic_engines for C11 ({mode})");
        let results = sym["results"].as_array().expect("symbolic results array");
        assert!(
            results.iter().any(|r| r["verdict"].as_str() == Some("BURNT")),
            "C11 ({mode}) expected BURNT result: {results:?}"
        );
        let verified_replay = results.iter().any(|r| {
            r["replay_verifications"]
                .as_array()
                .is_some_and(|arr| arr.iter().any(|rv| rv["reexecuted_verified"] == true))
        });
        assert!(
            verified_replay,
            "C11 ({mode}) expected reexecuted_verified=true: {results:?}"
        );

        let gout = run_oven(&["attack", "--engine", mode, "--format", "json", g05]);
        assert_eq!(
            gout.status.code(),
            Some(0),
            "G05 --engine {mode} expected rc=0, got {:?}\nstdout: {}\nstderr: {}",
            gout.status.code(),
            String::from_utf8_lossy(&gout.stdout),
            String::from_utf8_lossy(&gout.stderr)
        );
        let gj = parse_json(&gout);
        let gres = gj["symbolic_engines"]["results"]
            .as_array()
            .expect("G05 results");
        assert!(
            gres.iter().all(|r| r["verdict"].as_str() != Some("BURNT")),
            "G05 ({mode}) falsely BURNT: {gres:?}"
        );
    }

    // Native opt-in + shadow telemetry modes.
    let nat = run_oven(&["attack", "--engine", "native", "--format", "json", c11]);
    assert!(
        matches!(nat.status.code(), Some(0) | Some(2) | Some(5)),
        "unexpected native rc: {:?}",
        nat.status.code()
    );
    let nj = parse_json(&nat);
    assert!(
        nj["symbolic_engines"]["engine_requested"].as_str() == Some("native"),
        "expected engine_requested=native: {}",
        nj["symbolic_engines"]
    );

    let sh = run_oven(&[
        "attack",
        "--engine",
        "auto",
        "--shadow",
        "--format",
        "json",
        c11,
    ]);
    assert_eq!(sh.status.code(), Some(5));
    let sj = parse_json(&sh);
    assert_eq!(sj["symbolic_engines"]["shadow_enabled"], true);
}

#[test]
fn attack_engine_unavailable_fails_closed_without_fallback() {
    let c11 = "specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven";
    let out = Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(repo_root())
        .env("PATH", "")
        .env("HOME", "/nonexistent-po-w5-home")
        .args(["attack", "--engine", "tamarin", "--format", "json", c11])
        .output()
        .expect("run oven with empty PATH");
    assert_eq!(
        out.status.code(),
        Some(3),
        "expected exit 3 on explicit missing tamarin, got {:?}\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    let stdout = j.to_string();
    assert!(
        stdout.contains("engine_unavailable") || stdout.contains("E_ENGINE_UNAVAILABLE"),
        "expected EngineUnavailable in JSON: {stdout}"
    );
    assert!(
        j["symbolic_engines"]["native_reports"]
            .as_array()
            .is_none_or(|a| a.is_empty()),
        "must NOT silently fall back to native-symbolic-msr: {stdout}"
    );

    let sarif = Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(repo_root())
        .env("PATH", "")
        .env("HOME", "/nonexistent-po-w5-home")
        .args(["attack", "--engine", "tamarin", "--format", "sarif", c11])
        .output()
        .expect("run oven sarif with empty PATH");
    assert_eq!(sarif.status.code(), Some(3));
    let sj = parse_json(&sarif);
    let results = sj["runs"][0]["results"]
        .as_array()
        .expect("sarif results array");
    assert!(
        results
            .iter()
            .any(|r| r["ruleId"].as_str() == Some("E_ENGINE_UNAVAILABLE")),
        "SARIF must contain E_ENGINE_UNAVAILABLE: {results:?}"
    );
}

#[test]
fn w5_o1_fixtures_and_infoflow_span_accuracy() {
    let w5_01 =
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_01_s17a03_infoflow_downgrade.oven";
    let w5_02 =
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_02_deep_krn15_implicit_flow.oven";
    let w5_03 =
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_03_r2ux08_decrypt_hiding.oven";
    let w5_04 =
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_04_r2ux08_senc_false_fire.oven";
    let w5_05 =
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_05_deep_aux02_equiv_secret_leak.oven";
    let w5_06 =
        "specs/17-verified-reliability/oracles/fixtures/w5/w5_06_deep_aux16_equiv_same_branch_fp.oven";

    for leak_fixture in [w5_01, w5_02, w5_03] {
        let out = run_oven(&["bake", "--no-lean", "--format", "json", leak_fixture]);
        assert_ne!(
            out.status.code(),
            Some(0),
            "{leak_fixture} must fail bake:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        let diags = j["diagnostics"].as_array().expect("diagnostics array");
        let inf = diags
            .iter()
            .find(|d| d["code"].as_str() == Some("E_INFOFLOW_SECRET_LEAK"))
            .unwrap_or_else(|| panic!("{leak_fixture} missing E_INFOFLOW_SECRET_LEAK: {diags:?}"));
        let line = inf["primary_span"]["line"].as_u64().unwrap_or(0);
        let col = inf["primary_span"]["col"].as_u64().unwrap_or(0);
        assert!(
            line > 0 && col > 0,
            "{leak_fixture} E_INFOFLOW_SECRET_LEAK must carry non-zero span, got line={line} col={col}: {inf:?}"
        );
    }

    let ok_04 = run_oven(&["bake", "--no-lean", "--format", "json", w5_04]);
    assert_eq!(
        ok_04.status.code(),
        Some(0),
        "w5_04 must pass:\n{}\n{}",
        String::from_utf8_lossy(&ok_04.stdout),
        String::from_utf8_lossy(&ok_04.stderr)
    );

    let eq_05 = run_oven(&["attack", "--pillar", "equiv", "--format", "json", w5_05]);
    assert_ne!(eq_05.status.code(), Some(0));
    assert!(!String::from_utf8_lossy(&eq_05.stdout).contains("\"equivalent\""));

    let eq_06 = run_oven(&["attack", "--pillar", "equiv", "--format", "json", w5_06]);
    assert_eq!(
        eq_06.status.code(),
        Some(0),
        "w5_06 must pass:\n{}",
        String::from_utf8_lossy(&eq_06.stdout)
    );
    assert!(!String::from_utf8_lossy(&eq_06.stdout).contains("\"distinguished\""));
}

#[cfg(unix)]
fn write_executable_shim(dir: &std::path::Path, name: &str, script: &str) {
    use std::os::unix::fs::PermissionsExt;
    let p = dir.join(name);
    std::fs::write(&p, script).expect("write shim");
    let mut perms = std::fs::metadata(&p).expect("stat shim").permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&p, perms).expect("chmod shim");
}

#[cfg(unix)]
#[test]
fn rt_w5_04_bake_stage2_engine_disagreement_exits_6_all_formats() {
    let tmp = std::env::temp_dir().join(format!(
        "proofoven_rt_w5_04_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&tmp).expect("create tmp dir");

    // Shim Tamarin: emit a replayable witness block for `sec_bob_nb` before
    // `summary of summaries:`, mark `exists-trace` sanity lemmas and other
    // `all-traces` lemmas `verified`, and mark `sec_bob_nb` `falsified` so
    // Stage 2 replays Lowe's attack on C11 and gets a verified `Burnt` verdict.
    write_executable_shim(
        &tmp,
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
while IFS= read -r line; do
  case "$line" in
    "lemma sec_bob_nb:"*)
      echo "lemma sec_bob_nb:"
      echo "  solve(!KU(~nb))"
      echo "end"
      echo ""
      break
      ;;
  esac
done < "$last"
echo "summary of summaries:"
echo ""
echo "analyzed: $last"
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
          case "$name" in
            sec_bob_nb)
              echo "  ${name} (all-traces): falsified - found trace (3 steps)"
              ;;
            *)
              echo "  ${name} (all-traces): verified (2 steps)"
              ;;
          esac
          ;;
      esac
      ;;
  esac
done < "$last"
echo ""
exit 0
"#,
    );

    // Shim ProVerif: mark reachability-sanity queries `is false.` (reachable)
    // and security queries (`attacker(` or `inj-event(`) `is true.` so ProVerif
    // parses as `OverallEngineStatus::Proved` and conflicts with Tamarin's
    // replayed `Burnt` -> `EngineDisagreement` (exit code 6).
    write_executable_shim(
        &tmp,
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
        *\;*)
          body="${rest#*; }"
          ;;
        *)
          body="$rest"
          ;;
      esac
      case "$body" in
        *attacker\(*|*inj-event\(*)
          echo "Query ${body} is true."
          ;;
        *event\(*==\>*)
          echo "Query ${body} is false."
          ;;
        *event\(*)
          echo "Query not ${body} is false."
          ;;
        *)
          echo "Query ${body} is true."
          ;;
      esac
      ;;
  esac
done < "$last"
echo ""
exit 0
"#,
    );

    let c11 = "specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven";
    let path_env = format!("{}", tmp.display());

    let plain = Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-po-w5-home")
        .args(["bake", "--engine", "both", "--no-lean", "--format", "plain", c11])
        .output()
        .expect("run bake plain");
    let plain_out = String::from_utf8_lossy(&plain.stdout);
    assert_eq!(
        plain.status.code(),
        Some(6),
        "expected rc=6 in plain bake on EngineDisagreement, got {:?}\nstdout:\n{plain_out}\nstderr:\n{}",
        plain.status.code(),
        String::from_utf8_lossy(&plain.stderr)
    );
    assert!(
        plain_out.contains("Symbolic Protocol Engines")
            && plain_out.contains("ENGINE-DISAGREEMENT"),
        "expected symbolic engine summary card in Stage-2 plain output:\n{plain_out}"
    );

    let json_out = Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-po-w5-home")
        .args(["bake", "--engine", "both", "--no-lean", "--format", "json", c11])
        .output()
        .expect("run bake json");
    assert_eq!(
        json_out.status.code(),
        Some(6),
        "expected rc=6 in json bake on EngineDisagreement, got {:?}\nstdout:\n{}",
        json_out.status.code(),
        String::from_utf8_lossy(&json_out.stdout)
    );
    let j = parse_json(&json_out);
    assert_eq!(j["exit_code"], 6, "json exit_code mismatch: {j}");
    assert_eq!(
        j["symbolic_engines"]["disagreement_or_replay_failed"], true,
        "expected disagreement_or_replay_failed=true: {j}"
    );

    let sarif_out = Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(repo_root())
        .env("PATH", &path_env)
        .env("HOME", "/nonexistent-po-w5-home")
        .args(["bake", "--engine", "both", "--no-lean", "--format", "sarif", c11])
        .output()
        .expect("run bake sarif");
    assert_eq!(
        sarif_out.status.code(),
        Some(6),
        "expected rc=6 in sarif bake on EngineDisagreement, got {:?}\nstdout:\n{}",
        sarif_out.status.code(),
        String::from_utf8_lossy(&sarif_out.stdout)
    );
    let sj = parse_json(&sarif_out);
    let results = sj["runs"][0]["results"]
        .as_array()
        .expect("sarif results array");
    assert!(
        results
            .iter()
            .any(|r| r["ruleId"].as_str() == Some("E_ENGINE_DISAGREEMENT")),
        "SARIF must contain E_ENGINE_DISAGREEMENT: {results:?}"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn rt_w5_07_attack_pillar_equiv_inconclusive_exits_2() {
    let tmp = std::env::temp_dir().join(format!(
        "proofoven_rt_w5_07_{}_{}.oven",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let src = r#"level L1
protocol EquivInconclusiveProto
  parties: Alice
:
  round 1:
    Alice:
      xs = [1, 2, 3]
      for i in xs:
        output i
"#;
    std::fs::write(&tmp, src).expect("write temp equiv file");
    let path_str = tmp.to_str().unwrap();

    let j_out = run_oven(&["attack", "--pillar", "equiv", "--format", "json", path_str]);
    let j = parse_json(&j_out);
    assert_eq!(
        j_out.status.code(),
        Some(2),
        "expected rc=2 for inconclusive equiv, got {:?}\njson: {j}",
        j_out.status.code()
    );
    assert_eq!(j["exit_code"], 2);
    assert_eq!(j["trace_equiv"][0]["status"], "inconclusive", "{j}");

    let p_out = run_oven(&["attack", "--pillar", "equiv", "--format", "plain", path_str]);
    assert_eq!(p_out.status.code(), Some(2));
    let p_text = String::from_utf8_lossy(&p_out.stdout);
    assert!(
        p_text.contains("INCONCLUSIVE") && !p_text.contains("TRACE EQUIVALENT"),
        "unexpected plain equiv output:\n{p_text}"
    );

    let s_out = run_oven(&["attack", "--pillar", "equiv", "--format", "sarif", path_str]);
    assert_eq!(s_out.status.code(), Some(2));
    let sj = parse_json(&s_out);
    let results = sj["runs"][0]["results"]
        .as_array()
        .expect("sarif results array");
    assert!(
        results
            .iter()
            .any(|r| r["ruleId"].as_str() == Some("W_ATTACK_INCONCLUSIVE")),
        "SARIF must contain W_ATTACK_INCONCLUSIVE: {results:?}"
    );

    let _ = std::fs::remove_file(&tmp);
}

#[test]
fn rt_w5_08_attack_json_includes_stage1_diagnostics_on_exit_5() {
    let tmp = std::env::temp_dir().join(format!(
        "proofoven_rt_w5_08_{}_{}.oven",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let src = r#"level L1
fn reuse_nonce(m1: Bytes, m2: Bytes) -> (Bytes, Bytes):
  k <-$ Bits(128)
  c1 = k xor m1
  c2 = k xor m2
  return (c1, c2)
"#;
    std::fs::write(&tmp, src).expect("write temp nonce-reuse file");
    let path_str = tmp.to_str().unwrap();

    let out = run_oven(&["--format", "json", "attack", path_str]);
    let j = parse_json(&out);
    assert_eq!(
        out.status.code(),
        Some(5),
        "expected rc=5 for Stage 1 burnt error, got {:?}\njson: {j}",
        out.status.code()
    );
    assert_eq!(j["exit_code"], 5);
    let s1 = j["stage1_diagnostics"]
        .as_array()
        .expect("stage1_diagnostics array");
    assert!(
        s1.iter().any(|d| d["code"].as_str() == Some("E_TYPE_NONCE_REUSE")),
        "expected E_TYPE_NONCE_REUSE in stage1_diagnostics: {j}"
    );
    if j["report"].is_object() {
        let rdiags = j["report"]["diagnostics"]
            .as_array()
            .expect("report.diagnostics array");
        assert!(
            rdiags
                .iter()
                .any(|d| d["code"].as_str() == Some("E_TYPE_NONCE_REUSE")),
            "expected E_TYPE_NONCE_REUSE merged into report.diagnostics: {j}"
        );
    }

    let _ = std::fs::remove_file(&tmp);
}
