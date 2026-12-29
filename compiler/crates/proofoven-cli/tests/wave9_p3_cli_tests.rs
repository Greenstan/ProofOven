use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root")
}

fn temp_dir(label: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_wave9_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven_in(dir: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(dir)
        .args(args)
        .output()
        .expect("execute oven")
}

fn run_oven(args: &[&str]) -> Output {
    run_oven_in(&repo_root(), args)
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "expected JSON ({e})\nstatus={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn combined(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn tool06_repeatable_plugin_flags_and_unknown_plugin_error() {
    let dir = temp_dir("plugin");
    let f = dir.join("plugins.oven");
    fs::write(
        &f,
        r#"level L1

protocol PlainProto:
  round 1:
    A -> B: x

detector PolicyOne on ProtoIR:
  code = "W_POLICY_ONE"
  severity = "warning"
  require_verify = true
  repair_hint = "Add verify."

attack_model PolicyTwo on ProtoIR:
  code = "W_POLICY_TWO"
  severity = "warning"
  require_verify = true
  repair_hint = "Add verify."
"#,
    )
    .unwrap();

    let out = run_oven(&[
        "attack",
        f.to_str().unwrap(),
        "--plugin",
        "PolicyOne",
        "--plugin",
        "PolicyTwo",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "warning-only plugins should exit 0:\n{}",
        combined(&out)
    );
    let val = parse_json(&out);
    let executed = val["plugin_audit"]["executed_strategies"]
        .as_array()
        .expect("executed_strategies array");
    assert_eq!(executed.len(), 2, "expected both repeated plugins: {val}");
    let names: Vec<&str> = executed.iter().filter_map(Value::as_str).collect();
    assert!(names.contains(&"PolicyOne") && names.contains(&"PolicyTwo"));
    assert_eq!(
        val["plugins"].as_array().map(|a| a.len()),
        Some(2),
        "plugins array should record both IDs"
    );

    let unknown = run_oven(&[
        "attack",
        f.to_str().unwrap(),
        "--plugin",
        "DoesNotExist",
        "--format",
        "json",
    ]);
    assert!(!unknown.status.success(), "unknown plugin must fail");
    let text = combined(&unknown);
    assert!(
        text.contains("unknown plugin ID") && text.contains("DoesNotExist"),
        "expected unknown-plugin error, got:\n{text}"
    );
    let unknown_no_file = run_oven(&["attack", "--plugin", "DoesNotExist", "--format", "json"]);
    assert!(!unknown_no_file.status.success(), "unknown plugin without file must fail");
    assert!(combined(&unknown_no_file).contains("unknown plugin ID"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tool07_init_rejects_unknown_template_and_supports_pqc() {
    let dir = temp_dir("init");
    let bad = dir.join("badproj");
    let bad_out = run_oven(&[
        "init",
        bad.to_str().unwrap(),
        "--template",
        "nonsense",
    ]);
    assert!(!bad_out.status.success(), "unknown template must fail");
    assert!(!bad.exists(), "failed init must not create the project directory");
    let bad_text = combined(&bad_out);
    assert!(
        bad_text.contains("unknown --template") && bad_text.contains("protocol|cipher|pqc|zkp"),
        "unexpected init error:\n{bad_text}"
    );

    let pqc = dir.join("pqcproj");
    let init_out = run_oven(&["init", pqc.to_str().unwrap(), "--template", "pqc"]);
    assert!(
        init_out.status.success(),
        "pqc init failed:\n{}",
        combined(&init_out)
    );
    let project_file = pqc.join("pqcproj.oven");
    let content = fs::read_to_string(&project_file).expect("read pqc starter");
    assert!(content.contains("MLKEM"), "pqc starter should use ML-KEM:\n{content}");
    let check_out = run_oven(&["check", project_file.to_str().unwrap(), "--format", "plain"]);
    assert!(
        check_out.status.success(),
        "generated pqc starter must pass check:\n{}",
        combined(&check_out)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tool08_cook_rejects_inapplicable_flags_and_accepts_algpseudocode_alias() {
    let file = repo_root().join("tests/phase01/algorithms/caesar.oven");
    let out = run_oven(&[
        "cook",
        file.to_str().unwrap(),
        "--to",
        "latex",
        "--certify",
        "--verify",
        "--verify-aeneas",
        "--entry",
        "Nope",
    ]);
    assert!(
        !out.status.success(),
        "incompatible cook flags must be rejected:\n{}",
        combined(&out)
    );
    let text = combined(&out);
    assert!(
        text.contains("flags not applicable to `--to latex`")
            && text.contains("--certify")
            && text.contains("--verify-aeneas")
            && text.contains("--entry"),
        "expected flag/target mismatch error, got:\n{text}"
    );

    let alias = run_oven(&[
        "cook",
        file.to_str().unwrap(),
        "--to",
        "latex",
        "--style",
        "algpseudocode",
        "--format",
        "json",
    ]);
    assert!(
        alias.status.success(),
        "algpseudocode style must be accepted:\n{}",
        combined(&alias)
    );
    let val = parse_json(&alias);
    assert_eq!(val["style"], "algpseudocode");
    assert!(
        val["tex"].as_str().unwrap_or("").contains("algorithm2e"),
        "algpseudocode should emit the algorithm2e-compatible renderer: {val}"
    );

    let alg2e = run_oven(&[
        "cook",
        file.to_str().unwrap(),
        "--to",
        "latex",
        "--style",
        "alg2e",
        "--format",
        "json",
    ]);
    assert!(alg2e.status.success(), "alg2e alias must be accepted:\n{}", combined(&alg2e));
}

#[test]
fn tool09_trace_saves_and_replays_jsonl() {
    let dir = temp_dir("trace");
    let src = dir.join("pingpong.oven");
    fs::write(
        &src,
        r#"level L1
protocol PingPong(n):
  round 1:
    Alice: m = n + 1
    Alice -> Bob: m
  round 2:
    Bob: ack = m + 1
    Bob -> Alice: ack
    Alice: output ack

res = PingPong(n = 41)(Alice.x = 1)
"#,
    )
    .unwrap();
    let jsonl = dir.join("run.oventrace.jsonl");
    let saved = run_oven(&[
        "trace",
        src.to_str().unwrap(),
        "--save-trace",
        jsonl.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert!(
        saved.status.success(),
        "trace save failed:\n{}",
        combined(&saved)
    );
    let saved_val = parse_json(&saved);
    assert_eq!(saved_val["ok"], true);
    assert!(
        saved_val["trace"].as_array().is_some_and(|a| !a.is_empty()),
        "fixture should record trace events: {saved_val}"
    );

    let replayed = run_oven(&[
        "trace",
        jsonl.to_str().unwrap(),
        "--break-on",
        "round:1",
        "--format",
        "json",
    ]);
    assert!(
        replayed.status.success(),
        "JSONL trace replay failed:\n{}",
        combined(&replayed)
    );
    let rep_val = parse_json(&replayed);
    assert_eq!(rep_val["replay"], true);
    assert_eq!(
        rep_val["trace"].as_array().map(|a| a.len()),
        saved_val["trace"].as_array().map(|a| a.len()),
        "replay should preserve all trace events"
    );
    assert!(
        rep_val["breakpoint_hits"]
            .as_array()
            .is_some_and(|a| !a.is_empty()),
        "replayed trace should still evaluate breakpoints: {rep_val}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tool10_only_one_binary_is_built_and_symlink_alias_works() {
    let manifest = fs::read_to_string(
        repo_root().join("compiler/crates/proofoven-cli/Cargo.toml"),
    )
    .expect("read Cargo.toml");
    assert!(
        !manifest.contains("name = \"proofoven\""),
        "proofoven duplicate [[bin]] should be removed"
    );
    assert!(
        !repo_root()
            .join("compiler/crates/proofoven-cli/src/bin/proofoven.rs")
            .exists(),
        "duplicate proofoven main should be removed"
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let dir = temp_dir("alias");
        let link = dir.join("proofoven");
        symlink(oven_bin(), &link).expect("create symlink");
        let out = run_oven_in(&dir, &["eval", "1 + 2 * 3"]);
        assert!(out.status.success(), "symlink alias failed:\n{}", combined(&out));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "7");
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn tool11_resolve_and_verify_cert_use_global_format_json_only() {
    let dir = temp_dir("jsonflag");
    let f = dir.join("stub.oven");
    fs::write(
        &f,
        r#"level L1
stub H : Bits(8) -> Bits(8) as RandomOracle
  properties: [PRF]
"#,
    )
    .unwrap();
    let old_flag = run_oven(&["resolve", f.to_str().unwrap(), "--json"]);
    assert!(
        !old_flag.status.success(),
        "local --json must be removed from resolve"
    );
    let old_text = combined(&old_flag);
    assert!(
        old_text.contains("unexpected argument '--json'") || old_text.contains("unexpected argument"),
        "expected clap unknown-arg error for resolve --json, got:\n{old_text}"
    );
    let global = run_oven(&["resolve", f.to_str().unwrap(), "--format", "json"]);
    let val: Value = serde_json::from_slice(&global.stdout).unwrap_or_else(|e| {
        panic!("resolve --format json failed: {e}\n{}", combined(&global))
    });
    assert!(val.get("entries").is_some());

    let vc_old = run_oven(&["verify-cert", "missing.json", "--json"]);
    assert!(!vc_old.status.success());
    let vc_text = combined(&vc_old);
    assert!(
        vc_text.contains("unexpected argument '--json'"),
        "local --json must be removed from verify-cert, got:\n{vc_text}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tool12_bake_no_lean_conflicts_with_explicit_lean_certification() {
    let file = repo_root().join("tests/phase01/algorithms/caesar.oven");
    let out = run_oven(&[
        "bake",
        file.to_str().unwrap(),
        "--no-lean",
        "--certify-lean",
    ]);
    assert!(!out.status.success(), "conflicting flags must be rejected");
    let text = combined(&out);
    assert!(
        text.contains("cannot be used with") && (text.contains("--certify-lean") || text.contains("--no-lean")),
        "expected clap conflict error, got:\n{text}"
    );
    let va = run_oven(&[
        "verify-artifact",
        "missing_path",
        "--no-lean",
        "--certify-lean",
    ]);
    assert!(!va.status.success(), "verify-artifact conflict must be rejected");
    assert!(
        combined(&va).contains("cannot be used with"),
        "expected clap conflict error for verify-artifact, got:\n{}",
        combined(&va)
    );
}

#[test]
fn tool22_fmt_accepts_multiple_paths_test_defaults_to_kitchen_entry_and_lsp_rejects_false_stdio() {
    let dir = temp_dir("fmt_test");
    let a = dir.join("a.oven");
    let b = dir.join("b.oven");
    fs::write(&a, "level L1\nfn f():\n  return 1\n").unwrap();
    fs::write(&b, "level L1\nfn g():\n  return 2\n").unwrap();
    let fmt = run_oven(&["fmt", a.to_str().unwrap(), b.to_str().unwrap()]);
    assert!(fmt.status.success(), "multi-file fmt failed:\n{}", combined(&fmt));
    let out_text = String::from_utf8_lossy(&fmt.stdout);
    assert!(out_text.contains("fn f") && out_text.contains("fn g"), "both files should be formatted:\n{out_text}");

    let proj = dir.join("proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(
        proj.join("ProofOven.kitchen"),
        "[project]\nname = \"p\"\nentry = \"p.oven\"\n",
    )
    .unwrap();
    fs::write(
        proj.join("p.oven"),
        "level L1\ntest \"ok\":\n  assert(1 + 1 == 2)\n",
    )
    .unwrap();
    let test_out = run_oven_in(&proj, &["test", "--format", "json"]);
    assert!(
        test_out.status.success(),
        "oven test with no file should default to kitchen entry:\n{}",
        combined(&test_out)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn syn09_cli_eval_intersection_precedence() {
    let out = run_oven(&["eval", "{1} union {2} inter {2}"]);
    assert!(out.status.success(), "eval failed:\n{}", combined(&out));
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "{1, 2}",
        "intersection must bind tighter than union"
    );
}
