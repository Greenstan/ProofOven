use proofoven_cli::common::apply_eval_overrides;
use proofoven_cli::kitchen::{discover_kitchen, KitchenManifest};
use proofoven_cli::lsp::LspState;
use proofoven_cli::tui::{FocusPane, TraceTuiApp};
use proofoven_eval::{EvalOptions, PartyView, TraceEvent};
use ratatui::backend::TestBackend;
use ratatui::Terminal;
use std::collections::BTreeMap;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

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
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_phase1_cli_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn buffer_text(terminal: &Terminal<TestBackend>) -> String {
    let buf = terminal.backend().buffer();
    let mut out = String::new();
    for y in 0..buf.area.height {
        for x in 0..buf.area.width {
            out.push_str(buf[(x, y)].symbol());
        }
        out.push('\n');
    }
    out
}

#[test]
fn kitchen_auto_discovery_profile_override_and_cli_precedence() {
    let tmp = make_temp_dir("kitchen");
    let manifest = r#"
[project]
name = "demo_kitchen"
version = "0.1.0"
edition = "2026"
level = "L1"
entry = "main.oven"
src_dirs = ["src"]
test_dirs = ["tests"]

[security]
target_bits = 128
strict = false

[exec]
seed = "0x1234"
device = "cpu"
max_steps = 500000
allow_io_dirs = ["data/"]

[cook.latex]
out_dir = "out_tex"
style = "algorithm2e"
bib = true
strict_camera_ready = false

[cook.bin]
out_dir = "out_bin"
opt_level = "release"

[cook.lean]
out_dir = "out_lean"
kernel_version = "0.1.0"

[lint]
deny_warnings = false

[solvers]
timeout_secs = 15
cache = true

[dependencies]
local_pkg = { path = "../local" }

[profile.camera-ready]
level = "L3"
strict = true
deny_warnings = true
strict_camera_ready = true
"#;
    std::fs::create_dir_all(tmp.join("src")).unwrap();
    std::fs::create_dir_all(tmp.join("tests")).unwrap();
    std::fs::write(tmp.join("ProofOven.kitchen"), manifest).unwrap();
    std::fs::write(
        tmp.join("main.oven"),
        r#"level L1

fn add_one(x: Z) -> Z:
  x + 1

theorem pending_proof
  claim: add_one(1) == 2
proof:
  by admit

test "smoke":
  assert(add_one(1) == 2)
"#,
    )
    .unwrap();
    std::fs::write(tmp.join("src/helper.oven"), "fn helper(x: Z) -> Z:\n  x * 2\n").unwrap();

    // 1. Subdirectory auto-discovery + no <file> arg on `oven roast`
    let sub = tmp.join("src");
    let roast_out = Command::new(oven_bin())
        .current_dir(&sub)
        .args(["roast", "--format", "json"])
        .output()
        .expect("oven roast failed to spawn");
    assert!(
        roast_out.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&roast_out.stdout),
        String::from_utf8_lossy(&roast_out.stderr)
    );
    let roast_json: serde_json::Value = serde_json::from_slice(&roast_out.stdout).unwrap();
    assert_eq!(roast_json["seed"], "0x0000000000001234");
    assert!(roast_json["file"].as_str().unwrap().ends_with("main.oven"));

    // 2. CLI `--seed` overrides manifest `[exec].seed`
    let override_out = Command::new(oven_bin())
        .current_dir(&tmp)
        .args(["roast", "--seed", "99", "--format", "json"])
        .output()
        .expect("oven roast --seed failed");
    assert!(override_out.status.success());
    let override_json: serde_json::Value = serde_json::from_slice(&override_out.stdout).unwrap();
    assert_eq!(override_json["seed"], "0x0000000000000063");

    // 3. `oven bake --profile camera-ready` with NO <file> argument overrides level L1 -> L3
    // Wave 1' (Spec 15 F6): effective level L3 enforces E_L3_ADMIT_FORBIDDEN -> Underbaked (exit 3).
    let bake_out = Command::new(oven_bin())
        .current_dir(&tmp)
        .args(["bake", "--profile", "camera-ready", "--format", "json"])
        .output()
        .expect("oven bake failed");
    assert_eq!(
        bake_out.status.code(),
        Some(3),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&bake_out.stdout),
        String::from_utf8_lossy(&bake_out.stderr)
    );
    let bake_json: serde_json::Value = serde_json::from_slice(&bake_out.stdout).unwrap();
    assert_eq!(bake_json["level"], "L3");
    assert_eq!(bake_json["verdict"], "Underbaked");
    assert!(
        bake_json["diagnostics"]
            .as_array()
            .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_L3_ADMIT_FORBIDDEN")),
        "expected E_L3_ADMIT_FORBIDDEN in {bake_json}"
    );

    // 4. `--manifest` works from an unrelated directory
    let other_dir = make_temp_dir("other");
    let manifest_flag_out = Command::new(oven_bin())
        .current_dir(&other_dir)
        .args([
            "--manifest",
            tmp.join("ProofOven.kitchen").to_str().unwrap(),
            "check",
            "--format",
            "json",
        ])
        .output()
        .expect("oven --manifest check failed");
    assert!(
        manifest_flag_out.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&manifest_flag_out.stdout),
        String::from_utf8_lossy(&manifest_flag_out.stderr)
    );

    // 5. `oven cook --to latex` inherits kitchen `out_dir`, `style`, and `bib`
    let cook_out = Command::new(oven_bin())
        .current_dir(&tmp)
        .args(["cook", "--to", "latex", "--format", "json"])
        .output()
        .expect("oven cook failed");
    assert!(
        cook_out.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&cook_out.stdout),
        String::from_utf8_lossy(&cook_out.stderr)
    );
    let cook_json: serde_json::Value = serde_json::from_slice(&cook_out.stdout).unwrap();
    assert_eq!(cook_json["style"], "algorithm2e");
    assert!(tmp.join("out_tex/main.tex").exists());
    assert!(tmp.join("out_tex/oven_refs.bib").exists());

    // 6. `oven lock` generates deterministic `proofoven.lock` with BLAKE3 digests
    let lock1 = Command::new(oven_bin())
        .current_dir(&tmp)
        .args(["lock", "--format", "json"])
        .output()
        .expect("oven lock 1 failed");
    assert!(lock1.status.success());
    let lock_path = tmp.join("proofoven.lock");
    let lock_text_1 = std::fs::read_to_string(&lock_path).unwrap();

    let lock2 = Command::new(oven_bin())
        .current_dir(&tmp)
        .args(["lock"])
        .output()
        .expect("oven lock 2 failed");
    assert!(lock2.status.success());
    let lock_text_2 = std::fs::read_to_string(&lock_path).unwrap();
    assert_eq!(lock_text_1, lock_text_2, "proofoven.lock must be deterministic");

    let parsed_lock: toml::Value = toml::from_str(&lock_text_1).unwrap();
    assert_eq!(parsed_lock["lock_version"].as_integer(), Some(1));
    assert_eq!(parsed_lock["manifest_blake3"].as_str().unwrap().len(), 64);
    assert_eq!(parsed_lock["workspace_blake3"].as_str().unwrap().len(), 64);
    let files_tbl = parsed_lock["files"].as_table().unwrap();
    assert!(files_tbl.contains_key("main.oven"));
    assert!(files_tbl.contains_key("src/helper.oven"));

    // 7. `oven init` scaffolds a canonical ProofOven.kitchen parseable by KitchenManifest
    let init_dir = tmp.join("scaffolded");
    let init_out = Command::new(oven_bin())
        .current_dir(&tmp)
        .args(["init", init_dir.to_str().unwrap()])
        .output()
        .expect("oven init failed");
    assert!(init_out.status.success());
    let init_kitchen = std::fs::read_to_string(init_dir.join("ProofOven.kitchen")).unwrap();
    let parsed_init = KitchenManifest::parse_toml(&init_kitchen).unwrap();
    assert_eq!(parsed_init.project.name.as_deref(), Some("scaffolded"));
    assert_eq!(parsed_init.project.entry.as_deref(), Some("scaffolded.oven"));
    assert!(init_dir.join("scaffolded.oven").exists());

    let _ = std::fs::remove_dir_all(&tmp);
    let _ = std::fs::remove_dir_all(&other_dir);
}

#[test]
fn roast_and_sweep_cli_override_flags_and_eval_options() {
    let tmp = make_temp_dir("overrides");
    std::fs::create_dir_all(tmp.join("src")).unwrap();
    std::fs::write(
        tmp.join("ProofOven.kitchen"),
        r#"
[project]
name = "ov_test"
entry = "src/main.oven"
src_dirs = ["src"]

[exec]
max_steps = 123456
allow_io_dirs = ["data/"]
"#,
    )
    .unwrap();
    let loaded = discover_kitchen(Some(&tmp.join("ProofOven.kitchen")), None)
        .unwrap()
        .unwrap();
    let mut opts = EvalOptions::default();
    let inputs = vec![
        "Alice.x=42".to_string(),
        "Bob.msg=a=b=c".to_string(),
    ];
    apply_eval_overrides(
        &mut opts,
        Some(&tmp.join("src/main.oven")),
        &loaded.resolved,
        Some(&loaded.dir),
        Some("happy_path"),
        &inputs,
        Some("custom_gen"),
        true,
        true,
    )
    .unwrap();
    assert_eq!(opts.max_steps, 123456);
    assert_eq!(opts.scenario_filter.as_deref(), Some("happy_path"));
    assert_eq!(opts.input_overrides.get("Alice.x").map(String::as_str), Some("42"));
    assert_eq!(opts.input_overrides.get("Bob.msg").map(String::as_str), Some("a=b=c"));
    assert_eq!(opts.gen_override.as_deref(), Some("custom_gen"));
    assert!(opts.random_inputs);
    assert!(opts.redact_secrets);
    assert!(opts.base_dir.as_deref().unwrap().ends_with("src"));
    assert!(opts.search_dirs.iter().any(|d| d.ends_with("src")));
    assert!(opts.allow_io_dirs.iter().any(|d| d.ends_with("data/") || d.ends_with("data")));

    // CLI smoke checks for roast & sweep flags against a file with a real scenario
    let roast_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args([
            "roast",
            "tests/phase01/syntax/04_protocols_logging_stubs.oven",
            "--scenario",
            "pingpong_with_generator",
            "--input",
            "L.msg=7",
            "--input",
            "S.tag=\"k=v\"",
            "--gen",
            "gen_msg",
            "--random-inputs",
            "--redact-secrets",
            "--format",
            "json",
        ])
        .output()
        .expect("oven roast with overrides failed");
    assert!(
        roast_out.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&roast_out.stdout),
        String::from_utf8_lossy(&roast_out.stderr)
    );

    // Unknown --scenario fails cleanly via EvalOptions.scenario_filter
    let bad_sc = Command::new(oven_bin())
        .current_dir(repo_root())
        .args([
            "roast",
            "tests/phase01/algorithms/math_crt_ec.oven",
            "--scenario",
            "nonexistent_scenario",
            "--format",
            "json",
        ])
        .output()
        .expect("oven roast bad scenario failed");
    assert!(!bad_sc.status.success());

    let sweep_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args([
            "sweep",
            "tests/phase01/algorithms/caesar.oven",
            "--expr",
            "1 + 1 == 2",
            "--runs",
            "3",
            "--input",
            "A.x=1",
            "--gen",
            "gen_fn",
            "--random-inputs",
            "--format",
            "json",
        ])
        .output()
        .expect("oven sweep with overrides failed");
    assert!(
        sweep_out.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&sweep_out.stdout),
        String::from_utf8_lossy(&sweep_out.stderr)
    );

    // Invalid --input without '=' fails cleanly
    let bad_in = Command::new(oven_bin())
        .current_dir(repo_root())
        .args([
            "roast",
            "tests/phase01/algorithms/math_crt_ec.oven",
            "--input",
            "missing_equals",
        ])
        .output()
        .expect("oven roast bad input failed");
    assert!(!bad_in.status.success());

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn trace_tui_app_headless_test_backend_stepping_and_layout() {
    let events = vec![
        TraceEvent {
            step: 0,
            round: 1,
            party: Some("Alice".to_string()),
            kind: "send".to_string(),
            detail: "m1_hello".to_string(),
        },
        TraceEvent {
            step: 1,
            round: 1,
            party: Some("Bob".to_string()),
            kind: "recv".to_string(),
            detail: "m1_hello".to_string(),
        },
        TraceEvent {
            step: 2,
            round: 2,
            party: Some("Bob".to_string()),
            kind: "send".to_string(),
            detail: "m2_reply".to_string(),
        },
    ];
    let mut alice = PartyView::new("Alice");
    alice.inputs.insert("secret".to_string(), "42".to_string());
    alice.coins.push(("r".to_string(), "0xab".to_string()));
    alice.sent.push((1, "Bob".to_string(), "m1_hello".to_string()));
    alice.received.push((2, "Bob".to_string(), "m2_reply".to_string()));
    alice.ro_queries.push(("H".to_string(), "m1".to_string(), "0xcd".to_string()));
    alice.outputs.push("done".to_string());

    let mut bob = PartyView::new("Bob");
    bob.inputs.insert("key".to_string(), "99".to_string());
    bob.received.push((1, "Alice".to_string(), "m1_hello".to_string()));
    bob.sent.push((2, "Alice".to_string(), "m2_reply".to_string()));

    let mut views = BTreeMap::new();
    views.insert("Alice".to_string(), alice);
    views.insert("Bob".to_string(), bob);

    let mut app = TraceTuiApp::new("demo.oven", events, &views);
    let backend = TestBackend::new(120, 32);
    let mut terminal = Terminal::new(backend).unwrap();

    // Initial state: step 1/3, round 1, Alice selected
    terminal.draw(|f| app.draw(f)).unwrap();
    let frame1 = buffer_text(&terminal);
    assert!(frame1.contains("ProofOven Time-Travel Trace Debugger"), "{frame1}");
    assert!(frame1.contains("Step 1/3"), "{frame1}");
    assert!(frame1.contains("Round 1"), "{frame1}");
    assert!(frame1.contains("[Alice]"), "{frame1}");
    assert!(frame1.contains("m1_hello"), "{frame1}");
    assert!(frame1.contains("Tab: Party"), "{frame1}");
    // In Alice's PartyView at round 1, round-2 recv should not be visible in Received section yet
    assert!(!frame1.contains("r2 <- Bob: m2_reply"), "{frame1}");

    // Jump end -> step 3/3, round 2, round-2 recv visible
    app.jump_end();
    assert_eq!(app.selected_step, 2);
    terminal.draw(|f| app.draw(f)).unwrap();
    let frame2 = buffer_text(&terminal);
    assert!(frame2.contains("Step 3/3"), "{frame2}");
    assert!(frame2.contains("Round 2"), "{frame2}");
    assert!(frame2.contains("r2 <- Bob: m2_reply"), "{frame2}");

    // Step back -> step 2/3, jump start -> step 1/3
    app.step_back();
    assert_eq!(app.selected_step, 1);
    app.step_forward();
    assert_eq!(app.selected_step, 2);
    app.jump_start();
    assert_eq!(app.selected_step, 0);

    // Next party & toggle focus
    app.next_party();
    app.toggle_focus();
    assert_eq!(app.focus, FocusPane::PartyInspector);
    terminal.draw(|f| app.draw(f)).unwrap();
    let frame3 = buffer_text(&terminal);
    assert!(frame3.contains("[Bob]"), "{frame3}");
    assert!(frame3.contains("key = 99"), "{frame3}");
    assert!(frame3.contains("Focus: Party Inspector"), "{frame3}");
}

#[test]
fn check_watch_single_cycle_exits_cleanly() {
    let out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args([
            "check",
            "tests/phase01/algorithms/aes128.oven",
            "--watch",
            "--watch-cycles",
            "1",
            "--format",
            "plain",
        ])
        .output()
        .expect("oven check --watch failed");
    assert!(
        out.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stdout.contains("ProofOven Check"), "stdout: {stdout}");
    assert!(stderr.contains("watch cycle 1"), "stderr: {stderr}");
}

#[test]
fn lsp_cache_hit_unit_and_stdio_hover_and_inlay_hints() {
    let src = r#"level L1

fn encrypt_demo(pt: Z_256[*], delta: Z, lambda: Z) -> Z_256[*]:
  r <-$ Z_q
  // comment xor -> ignore me
  s = "string xor -> ignore me"
  ok = (delta <= lambda) ==> (lambda >= delta)
  pt xor r
"#;

    // 1. Unit test early-cutoff BLAKE3 cache hit
    let mut state = LspState::default();
    let (hit1, d1) = state.update_document("file:///demo.oven", src);
    assert!(!hit1);
    let (hit2, d2) = state.update_document("file:///demo.oven", src);
    assert!(hit2, "duplicate update with identical BLAKE3 must hit cache");
    assert_eq!(state.cache_hits, 1);
    assert_eq!(d1, d2);

    // 2. Full stdio integration test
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
                    "uri": "file:///tmp/rich.oven",
                    "languageId": "proofoven",
                    "version": 1,
                    "text": src
                }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": "file:///tmp/rich.oven" },
                "position": { "line": 2, "character": 5 }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/inlayHint",
            "params": {
                "textDocument": { "uri": "file:///tmp/rich.oven" },
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 10, "character": 0 }
                }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": "file:///tmp/rich.oven", "version": 2 },
                "contentChanges": [{ "text": src }]
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 4,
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
    assert!(out.status.success(), "lsp exit: {:?}", out.status);
    let stdout = String::from_utf8_lossy(&out.stdout);

    // Parse all framed JSON-RPC messages
    let mut parsed_msgs: Vec<serde_json::Value> = Vec::new();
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
        let body = &rest[body_start..body_start + len];
        parsed_msgs.push(serde_json::from_str(body).unwrap());
        rest = &rest[body_start + len..];
    }

    let init = parsed_msgs.iter().find(|m| m["id"] == 1).unwrap();
    assert_eq!(init["result"]["capabilities"]["hoverProvider"], true);
    assert_eq!(init["result"]["capabilities"]["inlayHintProvider"], true);

    let hover = parsed_msgs.iter().find(|m| m["id"] == 2).unwrap();
    let md = hover["result"]["contents"]["value"]
        .as_str()
        .expect("hover must return markdown");
    assert!(md.contains("encrypt_demo"), "hover md: {md}");
    assert!(md.contains("Big-O"), "hover md: {md}");
    assert!(md.contains("Effects"), "hover md: {md}");
    assert!(md.contains("IR Digest"), "hover md: {md}");

    let hints = parsed_msgs.iter().find(|m| m["id"] == 3).unwrap();
    let hint_arr = hints["result"].as_array().unwrap();
    let labels: Vec<&str> = hint_arr
        .iter()
        .map(|h| h["label"].as_str().unwrap())
        .collect();
    for expected in ["→", "←$", "⊕", "⇒", "≤", "≥", "δ", "λ"] {
        assert!(
            labels.contains(&expected),
            "expected inlay hint `{expected}`, got {labels:?}"
        );
    }
    // Verify comment line (line 4) and string line (line 5) produced zero hints
    for h in hint_arr {
        let line = h["position"]["line"].as_u64().unwrap();
        assert!(
            line != 4 && line != 5,
            "unexpected inlay hint inside comment/string on line {line}: {h}"
        );
    }

    // Verify duplicate didChange produced identical publishDiagnostics
    let pub_diags: Vec<&serde_json::Value> = parsed_msgs
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .collect();
    assert_eq!(pub_diags.len(), 2);
    assert_eq!(pub_diags[0]["params"]["diagnostics"], pub_diags[1]["params"]["diagnostics"]);
}
