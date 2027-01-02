use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("resolve ProofOven repo root")
}

fn make_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_phase4b_kernel_studio_{}_{}_{}",
        label,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn run_oven_in(cwd: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).to_string()
}

#[test]
fn kernel_executes_literate_oven_md_with_shared_state_and_writes_out() {
    let root = repo_root();
    let tmp = make_temp_dir("literate_out");
    let out_md = tmp.join("literate_crypto_demo.executed.md");
    let notebook = root.join("tests/phase04/literate_crypto_demo.oven.md");
    assert!(notebook.is_file(), "missing demo notebook at {}", notebook.display());

    let out = run_oven_in(
        &root,
        &[
            "kernel",
            notebook.to_str().unwrap(),
            "--out",
            out_md.to_str().unwrap(),
            "--seed",
            "0x1337",
            "--format",
            "json",
        ],
    );
    let stdout = stdout_str(&out);
    let stderr = stderr_str(&out);
    assert!(
        out.status.success(),
        "expected exit 0 for demo notebook.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    let json: serde_json::Value =
        serde_json::from_str(&stdout).expect("kernel --format json must emit valid JSON");
    assert_eq!(json["ok"], serde_json::json!(true));
    assert_eq!(json["total_cells"], serde_json::json!(3));
    assert_eq!(json["passed_cells"], serde_json::json!(3));
    assert_eq!(json["failed_cells"], serde_json::json!(0));

    let cells = json["cells"].as_array().expect("cells must be a JSON array");
    assert_eq!(cells.len(), 3, "expected 3 executed cells");
    for (idx, cell) in cells.iter().enumerate() {
        assert_eq!(
            cell["ok"],
            serde_json::json!(true),
            "cell #{} failed: {cell}",
            idx + 1
        );
        assert_eq!(cell["status"], serde_json::json!("PASS"));
    }

    // Verify cross-cell state worked in Cell 2 (calling rsa_crt_recombine from Cell 1)
    let cell2_prints = cells[1]["prints"]
        .as_array()
        .expect("cell 2 prints array")
        .iter()
        .filter_map(|v| v.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        cell2_prints.contains("Cell 2 OK") && cell2_prints.contains("aes_roundtrip=true"),
        "expected Cell 2 cross-cell print output, got: {cell2_prints}"
    );

    // Verify --out executed Markdown contains original prose AND rendered outputs
    let rendered = fs::read_to_string(&out_md).expect("read rendered executed markdown");
    assert!(
        rendered.contains("# ProofOven Literate Cryptography Demo"),
        "rendered markdown must preserve prose heading"
    );
    assert!(
        rendered.contains("> Output:"),
        "rendered markdown must contain rendered > Output: blocks"
    );
    assert!(
        rendered.contains("✓ PASS"),
        "rendered markdown must include live PASS badges"
    );
    assert!(
        rendered.contains("Cell 3 OK: P256 group identities verified"),
        "rendered markdown must include Cell 3 print output"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn kernel_reports_failing_cell_with_nonzero_exit() {
    let root = repo_root();
    let tmp = make_temp_dir("failing_cell");
    let nb_path = tmp.join("failing.oven.md");
    fs::write(
        &nb_path,
        r#"# Failing Notebook Test

```oven
a = 40
b = 2
assert(a + b == 42)
```

```oven
assert(1 == 2, "intentional cell failure")
```
"#,
    )
    .expect("write failing notebook");

    let out = run_oven_in(
        &root,
        &["kernel", nb_path.to_str().unwrap(), "--format", "json"],
    );
    let stdout = stdout_str(&out);
    assert!(
        !out.status.success(),
        "expected non-zero exit code for failing cell.\nstdout:\n{stdout}"
    );

    let json: serde_json::Value =
        serde_json::from_str(&stdout).expect("failing kernel --format json must still emit valid JSON");
    assert_eq!(json["ok"], serde_json::json!(false));
    assert_eq!(json["total_cells"], serde_json::json!(2));
    assert_eq!(json["passed_cells"], serde_json::json!(1));
    assert_eq!(json["failed_cells"], serde_json::json!(1));

    let cells = json["cells"].as_array().expect("cells array");
    assert_eq!(cells[0]["ok"], serde_json::json!(true));
    assert_eq!(cells[1]["ok"], serde_json::json!(false));
    let err_msg = cells[1]["error"].as_str().unwrap_or("");
    assert!(
        err_msg.contains("intentional cell failure") || !err_msg.is_empty(),
        "expected cell 2 error message, got: {err_msg}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn kernel_install_jupyter_writes_valid_kernelspec_and_stdio_executes() {
    let root = repo_root();
    let tmp = make_temp_dir("jupyter_stdio");
    let ks_dir = tmp.join("kernels/proofoven");

    // 1. Test --install-jupyter --kernelspec-dir <tmp>
    let install_out = run_oven_in(
        &root,
        &[
            "kernel",
            "--install-jupyter",
            "--kernelspec-dir",
            ks_dir.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(
        install_out.status.success(),
        "install-jupyter failed: {}",
        stderr_str(&install_out)
    );

    let kernel_json_path = ks_dir.join("kernel.json");
    assert!(
        kernel_json_path.is_file(),
        "kernel.json must be written at {}",
        kernel_json_path.display()
    );
    let ks_raw = fs::read_to_string(&kernel_json_path).expect("read kernel.json");
    let ks: serde_json::Value =
        serde_json::from_str(&ks_raw).expect("kernel.json must be valid JSON");
    assert_eq!(ks["language"], serde_json::json!("oven"));
    assert_eq!(ks["display_name"], serde_json::json!("ProofOven"));
    let argv = ks["argv"].as_array().expect("argv must be array");
    assert!(
        argv.iter().any(|v| v.as_str() == Some("kernel"))
            && argv.iter().any(|v| v.as_str() == Some("--stdio")),
        "argv must invoke `kernel --stdio`, got: {argv:?}"
    );

    // 2. Test --stdio JSON-RPC stateful execution across two requests + complete + shutdown
    let mut child = Command::new(oven_bin())
        .current_dir(&root)
        .args(["kernel", "--stdio"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn oven kernel --stdio");

    {
        let stdin = child.stdin.as_mut().expect("open stdin");
        writeln!(
            stdin,
            r#"{{"id": 1, "method": "execute", "code": "fn triple(n: Int) -> Int:\n  return n * 3\nbase_val = 14"}}"#
        )
        .unwrap();
        writeln!(
            stdin,
            r#"{{"id": 2, "method": "execute", "code": "triple(base_val)"}}"#
        )
        .unwrap();
        writeln!(
            stdin,
            r#"{{"id": 3, "method": "complete", "code": "tri"}}"#
        )
        .unwrap();
        writeln!(stdin, r#"{{"id": 4, "method": "shutdown"}}"#).unwrap();
    }

    let output = child.wait_with_output().expect("wait for stdio kernel");
    let stdout = stdout_str(&output);
    let stderr = stderr_str(&output);
    assert!(
        output.status.success(),
        "stdio kernel failed.\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    let lines: Vec<serde_json::Value> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("each stdio response line must be valid JSON"))
        .collect();
    assert_eq!(lines.len(), 4, "expected 4 JSON-RPC responses, got: {lines:?}");

    assert_eq!(lines[0]["id"], serde_json::json!(1));
    assert_eq!(lines[0]["ok"], serde_json::json!(true));

    assert_eq!(lines[1]["id"], serde_json::json!(2));
    assert_eq!(lines[1]["ok"], serde_json::json!(true));
    assert_eq!(lines[1]["result"], serde_json::json!("42"));

    assert_eq!(lines[2]["id"], serde_json::json!(3));
    assert_eq!(lines[2]["ok"], serde_json::json!(true));
    let matches = lines[2]["matches"]
        .as_array()
        .expect("complete matches array");
    assert!(
        matches.iter().any(|m| m.as_str() == Some("triple")),
        "expected `triple` in completion matches, got: {matches:?}"
    );

    assert_eq!(lines[3]["id"], serde_json::json!(4));
    assert_eq!(lines[3]["ok"], serde_json::json!(true));
    assert_eq!(lines[3]["status"], serde_json::json!("shutdown"));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn studio_check_outputs_valid_json_and_rich_card() {
    let root = repo_root();

    // 1. --check --format json
    let json_out = run_oven_in(&root, &["studio", "--check", "--format", "json"]);
    let json_stdout = stdout_str(&json_out);
    assert!(
        json_out.status.success(),
        "oven studio --check --format json must exit 0.\nstderr:\n{}",
        stderr_str(&json_out)
    );
    let parsed: serde_json::Value =
        serde_json::from_str(&json_stdout).expect("studio --check --format json must be valid JSON");
    assert_eq!(parsed["ok"], serde_json::json!(true));
    assert_eq!(parsed["mode"], serde_json::json!("check"));
    assert_eq!(parsed["port"], serde_json::json!(1420));
    assert!(parsed["checks"]["studio_workspace"].is_object());
    assert!(parsed["checks"]["oven_binary"]["found"].as_bool().unwrap_or(false));
    assert!(parsed["checks"]["bun"].is_object());
    assert!(parsed["checks"]["npm"].is_object());
    assert!(parsed["checks"]["lean"].is_object());

    // 2. --check --format plain
    let plain_out = run_oven_in(&root, &["studio", "--check", "--format", "plain"]);
    let plain_stdout = stdout_str(&plain_out);
    assert!(
        plain_out.status.success(),
        "oven studio --check --format plain must exit 0"
    );
    assert!(
        plain_stdout.contains("ProofOven Studio Check"),
        "plain output must include Studio Check header, got:\n{plain_stdout}"
    );
    assert!(
        plain_stdout.contains("oven binary"),
        "plain output must report oven binary status"
    );

    // 3. Normal headless invocation (without --check) must also succeed cleanly
    let launch_out = run_oven_in(&root, &["studio", "--port", "5173", "--format", "plain"]);
    let launch_stdout = stdout_str(&launch_out);
    assert!(
        launch_out.status.success(),
        "oven studio headless guidance must exit 0"
    );
    assert!(
        launch_stdout.contains("5173"),
        "launch guidance must reflect requested --port"
    );
}
