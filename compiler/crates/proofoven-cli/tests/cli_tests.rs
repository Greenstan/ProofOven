use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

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

#[test]
fn eval_crt_standalone() {
    let out = run_oven(&["eval", "crt([(2, 3), (3, 5), (2, 7)])"]);
    assert!(
        out.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.trim() == "23", "expected 23, got: {stdout:?}");
}

#[test]
fn compile_aes128_prints_blake3_and_typed_ir() {
    let out = run_oven(&["compile", "tests/phase01/algorithms/aes128.oven"]);
    assert!(
        out.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("BLAKE3"), "stdout: {stdout}");
    assert!(stdout.contains("TypedIR"), "stdout: {stdout}");
    assert!(stdout.contains("COMPILED"), "stdout: {stdout}");
}

#[test]
fn eval_caesar_with_file() {
    let out = run_oven(&[
        "eval",
        "tests/phase01/algorithms/caesar.oven",
        "Alpha26.decode(caesar_enc(Alpha26(\"HELLO\"), 3))",
    ]);
    assert!(
        out.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("\"KHOOR\""),
        "expected \"KHOOR\", got: {stdout:?}"
    );
}

#[test]
fn init_check_fmt_lint_attack_sweep_trace_test_repl_and_cook_check() {
    let tmp = std::env::temp_dir().join(format!("oven_cli_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // init
    let proj_dir = tmp.join("demo_proto");
    let init_out = run_oven(&[
        "init",
        proj_dir.to_str().unwrap(),
        "--template",
        "protocol",
    ]);
    assert!(init_out.status.success(), "init stderr: {}", String::from_utf8_lossy(&init_out.stderr));
    assert!(proj_dir.join("ProofOven.kitchen").exists());
    assert!(proj_dir.join(".gitignore").exists());

    // check & fmt & lint
    let check_out = run_oven(&["check", "tests/phase01/algorithms/aes128.oven"]);
    assert!(check_out.status.success(), "check: {}", String::from_utf8_lossy(&check_out.stdout));

    let fmt_out = run_oven(&["fmt", "tests/phase01/algorithms/caesar.oven"]);
    assert!(fmt_out.status.success(), "fmt: {}", String::from_utf8_lossy(&fmt_out.stderr));

    let lint_out = run_oven(&["lint", "tests/phase01/algorithms/aes128.oven"]);
    assert!(lint_out.status.success(), "lint: {}", String::from_utf8_lossy(&lint_out.stdout));

    // attack alias burn
    let burn_out = run_oven(&["burn", "tests/phase01/algorithms/caesar.oven"]);
    assert_eq!(burn_out.status.code(), Some(5));

    // sweep
    let sweep_out = run_oven(&[
        "sweep",
        "tests/phase01/algorithms/caesar.oven",
        "--expr",
        "Alpha26.decode(caesar_enc(Alpha26(\"HELLO\"), 3)) == \"KHOOR\"",
        "--runs",
        "5",
    ]);
    assert!(sweep_out.status.success(), "sweep: {}", String::from_utf8_lossy(&sweep_out.stderr));

    // trace
    let trace_path = tmp.join("trace.jsonl");
    let trace_out = run_oven(&[
        "trace",
        "tests/phase01/algorithms/math_crt_ec.oven",
        "--save-trace",
        trace_path.to_str().unwrap(),
    ]);
    assert!(trace_out.status.success(), "trace: {}", String::from_utf8_lossy(&trace_out.stderr));
    assert!(trace_path.exists());

    // cook --to latex --out & --check
    let latex_dir = tmp.join("latex_out");
    let cook_out = run_oven(&[
        "cook",
        "tests/phase01/algorithms/ipsica_e.oven",
        "--to",
        "latex",
        "--bib",
        "--out",
        latex_dir.to_str().unwrap(),
    ]);
    assert!(cook_out.status.success(), "cook: {}", String::from_utf8_lossy(&cook_out.stderr));
    assert!(latex_dir.join("ipsica_e.tex").exists());
    assert!(latex_dir.join("ipsica_e.tikz.tex").exists());
    assert!(latex_dir.join("ipsica_e_bigo.tex").exists());
    assert!(latex_dir.join("oven_refs.bib").exists());

    let drift_out = run_oven(&[
        "latex",
        "tests/phase01/algorithms/ipsica_e.oven",
        "--out",
        latex_dir.to_str().unwrap(),
        "--check",
    ]);
    assert!(drift_out.status.success(), "drift check: {}", String::from_utf8_lossy(&drift_out.stderr));

    // repl stateful multi-line session
    let mut repl = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["repl", "tests/phase01/algorithms/caesar.oven"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to spawn repl");
    {
        let mut stdin = repl.stdin.take().unwrap();
        writeln!(stdin, "pt = Alpha26(\"HELLO\")").unwrap();
        writeln!(stdin, "Alpha26.decode(caesar_enc(pt, 3))").unwrap();
        writeln!(stdin, ":bigo caesar_enc").unwrap();
        writeln!(stdin, ":q").unwrap();
    }
    let repl_out = repl.wait_with_output().unwrap();
    assert!(repl_out.status.success());
    let repl_stdout = String::from_utf8_lossy(&repl_out.stdout);
    assert!(repl_stdout.contains("\"KHOOR\""), "repl stdout: {repl_stdout}");
    assert!(repl_stdout.contains("caesar_enc"), "repl stdout: {repl_stdout}");

    // proofoven alias binary
    let alias_out = Command::new(env!("CARGO_BIN_EXE_proofoven"))
        .current_dir(repo_root())
        .args(["eval", "1 + 2 * 3"])
        .output()
        .expect("failed to execute proofoven alias");
    assert!(alias_out.status.success());
    assert_eq!(String::from_utf8_lossy(&alias_out.stdout).trim(), "7");

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn bake_caesar_returns_exit_5_burnt_with_brk19_and_repair() {
    let out = run_oven(&["bake", "tests/phase01/algorithms/caesar.oven"]);
    assert_eq!(
        out.status.code(),
        Some(5),
        "expected exit 5 (BURNT), got {:?}\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("BURNT"), "stdout: {stdout}");
    assert!(stdout.contains("BRK-19"), "stdout: {stdout}");
    assert!(stdout.contains("Repair Recipe"), "stdout: {stdout}");
}

#[test]
fn roast_math_crt_ec_succeeds() {
    let out = run_oven(&["roast", "tests/phase01/algorithms/math_crt_ec.oven"]);
    assert!(
        out.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("ProofOven Roast"), "stdout: {stdout}");
}

#[test]
fn cook_ipsica_latex_emits_cryptocode_and_provenance_header() {
    let out = run_oven(&[
        "cook",
        "tests/phase01/algorithms/ipsica_e.oven",
        "--to",
        "latex",
        "--bib",
    ]);
    assert!(
        out.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("% proofoven-ir-blake3:"),
        "stdout: {stdout}"
    );
    assert!(
        stdout.contains("cryptocode")
            || stdout.contains(r"\procedure")
            || stdout.contains(r"\begin{pchstack}")
            || stdout.contains(r"\sendmessageright"),
        "expected cryptocode LaTeX, got: {stdout}"
    );
    assert!(stdout.contains("oven_refs.bib"), "stdout: {stdout}");
}

#[test]
fn bigo_ipsica_prints_delta_scaling() {
    let out = run_oven(&["bigo", "tests/phase01/algorithms/ipsica_e.oven"]);
    assert!(
        out.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("O(delta"),
        "expected O(delta scaling, got: {stdout}"
    );
}

#[test]
fn doctor_json_outputs_valid_json() {
    let out = run_oven(&["doctor", "--format", "json"]);
    assert!(
        out.status.success(),
        "stderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("doctor --format json must be valid JSON");
    assert_eq!(parsed.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert!(parsed.get("runtime").is_some());
}

#[test]
fn no_color_suppresses_all_ansi_escapes() {
    let out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("NO_COLOR", "1")
        .args([
            "--color",
            "always",
            "compile",
            "tests/phase01/algorithms/aes128.oven",
        ])
        .output()
        .expect("failed to execute oven");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !stdout.contains('\x1b'),
        "found unexpected ANSI escape under NO_COLOR=1: {stdout:?}"
    );
}

#[test]
fn lsp_stdio_initialize_diagnostics_shutdown() {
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
                    "uri": "file:///tmp/test.oven",
                    "languageId": "proofoven",
                    "version": 1,
                    "text": "fn bad(:\n"
                }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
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
    assert!(stdout.contains("oven-lsp"), "stdout: {stdout}");
    assert!(
        stdout.contains("textDocument/publishDiagnostics"),
        "stdout: {stdout}"
    );
}
