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
        "tests/phase01/algorithms/psi_ca.oven",
        "--to",
        "latex",
        "--bib",
        "--out",
        latex_dir.to_str().unwrap(),
    ]);
    assert!(cook_out.status.success(), "cook: {}", String::from_utf8_lossy(&cook_out.stderr));
    assert!(latex_dir.join("psi_ca.tex").exists());
    assert!(latex_dir.join("psi_ca.tikz.tex").exists());
    assert!(latex_dir.join("psi_ca_bigo.tex").exists());
    assert!(latex_dir.join("oven_refs.bib").exists());

    let drift_out = run_oven(&[
        "latex",
        "tests/phase01/algorithms/psi_ca.oven",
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

    // proofoven alias: one `oven` binary invoked through a symlink (TOOL-10)
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let alias_path = tmp.join("proofoven");
        symlink(env!("CARGO_BIN_EXE_oven"), &alias_path).expect("create proofoven symlink");
        let alias_out = Command::new(&alias_path)
            .current_dir(repo_root())
            .args(["eval", "1 + 2 * 3"])
            .output()
            .expect("failed to execute proofoven symlink alias");
        assert!(alias_out.status.success());
        assert_eq!(String::from_utf8_lossy(&alias_out.stdout).trim(), "7");
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn bake_caesar_returns_no_claims_and_attack_returns_exit_5_burnt_with_brk19() {
    // Bare algorithm file (no security claim): `oven bake` returns NoClaims (exit 0)
    // with W_BAKE_NO_CLAIMS and W_UNCLAIMED_ATTACK_FOUND warnings.
    let bake_out = run_oven(&["bake", "tests/phase01/algorithms/caesar.oven"]);
    assert_eq!(
        bake_out.status.code(),
        Some(0),
        "expected exit 0 (NO CLAIMS) for bare caesar.oven, got {:?}\nstdout: {}\nstderr: {}",
        bake_out.status.code(),
        String::from_utf8_lossy(&bake_out.stdout),
        String::from_utf8_lossy(&bake_out.stderr)
    );
    let bake_stdout = String::from_utf8_lossy(&bake_out.stdout);
    assert!(bake_stdout.contains("NO CLAIMS"), "stdout: {bake_stdout}");
    assert!(bake_stdout.contains("W_BAKE_NO_CLAIMS"), "stdout: {bake_stdout}");
    assert!(
        bake_stdout.contains("W_UNCLAIMED_ATTACK_FOUND"),
        "stdout: {bake_stdout}"
    );
    assert!(bake_stdout.contains("BRK-19"), "stdout: {bake_stdout}");

    // `oven attack` performs claim-free cryptanalysis and returns exit 5 (BURNT).
    let atk_out = run_oven(&["attack", "tests/phase01/algorithms/caesar.oven"]);
    assert_eq!(
        atk_out.status.code(),
        Some(5),
        "expected exit 5 (BURNT) from oven attack, got {:?}\nstdout: {}\nstderr: {}",
        atk_out.status.code(),
        String::from_utf8_lossy(&atk_out.stdout),
        String::from_utf8_lossy(&atk_out.stderr)
    );
    let atk_stdout = String::from_utf8_lossy(&atk_out.stdout);
    assert!(atk_stdout.contains("BURNT"), "stdout: {atk_stdout}");
    assert!(atk_stdout.contains("BRK-19"), "stdout: {atk_stdout}");
    assert!(atk_stdout.contains("Repair Recipe"), "stdout: {atk_stdout}");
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
fn cook_psi_ca_latex_emits_cryptocode_and_provenance_header() {
    let out = run_oven(&[
        "cook",
        "tests/phase01/algorithms/psi_ca.oven",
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
fn bigo_psi_ca_prints_delta_scaling() {
    let out = run_oven(&["bigo", "tests/phase01/algorithms/psi_ca.oven"]);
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

#[test]
fn bake_burns_protocols_using_broken_and_legacy_primitives_and_lint_respects_allow() {
    let tmp = std::env::temp_dir().join(format!("oven_legacy_guard_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // 1. Broken primitives (MD5, DES, AES_ECB) -> BURNT (exit 5) with replacement advice
    let md5_file = tmp.join("md5_proto.oven");
    std::fs::write(
        &md5_file,
        r#"level L1
import std.legacy.MD5

protocol BrokenHashProto
  threat active adversary (PPT)
:
  round 1:
    A: h = MD5(x)
       c = DES.encrypt(k, x)
       e = AES_ECB.encrypt(k, x)
    A -> B: (h, c, e)
    B: output h
"#,
    )
    .unwrap();

    let lint_out = run_oven(&["lint", md5_file.to_str().unwrap(), "--format", "json"]);
    let lint_json: serde_json::Value = serde_json::from_slice(&lint_out.stdout).unwrap();
    let diags = lint_json["diagnostics"].as_array().unwrap();
    assert!(
        diags.iter().any(|d| d["code"] == "W_BROKEN_PRIMITIVE"),
        "expected W_BROKEN_PRIMITIVE in lint diagnostics: {diags:?}"
    );

    let bake_out = run_oven(&["bake", md5_file.to_str().unwrap(), "--format", "plain"]);
    assert_eq!(
        bake_out.status.code(),
        Some(5),
        "expected BURNT (exit 5) for MD5/DES/AES_ECB protocol, stdout:\n{}",
        String::from_utf8_lossy(&bake_out.stdout)
    );
    let bake_stdout = String::from_utf8_lossy(&bake_out.stdout);
    assert!(bake_stdout.contains("BURNT"), "stdout:\n{bake_stdout}");
    assert!(bake_stdout.contains("SHA256"), "expected SHA256 replacement: {bake_stdout}");
    assert!(bake_stdout.contains("AES_GCM"), "expected AES_GCM replacement: {bake_stdout}");

    // 2. Weak legacy primitive (TripleDES) -> BURNT (WEAK) (exit 4)
    let tdes_file = tmp.join("tdes_proto.oven");
    std::fs::write(
        &tdes_file,
        r#"level L1
import std.legacy.TripleDES

protocol LegacyTripleDesProto
  threat active adversary (PPT)
:
  round 1:
    A: c = TripleDES.encrypt(k, m)
    A -> B: c
    B: output c
"#,
    )
    .unwrap();

    let tdes_bake = run_oven(&["bake", tdes_file.to_str().unwrap(), "--format", "plain"]);
    assert_eq!(
        tdes_bake.status.code(),
        Some(4),
        "expected BURNT (WEAK) (exit 4) for TripleDES protocol, stdout:\n{}",
        String::from_utf8_lossy(&tdes_bake.stdout)
    );
    let tdes_stdout = String::from_utf8_lossy(&tdes_bake.stdout);
    assert!(tdes_stdout.contains("BURNT (WEAK)"), "stdout:\n{tdes_stdout}");
    assert!(tdes_stdout.contains("Sweet32"), "expected Sweet32 broken assumption: {tdes_stdout}");
    assert!(tdes_stdout.contains("AES_GCM"), "expected AES_GCM replacement: {tdes_stdout}");

    // 3. `@allow(legacy_primitive)` silences `oven lint --deny-warnings`
    let allowed_file = tmp.join("allowed_legacy.oven");
    std::fs::write(
        &allowed_file,
        r#"@allow(legacy_primitive)
import std.legacy.MD5

fn demo(x):
  return MD5(x)
"#,
    )
    .unwrap();
    let allow_lint = run_oven(&[
        "lint",
        allowed_file.to_str().unwrap(),
        "--deny-warnings",
        "--format",
        "json",
    ]);
    assert!(
        allow_lint.status.success(),
        "expected @allow(legacy_primitive) to pass --deny-warnings:\n{}",
        String::from_utf8_lossy(&allow_lint.stdout)
    );

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn lsp_hover_enriches_stdlib_primitives_with_security_metadata() {
    let doc_src = "x = MD5(a)\ny = SHA256(a)\nz = TripleDES(k, a)\nw = MLKEM(s)\n";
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
                    "uri": "file:///tmp/hover_prims.oven",
                    "languageId": "proofoven",
                    "version": 1,
                    "text": doc_src
                }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": "file:///tmp/hover_prims.oven" },
                "position": { "line": 0, "character": 5 }
            }
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": "file:///tmp/hover_prims.oven" },
                "position": { "line": 3, "character": 5 }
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
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("BROKEN"), "expected BROKEN hover for MD5: {stdout}");
    assert!(stdout.contains("SHA256 or BLAKE3"), "expected replacement in MD5 hover: {stdout}");
    assert!(stdout.contains("RECOMMENDED"), "expected RECOMMENDED hover for MLKEM: {stdout}");
    assert!(stdout.contains("FIPS 203"), "expected FIPS 203 in MLKEM hover: {stdout}");
}
