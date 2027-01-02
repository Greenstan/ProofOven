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
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn make_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_w8b_{label}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven(cwd: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("spawn oven")
}

fn run_oven_stdin(cwd: &Path, args: &[&str], stdin_bytes: &[u8]) -> Output {
    let mut child = Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn oven with stdin");
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(stdin_bytes);
    }
    child.wait_with_output().expect("wait oven")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn combined_str(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn assert_valid_sarif(out: &Output, label: &str) -> serde_json::Value {
    let raw = stdout_str(out);
    let val: serde_json::Value =
        serde_json::from_str(&raw).unwrap_or_else(|e| panic!("{label}: invalid SARIF JSON ({e}):\n{raw}"));
    assert_eq!(val["version"], "2.1.0", "{label}: wrong SARIF version:\n{raw}");
    assert!(val["runs"].is_array(), "{label}: missing runs array:\n{raw}");
    val
}

#[test]
fn w8_03_diff_detects_sabotaged_spec_and_emits_sarif() {
    let root = repo_root();
    let base = "specs/17-verified-reliability/oracles/fixtures/w8/w8_03_r4ui01_diff_baseline.oven";
    let sab = "specs/17-verified-reliability/oracles/fixtures/w8/w8_03_r4ui01_diff_sabotaged.oven";

    let plain = run_oven(&root, &["--format", "plain", "diff", base, sab]);
    let plain_txt = combined_str(&plain);
    assert!(
        !plain_txt.contains("[IDENTICAL]"),
        "w8_03 must never report [IDENTICAL]:\n{plain_txt}"
    );

    let json_out = run_oven(&root, &["--format", "json", "diff", base, sab]);
    let j: serde_json::Value =
        serde_json::from_str(&stdout_str(&json_out)).expect("diff json");
    assert_eq!(j["has_changes"], true, "expected has_changes=true: {j}");
    assert_eq!(
        j["security_regression"], true,
        "expected security_regression=true: {j}"
    );
    assert!(
        !j["admits_added"].as_array().unwrap().is_empty(),
        "expected admit regression: {j}"
    );
    assert!(
        j["legacy_primitives_added"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().is_some_and(|s| s.contains("MD5"))),
        "expected MD5 in legacy_primitives_added: {j}"
    );

    let sarif_out = run_oven(&root, &["--format", "sarif", "diff", base, sab]);
    let sarif = assert_valid_sarif(&sarif_out, "diff sabotaged");
    assert!(
        !sarif["runs"][0]["results"].as_array().unwrap().is_empty(),
        "expected non-empty SARIF results on sabotaged diff: {sarif}"
    );
}

#[test]
fn w8_04_exotic_scorecard_rejects_empty_md5_and_parent_dir_collision() {
    let root = repo_root();
    let empty_dir =
        "specs/17-verified-reliability/oracles/fixtures/w8/w8_04_empty_scorecard";
    let out = run_oven(
        &root,
        &["--format", "plain", "exotic-scorecard", "--dir", empty_dir],
    );
    assert_ne!(out.status.code(), Some(0), "empty scorecard must exit non-zero");
    let text = combined_str(&out);
    assert!(
        !text.contains("PASS"),
        "0-byte empty file must never PASS:\n{text}"
    );

    let tmp = make_temp_dir("exotic_rules");
    let ex01_dir = tmp.join("ex01");
    fs::create_dir_all(&ex01_dir).unwrap();
    fs::write(
        ex01_dir.join("alpha.oven"),
        "level L1\nimport std.legacy.MD5\nfn f() -> Bytes:\n  return MD5(\"abc\")\ntest \"t\":\n  assert(true)\n",
    )
    .unwrap();
    fs::write(
        ex01_dir.join("beta.oven"),
        "level L1\nfn g(x: Int) -> Int:\n  return x + 1\ntest \"t\":\n  assert(g(1) == 2)\n",
    )
    .unwrap();
    let j_out = run_oven(
        &root,
        &[
            "--format",
            "json",
            "exotic-scorecard",
            "--dir",
            ex01_dir.to_str().unwrap(),
        ],
    );
    assert_ne!(
        j_out.status.code(),
        Some(0),
        "scorecard with broken MD5 import must exit non-zero"
    );
    let j: serde_json::Value =
        serde_json::from_str(&stdout_str(&j_out)).expect("scorecard json");
    let protos = j["protocols"].as_array().unwrap();
    // Parent dir name `ex01` must NOT hijack `alpha.oven` / `beta.oven` into EX-01.
    assert!(
        protos.iter().any(|p| p["id"] == "CUSTOM-01"),
        "expected CUSTOM-01 instead of parent-dir EX-01 hijack: {j}"
    );
    assert!(
        protos.iter().any(|p| p["id"] == "CUSTOM-02"),
        "expected CUSTOM-02 instead of dropping sibling file: {j}"
    );
    let alpha = protos
        .iter()
        .find(|p| p["name"] == "alpha")
        .expect("alpha entry");
    assert_eq!(alpha["passed"], false, "MD5 file must fail: {alpha}");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn w8_05_kernel_utf8_completion_jupyter_metadata_and_markdown_safety() {
    let root = repo_root();
    let fixture = fs::read(
        root.join("specs/17-verified-reliability/oracles/fixtures/w8/w8_05_r4ui03_kernel_utf8_panic.jsonl"),
    )
    .expect("read w8_05 fixture");
    let out = run_oven_stdin(&root, &["--format", "plain", "kernel", "--stdio"], &fixture);
    assert_eq!(out.status.code(), Some(0), "kernel utf8 failed: {}", combined_str(&out));
    assert!(!combined_str(&out).contains("panicked"), "kernel panicked: {}", combined_str(&out));

    // Mid-char cursor_pos must not panic either.
    let mid = b"{\"id\":1,\"method\":\"complete\",\"code\":\"\xc3\xa9x\",\"cursor_pos\":1}\n{\"id\":2,\"method\":\"shutdown\"}\n";
    let mid_out = run_oven_stdin(&root, &["--format", "plain", "kernel", "--stdio"], mid);
    assert_eq!(mid_out.status.code(), Some(0), "mid-char kernel failed: {}", combined_str(&mid_out));
    assert!(!combined_str(&mid_out).contains("panicked"));

    // --install-jupyter must include {connection_file} and honestly mark ZMQ unsupported.
    let tmp = make_temp_dir("kernel_jupyter");
    let ks_dir = tmp.join("ks");
    let inst = run_oven(
        &root,
        &[
            "--format",
            "json",
            "kernel",
            "--install-jupyter",
            "--kernelspec-dir",
            ks_dir.to_str().unwrap(),
        ],
    );
    assert_eq!(inst.status.code(), Some(0), "install-jupyter failed: {}", combined_str(&inst));
    let inst_j: serde_json::Value =
        serde_json::from_str(&stdout_str(&inst)).expect("install json");
    assert_eq!(inst_j["jupyter_zmq_supported"], false);
    let argv = inst_j["kernelspec"]["argv"].as_array().unwrap();
    assert!(
        argv.iter().any(|a| a.as_str() == Some("{connection_file}")),
        "kernel.json argv must contain {{connection_file}}: {inst_j}"
    );

    // Nested ```oven inside ````markdown must not execute; multi-line print must stay fenced.
    let nb = tmp.join("nb.oven.md");
    let nb_out = tmp.join("nb_out.md");
    fs::write(
        &nb,
        concat!(
            "````markdown\n",
            "```oven\n",
            "assert(false)\n",
            "```\n",
            "````\n\n",
            "```oven\n",
            "print(\"line1\\n```\\n# heading\")\n",
            "```\n"
        ),
    )
    .unwrap();
    let run_nb = run_oven(
        &root,
        &[
            "--format",
            "json",
            "kernel",
            nb.to_str().unwrap(),
            "--out",
            nb_out.to_str().unwrap(),
        ],
    );
    assert_eq!(run_nb.status.code(), Some(0), "notebook failed: {}", combined_str(&run_nb));
    let rendered = fs::read_to_string(&nb_out).unwrap();
    assert!(rendered.contains("> ````text"), "expected escaped outer fence:\n{rendered}");
    assert!(rendered.contains("> # heading"), "expected blockquote prefix on continuation line:\n{rendered}");

    // Static check rejects broken legacy MD5 import in notebook cell.
    let bad_nb = tmp.join("bad_nb.oven.md");
    fs::write(&bad_nb, "```oven\nlevel L3\nimport std.legacy.MD5\n```\n").unwrap();
    let bad_res = run_oven(&root, &["--format", "json", "kernel", bad_nb.to_str().unwrap()]);
    assert_eq!(bad_res.status.code(), Some(1), "MD5 cell must fail: {}", combined_str(&bad_res));

    let _ = fs::remove_dir_all(&tmp);
}

fn lsp_frame(payload: &str) -> Vec<u8> {
    format!("Content-Length: {}\r\n\r\n{payload}", payload.len()).into_bytes()
}

#[test]
fn w8_07_lsp_utf8_inlay_hover_code_action_and_lint_notion() {
    let root = repo_root();
    let fixture = fs::read(
        root.join("specs/17-verified-reliability/oracles/fixtures/w8/w8_07_r2cmp09_lsp_utf8_panic.lsp"),
    )
    .expect("read w8_07 fixture");
    let out = run_oven_stdin(&root, &["lsp"], &fixture);
    assert_eq!(out.status.code(), Some(0), "lsp w8_07 failed: {}", combined_str(&out));
    assert!(!combined_str(&out).contains("panicked"));

    // Hover after multibyte UTF-8 and codeAction preserving UTF-8 comments.
    let doc = "level L1\nimport std.hash.SHA256\nfn toy_encrypt(pt: Int, k: Int) -> Int:\n  // \u{03bb}-security comment\n  s = \"\u{03bb}\u{03bb}\u{03bb}\u{03bb}\" + SHA256(hex\"00\")\n  return pt + k\nfn toy_decrypt(ct: Int, k: Int) -> Int:\n  return ct - k\n";
    let mut stream = Vec::new();
    stream.extend(lsp_frame(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}"#));
    stream.extend(lsp_frame(&serde_json::json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": "file:///utf8_demo.oven", "languageId": "oven", "version": 1, "text": doc } }
    }).to_string()));
    stream.extend(lsp_frame(r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///utf8_demo.oven"},"position":{"line":4,"character":15}}}"#));
    stream.extend(lsp_frame(r#"{"jsonrpc":"2.0","id":3,"method":"textDocument/codeAction","params":{"textDocument":{"uri":"file:///utf8_demo.oven"},"range":{"start":{"line":2,"character":0},"end":{"line":7,"character":0}}}}"#));
    stream.extend(lsp_frame(r#"{"jsonrpc":"2.0","id":4,"method":"shutdown","params":null}"#));
    stream.extend(lsp_frame(r#"{"jsonrpc":"2.0","method":"exit","params":null}"#));

    let lsp_out = run_oven_stdin(&root, &["lsp"], &stream);
    assert_eq!(lsp_out.status.code(), Some(0), "lsp utf8 failed: {}", combined_str(&lsp_out));
    let raw = stdout_str(&lsp_out);
    assert!(raw.contains("SHA256"), "expected SHA256 hover across multibyte UTF-8:\n{raw}");
    assert!(raw.contains("\u{03bb}-security comment"), "expected intact UTF-8 comment:\n{raw}");
    assert!(!raw.contains("\u{00ce}\u{00bb}"), "mojibake detected in codeAction:\n{raw}");

    // Lint must validate claim notion resolution consistently with check.
    let tmp = make_temp_dir("lint_notion");
    let bad = tmp.join("unk_notion.oven");
    fs::write(
        &bad,
        "level L2\nscheme S is SymEnc:\n  fn keygen() -> Int:\n    return 1\n  fn encrypt(k: Int, m: Int) -> Int:\n    return m + k\n  fn decrypt(k: Int, c: Int) -> Int:\n    return c - k\ntheorem T\n  claim: S is TOTALLY_FAKE_NOTION\n  bound: 0\nproof:\n  S ~> S by canonicalize\n",
    )
    .unwrap();
    let lint_out = run_oven(&root, &["--format", "plain", "lint", bad.to_str().unwrap()]);
    assert_ne!(lint_out.status.code(), Some(0), "lint must reject unknown claim notion");
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn eval_honors_explicit_manifest_io_sandbox() {
    let tmp = make_temp_dir("eval_manifest");
    let outside = tmp.join("outside.json");
    fs::write(&outside, r#"{"secret":"TOP_SECRET_MARKER"}"#).unwrap();

    let proj = tmp.join("proj");
    fs::create_dir_all(proj.join("allowed")).unwrap();
    let kitchen = proj.join("custom.kitchen");
    fs::write(
        &kitchen,
        "[project]\nname = \"sbx\"\nversion = \"0.1.0\"\n[exec]\nallow_io_dirs = [\"allowed\"]\n",
    )
    .unwrap();
    let expr = format!(
        "io.read_json(\"{}\")",
        outside.display().to_string().replace('\\', "/")
    );
    let out = run_oven(
        &tmp,
        &[
            "eval",
            "--manifest",
            kitchen.to_str().unwrap(),
            &expr,
        ],
    );
    let out_txt = combined_str(&out);
    assert_ne!(out.status.code(), Some(0), "eval --manifest must block outside read: {out_txt}");
    assert!(
        out_txt.contains("allow_io_dirs") || out_txt.contains("sandbox"),
        "expected sandbox rejection message: {out_txt}"
    );
    assert!(
        !out_txt.contains("TOP_SECRET_MARKER"),
        "secret leaked from outside sandbox: {out_txt}"
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn file_imports_validator_catches_missing_cyclic_and_bad_symbols() {
    let tmp = make_temp_dir("file_imports");
    let missing = tmp.join("missing.oven");
    fs::write(&missing, "level L2\nimport totally_missing_mod\nfn f() -> Int:\n  return 1\n").unwrap();
    let m_out = run_oven(&tmp, &["--format", "plain", "check", missing.to_str().unwrap()]);
    assert_eq!(m_out.status.code(), Some(1), "missing import must fail check: {}", combined_str(&m_out));
    assert!(combined_str(&m_out).contains("E_IMPORT_NOT_FOUND"));

    let cyc_a = tmp.join("cyc_a.oven");
    let cyc_b = tmp.join("cyc_b.oven");
    fs::write(&cyc_a, "level L2\nimport cyc_b\nfn a() -> Int:\n  return 1\n").unwrap();
    fs::write(&cyc_b, "level L2\nimport cyc_a\nfn b() -> Int:\n  return 2\n").unwrap();
    let c_out = run_oven(&tmp, &["--format", "plain", "check", cyc_a.to_str().unwrap()]);
    assert_eq!(c_out.status.code(), Some(1), "cyclic import must fail check: {}", combined_str(&c_out));
    assert!(combined_str(&c_out).contains("E_IMPORT_CYCLE"));

    let lib = tmp.join("libok.oven");
    let bad_sym = tmp.join("bad_sym.oven");
    fs::write(&lib, "level L1\nfn real_fn() -> Int:\n  return 1\n").unwrap();
    fs::write(&bad_sym, "level L1\nimport libok.{missing_fn}\nfn g() -> Int:\n  return 1\n").unwrap();
    let s_out = run_oven(&tmp, &["--format", "plain", "check", bad_sym.to_str().unwrap()]);
    assert_eq!(s_out.status.code(), Some(1), "missing grouped symbol must fail: {}", combined_str(&s_out));
    assert!(combined_str(&s_out).contains("E_IMPORT_NOT_FOUND"));

    let local_mod = tmp.join("local_mod.oven");
    fs::write(&local_mod, "level L1\nmodule LocalFoo:\n  fn h() -> Int:\n    return 1\nimport LocalFoo\n").unwrap();
    let l_out = run_oven(&tmp, &["--format", "plain", "check", local_mod.to_str().unwrap()]);
    assert_eq!(l_out.status.code(), Some(0), "local inline module must not false-positive: {}", combined_str(&l_out));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn init_templates_all_parse_check_and_test() {
    let tmp = make_temp_dir("init_templates");
    for tpl in ["protocol", "cipher", "pqc", "zkp"] {
        let proj = tmp.join(format!("proj_{tpl}"));
        let init_out = run_oven(
            &tmp,
            &["--format", "plain", "init", proj.to_str().unwrap(), "--template", tpl],
        );
        assert_eq!(init_out.status.code(), Some(0), "init {tpl} failed: {}", combined_str(&init_out));
        let main_file = proj.join(format!("proj_{tpl}.oven"));
        let chk = run_oven(&proj, &["--format", "plain", "check", main_file.to_str().unwrap()]);
        assert_eq!(chk.status.code(), Some(0), "check {tpl} failed: {}", combined_str(&chk));
        let tst = run_oven(&proj, &["--format", "plain", "test", main_file.to_str().unwrap()]);
        assert_eq!(tst.status.code(), Some(0), "test {tpl} failed: {}", combined_str(&tst));
    }
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn vary_bounds_sweep_redact_trace_derived_sarif_and_tui_tty() {
    let tmp = make_temp_dir("misc_surfaces");

    // Shift-overflow and span-limit vary bounds rejected cleanly
    let shl = tmp.join("shl_vary.oven");
    fs::write(
        &shl,
        "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: 1..(1 << 60)))\n",
    )
    .unwrap();
    let b_out = run_oven(&tmp, &["--format", "plain", "bench", shl.to_str().unwrap()]);
    assert_eq!(b_out.status.code(), Some(1), "shift vary bound must fail cleanly: {}", combined_str(&b_out));
    assert!(!combined_str(&b_out).contains("panicked"));

    // sweep --runs 0 rejected
    let ok_f = tmp.join("ok.oven");
    fs::write(
        &ok_f,
        "level L1\nfn id(x: Int) -> Int:\n  return x\nfn shift(x: Int) -> Int:\n  return x + 7\ntest \"t\":\n  i = 0\n  r = 10\n  while i < 1:\n    r = inv(shift)(r)\n    i = i + 1\n  assert(r == 3)\n",
    )
    .unwrap();
    let sw = run_oven(&tmp, &["--format", "plain", "sweep", "--runs", "0", "--expr", "true", ok_f.to_str().unwrap()]);
    assert_eq!(sw.status.code(), Some(1), "sweep --runs 0 must fail");

    // compile --show-derived finds inv(...) inside while loop
    let der = run_oven(&tmp, &["--format", "json", "compile", "--show-derived", ok_f.to_str().unwrap()]);
    assert_eq!(der.status.code(), Some(0));
    let der_j: serde_json::Value = serde_json::from_str(&stdout_str(&der)).unwrap();
    assert!(
        !der_j["derived"].as_array().unwrap().is_empty(),
        "expected derived inverse inside while loop: {der_j}"
    );

    // roast --redact-secrets scrubs prints, logs, and saved trace JSONL
    let sec = tmp.join("sec.oven");
    let tr_out = tmp.join("sec.oventrace.jsonl");
    fs::write(
        &sec,
        "level L1\nprotocol Sec:\n  parties: [Alice, Bob]\n  round 1:\n    Alice:\n      sk = \"TOP_SECRET_KEY_XYZ\"\n      print(\"p:\", sk)\n      log(\"l:\", sk)\n    Alice -> Bob: \"ok\"\nres = Sec()\n",
    )
    .unwrap();
    let r_out = run_oven(
        &tmp,
        &[
            "--format",
            "plain",
            "roast",
            "--redact-secrets",
            "--save-trace",
            tr_out.to_str().unwrap(),
            sec.to_str().unwrap(),
        ],
    );
    assert_eq!(r_out.status.code(), Some(0), "roast failed: {}", combined_str(&r_out));
    assert!(!combined_str(&r_out).contains("TOP_SECRET_KEY_XYZ"), "secret leaked in roast output");
    let trace_txt = fs::read_to_string(&tr_out).unwrap();
    assert!(!trace_txt.contains("TOP_SECRET_KEY_XYZ"), "secret leaked in trace JSONL");

    // trace --into-primitives does not fabricate rounds for dead branches or string literals
    let prim = tmp.join("prim.oven");
    fs::write(
        &prim,
        "level L1\nimport std.hash.SHA256\nimport std.crypto.AES128\nif false:\n  dead = SHA256(\"never_executed\")\nprint(\"Mentioning AES128(k, pt) in string\")\n",
    )
    .unwrap();
    let p_out = run_oven(&tmp, &["--format", "json", "trace", "--into-primitives", prim.to_str().unwrap()]);
    assert_eq!(p_out.status.code(), Some(0), "trace failed: {}", combined_str(&p_out));
    let p_j: serde_json::Value = serde_json::from_str(&stdout_str(&p_out)).unwrap();
    assert_eq!(p_j["primitive_trace_count"], 0, "expected 0 fake primitive steps: {p_j}");

    // trace --tui without TTY falls back cleanly
    let tui_out = run_oven(&tmp, &["--format", "plain", "trace", "--tui", ok_f.to_str().unwrap()]);
    assert_eq!(tui_out.status.code(), Some(0), "trace --tui non-TTY failed: {}", combined_str(&tui_out));

    // Valid SARIF across peripheral subcommands
    for args in [
        vec!["--format", "sarif", "bigo", ok_f.to_str().unwrap()],
        vec!["--format", "sarif", "bench", ok_f.to_str().unwrap()],
        vec!["--format", "sarif", "roast", ok_f.to_str().unwrap()],
        vec!["--format", "sarif", "eval", "1 + 2"],
        vec!["--format", "sarif", "trace", ok_f.to_str().unwrap()],
        vec!["--format", "sarif", "fmt", "--check", ok_f.to_str().unwrap()],
        vec!["--format", "sarif", "completions", "bash"],
    ] {
        let s_out = run_oven(&tmp, &args);
        assert_valid_sarif(&s_out, &format!("sarif {:?}", args));
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn studio_csp_and_vscode_manifest_are_consistent() {
    let root = repo_root();
    let tauri_conf: serde_json::Value = serde_json::from_str(
        &fs::read_to_string(root.join("studio/src-tauri/tauri.conf.json")).unwrap(),
    )
    .unwrap();
    assert!(
        tauri_conf["app"]["security"]["csp"].is_string(),
        "tauri CSP must not be null"
    );

    let vscode_pkg: serde_json::Value = serde_json::from_str(
        &fs::read_to_string(root.join("editors/vscode/package.json")).unwrap(),
    )
    .unwrap();
    assert!(
        vscode_pkg["contributes"].get("configuration").is_none(),
        "editors/vscode/package.json must not advertise dead LSP client settings without a main entrypoint"
    );
}
