#![forbid(unsafe_code)]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn make_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_gw5_b5b_{}_{}_{}",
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

fn run_oven_with_stdin(cwd: &Path, args: &[&str], stdin_data: &str) -> Output {
    let mut child = Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn oven binary");
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(stdin_data.as_bytes())
            .expect("write stdin to oven");
    }
    child.wait_with_output().expect("wait for oven output")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).to_string()
}

fn combined_str(out: &Output) -> String {
    format!("{}\n{}", stdout_str(out), stderr_str(out))
}

fn build_single_file_tar(entry_name: &str, content: &[u8]) -> Vec<u8> {
    let mut header = [0u8; 512];
    let name_bytes = entry_name.as_bytes();
    header[..name_bytes.len()].copy_from_slice(name_bytes);
    header[100..108].copy_from_slice(b"0000644\0");
    header[108..116].copy_from_slice(b"0000000\0");
    header[116..124].copy_from_slice(b"0000000\0");
    let size_oct = format!("{:011o}\0", content.len());
    header[124..136].copy_from_slice(size_oct.as_bytes());
    header[136..148].copy_from_slice(b"00000000000\0");
    header[148..156].copy_from_slice(b"        ");
    header[156] = b'0';
    header[257..263].copy_from_slice(b"ustar\0");
    header[263..265].copy_from_slice(b"00");
    let cksum: u32 = header.iter().map(|&b| b as u32).sum();
    let cksum_str = format!("{cksum:06o}\0 ");
    header[148..156].copy_from_slice(cksum_str.as_bytes());

    let mut tar = Vec::new();
    tar.extend_from_slice(&header);
    tar.extend_from_slice(content);
    let rem = content.len() % 512;
    if rem != 0 {
        tar.extend(std::iter::repeat_n(0u8, 512 - rem));
    }
    tar.extend(std::iter::repeat_n(0u8, 1024));
    tar
}

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}

// =========================================================================
// 1. Opus:RT-6-9 & Q3.8:EXT-GW5-20 — Unified allow_io_dirs & default sandbox
// =========================================================================

#[test]
fn io_sandbox_manifest_enforced_uniformly_across_all_entrypoints() {
    let root = make_temp_dir("io_manifest");
    let proj = root.join("proj");
    let allowed = proj.join("allowed");
    let sibling_prefix = proj.join("allowed_evil");
    let outside = root.join("outside");
    fs::create_dir_all(&allowed).unwrap();
    fs::create_dir_all(&sibling_prefix).unwrap();
    fs::create_dir_all(&outside).unwrap();

    fs::write(allowed.join("ok.csv"), "a,b\n1,2\n").unwrap();
    fs::write(sibling_prefix.join("x.csv"), "evil,data\n").unwrap();
    let secret_path = outside.join("secret.csv");
    fs::write(&secret_path, "secret_value\n").unwrap();

    fs::write(
        proj.join("ProofOven.kitchen"),
        r#"[project]
name = "iotest"
entry = "prog.oven"

[exec]
allow_io_dirs = ["allowed"]
"#,
    )
    .unwrap();

    let secret_escaped = secret_path.display().to_string();
    let lib_src = format!(
        "level L1\nfn grab_secret():\n  return io.read_csv(\"{secret_escaped}\")\nfn grab_ok():\n  return io.read_csv(\"allowed/ok.csv\")\n"
    );
    fs::write(proj.join("lib.oven"), &lib_src).unwrap();

    let leak_src = format!(
        "level L1\nrows = io.read_csv(\"{secret_escaped}\")\nprint(rows)\n"
    );
    fs::write(proj.join("leak.oven"), &leak_src).unwrap();

    let leak_prefix = "level L1\nrows = io.read_csv(\"allowed_evil/x.csv\")\nprint(rows)\n";
    fs::write(proj.join("leak_prefix.oven"), leak_prefix).unwrap();

    let leak_trav =
        "level L1\nrows = io.read_csv(\"allowed/../../outside/secret.csv\")\nprint(rows)\n";
    fs::write(proj.join("leak_trav.oven"), leak_trav).unwrap();

    let test_src = format!(
        "level L1\ntest \"no_escape\":\n  rows = io.read_csv(\"{secret_escaped}\")\n  print(rows)\n"
    );
    fs::write(proj.join("t.oven"), &test_src).unwrap();

    let nb_src = format!(
        "# Sandbox notebook\n\n```oven\nrows = io.read_csv(\"{secret_escaped}\")\n```\n"
    );
    fs::write(proj.join("nb.oven.md"), &nb_src).unwrap();

    // Allowed read succeeds in eval
    let ok_eval = run_oven_in(&proj, &["eval", "--format", "plain", "lib.oven", "grab_ok()"]);
    assert!(
        ok_eval.status.success(),
        "allowed read should succeed in eval: {}",
        combined_str(&ok_eval)
    );

    // eval blocks outside, traversal, and sibling prefix
    for (file, expr) in [
        ("lib.oven", "grab_secret()"),
        ("lib.oven", "io.read_csv(\"allowed/../../outside/secret.csv\")"),
        ("lib.oven", "io.read_csv(\"allowed_evil/x.csv\")"),
    ] {
        let out = run_oven_in(&proj, &["eval", "--format", "plain", file, expr]);
        assert!(
            !out.status.success(),
            "eval should block {expr}: {}",
            combined_str(&out)
        );
        assert!(
            combined_str(&out).contains("sandbox error"),
            "expected sandbox error from eval for {expr}, got: {}",
            combined_str(&out)
        );
    }

    // roast blocks outside, traversal, and sibling prefix
    for file in ["leak.oven", "leak_prefix.oven", "leak_trav.oven"] {
        let out = run_oven_in(&proj, &["roast", "--format", "plain", file]);
        assert!(
            !out.status.success(),
            "roast should block {file}: {}",
            combined_str(&out)
        );
        assert!(
            combined_str(&out).contains("sandbox error"),
            "expected sandbox error from roast for {file}, got: {}",
            combined_str(&out)
        );
    }

    // test blocks outside read
    let out_test = run_oven_in(&proj, &["test", "--format", "plain", "t.oven"]);
    assert!(!out_test.status.success(), "test should block outside read");
    assert!(
        combined_str(&out_test).contains("sandbox error"),
        "expected sandbox error from test, got: {}",
        combined_str(&out_test)
    );

    // trace blocks outside read
    let out_trace = run_oven_in(&proj, &["trace", "--format", "plain", "leak.oven"]);
    assert!(!out_trace.status.success(), "trace should block outside read");
    assert!(
        combined_str(&out_trace).contains("sandbox error"),
        "expected sandbox error from trace, got: {}",
        combined_str(&out_trace)
    );

    // repl blocks outside read
    let repl_in = format!("io.read_csv(\"{secret_escaped}\")\n:quit\n");
    let out_repl = run_oven_with_stdin(&proj, &["repl", "--color", "never"], &repl_in);
    assert!(
        combined_str(&out_repl).contains("sandbox error")
            && !combined_str(&out_repl).contains("secret_value"),
        "repl must block outside read with sandbox error, got: {}",
        combined_str(&out_repl)
    );

    // kernel notebook blocks outside read
    let out_nb = run_oven_in(&proj, &["kernel", "--format", "json", "nb.oven.md"]);
    assert!(!out_nb.status.success(), "kernel notebook should fail on outside read");
    assert!(
        combined_str(&out_nb).contains("sandbox error")
            && !combined_str(&out_nb).contains("secret_value"),
        "kernel notebook must block outside read, got: {}",
        combined_str(&out_nb)
    );

    // kernel --stdio blocks outside read
    let stdio_req = format!(
        "{}\n{{\"id\":2,\"method\":\"shutdown\"}}\n",
        serde_json::json!({
            "id": 1,
            "method": "execute",
            "code": format!("io.read_csv(\"{secret_escaped}\")")
        })
    );
    let out_stdio = run_oven_with_stdin(&proj, &["kernel", "--stdio"], &stdio_req);
    assert!(
        combined_str(&out_stdio).contains("sandbox error")
            && !combined_str(&out_stdio).contains("secret_value"),
        "kernel --stdio must block outside read, got: {}",
        combined_str(&out_stdio)
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn io_sandbox_no_manifest_blocks_etc_passwd_and_allows_script_dir() {
    let dir = make_temp_dir("io_nomani");
    fs::write(dir.join("local.csv"), "k,v\n1,2\n").unwrap();
    fs::write(
        dir.join("ok_local.oven"),
        "level L1\nrows = io.read_csv(\"local.csv\")\nprint(rows[0])\n",
    )
    .unwrap();
    fs::write(
        dir.join("leak_passwd.oven"),
        "level L1\nrows = io.read_csv(\"/etc/passwd\")\nprint(rows[0])\n",
    )
    .unwrap();
    fs::write(
        dir.join("t_passwd.oven"),
        "level L1\ntest \"p\":\n  rows = io.read_csv(\"/etc/passwd\")\n  print(rows)\n",
    )
    .unwrap();
    fs::write(
        dir.join("nb_passwd.oven.md"),
        "```oven\nrows = io.read_csv(\"/etc/passwd\")\n```\n",
    )
    .unwrap();

    // Local relative file inside script dir works under roast & eval
    let ok_roast = run_oven_in(&dir, &["roast", "--format", "plain", "ok_local.oven"]);
    assert!(
        ok_roast.status.success(),
        "local read should succeed without manifest: {}",
        combined_str(&ok_roast)
    );
    let ok_eval = run_oven_in(
        &dir,
        &["eval", "--format", "plain", "ok_local.oven", "io.read_csv(\"local.csv\")"],
    );
    assert!(
        ok_eval.status.success(),
        "local read in eval should succeed without manifest: {}",
        combined_str(&ok_eval)
    );

    // /etc/passwd blocked everywhere even with NO ProofOven.kitchen
    for args in [
        vec!["roast", "--format", "plain", "leak_passwd.oven"],
        vec!["eval", "--format", "plain", "io.read_csv(\"/etc/passwd\")"],
        vec!["eval", "--format", "plain", "ok_local.oven", "io.read_csv(\"/etc/passwd\")"],
        vec!["test", "--format", "plain", "t_passwd.oven"],
        vec!["trace", "--format", "plain", "leak_passwd.oven"],
        vec!["kernel", "--format", "json", "nb_passwd.oven.md"],
    ] {
        let out = run_oven_in(&dir, &args);
        assert!(
            !out.status.success(),
            "command {:?} should block /etc/passwd without manifest: {}",
            args,
            combined_str(&out)
        );
        assert!(
            combined_str(&out).contains("sandbox error"),
            "command {:?} must emit sandbox error, got: {}",
            args,
            combined_str(&out)
        );
    }

    let repl_out = run_oven_with_stdin(
        &dir,
        &["repl", "--color", "never"],
        "io.read_csv(\"/etc/passwd\")\n:quit\n",
    );
    assert!(
        combined_str(&repl_out).contains("sandbox error")
            && !combined_str(&repl_out).contains("root:x:0:0"),
        "repl must block /etc/passwd without manifest, got: {}",
        combined_str(&repl_out)
    );

    let stdio_out = run_oven_with_stdin(
        &dir,
        &["kernel", "--stdio"],
        "{\"id\":1,\"method\":\"execute\",\"code\":\"io.read_csv(\\\"/etc/passwd\\\")\"}\n{\"id\":2,\"method\":\"shutdown\"}\n",
    );
    assert!(
        combined_str(&stdio_out).contains("sandbox error")
            && !combined_str(&stdio_out).contains("root:x:0:0"),
        "kernel --stdio must block /etc/passwd without manifest, got: {}",
        combined_str(&stdio_out)
    );

    let _ = fs::remove_dir_all(&dir);
}

// =========================================================================
// 2. DS:EXT-GW5-167 — resolve behavioral-law harness loads user scope
// =========================================================================

#[test]
fn resolve_law_harness_loads_user_helpers_constants_and_modules() {
    let dir = make_temp_dir("resolve_scope");
    let src = r#"level L1

const EXPECT_TAG_LEN = 16

fn ident(x: (Bits(*), Bits(*))) -> (Bits(*), Bits(*)):
  return x

module Helpers:
  fn id(x: Bits(*)) -> Bits(*):
    return x

stub SessionCipher : AEAD:
  properties: [IND_CCA]
  law roundtrip(k, n, m, ad): dec(k, n, ident(enc(k, n, m, ad)), ad) == Helpers.id(m)
  law tag_check(): tag_len == EXPECT_TAG_LEN * 8
"#;
    let file = dir.join("law_helper.oven");
    fs::write(&file, src).unwrap();

    let out = run_oven_in(
        &dir,
        &["resolve", file.to_str().unwrap(), "--format", "json"],
    );
    assert!(
        out.status.success(),
        "resolve should succeed with user fn/const/module in law:\nstdout:\n{}\nstderr:\n{}",
        stdout_str(&out),
        stderr_str(&out)
    );
    let json: serde_json::Value = serde_json::from_str(&stdout_str(&out)).expect("parse json");
    assert_eq!(json["ok"], true);
    let candidates = json["entries"][0]["outcome"]["candidates"]
        .as_array()
        .expect("candidates array");
    assert!(!candidates.is_empty(), "expected at least one candidate");

    // Enclosing module scope inside `module Wrap:`
    let mod_src = r#"level L1

module Wrap:
  fn wrap_id(x):
    return x

  stub InnerCipher : AEAD:
    properties: [IND_CCA]
    law rt(k, n, m, ad): dec(k, n, wrap_id(enc(k, n, m, ad)), ad) == wrap_id(m)
"#;
    let mod_file = dir.join("law_mod.oven");
    fs::write(&mod_file, mod_src).unwrap();
    let mod_out = run_oven_in(
        &dir,
        &["resolve", mod_file.to_str().unwrap(), "--format", "json"],
    );
    assert!(
        mod_out.status.success(),
        "resolve should succeed with enclosing module helper:\nstdout:\n{}\nstderr:\n{}",
        stdout_str(&mod_out),
        stderr_str(&mod_out)
    );

    // Genuinely violated law must still fail with E_RESOLVE_NO_MATCH
    let bad_src = r#"level L1

fn always_false(x: Bool) -> Bool:
  return false

stub BadCipher : AEAD:
  properties: [IND_CCA]
  law nope(k, n, m, ad): always_false(dec(k, n, enc(k, n, m, ad), ad) == m)
"#;
    let bad_file = dir.join("law_bad.oven");
    fs::write(&bad_file, bad_src).unwrap();
    let bad_out = run_oven_in(
        &dir,
        &["resolve", bad_file.to_str().unwrap(), "--format", "json"],
    );
    assert!(!bad_out.status.success(), "violated law must fail resolve");
    let bad_json: serde_json::Value = serde_json::from_str(&stdout_str(&bad_out)).unwrap();
    assert_eq!(bad_json["ok"], false);
    assert_eq!(bad_json["entries"][0]["outcome"]["code"], "E_RESOLVE_NO_MATCH");

    let _ = fs::remove_dir_all(&dir);
}

// =========================================================================
// 3. DS:EXT-GW5-189 — diff canonical header expressions without Debug/Span
// =========================================================================

#[test]
fn diff_header_expressions_are_whitespace_invariant_and_span_free() {
    let dir = make_temp_dir("diff_canonical");
    let v1 = dir.join("v1.oven");
    let v2 = dir.join("v2.oven");

    fs::write(
        &v1,
        r#"level L1
protocol P(x: Int):
  requires x > 1
  assuming len(x) == 32
  A -> B: x
"#,
    )
    .unwrap();
    fs::write(
        &v2,
        r#"level L1

// extra comment shifting lines and byte offsets
protocol P(x: Int):
    requires   x  >  1
    assuming   len( x )  ==  32
    A -> B: x
"#,
    )
    .unwrap();

    let out = run_oven_in(
        &dir,
        &["diff", "--format", "json", v1.to_str().unwrap(), v2.to_str().unwrap()],
    );
    assert!(out.status.success(), "diff failed: {}", combined_str(&out));
    let raw = stdout_str(&out);
    assert!(!raw.contains("Spanned"), "diff leaked Debug Spanned: {raw}");
    assert!(!raw.contains("Span {"), "diff leaked Span struct: {raw}");
    let json: serde_json::Value = serde_json::from_str(&raw).expect("parse diff json");
    assert_eq!(json["has_changes"], false, "whitespace-only diff must be identical: {raw}");
    assert!(
        json["protocol_diffs"].as_array().unwrap().is_empty(),
        "expected empty protocol_diffs: {raw}"
    );

    // Real semantic change must be reported canonically without Spanned/Span
    let v3 = dir.join("v3.oven");
    fs::write(
        &v3,
        r#"level L1
protocol P(x: Int):
  requires x > 2
  assuming len(x) == 32
  A -> B: x
"#,
    )
    .unwrap();
    let out_chg = run_oven_in(
        &dir,
        &["diff", "--format", "json", v1.to_str().unwrap(), v3.to_str().unwrap()],
    );
    assert!(out_chg.status.success());
    let raw_chg = stdout_str(&out_chg);
    assert!(!raw_chg.contains("Spanned") && !raw_chg.contains("Span {"));
    let json_chg: serde_json::Value = serde_json::from_str(&raw_chg).unwrap();
    assert_eq!(json_chg["has_changes"], true);
    assert_eq!(json_chg["protocol_diffs"][0]["requires_removed"][0], "(x > 1)");
    assert_eq!(json_chg["protocol_diffs"][0]["requires_added"][0], "(x > 2)");

    let _ = fs::remove_dir_all(&dir);
}

// =========================================================================
// 4. DS:EXT-GW5-190 — pantry mirror validation & update metadata preservation
// =========================================================================

#[test]
fn pantry_mirror_rejects_invalid_and_incomplete_archives_and_rolls_back() {
    let root = make_temp_dir("pantry_invalid_mirror");
    let proj = root.join("proj");
    let mirror = root.join("mirror");
    let empty_home = root.join("empty_home");
    fs::create_dir_all(&mirror).unwrap();
    fs::create_dir_all(&empty_home).unwrap();

    let init = run_oven_in(&root, &["init", "proj", "--template", "protocol"]);
    assert!(init.status.success(), "init failed: {}", combined_str(&init));
    let kitchen_before = fs::read_to_string(proj.join("ProofOven.kitchen")).unwrap();

    // Case A: non-tar payload with matching SHA-256
    let junk = b"not-a-tar-payload";
    let junk_sha = sha256_hex(junk);
    fs::write(mirror.join("smt.tar"), junk).unwrap();
    fs::write(
        mirror.join("manifest.json"),
        serde_json::to_string_pretty(&serde_json::json!({
            "packs": {
                "@pack/smt": { "file": "smt.tar", "sha256": junk_sha }
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let out_junk = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args([
            "pantry",
            "install",
            "@pack/smt",
            "--mirror",
            mirror.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(!out_junk.status.success(), "invalid non-tar payload must fail");
    let json_junk: serde_json::Value = serde_json::from_str(&stdout_str(&out_junk)).unwrap();
    assert_eq!(json_junk["ok"], false);
    assert_eq!(json_junk["code"], "E_PANTRY_INVALID_ARCHIVE");
    assert_eq!(json_junk["rolled_back"], true);
    assert_eq!(
        fs::read_to_string(proj.join("ProofOven.kitchen")).unwrap(),
        kitchen_before
    );
    assert!(!proj.join(".proofoven/pantry/packs/smt").exists());
    assert!(!proj.join(".proofoven/pantry/.staging").exists());

    // Case B: valid tar archive missing any expected @pack/smt binary
    let wrong_tar = build_single_file_tar("docs/readme.txt", b"hello\n");
    let wrong_sha = sha256_hex(&wrong_tar);
    fs::write(mirror.join("smt.tar"), &wrong_tar).unwrap();
    fs::write(
        mirror.join("manifest.json"),
        serde_json::to_string_pretty(&serde_json::json!({
            "packs": {
                "@pack/smt": { "file": "smt.tar", "sha256": wrong_sha }
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let out_wrong = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args([
            "pantry",
            "install",
            "@pack/smt",
            "--mirror",
            mirror.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(!out_wrong.status.success(), "archive without pack binary must fail");
    let json_wrong: serde_json::Value = serde_json::from_str(&stdout_str(&out_wrong)).unwrap();
    assert_eq!(json_wrong["code"], "E_PANTRY_INVALID_ARCHIVE");
    assert_eq!(json_wrong["rolled_back"], true);
    assert!(!proj.join(".proofoven/pantry/packs/smt").exists());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn pantry_update_preserves_mirror_metadata_and_status() {
    let root = make_temp_dir("pantry_mirror_update");
    let proj = root.join("proj");
    let mirror = root.join("mirror");
    let empty_home = root.join("empty_home");
    fs::create_dir_all(&mirror).unwrap();
    fs::create_dir_all(&empty_home).unwrap();

    let init = run_oven_in(&root, &["init", "proj", "--template", "protocol"]);
    assert!(init.status.success(), "init failed: {}", combined_str(&init));

    let smt_tar = build_single_file_tar("bin/z3.stub", b"#!/bin/sh\necho z3-mock\n");
    let smt_sha = sha256_hex(&smt_tar);
    fs::write(mirror.join("smt.tar"), &smt_tar).unwrap();
    fs::write(
        mirror.join("manifest.json"),
        serde_json::to_string_pretty(&serde_json::json!({
            "packs": {
                "@pack/smt": { "file": "smt.tar", "sha256": smt_sha }
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let inst = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args([
            "pantry",
            "install",
            "@pack/smt",
            "--mirror",
            mirror.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(inst.status.success(), "mirror install failed: {}", combined_str(&inst));
    let inst_json: serde_json::Value = serde_json::from_str(&stdout_str(&inst)).unwrap();
    assert_eq!(inst_json["pack"]["status"], "installed-mirror");
    let inst_blake3 = inst_json["pack"]["blake3"].as_str().unwrap().to_string();

    let lock_before = fs::read_to_string(proj.join("proofoven.lock")).unwrap();
    assert!(lock_before.contains(&smt_sha));
    assert!(lock_before.contains("installed-mirror"));

    let upd = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args(["pantry", "update", "--format", "json"])
        .output()
        .unwrap();
    assert!(upd.status.success(), "pantry update failed: {}", combined_str(&upd));
    let upd_json: serde_json::Value = serde_json::from_str(&stdout_str(&upd)).unwrap();
    assert_eq!(
        upd_json["changed_count"], 0,
        "pantry update must not flip mirror pack metadata/status: {upd_json}"
    );

    let lock_after = fs::read_to_string(proj.join("proofoven.lock")).unwrap();
    assert!(lock_after.contains(&smt_sha), "sha256 lost after update:\n{lock_after}");
    assert!(lock_after.contains(&inst_blake3), "blake3 changed after update:\n{lock_after}");
    assert!(lock_after.contains("installed-mirror"), "status flipped after update:\n{lock_after}");
    assert!(lock_after.contains("smt.tar"), "payload metadata lost after update:\n{lock_after}");

    let _ = fs::remove_dir_all(&root);
}

// =========================================================================
// 5. Kimi:RT-4-17 & Q3.8:EXT-GW5-18/19 — vary range validation
// =========================================================================

#[test]
fn bench_and_bigo_reject_invalid_vary_ranges_cleanly() {
    let dir = make_temp_dir("vary_bounds");
    let cases = [
        (
            "rev_16_1.oven",
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: 16..1))\n",
        ),
        (
            "rev_3_2.oven",
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: 3..2))\n",
        ),
        (
            "huge.oven",
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: 1..99999999999999999999999))\n",
        ),
        (
            "neg.oven",
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: -5..10))\n",
        ),
        (
            "const_rev.oven",
            "level L1\nconst HI = 20\nconst LO = 100\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: LO..HI))\n",
        ),
        (
            "empty_list.oven",
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: []))\n",
        ),
        (
            "huge_list.oven",
            "level L1\nfn f(n: Int) -> Int:\n  return n\nbench \"b\":\n  big_o(f, vary = (n: [1, 10000000]))\n",
        ),
    ];

    for (name, src) in cases {
        let path = dir.join(name);
        fs::write(&path, src).unwrap();

        let b_out = run_oven_in(&dir, &["bench", name, "--format", "plain"]);
        assert_eq!(
            b_out.status.code(),
            Some(1),
            "bench {name} must exit 1 (never panic/SIGABRT), got {:?}\n{}",
            b_out.status.code(),
            combined_str(&b_out)
        );
        let out_text = combined_str(&b_out);
        assert!(
            out_text.contains("invalid vary") || out_text.contains("big_o `vary`"),
            "bench {name} should print clear vary diagnostic, got: {out_text}"
        );

        let bg_out = run_oven_in(&dir, &["bigo", "--empirical", name, "--format", "plain"]);
        assert_eq!(
            bg_out.status.code(),
            Some(1),
            "bigo --empirical {name} must exit 1 (never panic/SIGABRT), got {:?}\n{}",
            bg_out.status.code(),
            combined_str(&bg_out)
        );
    }

    // Valid range still passes cleanly
    let valid_path = dir.join("valid.oven");
    fs::write(
        &valid_path,
        "level L1\nfn f(n: Int) -> Int:\n  return n * n\nbench \"b\":\n  big_o(f, vary = (n: 1..16))\n",
    )
    .unwrap();
    let ok_bench = run_oven_in(&dir, &["bench", "valid.oven", "--format", "plain"]);
    assert!(
        ok_bench.status.success(),
        "valid bench should succeed: {}",
        combined_str(&ok_bench)
    );

    let _ = fs::remove_dir_all(&dir);
}
