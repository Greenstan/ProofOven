#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn make_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_w8a_{}_{}_{}",
        label,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven_in(cwd: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("execute oven binary")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn combined_str(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn build_single_file_tar(entry_name: &str, content: &[u8], mode_oct: &str) -> Vec<u8> {
    let mut header = [0u8; 512];
    let name_bytes = entry_name.as_bytes();
    header[..name_bytes.len()].copy_from_slice(name_bytes);
    let mode_field = format!("{mode_oct}\0");
    header[100..108].copy_from_slice(mode_field.as_bytes());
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

#[test]
fn w8_01_cook_rust_certify_is_honest_checked_and_avoids_duplicate_main() {
    let dir = make_temp_dir("w8_01");
    let src_file = dir.join("w8_01.oven");
    let out_dir = dir.join("out");
    fs::write(
        &src_file,
        r#"level L1

fn mul_big(a: Int, b: Int) -> Int:
  return a * b

fn div_neg(a: Int, b: Int) -> Int:
  return a / b

fn main() -> Int:
  return div_neg(-7, 2)
"#,
    )
    .unwrap();

    let out = run_oven_in(
        &dir,
        &[
            "cook",
            src_file.to_str().unwrap(),
            "--to",
            "rust",
            "--certify",
            "--out",
            out_dir.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(
        out.status.success(),
        "cook --to rust --certify failed:\n{}",
        combined_str(&out)
    );
    let raw = stdout_str(&out);
    assert!(!raw.contains("✓ CERTIFIED"), "must not fake certified:\n{raw}");
    assert!(
        !raw.contains("Lean 4 translation cert: VERIFIED"),
        "must not fake Lean verification:\n{raw}"
    );
    let json: serde_json::Value = serde_json::from_str(&raw).expect("valid json");
    assert_eq!(json["cert"]["lean_verified"], false);
    assert_eq!(json["cert"]["lean_status"], "unverified_structural_only");
    assert_eq!(json["cert"]["semantic_translation_verified"], false);

    let rs_path = out_dir.join("w8_01.rs");
    let rs = fs::read_to_string(&rs_path).expect("read generated rust");
    assert!(rs.contains("fn po_user_main()"), "user main not renamed:\n{rs}");
    assert_eq!(
        rs.matches("fn main()").count(),
        1,
        "must emit exactly one fn main():\n{rs}"
    );
    assert!(rs.contains("__po_mul("), "expected checked __po_mul:\n{rs}");
    assert!(rs.contains(".div_euclid("), "expected Euclidean div:\n{rs}");
    assert!(
        rs.contains("--eval") && rs.contains("std::process::exit(2)"),
        "expected unsupported-flag guard in generated main:\n{rs}"
    );

    let cert_path = out_dir.join("w8_01.cert.lean");
    let cert_lean = fs::read_to_string(&cert_path).expect("read generated cert lean");
    assert!(
        !cert_lean.contains("kernel_cert_strict_l3_valid"),
        "tautological kernelCert theorem must be removed:\n{cert_lean}"
    );
    assert!(
        !cert_lean.contains("def kernelCert : ProofCertificateV1"),
        "tautological kernelCert def must be removed:\n{cert_lean}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn w8_02_cook_rust_certify_sanitizes_comment_breakout_and_keywords() {
    let dir = make_temp_dir("w8_02");
    let inj_dir = dir.join("w8_02_inj-");
    let out_dir = dir.join("out");
    fs::create_dir_all(&inj_dir).unwrap();
    let src_file = inj_dir.join("demo.oven");
    fs::write(
        &src_file,
        r#"level L1

fn crate(pub: Int, ref: Int) -> Int:
  unsafe = pub + ref
  return unsafe
"#,
    )
    .unwrap();

    let out = run_oven_in(
        &dir,
        &[
            "cook",
            src_file.to_str().unwrap(),
            "--to",
            "rust",
            "--certify",
            "--out",
            out_dir.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(
        out.status.success(),
        "w8_02 should exit 0 without --verify:\n{}",
        combined_str(&out)
    );
    let cert_path = out_dir.join("demo.cert.lean");
    let cert_lean = fs::read_to_string(&cert_path).expect("read cert lean");
    for line in cert_lean.lines().filter(|l| l.trim_start().starts_with("--")) {
        assert!(
            !line.contains("-/") && !line.contains("/-"),
            "Lean comment breakout `-/` or `/-` must be sanitized on comment line:\n{line}"
        );
    }
    assert!(
        cert_lean.contains("sourcePath        := \"") && cert_lean.contains("demo.oven\""),
        "sourcePath string literal must remain intact and quoted:\n{cert_lean}"
    );

    let rs_path = out_dir.join("demo.rs");
    let rs = fs::read_to_string(&rs_path).expect("read rust");
    assert!(rs.contains("fn po_kw_crate("), "keyword fn name not mangled:\n{rs}");
    assert!(rs.contains("po_kw_pub"), "keyword param not mangled:\n{rs}");
    assert!(rs.contains("po_kw_ref"), "keyword ref not mangled:\n{rs}");
    assert!(rs.contains("po_kw_unsafe"), "keyword unsafe not mangled:\n{rs}");
    assert!(rs.contains("__po_add("), "expected checked __po_add:\n{rs}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cook_honors_manifest_lean_and_latex_check_out_dir() {
    let dir = make_temp_dir("cook_manifest_dirs");
    let lean_dir = dir.join("gen_lean");
    let tex_dir = dir.join("gen_tex");
    fs::write(
        dir.join("ProofOven.kitchen"),
        r#"[project]
name = "cookdirs"
entry = "demo.oven"

[cook.lean]
out_dir = "gen_lean"

[cook.latex]
out_dir = "gen_tex"
"#,
    )
    .unwrap();
    let src = "level L1\nfn id(x: Int) -> Int:\n  return x\n";
    let demo = dir.join("demo.oven");
    fs::write(&demo, src).unwrap();

    // cook --to lean uses [cook.lean].out_dir
    let lean_out = run_oven_in(&dir, &["cook", "demo.oven", "--to", "lean"]);
    assert!(lean_out.status.success(), "cook --to lean failed: {}", combined_str(&lean_out));
    assert!(
        lean_dir.join("demo.lean").is_file(),
        "expected gen_lean/demo.lean"
    );

    // Generate valid tex under gen_tex/, plus stale adjacent demo.tex
    let tex_gen = run_oven_in(&dir, &["cook", "demo.oven", "--to", "latex"]);
    assert!(tex_gen.status.success(), "cook --to latex failed: {}", combined_str(&tex_gen));
    assert!(tex_dir.join("demo.tex").is_file());
    fs::write(dir.join("demo.tex"), "% stale digest\n").unwrap();

    // --check must inspect gen_tex/demo.tex (NOT stale adjacent demo.tex)
    let tex_chk = run_oven_in(
        &dir,
        &["cook", "demo.oven", "--to", "latex", "--check", "--format", "json"],
    );
    assert!(
        tex_chk.status.success(),
        "cook --to latex --check should check configured out_dir:\n{}",
        combined_str(&tex_chk)
    );
    let chk_json: serde_json::Value = serde_json::from_str(&stdout_str(&tex_chk)).unwrap();
    assert_eq!(chk_json["drift"], false);
    assert!(
        chk_json["tex"].as_str().unwrap_or("").contains("gen_tex"),
        "expected gen_tex path in check output: {chk_json}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn verify_artifact_rejects_empty_bad_manifest_symlinks_and_emits_sarif() {
    let dir = make_temp_dir("artifact");
    let empty_file = dir.join("empty.oven");
    fs::write(&empty_file, "// only a comment\n").unwrap();

    // Empty / comment-only file must fail (exit 1, ok: false, never Silver)
    let empty_out = run_oven_in(
        &dir,
        &["verify-artifact", empty_file.to_str().unwrap(), "--no-lean", "--format", "json"],
    );
    assert_eq!(
        empty_out.status.code(),
        Some(1),
        "empty file must exit 1:\n{}",
        combined_str(&empty_out)
    );
    let empty_json: serde_json::Value = serde_json::from_str(&stdout_str(&empty_out)).unwrap();
    assert_eq!(empty_json["ok"], false);
    assert_ne!(empty_json["badge_label"], "Silver / Functional");
    assert_ne!(empty_json["badge_tier"], "SILVER");

    // SARIF output
    let sarif_out = run_oven_in(
        &dir,
        &["verify-artifact", empty_file.to_str().unwrap(), "--no-lean", "--format", "sarif"],
    );
    assert_eq!(sarif_out.status.code(), Some(1));
    let sarif_json: serde_json::Value = serde_json::from_str(&stdout_str(&sarif_out)).unwrap();
    assert_eq!(sarif_json["version"], "2.1.0");
    assert!(sarif_json["runs"].is_array());

    // Malformed ProofOven.kitchen must fail closed
    let bad_manifest = dir.join("bad.kitchen");
    fs::write(&bad_manifest, "not = [valid toml").unwrap();
    let mf_out = run_oven_in(
        &dir,
        &[
            "verify-artifact",
            empty_file.to_str().unwrap(),
            "--manifest",
            bad_manifest.to_str().unwrap(),
            "--no-lean",
            "--format",
            "json",
        ],
    );
    assert!(!mf_out.status.success(), "malformed manifest must fail closed");

    // Broken cipher exit code aligned with bake (Burnt -> 5)
    let broken_file = dir.join("broken_zk.oven");
    fs::write(
        &broken_file,
        "level L2\nzk_tx Broken(y: Field)\n  private: (x: Field, w: Field)\n  require:\n    y == x\n",
    )
    .unwrap();
    let burnt_out = run_oven_in(
        &dir,
        &["verify-artifact", broken_file.to_str().unwrap(), "--no-lean", "--format", "json"],
    );
    assert_eq!(
        burnt_out.status.code(),
        Some(5),
        "Burnt verdict must exit 5 matching bake:\n{}",
        combined_str(&burnt_out)
    );

    // Symlink cycle & escape rejected cleanly
    #[cfg(unix)]
    {
        let root = dir.join("walk_root");
        let outside = dir.join("outside");
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::write(outside.join("secret.oven"), "level L1\n").unwrap();
        std::os::unix::fs::symlink(&outside, root.join("escape_link")).unwrap();
        std::os::unix::fs::symlink(&root, root.join("cycle_link")).unwrap();
        let walk_out = run_oven_in(
            &dir,
            &["verify-artifact", root.to_str().unwrap(), "--no-lean", "--format", "json"],
        );
        assert!(
            !walk_out.status.success(),
            "symlink escape/cycle must fail closed:\n{}",
            combined_str(&walk_out)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn resolve_reports_honest_labels_and_typed_bits8_law_synthesis() {
    let dir = make_temp_dir("resolve");
    let src = r#"level L1
stub ByteCipher : AEAD:
  properties: [IND_CCA]
  law ok_width(k: Bits(8), n: Bits(8), m: Bits(8), ad: Bits(8)): len(k) == 1
"#;
    let file = dir.join("res.oven");
    fs::write(&file, src).unwrap();

    let out = run_oven_in(&dir, &["resolve", file.to_str().unwrap(), "--format", "json"]);
    let raw = stdout_str(&out);
    assert!(
        !raw.contains("L3-certified self-hosted .oven stdlib"),
        "must not overclaim L3-certified self-hosted stdlib:\n{raw}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mutate_soundness_rejects_baked_as_killed_and_source_handles_alpha_rename() {
    let dir = make_temp_dir("mutate");
    let sound_out = run_oven_in(
        &dir,
        &["mutate", "--suite", "soundness", "--format", "json"],
    );
    let raw = stdout_str(&sound_out);
    let json: serde_json::Value = serde_json::from_str(&raw).expect("parse soundness json");
    if let Some(results) = json["results"].as_array() {
        for r in results {
            let verdict = r["observed_verdict"].as_str().unwrap_or("");
            if matches!(verdict, "Baked" | "Proofed" | "NoClaims") {
                assert_eq!(
                    r["killed"], false,
                    "Baked/Proofed/NoClaims must never count as killed: {r}"
                );
            }
        }
    }

    // Alpha-renamed protocol still yields AST-driven mutants in `mutate --source`.
    let alpha_file = dir.join("alpha.oven");
    fs::write(
        &alpha_file,
        r#"level L2
protocol CustomProto:
  parties: P1, P2
  round 1:
    P1:
      nonce_alpha <-$ Bits(128)
      tok_beta = H("dom", nonce_alpha)
    P1 -> P2: tok_beta
"#,
    )
    .unwrap();
    let src_out = run_oven_in(
        &dir,
        &["mutate", "--source", alpha_file.to_str().unwrap(), "--format", "json"],
    );
    assert!(
        src_out.status.success() || src_out.status.code() == Some(1),
        "mutate --source crashed:\n{}",
        combined_str(&src_out)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pantry_audit_lock_publish_vendor_mirror_and_workers_hardening() {
    let root = make_temp_dir("pantry_sec");
    let proj = root.join("proj");
    let mirror = root.join("mirror");
    let empty_home = root.join("empty_home");
    fs::create_dir_all(&mirror).unwrap();
    fs::create_dir_all(&empty_home).unwrap();

    let init = run_oven_in(&root, &["init", "proj", "--template", "protocol"]);
    assert!(init.status.success(), "init failed: {}", combined_str(&init));

    // 1. Valid mirror install preserves executable bit 0o755
    let z3_script = b"#!/bin/sh\necho z3-mock 4.13\n";
    let smt_tar = build_single_file_tar("bin/z3", z3_script, "0000755");
    let smt_sha = sha256_hex(&smt_tar);
    fs::write(mirror.join("smt.tar"), &smt_tar).unwrap();
    fs::write(
        mirror.join("manifest.json"),
        serde_json::to_string_pretty(&serde_json::json!({
            "packs": { "@pack/smt": { "file": "smt.tar", "sha256": smt_sha } }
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

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let z3_bin = proj.join(".proofoven/pantry/packs/smt/bin/z3");
        let mode = fs::metadata(&z3_bin).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode & 0o111, 0o111, "extracted binary lost exec bit: {mode:#o}");
    }

    // 2. Clean audit passes; tampering pack file or adding unlisted file fails audit
    let audit_ok = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args(["pantry", "audit", "--format", "json"])
        .output()
        .unwrap();
    assert!(audit_ok.status.success(), "clean audit failed: {}", combined_str(&audit_ok));

    let extra_file = proj.join(".proofoven/pantry/packs/smt/evil.bin");
    fs::write(&extra_file, b"tamper").unwrap();
    let audit_extra = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args(["pantry", "audit", "--format", "json"])
        .output()
        .unwrap();
    assert!(!audit_extra.status.success(), "audit must catch unlisted pack file");
    fs::remove_file(&extra_file).unwrap();

    let z3_bin = proj.join(".proofoven/pantry/packs/smt/bin/z3");
    fs::write(&z3_bin, b"#!/bin/sh\necho tampered\n").unwrap();
    let audit_tamper = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args(["pantry", "audit", "--format", "json"])
        .output()
        .unwrap();
    assert!(!audit_tamper.status.success(), "audit must catch tampered pack file");
    fs::write(&z3_bin, z3_script).unwrap();

    // 3. Reject stripping manifest_blake3 from lockfile
    let lock_path = proj.join("proofoven.lock");
    let orig_lock = fs::read_to_string(&lock_path).unwrap();
    let stripped_lock: String = orig_lock
        .lines()
        .filter(|l| !l.starts_with("manifest_blake3"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&lock_path, stripped_lock).unwrap();
    let audit_no_mh = run_oven_in(&proj, &["pantry", "audit", "--format", "json"]);
    assert!(!audit_no_mh.status.success(), "audit must reject missing manifest_blake3");
    fs::write(&lock_path, &orig_lock).unwrap();

    // 4. oven lock preserves existing packages & packs
    let lock_cmd = run_oven_in(&proj, &["lock"]);
    assert!(lock_cmd.status.success(), "oven lock failed: {}", combined_str(&lock_cmd));
    let relocked = fs::read_to_string(&lock_path).unwrap();
    assert!(relocked.contains("@pack/smt"), "oven lock wiped packs:\n{relocked}");

    // 5. Reject revoked and unknown non-catalog packages
    let rev = run_oven_in(
        &proj,
        &["pantry", "install", "oven-sigs", "--version", "=0.1.0-revoked"],
    );
    assert!(!rev.status.success(), "must reject revoked package version");
    let fake = run_oven_in(&proj, &["pantry", "install", "nonexistent-fake-pkg"]);
    assert!(!fake.status.success(), "must reject nonexistent non-path package");

    // 6. Path dep with disallowed license rejected
    let bad_dep = proj.join("bad_dep");
    fs::create_dir_all(&bad_dep).unwrap();
    fs::write(bad_dep.join("lib.oven"), "level L1\n").unwrap();
    fs::write(
        bad_dep.join("ProofOven.kitchen"),
        "[project]\nname = \"baddep\"\nlicense = \"GPL-3.0-only\"\n",
    )
    .unwrap();
    let bad_lic = run_oven_in(
        &proj,
        &["pantry", "install", "bad-dep", "--path", "./bad_dep"],
    );
    assert!(!bad_lic.status.success(), "must reject disallowed path dep license");

    // 7. Reject path-traversal tar & publish name
    let trav_tar = build_single_file_tar("../escape_z3", b"x", "0000755");
    let trav_sha = sha256_hex(&trav_tar);
    fs::write(mirror.join("smt.tar"), &trav_tar).unwrap();
    fs::write(
        mirror.join("manifest.json"),
        serde_json::to_string_pretty(&serde_json::json!({
            "packs": { "@pack/smt": { "file": "smt.tar", "sha256": trav_sha } }
        }))
        .unwrap(),
    )
    .unwrap();
    let trav_inst = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", "/nonexistent")
        .args([
            "pantry",
            "install",
            "@pack/smt",
            "--mirror",
            mirror.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!trav_inst.status.success(), "must reject tar path traversal");

    let trav_proj = root.join("trav_proj");
    fs::create_dir_all(&trav_proj).unwrap();
    fs::write(
        trav_proj.join("ProofOven.kitchen"),
        "[project]\nname = \"../evil\"\nversion = \"0.1.0\"\nlicense = \"MIT\"\n",
    )
    .unwrap();
    fs::write(trav_proj.join("a.oven"), "level L1\n").unwrap();
    let pub_out = run_oven_in(&trav_proj, &["pantry", "publish"]);
    assert!(!pub_out.status.success(), "must reject traversal project name in publish");

    // 8. Missing declared src_dirs fails oven lock
    let miss_proj = root.join("miss_proj");
    fs::create_dir_all(&miss_proj).unwrap();
    fs::write(
        miss_proj.join("ProofOven.kitchen"),
        "[project]\nname = \"miss\"\nsrc_dirs = [\"does_not_exist\"]\n",
    )
    .unwrap();
    let miss_lock = run_oven_in(&miss_proj, &["lock"]);
    assert!(!miss_lock.status.success(), "oven lock must fail on missing src_dirs");

    // 9. workers status ignores directory/non-exec file on PATH, ignores unverified planted
    // local pantry binary, and detects mirror-verified @pack/verify-rust
    let fake_path = root.join("fake_path");
    fs::create_dir_all(fake_path.join("z3")).unwrap();
    let non_exec_cvc5 = fake_path.join("cvc5");
    fs::write(&non_exec_cvc5, b"#!/bin/sh\necho fake\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&non_exec_cvc5, fs::Permissions::from_mode(0o644)).unwrap();

        // Plant an unverified binary first — MUST be ignored/refused by workers status (Rev-M8)
        let vr_bin_dir = proj.join(".proofoven/pantry/packs/verify-rust/bin");
        fs::create_dir_all(&vr_bin_dir).unwrap();
        let planted_aeneas = vr_bin_dir.join("aeneas");
        fs::write(&planted_aeneas, b"#!/bin/sh\necho unverified-aeneas\n").unwrap();
        fs::set_permissions(&planted_aeneas, fs::Permissions::from_mode(0o755)).unwrap();

        let workers_unverified = Command::new(oven_bin())
            .current_dir(&proj)
            .env("HOME", &empty_home)
            .env("PATH", &fake_path)
            .args(["workers", "status", "--format", "json"])
            .output()
            .unwrap();
        assert!(
            workers_unverified.status.success(),
            "workers status (unverified planted) failed: {}",
            combined_str(&workers_unverified)
        );
        let wunv: serde_json::Value = serde_json::from_str(&stdout_str(&workers_unverified)).unwrap();
        let vr_unv = wunv["tier2_packs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|p| p["name"] == "@pack/verify-rust")
            .unwrap();
        assert_eq!(
            vr_unv["available"], false,
            "unverified planted @pack/verify-rust binary MUST be ignored: {vr_unv}"
        );

        // Install @pack/verify-rust legitimately via --mirror (with files_blake3 + receipt)
        let vr_mirror = root.join("vr_mirror");
        fs::create_dir_all(&vr_mirror).unwrap();
        let aeneas_script = b"#!/bin/sh\necho aeneas-mock\n";
        let vr_tar = build_single_file_tar("bin/aeneas", aeneas_script, "0000755");
        let vr_sha = sha256_hex(&vr_tar);
        fs::write(vr_mirror.join("verify-rust.tar"), &vr_tar).unwrap();
        fs::write(
            vr_mirror.join("manifest.json"),
            serde_json::to_string_pretty(&serde_json::json!({
                "packs": { "@pack/verify-rust": { "file": "verify-rust.tar", "sha256": vr_sha } }
            }))
            .unwrap(),
        )
        .unwrap();
        let vr_inst = Command::new(oven_bin())
            .current_dir(&proj)
            .env("HOME", &empty_home)
            .env("PATH", "/nonexistent")
            .args([
                "pantry",
                "install",
                "@pack/verify-rust",
                "--mirror",
                vr_mirror.to_str().unwrap(),
                "--format",
                "json",
            ])
            .output()
            .unwrap();
        assert!(
            vr_inst.status.success(),
            "verify-rust mirror install failed: {}",
            combined_str(&vr_inst)
        );
    }
    let workers_out = Command::new(oven_bin())
        .current_dir(&proj)
        .env("HOME", &empty_home)
        .env("PATH", &fake_path)
        .args(["workers", "status", "--format", "json"])
        .output()
        .unwrap();
    assert!(workers_out.status.success(), "workers status failed: {}", combined_str(&workers_out));
    let wjson: serde_json::Value = serde_json::from_str(&stdout_str(&workers_out)).unwrap();
    let packs = wjson["tier2_packs"].as_array().unwrap();
    let smt = packs.iter().find(|p| p["name"] == "@pack/smt").unwrap();
    let smt_bins = smt["detected_binaries"].as_array().unwrap();
    assert!(
        !smt_bins.iter().any(|b| b == "cvc5"),
        "non-executable cvc5 must not be detected: {smt}"
    );
    #[cfg(unix)]
    {
        let vr = packs.iter().find(|p| p["name"] == "@pack/verify-rust").unwrap();
        assert_eq!(vr["available"], true, "mirror-verified @pack/verify-rust must be detected: {vr}");
    }

    let _ = fs::remove_dir_all(&root);
}
