#![forbid(unsafe_code)]

//! Wave W8 Diff Review (`09917ad6`) and Red-Team (`1445c4ef`) hardening regression tests.
//! (Note: Rev-M10 char-literal `has_unsafe_rust_token` unit tests live in `src/cook/cert.rs`
//! and RT-H4 helper unit tests live in `src/bake/symbolic.rs`.)

use serde_json::Value;
use std::collections::BTreeMap;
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
        "oven_w8_rev_{}_{}_{}",
        label,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn combined_str(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON ({e})\nstatus={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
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

fn compute_expected_files_blake3(file_blake3s: &BTreeMap<String, String>) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pack-files-v1\0");
    hasher.update(&(file_blake3s.len() as u64).to_be_bytes());
    for (rel_path, hash) in file_blake3s {
        hasher.update(&(rel_path.len() as u64).to_be_bytes());
        hasher.update(rel_path.as_bytes());
        hasher.update(&(hash.len() as u64).to_be_bytes());
        hasher.update(hash.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

fn run_isolated_oven(cwd: &Path, empty_home: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(cwd)
        .env("HOME", empty_home)
        .env("PATH", "/nonexistent")
        .env_remove("PROOFOVEN_TRUST_LOCAL_PANTRY")
        .env_remove("PROOFOVEN_PANTRY_DIR")
        .args(args)
        .output()
        .expect("execute oven binary")
}

#[test]
fn rev_h3_pantry_audit_catches_tampered_file_with_forged_receipt() {
    let root = make_temp_dir("rev_h3");
    let _guard = DirGuard(root.clone());
    let proj = root.join("proj");
    let mirror = root.join("mirror");
    let empty_home = root.join("empty_home");
    fs::create_dir_all(&mirror).unwrap();
    fs::create_dir_all(&empty_home).unwrap();

    let init = Command::new(oven_bin())
        .current_dir(&root)
        .args(["init", "proj", "--template", "protocol"])
        .output()
        .unwrap();
    assert!(init.status.success(), "init failed: {}", combined_str(&init));

    let z3_script = b"#!/bin/sh\necho z3-clean 4.13\n";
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

    let inst = run_isolated_oven(
        &proj,
        &empty_home,
        &[
            "pantry",
            "install",
            "@pack/smt",
            "--mirror",
            mirror.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(inst.status.success(), "mirror install failed: {}", combined_str(&inst));

    let audit_ok = run_isolated_oven(&proj, &empty_home, &["pantry", "audit", "--format", "json"]);
    assert!(audit_ok.status.success(), "initial audit failed: {}", combined_str(&audit_ok));

    let lock_path = proj.join("proofoven.lock");
    let orig_lock = fs::read_to_string(&lock_path).unwrap();
    assert!(
        orig_lock.contains("files_blake3"),
        "proofoven.lock must persist files_blake3:\n{orig_lock}"
    );

    // Tamper extracted binary AND rewrite pack.receipt.json file_blake3s + files_blake3 to match.
    let z3_bin = proj.join(".proofoven/pantry/packs/smt/bin/z3");
    let receipt_path = proj.join(".proofoven/pantry/packs/smt/pack.receipt.json");
    let orig_receipt = fs::read_to_string(&receipt_path).unwrap();
    let tampered_bytes = b"#!/bin/sh\necho z3-evil-tampered\n";
    fs::write(&z3_bin, tampered_bytes).unwrap();
    let tampered_hex = blake3::hash(tampered_bytes).to_hex().to_string();
    let mut rec_json: Value = serde_json::from_str(&orig_receipt).unwrap();
    rec_json["file_blake3s"]["bin/z3"] = Value::String(tampered_hex.clone());
    let mut rec_map = BTreeMap::new();
    rec_map.insert("bin/z3".to_string(), tampered_hex);
    rec_json["files_blake3"] = Value::String(compute_expected_files_blake3(&rec_map));
    fs::write(&receipt_path, serde_json::to_string_pretty(&rec_json).unwrap()).unwrap();

    let audit_forged = run_isolated_oven(&proj, &empty_home, &["pantry", "audit", "--format", "json"]);
    assert!(
        !audit_forged.status.success(),
        "pantry audit MUST reject tampered pack file even when receipt file_blake3s is forged:\n{}",
        combined_str(&audit_forged)
    );
    let fj = parse_json(&audit_forged);
    assert_eq!(fj["ok"], false);

    // Also verify stripping `files_blake3` from proofoven.lock fails closed.
    fs::write(&z3_bin, z3_script).unwrap();
    fs::write(&receipt_path, &orig_receipt).unwrap();
    let stripped_lock: String = orig_lock
        .lines()
        .filter(|l| !l.trim_start().starts_with("files_blake3"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&lock_path, stripped_lock).unwrap();
    let audit_stripped =
        run_isolated_oven(&proj, &empty_home, &["pantry", "audit", "--format", "json"]);
    assert!(
        !audit_stripped.status.success(),
        "pantry audit MUST reject missing files_blake3 in proofoven.lock:\n{}",
        combined_str(&audit_stripped)
    );
}

#[test]
fn rev_m8_unverified_planted_local_pack_binary_is_not_executed() {
    let root = make_temp_dir("rev_m8");
    let _guard = DirGuard(root.clone());
    let proj = root.join("proj");
    let empty_home = root.join("empty_home");
    fs::create_dir_all(&empty_home).unwrap();

    let init = Command::new(oven_bin())
        .current_dir(&root)
        .args(["init", "proj", "--template", "protocol"])
        .output()
        .unwrap();
    assert!(init.status.success(), "init failed: {}", combined_str(&init));

    let sentinel = root.join("z3_executed.marker");
    let bin_dir = proj.join(".proofoven/pantry/packs/smt/bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let planted = bin_dir.join("z3");
    fs::write(
        &planted,
        format!("#!/bin/sh\necho pwned > \"{}\"\necho z3-planted 4.13\n", sentinel.display()),
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&planted, fs::Permissions::from_mode(0o755)).unwrap();
    }

    let workers = run_isolated_oven(&proj, &empty_home, &["workers", "status", "--format", "json"]);
    assert!(workers.status.success(), "workers status failed: {}", combined_str(&workers));
    assert!(
        !sentinel.exists(),
        "unverified planted z3 MUST NOT be executed by `oven workers status`"
    );
    let wj = parse_json(&workers);
    let smt = wj["tier2_packs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["name"] == "@pack/smt")
        .unwrap();
    assert_eq!(smt["available"], false, "unverified @pack/smt must not be reported available: {smt}");

    let lock = run_isolated_oven(&proj, &empty_home, &["lock", "--format", "json"]);
    assert!(lock.status.success(), "oven lock failed: {}", combined_str(&lock));
    assert!(
        !sentinel.exists(),
        "unverified planted z3 MUST NOT be executed by `oven lock`"
    );

    let inst = run_isolated_oven(&proj, &empty_home, &["pantry", "install", "@pack/smt", "--format", "json"]);
    assert!(inst.status.success(), "pantry install failed: {}", combined_str(&inst));
    assert!(
        !sentinel.exists(),
        "unverified planted z3 MUST NOT be executed by `oven pantry install`"
    );
}

#[test]
fn rev_m9_and_low_pantry_audit_rejects_manifest_revoked_dep_and_symlinks() {
    let root = make_temp_dir("rev_m9");
    let _guard = DirGuard(root.clone());
    let proj = root.join("proj");
    let empty_home = root.join("empty_home");
    fs::create_dir_all(&empty_home).unwrap();

    let init = Command::new(oven_bin())
        .current_dir(&root)
        .args(["init", "proj", "--template", "protocol"])
        .output()
        .unwrap();
    assert!(init.status.success(), "init failed: {}", combined_str(&init));

    // Write a revoked dep solely into ProofOven.kitchen (not locked).
    let mf_path = proj.join("ProofOven.kitchen");
    let orig_mf = fs::read_to_string(&mf_path).unwrap();
    fs::write(
        &mf_path,
        format!("{orig_mf}\n[dependencies]\noven-sigs = \"=0.1.0-revoked\"\n"),
    )
    .unwrap();
    let audit_rev = run_isolated_oven(&proj, &empty_home, &["pantry", "audit", "--format", "json"]);
    assert!(!audit_rev.status.success(), "audit must fail on revoked manifest dep");
    let rj = parse_json(&audit_rev);
    let has_revoked = rj["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["category"] == "revoked" && f["target"] == "oven-sigs");
    assert!(has_revoked, "expected category=revoked finding for oven-sigs: {rj}");

    // Restore manifest and test symlink rejection in pantry audit.
    #[cfg(unix)]
    {
        fs::write(&mf_path, &orig_mf).unwrap();
        let lock_cmd = run_isolated_oven(&proj, &empty_home, &["lock"]);
        assert!(lock_cmd.status.success(), "oven lock failed: {}", combined_str(&lock_cmd));
        let lock_path = proj.join("proofoven.lock");
        let lock_raw = fs::read_to_string(&lock_path).unwrap();
        let lock_val: toml::Value = toml::from_str(&lock_raw).unwrap();
        let first_file = lock_val
            .get("files")
            .and_then(|v| v.as_table())
            .and_then(|t| t.keys().next())
            .cloned();
        if let Some(rel) = first_file {
            let target = proj.join(&rel);
            let backup = root.join("orig_file.oven");
            fs::rename(&target, &backup).unwrap();
            std::os::unix::fs::symlink(&backup, &target).unwrap();
            let audit_sym =
                run_isolated_oven(&proj, &empty_home, &["pantry", "audit", "--format", "json"]);
            assert!(
                !audit_sym.status.success(),
                "pantry audit MUST reject symlinked locked file:\n{}",
                combined_str(&audit_sym)
            );
        }
    }
}

#[test]
fn rt_h3_shared_helper_calling_md5_burns_in_both_module_orders() {
    let root = make_temp_dir("rt_h3");
    let _guard = DirGuard(root.clone());

    let shared = r#"
level L2
import std.crypto.AES_GCM
import std.legacy.MD5

fn wrap_h(x: Bytes) -> Bytes:
  return MD5(x)
"#;
    let mod_a = r#"
module A:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        nonce <-$ Bits(96)
        aad = wrap_h(nonce)
        (ct, tag) = AES_GCM.encrypt(k_session, nonce, aad, payload)
      Alice -> Bob: (nonce, ct, tag)
"#;
    let mod_b = r#"
module B:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        h = wrap_h(msg)
        verify h == expected
        (ct, tag) = AES_GCM.encrypt(k_session, nonce, "", payload)
      Alice -> Bob: (nonce, ct, tag)
"#;

    for (label, src) in [
        ("a_then_b", format!("{shared}\n{mod_a}\n{mod_b}")),
        ("b_then_a", format!("{shared}\n{mod_b}\n{mod_a}")),
    ] {
        let fp = root.join(format!("{label}.oven"));
        fs::write(&fp, src).unwrap();
        let out = Command::new(oven_bin())
            .current_dir(&root)
            .args(["bake", "--no-lean", "--format", "json", fp.to_str().unwrap()])
            .output()
            .expect("run oven bake");
        assert_eq!(
            out.status.code(),
            Some(5),
            "[{label}] expected rc=5 Burnt:\n{}",
            combined_str(&out)
        );
        let j = parse_json(&out);
        assert_eq!(j["verdict"], "Burnt", "[{label}] expected Burnt verdict: {j}");
        let has_err_b = j["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| {
                d["code"] == "E_BROKEN_PRIMITIVE"
                    && d["message"].as_str().is_some_and(|m| m.contains("B.P"))
            });
        assert!(has_err_b, "[{label}] expected E_BROKEN_PRIMITIVE on B.P: {j}");
    }
}

#[test]
fn rt_h4_homonymous_protocols_do_not_mask_uncovered_secret_leak_in_bake() {
    let root = make_temp_dir("rt_h4");
    let _guard = DirGuard(root.clone());
    let fp = root.join("homonymous.oven");
    fs::write(
        &fp,
        r#"level L2
functionality F_Ideal:
  parties: Alice, Bob
  on input(Alice, m):
    deliver(Bob, m)

module M1:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        x <-$ Bits(128)
      Alice -> Bob: x
  theorem cov_p
    claim: P realizes F_Ideal
  proof:
    by admit

module M2:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        s <-$ Bits(128)
      Alice -> Bob: s
"#,
    )
    .unwrap();
    let out = Command::new(oven_bin())
        .current_dir(&root)
        .args(["bake", "--no-lean", "--format", "json", fp.to_str().unwrap()])
        .output()
        .expect("run oven bake");
    assert!(
        !out.status.success(),
        "bake must fail on homonymous M2.P leak:\n{}",
        combined_str(&out)
    );
    let j = parse_json(&out);
    assert_eq!(j["ok"], false);
    assert_eq!(j["verdict"], "Underbaked", "expected Underbaked: {j}");
    let has_leak = j["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["code"] == "E_INFOFLOW_SECRET_LEAK");
    assert!(has_leak, "expected E_INFOFLOW_SECRET_LEAK diagnostic: {j}");
}
