use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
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
        "oven_phase4a_test_{}_{}_{}",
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

fn assert_ok(out: &Output, ctx: &str) {
    assert!(
        out.status.success(),
        "{ctx} failed (code {:?})\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        stdout_str(out),
        stderr_str(out)
    );
}

/// Build a minimal POSIX ustar `.tar` archive containing one regular file.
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
    // End-of-archive two zero blocks
    tar.extend(std::iter::repeat_n(0u8, 1024));
    tar
}

/// Pure-Rust SHA-256 helper for test fixture generation.
fn test_sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = data.to_vec();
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
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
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
    h.iter().map(|w| format!("{w:08x}")).collect()
}

#[test]
fn compile_emit_lean_produces_real_lean4_without_trivial_stub() {
    let root = repo_root();
    let out_dir = make_temp_dir("compile_lean");
    let psi_file = root.join("benchmarks/psi/psi_ca.oven");
    assert!(psi_file.is_file(), "missing {}", psi_file.display());

    let out = run_oven_in(
        &root,
        &[
            "compile",
            psi_file.to_str().unwrap(),
            "--emit",
            "lean",
            "--out",
            out_dir.to_str().unwrap(),
            "--format",
            "plain",
        ],
    );
    assert_ok(&out, "oven compile --emit lean");

    let lean_path = out_dir.join("psi_ca.lean");
    assert!(lean_path.is_file(), "expected emitted Lean file at {}", lean_path.display());
    let lean_src = fs::read_to_string(&lean_path).expect("read emitted .lean");

    assert!(
        !lean_src.contains("by trivial"),
        "emitted Lean must not contain `by trivial` stub:\n{lean_src}"
    );
    assert!(
        !lean_src.contains("outline stub"),
        "emitted Lean must not contain `outline stub`:\n{lean_src}"
    );
    assert!(
        !lean_src.contains("by sorry"),
        "emitted Lean must not contain `by sorry`:\n{lean_src}"
    );
    assert!(
        lean_src.contains("import ProofOven.Kernel"),
        "emitted Lean must import ProofOven.Kernel:\n{lean_src}"
    );
    assert!(
        lean_src.contains("ProofCertificateV1"),
        "emitted Lean must define ProofCertificateV1:\n{lean_src}"
    );

    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn pantry_install_pack_from_mirror_verifies_sha256_and_rolls_back_on_mismatch() {
    let root = make_temp_dir("pantry_mirror");
    let proj_dir = root.join("proj");
    let mirror_dir = root.join("mirror");
    fs::create_dir_all(&mirror_dir).unwrap();

    // 1. Scaffold isolated project
    let init = run_oven_in(&root, &["init", "proj", "--template", "protocol"]);
    assert_ok(&init, "oven init proj");

    // 2. Build a valid POSIX tar payload for @pack/smt and write mirror manifest.json
    let smt_tar = build_single_file_tar("bin/z3.stub", b"#!/bin/sh\necho z3-mock-4.13\n");
    let smt_sha256 = test_sha256_hex(&smt_tar);
    let smt_blake3 = blake3::hash(&smt_tar).to_hex().to_string();
    fs::write(mirror_dir.join("smt.tar"), &smt_tar).unwrap();
    let manifest_json = serde_json::json!({
        "packs": {
            "@pack/smt": {
                "file": "smt.tar",
                "sha256": smt_sha256
            }
        }
    });
    fs::write(
        mirror_dir.join("manifest.json"),
        serde_json::to_string_pretty(&manifest_json).unwrap(),
    )
    .unwrap();

    // 3. Install @pack/smt from mirror -> must succeed, extract, and record SHA-256 & BLAKE3 in proofoven.lock
    let inst_ok = run_oven_in(
        &proj_dir,
        &[
            "pantry",
            "install",
            "@pack/smt",
            "--mirror",
            mirror_dir.to_str().unwrap(),
            "--format",
            "plain",
        ],
    );
    assert_ok(&inst_ok, "pantry install @pack/smt --mirror");
    let ok_stdout = stdout_str(&inst_ok);
    assert!(
        ok_stdout.contains("Installed @pack/smt (SHA-256 verified)"),
        "expected verified install message, got:\n{ok_stdout}"
    );

    let extracted_file = proj_dir.join(".proofoven/pantry/packs/smt/bin/z3.stub");
    assert!(
        extracted_file.is_file(),
        "expected extracted file at {}",
        extracted_file.display()
    );
    let lock_after_ok = fs::read_to_string(proj_dir.join("proofoven.lock")).unwrap();
    assert!(
        lock_after_ok.contains(&smt_sha256),
        "proofoven.lock must record exact SHA-256:\n{lock_after_ok}"
    );
    assert!(
        lock_after_ok.contains(&smt_blake3),
        "proofoven.lock must record exact BLAKE3:\n{lock_after_ok}"
    );

    // 4. Snapshot ProofOven.kitchen and proofoven.lock before tampered install
    let kitchen_snapshot = fs::read_to_string(proj_dir.join("ProofOven.kitchen")).unwrap();
    let lock_snapshot = lock_after_ok.clone();

    // Create a corrupted payload for @pack/lean (1 byte flipped vs manifest SHA-256)
    let mut lean_tar = build_single_file_tar("bin/lean.stub", b"#!/bin/sh\necho lean-4.16\n");
    let expected_lean_sha256 = test_sha256_hex(&lean_tar);
    lean_tar[10] ^= 0x01; // corrupt 1 byte!
    fs::write(mirror_dir.join("lean.tar"), &lean_tar).unwrap();
    let bad_manifest = serde_json::json!({
        "file": "lean.tar",
        "sha256": expected_lean_sha256
    });
    fs::write(
        mirror_dir.join("lean.manifest.json"),
        serde_json::to_string_pretty(&bad_manifest).unwrap(),
    )
    .unwrap();

    // 5. Attempt install -> MUST fail with E_PANTRY_SHA256_MISMATCH and rollback cleanly
    let inst_bad = run_oven_in(
        &proj_dir,
        &[
            "pantry",
            "install",
            "@pack/lean",
            "--mirror",
            mirror_dir.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(
        !inst_bad.status.success(),
        "corrupted pack install must fail!"
    );
    let bad_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&inst_bad)).expect("valid error json");
    assert_eq!(bad_json["ok"], false);
    assert_eq!(bad_json["code"], "E_PANTRY_SHA256_MISMATCH");
    assert_eq!(bad_json["rolled_back"], true);

    // Verify staging was deleted and manifests/lockfile are untouched
    assert!(
        !proj_dir.join(".proofoven/pantry/.staging").exists(),
        "staging dir must be rolled back on mismatch"
    );
    assert!(
        !proj_dir.join(".proofoven/pantry/packs/lean").exists(),
        "corrupted pack must not be installed"
    );
    assert_eq!(
        fs::read_to_string(proj_dir.join("ProofOven.kitchen")).unwrap(),
        kitchen_snapshot,
        "ProofOven.kitchen must not be mutated on SHA-256 mismatch"
    );
    assert_eq!(
        fs::read_to_string(proj_dir.join("proofoven.lock")).unwrap(),
        lock_snapshot,
        "proofoven.lock must not be mutated on SHA-256 mismatch"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn trace_into_primitives_emits_sha256_round_steps_and_zero_overhead_by_default() {
    let dir = make_temp_dir("trace_prims");
    let oven_file = dir.join("prim_trace.oven");
    fs::write(
        &oven_file,
        r#"level L1
import std.hash.SHA256
import std.cipher.AES128

h = SHA256("abc")
k = hex"000102030405060708090a0b0c0d0e0f"
pt = hex"00112233445566778899aabbccddeeff"
ct = AES128.encrypt(key = k, pt = pt)
print("done")
"#,
    )
    .unwrap();

    // 1. Default `oven trace` (without --into-primitives) -> zero primitive subcomponent steps
    let default_plain = run_oven_in(
        &dir,
        &["trace", oven_file.to_str().unwrap(), "--format", "plain"],
    );
    assert_ok(&default_plain, "oven trace default plain");
    let def_out = stdout_str(&default_plain);
    assert!(
        !def_out.contains("W[0..64]"),
        "default trace must omit SHA-256 schedule:\n{def_out}"
    );
    assert!(
        !def_out.contains("(a..h)"),
        "default trace must omit SHA-256 rounds:\n{def_out}"
    );
    assert!(
        !def_out.contains("SubBytes="),
        "default trace must omit AES-128 rounds:\n{def_out}"
    );

    let default_json_out = run_oven_in(
        &dir,
        &["trace", oven_file.to_str().unwrap(), "--format", "json"],
    );
    assert_ok(&default_json_out, "oven trace default json");
    let def_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&default_json_out)).expect("valid json");
    assert_eq!(def_json["into_primitives"], false);
    assert_eq!(def_json["primitive_trace_count"], 0);

    // 2. `oven trace --into-primitives` -> emits SHA-256 W[0..64], (a..h) rounds, and AES-128 steps
    let prim_plain = run_oven_in(
        &dir,
        &[
            "trace",
            oven_file.to_str().unwrap(),
            "--into-primitives",
            "--format",
            "plain",
        ],
    );
    assert_ok(&prim_plain, "oven trace --into-primitives plain");
    let prim_out = stdout_str(&prim_plain);
    assert!(prim_out.contains("W[0..64]"), "missing W[0..64]:\n{prim_out}");
    assert!(prim_out.contains("(a..h)="), "missing (a..h) rounds:\n{prim_out}");
    assert!(
        prim_out.contains("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        "missing exact FIPS 180-4 SHA-256('abc') digest:\n{prim_out}"
    );
    assert!(prim_out.contains("SubBytes="), "missing AES SubBytes:\n{prim_out}");
    assert!(prim_out.contains("ShiftRows="), "missing AES ShiftRows:\n{prim_out}");
    assert!(prim_out.contains("MixColumns="), "missing AES MixColumns:\n{prim_out}");
    assert!(prim_out.contains("AddRoundKey="), "missing AES AddRoundKey:\n{prim_out}");
    assert!(
        prim_out.contains("69c4e0d86a7b0430d8cdb78070b4c55a"),
        "missing exact FIPS 197 AES-128 ciphertext:\n{prim_out}"
    );

    let prim_json_out = run_oven_in(
        &dir,
        &[
            "trace",
            oven_file.to_str().unwrap(),
            "--into-primitives",
            "--format",
            "json",
        ],
    );
    assert_ok(&prim_json_out, "oven trace --into-primitives json");
    let prim_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&prim_json_out)).expect("valid json");
    assert_eq!(prim_json["into_primitives"], true);
    assert!(
        prim_json["primitive_trace_count"].as_u64().unwrap() >= 70,
        "expected >= 70 primitive subcomponent trace events"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn phase04_course_specs_all_roast_and_pass_tests() {
    let root = repo_root();
    let specs = [
        "tests/phase04/pki_x509_and_openpgp.oven",
        "tests/phase04/tls_classic_vs_tls13.oven",
        "tests/phase04/needham_schroeder_denning_sacco.oven",
    ];

    for rel in &specs {
        let path = root.join(rel);
        assert!(path.is_file(), "missing course spec {}", path.display());

        // Verify 100% keyboard ASCII
        let src = fs::read_to_string(&path).expect("read course spec");
        assert!(
            src.is_ascii(),
            "{rel} must be 100% keyboard ASCII"
        );

        // 1. oven check
        let check = run_oven_in(&root, &["check", path.to_str().unwrap(), "--format", "plain"]);
        assert_ok(&check, &format!("oven check {rel}"));

        // 2. oven roast
        let roast = run_oven_in(&root, &["roast", path.to_str().unwrap(), "--format", "plain"]);
        assert_ok(&roast, &format!("oven roast {rel}"));

        // 3. oven test (inline test blocks)
        let test = run_oven_in(&root, &["test", path.to_str().unwrap(), "--format", "json"]);
        assert_ok(&test, &format!("oven test {rel}"));
        let test_json: serde_json::Value =
            serde_json::from_str(&stdout_str(&test)).expect("valid oven test json");
        assert_eq!(test_json["ok"], true, "tests failed in {rel}: {test_json}");
        assert!(
            test_json["passed"].as_u64().unwrap_or(0) >= 3,
            "expected >= 3 passing inline tests in {rel}: {test_json}"
        );
    }
}
