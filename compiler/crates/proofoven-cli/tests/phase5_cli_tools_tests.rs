use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "proofoven_p5_cli_{}_{}_{}",
        std::process::id(),
        nanos,
        tag
    ));
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const PURE_XOR_CIPHER_OVEN: &str = r#"// Pure safe-Rust transpilation fixture for Tier-0 certification
fn xor_fold(a: Byte, b: Byte) -> Byte:
  return (a xor b) & 0xFF

fn mix_round(x: Byte, k: Byte) -> Byte:
  t = xor_fold(x, k)
  return ((t << 1) | (t >> 7)) & 0xFF

out = mix_round(0x5A, 0x3C)
assert(out == 0xCC)
"#;

const CLEAN_L3_ARTIFACT_OVEN: &str = r#"// Clean L3 artifact fixture (0 open admits)
level L3
import std.assump.DDH

module CleanArtifact(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  protocol CleanPing
    assuming DDH(G)
    threat semi-honest
  :
    parties: [Alice, Bob]
    round 1:
      Alice: x <-$ Z_q
      Alice -> Bob: g^x
    round 2:
      Bob: y <-$ Z_q
      Bob -> Alice: g^y

  game Real_Ping:
    x <-$ Z_q
    y <-$ Z_q
    return (g^x, g^y, g^(x * y))

  game Ideal_Ping:
    x <-$ Z_q
    y <-$ Z_q
    z <-$ Z_q
    return (g^x, g^y, g^z)

  reduction Red_Ping(ch) for DDH(G):
    return ch

  lemma ping_ddh
    assuming DDH(G)
    claim: Real_Ping ~= Ideal_Ping
    bound: Adv(DDH(G))
  proof:
    Real_Ping
      ~> Ideal_Ping by reduce DDH(G) using Red_Ping

test "clean ping arithmetic":
  assert(2 + 2 == 4)
"#;

const PAR_BAKED_ARTIFACT_OVEN: &str = r#"// L2 artifact fixture with an open admit_hop (Silver / Functional)
level L2
import std.assump.{DDH, DLOG}

module ParBakedArtifact(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  protocol DraftProto
    assuming DDH(G), DLOG(G)
    threat semi-honest
  :
    parties: [Prover, Verifier]
    round 1:
      Prover: r <-$ Z_q
      Prover -> Verifier: g^r

  theorem draft_security
    assuming DDH(G), DLOG(G)
    claim: Real_Draft ~= Ideal_Draft
    bound: Adv(DLOG(G)) + Adv(DDH(G))
  proof:
    Real_Draft
      ~> G1          by admit("pending_step", bound = Adv(DLOG(G))) | loss: Adv(DLOG(G))
      ~> Ideal_Draft by reduce DDH(G) using Red_Draft               | loss: Adv(DDH(G))
"#;

const BROKEN_MD5_ARTIFACT_OVEN: &str = r#"// Intentionally broken protocol using MD5 (must fail with Burnt)
level L1
import std.legacy.MD5

protocol BrokenMD5Auth
  threat active_mitm
:
  parties: [Client, Server]
  round 1:
    Client: h = MD5("secret_token")
    Client -> Server: h
"#;

#[test]
fn cook_rust_certify_emits_lean_cert_and_verifies_with_lean4() {
    let dir = temp_dir("cook_certify");
    let _guard = DirGuard(dir.clone());
    let src_path = dir.join("xor_cipher.oven");
    let out_dir = dir.join("out");
    fs::write(&src_path, PURE_XOR_CIPHER_OVEN).expect("write oven source");

    // Without `--verify`, `--certify` emits the Lean cert and honestly reports `not_verified`.
    let out_unverified = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["cook", "--format", "json", "--to", "rust", "--certify", "--out"])
        .arg(&out_dir)
        .arg(&src_path)
        .output()
        .expect("run oven cook --to rust --certify");
    assert!(out_unverified.status.success());
    let json_unv: serde_json::Value =
        serde_json::from_slice(&out_unverified.stdout).expect("parse JSON output");
    assert_eq!(json_unv["cert"]["lean_status"], "not_verified");
    assert_eq!(json_unv["cert"]["lean_verified"], false);

    // With `--verify`, live Lean 4 verification runs when `lake` is available.
    let output = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["cook", "--format", "json", "--to", "rust", "--certify", "--verify", "--out"])
        .arg(&out_dir)
        .arg(&src_path)
        .output()
        .expect("run oven cook --to rust --certify --verify");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "cook --to rust --certify failed (status {:?})\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status.code()
    );

    let json: serde_json::Value = serde_json::from_str(&stdout).expect("parse JSON output");
    assert_eq!(json["ok"], true);
    assert_eq!(json["to"], "rust");
    assert_eq!(json["backend"], "native-rust");

    let rs_path = out_dir.join("xor_cipher.rs");
    let cert_path = out_dir.join("xor_cipher.cert.lean");
    assert!(rs_path.is_file(), "expected generated {}", rs_path.display());
    assert!(cert_path.is_file(), "expected companion {}", cert_path.display());

    let rs_text = fs::read_to_string(&rs_path).expect("read .rs");
    let cert_text = fs::read_to_string(&cert_path).expect("read .cert.lean");

    assert!(rs_text.starts_with("#![forbid(unsafe_code)]"));
    let expected_oven_b3 = blake3::hash(PURE_XOR_CIPHER_OVEN.as_bytes())
        .to_hex()
        .to_string();
    let expected_rust_b3 = blake3::hash(rs_text.as_bytes()).to_hex().to_string();

    assert_eq!(json["oven_blake3"], expected_oven_b3);
    assert_eq!(json["rust_blake3"], expected_rust_b3);
    assert!(cert_text.contains("import ProofOven.Kernel"));
    assert!(cert_text.contains(&expected_oven_b3));
    assert!(cert_text.contains(&expected_rust_b3));
    assert!(cert_text.contains("ProofCertificateV1"));
    assert!(cert_text.contains("witness_safe_rust"));

    // Verify certificate metadata; if Lean 4 (`lake`) is available in this environment, it must verify cleanly!
    let cert = &json["cert"];
    assert_eq!(cert["forbid_unsafe_code"], true);
    assert_eq!(cert["zero_unsafe_tokens"], true);
    if cert["lean_status"] == "verified" {
        assert_eq!(cert["lean_verified"], true);
        assert_eq!(cert["axiom_audit_clean"], true);
    } else {
        assert_eq!(cert["lean_status"], "lean_unavailable");
    }

    // Also confirm the generated Rust compiles cleanly with `-D warnings`
    let bin_path = dir.join("xor_cipher_bin");
    let rustc = Command::new("rustc")
        .args(["--edition=2021", "-O", "-D", "warnings", "-o"])
        .arg(&bin_path)
        .arg(&rs_path)
        .output()
        .expect("run rustc");
    assert!(
        rustc.status.success(),
        "rustc failed: {}",
        String::from_utf8_lossy(&rustc.stderr)
    );
}

#[test]
fn cook_rust_verify_aeneas_reports_structured_missing_pack_diagnostic() {
    let dir = temp_dir("cook_aeneas_missing");
    let _guard = DirGuard(dir.clone());
    let src_path = dir.join("xor_cipher.oven");
    let empty_pantry = dir.join("empty_pantry");
    fs::create_dir_all(&empty_pantry).unwrap();
    fs::write(&src_path, PURE_XOR_CIPHER_OVEN).expect("write oven source");

    // Isolate PATH and PROOFOVEN_PANTRY_DIR so charon & aeneas are guaranteed absent
    let output = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PATH", "/nonexistent_dir_for_test")
        .env("HOME", &empty_pantry)
        .env("PROOFOVEN_PANTRY_DIR", &empty_pantry)
        .args(["cook", "--format", "json", "--to", "rust", "--verify-aeneas"])
        .arg(&src_path)
        .output()
        .expect("run oven cook --to rust --verify-aeneas");

    assert!(
        !output.status.success(),
        "must NEVER silently fake a pass when @pack/verify-rust is not installed"
    );

    let stdout = String::from_utf8_lossy(&output.stdout);
    let json: serde_json::Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("expected structured JSON diagnostic, got error {e}:\n{stdout}"));
    assert_eq!(json["ok"], false);
    assert_eq!(json["code"], "E_PACK_VERIFY_RUST_MISSING");
    assert_eq!(json["pack"], "@pack/verify-rust");
    assert_eq!(json["install_command"], "oven pantry install @pack/verify-rust");
    let missing = json["missing_binaries"].as_array().expect("missing_binaries array");
    assert!(missing.iter().any(|v| v == "charon"));
    assert!(missing.iter().any(|v| v == "aeneas"));
}

#[cfg(unix)]
#[test]
fn cook_rust_verify_aeneas_executes_charon_and_aeneas_when_pack_installed() {
    use std::os::unix::fs::PermissionsExt;

    let dir = temp_dir("cook_aeneas_mock_pack");
    let _guard = DirGuard(dir.clone());
    let src_path = dir.join("xor_cipher.oven");
    let out_dir = dir.join("out");
    fs::write(&src_path, PURE_XOR_CIPHER_OVEN).expect("write oven source");

    // Install mock `charon` and `aeneas` scripts inside PROOFOVEN_PANTRY_DIR/packs/verify-rust/bin/
    let pack_bin = dir.join("pantry").join("packs").join("verify-rust").join("bin");
    fs::create_dir_all(&pack_bin).unwrap();

    let charon_sh = pack_bin.join("charon");
    fs::write(
        &charon_sh,
        "#!/bin/sh\n# Mock charon: create the requested --dest-file\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"--dest-file\" ]; then\n    shift\n    printf '{\"llbc\":true}\\n' > \"$1\"\n    exit 0\n  fi\n  shift\ndone\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&charon_sh, fs::Permissions::from_mode(0o755)).unwrap();

    let aeneas_sh = pack_bin.join("aeneas");
    fs::write(
        &aeneas_sh,
        "#!/bin/sh\n# Mock aeneas: emit a Lean file in -dest\ndest=\".\"\nwhile [ $# -gt 0 ]; do\n  if [ \"$1\" = \"-dest\" ]; then\n    shift\n    dest=\"$1\"\n  fi\n  shift\ndone\nprintf '%s\\n' '-- Aeneas generated Lean' > \"$dest/XorCipher.lean\"\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&aeneas_sh, fs::Permissions::from_mode(0o755)).unwrap();

    let output = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("PROOFOVEN_PANTRY_DIR", dir.join("pantry"))
        .args([
            "cook",
            "--format",
            "json",
            "--to",
            "rust",
            "--verify-aeneas",
            "--out",
        ])
        .arg(&out_dir)
        .arg(&src_path)
        .output()
        .expect("run oven cook --verify-aeneas with pack installed");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "expected success with installed pack\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let json: serde_json::Value = serde_json::from_str(&stdout).expect("parse JSON");
    assert_eq!(json["ok"], true);
    assert_eq!(json["aeneas"]["status"], "verified");
    assert_eq!(json["aeneas"]["llbc_extracted"], true);
    assert!(out_dir.join("aeneas_lean").join("XorCipher.lean").is_file());
}

#[test]
fn exotic_scorecard_scores_matrix_and_catches_paired_mutant() {
    let dir = temp_dir("exotic_scorecard");
    let _guard = DirGuard(dir.clone());

    // Populate EX-01 (honest + paired broken mutant) and EX-04 (honest)
    fs::write(dir.join("ex01_rsw_timelock.oven"), CLEAN_L3_ARTIFACT_OVEN).unwrap();
    fs::write(dir.join("ex01_rsw_broken.oven"), BROKEN_MD5_ARTIFACT_OVEN).unwrap();
    fs::write(dir.join("ex04_bb84_qkd.oven"), CLEAN_L3_ARTIFACT_OVEN).unwrap();

    // JSON output check
    let out_json = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["exotic-scorecard", "--format", "json", "--dir"])
        .arg(&dir)
        .output()
        .expect("run exotic-scorecard json");
    assert!(
        out_json.status.success(),
        "exotic-scorecard json failed: {}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let json: serde_json::Value =
        serde_json::from_slice(&out_json.stdout).expect("valid scorecard JSON");
    assert_eq!(json["schema"], "ExoticScorecardV1");
    assert_eq!(json["total_matrix_entries"], 24);
    assert_eq!(json["present_count"], 2);
    assert_eq!(json["passed_count"], 2);

    let protocols = json["protocols"].as_array().expect("protocols array");
    assert_eq!(protocols.len(), 24);
    let ex01 = protocols.iter().find(|p| p["id"] == "EX-01").expect("EX-01 row");
    assert_eq!(ex01["present"], true);
    assert_eq!(ex01["mutant_caught"], true);
    assert_eq!(ex01["total_score"], 20);
    assert_eq!(ex01["passed"], true);
    assert_eq!(ex01["axes"]["expressiveness"], 4);
    assert_eq!(ex01["axes"]["execution"], 4);
    assert_eq!(ex01["axes"]["audit"], 4);
    assert_eq!(ex01["axes"]["proof"], 4);
    assert_eq!(ex01["axes"]["latex"], 4);

    let ex02 = protocols.iter().find(|p| p["id"] == "EX-02").expect("EX-02 row");
    assert_eq!(ex02["present"], false);
    assert_eq!(ex02["status"], "MISSING");

    // Rich Unicode table check
    let out_rich = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["exotic-scorecard", "--format", "rich", "--dir"])
        .arg(&dir)
        .output()
        .expect("run exotic-scorecard rich");
    assert!(out_rich.status.success());
    let rich_str = String::from_utf8_lossy(&out_rich.stdout);
    assert!(rich_str.contains("EX-01"));
    assert!(rich_str.contains("EX-24"));
    assert!(rich_str.contains("20 / 20"));
    assert!(rich_str.contains("╭─"));
}

#[test]
fn verify_artifact_gold_silver_burnt_and_svg_badge() {
    let dir = temp_dir("verify_artifact");
    let _guard = DirGuard(dir.clone());

    // 1. Gold / Certified project directory (with ProofOven.kitchen)
    let gold_dir = dir.join("gold_project");
    fs::create_dir_all(&gold_dir).unwrap();
    fs::write(
        gold_dir.join("ProofOven.kitchen"),
        "[project]\nname = \"gold_artifact\"\nentry = \"main.oven\"\n",
    )
    .unwrap();
    fs::write(gold_dir.join("main.oven"), CLEAN_L3_ARTIFACT_OVEN).unwrap();
    let gold_svg = dir.join("badges").join("gold.svg");

    let gold_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["verify-artifact", "--format", "json", "--out-badge"])
        .arg(&gold_svg)
        .arg(&gold_dir)
        .output()
        .expect("run verify-artifact gold");
    assert!(
        gold_out.status.success(),
        "gold verify-artifact failed:\n{}\n{}",
        String::from_utf8_lossy(&gold_out.stdout),
        String::from_utf8_lossy(&gold_out.stderr)
    );
    let gold_json: serde_json::Value =
        serde_json::from_slice(&gold_out.stdout).expect("parse gold JSON");
    assert_eq!(gold_json["schema"], "ArtifactBadgeV1");
    assert_eq!(gold_json["ok"], true);
    // Wave 1' (Spec 15 F1): clean L3 V1/V2 artifacts award Silver / Functional
    // ("Structurally Checked (V3 Pending)") until V3 semantic certificates land in Slice 1.
    assert_eq!(gold_json["badge_tier"], "Silver / Functional");
    assert_eq!(gold_json["cert_backend"], "Structurally Checked (V3 Pending)");
    assert_eq!(gold_json["rigor_level"], "L3");
    assert_eq!(gold_json["open_admits"], 0);
    assert_eq!(gold_json["kitchen_manifest_included"], true);
    let short_hash = gold_json["short_blake3"].as_str().expect("short_blake3");
    assert_eq!(short_hash.len(), 12);

    assert!(gold_svg.is_file(), "clean L3 SVG badge should be written");
    let svg_text = fs::read_to_string(&gold_svg).unwrap();
    assert!(svg_text.contains("<svg") && svg_text.contains("</svg>"));
    assert!(svg_text.contains("ProofOven Functional · L3 Structurally Checked (V3 Pending)"));
    assert!(svg_text.contains(&format!("BLAKE3:{short_hash}")));

    // 2. Silver / Functional (Par-Baked with open admit_hop)
    let silver_file = dir.join("par_baked.oven");
    fs::write(&silver_file, PAR_BAKED_ARTIFACT_OVEN).unwrap();
    let silver_svg = dir.join("badges").join("silver.svg");
    let silver_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["verify-artifact", "--format", "json", "--out-badge"])
        .arg(&silver_svg)
        .arg(&silver_file)
        .output()
        .expect("run verify-artifact silver");
    assert!(
        silver_out.status.success(),
        "silver Par-Baked verify-artifact should exit 0:\n{}",
        String::from_utf8_lossy(&silver_out.stdout)
    );
    let silver_json: serde_json::Value =
        serde_json::from_slice(&silver_out.stdout).expect("parse silver JSON");
    assert_eq!(silver_json["ok"], true);
    assert_eq!(silver_json["badge_tier"], "Silver / Functional");
    assert!(silver_json["open_admits"].as_u64().unwrap_or(0) >= 1);
    let silver_svg_text = fs::read_to_string(&silver_svg).unwrap();
    assert!(silver_svg_text.contains("Par-Baked"));

    // 3. Burnt / Failed (broken MD5 protocol must fail with non-zero exit!)
    let burnt_file = dir.join("broken_md5.oven");
    fs::write(&burnt_file, BROKEN_MD5_ARTIFACT_OVEN).unwrap();
    let burnt_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["verify-artifact", "--format", "json"])
        .arg(&burnt_file)
        .output()
        .expect("run verify-artifact burnt");
    assert!(
        !burnt_out.status.success(),
        "burnt artifact MUST fail with non-zero exit"
    );
    let burnt_json: serde_json::Value =
        serde_json::from_slice(&burnt_out.stdout).expect("parse burnt JSON");
    assert_eq!(burnt_json["ok"], false);
    assert_eq!(burnt_json["badge_tier"], "Failed");

    // 4. --strict on Gold L3 spec checks soundness mutation suite + Lean axiom hygiene
    let strict_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["verify-artifact", "--format", "json", "--strict"])
        .arg(Path::new(&gold_dir))
        .output()
        .expect("run verify-artifact --strict");
    assert!(
        strict_out.status.success(),
        "strict verify-artifact failed:\n{}\n{}",
        String::from_utf8_lossy(&strict_out.stdout),
        String::from_utf8_lossy(&strict_out.stderr)
    );
    let strict_json: serde_json::Value =
        serde_json::from_slice(&strict_out.stdout).expect("parse strict JSON");
    assert_eq!(strict_json["ok"], true);
    assert_eq!(strict_json["strict_mode"], true);
    assert_eq!(strict_json["strict_audit"]["passed"], true);
    assert_eq!(strict_json["strict_audit"]["mutation_kill_rate"], 100.0);
}
