//! Phase 10 (`ProofCertificateV2`) Gate 1 End-to-End CLI & Offline Verification Tests.
//!
//! Verifies:
//! 1. Gate 1 — All 12 EasyCrypt-class `.oven` specs (`tests/phase10_v2/ec01..ec12*.oven`):
//!    - `oven bake <file> --level L3 --cert-v2 --certify-both --emit-cert <tmp.cert.json> --format json`
//!      exits 0, verdict `Baked`, 0 open admits, 0 Rust<->Lean divergences, `cert_schema_version == 2`
//!    - Emitted `<tmp.cert.json>` parses as `schema_version == 2` (`ProofCertificateV2` or array)
//!    - Offline `oven verify-cert <tmp.cert.json> --source <file> --both --format json`
//!      exits 0, `accepted == true`, `agreed == true`, `schema_version == 2`
//! 2. `--cert-v2` with `--certify-rust`, `--certify-lean`, and plain Fine-Print Receipt rendering
//! 3. Adversarial offline tampering on emitted V2 certs:
//!    - Mutated `proof_pure_digest` -> exit 3 (`E_CERT_PURE_DIGEST_MISMATCH`)
//!    - Tampered game statement (resealed) -> exit 3, Rust<->Lean parity reject
//!    - Flipped `bad_flag` in `BadEventV2` (resealed) -> exit 3, Rust<->Lean parity reject
//!    - Missing game in `games` table (resealed) -> exit 3 (`E_CERT_V2_MISSING_GAME_IR`)
//!    - Duplicate JSON key in V2 cert -> exit 3 (`E_CERT_DUPLICATE_JSON_KEY`)
//!    - Modified `.oven` source passed to `--source` -> exit 3 (`E_CERT_SOURCE_MISMATCH`)
//! 4. Mutation suite gates:
//!    - `oven mutate --suite v2-soundness --format json` -> 12/12 killed (100%), exit 0
//!    - `oven mutate --suite soundness --format json` -> 22/22 killed (100%), exit 0
//!    - `oven mutate --suite all --format json` -> 34/34 killed (100%), exit 0

use proofoven_certcheck::{CryptoConst, GameStmt, HopEvidenceV2, ProofCertificateV2};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

const GATE1_SPECS: &[&str] = &[
    "tests/phase10_v2/ec01_otp_perfect_secrecy.oven",
    "tests/phase10_v2/ec02_prf_ind_cpa.oven",
    "tests/phase10_v2/ec03_hashed_elgamal_ind_cpa.oven",
    "tests/phase10_v2/ec04_hybrid_multiuser_elgamal.oven",
    "tests/phase10_v2/ec05_fo_mlkem_ind_cca2.oven",
    "tests/phase10_v2/ec06_schnorr_fs_euf_cma.oven",
    "tests/phase10_v2/ec07_cbc_mac_fixed_len_prf.oven",
    "tests/phase10_v2/ec08_sponge_indifferentiability.oven",
    "tests/phase10_v2/ec09_chop_md_indifferentiability.oven",
    "tests/phase10_v2/ec10_shamir_secret_sharing.oven",
    "tests/phase10_v2/ec11_even_mansour_hcoeff.oven",
    "tests/phase10_v2/ec12_kzg_agm_binding.oven",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_phase10_v2_cli_{tag}_{}_{}",
        std::process::id(),
        n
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

fn run_oven(cwd: &Path, args: &[&str]) -> Output {
    let path_env = {
        let home = std::env::var("HOME").unwrap_or_default();
        let orig = std::env::var("PATH").unwrap_or_default();
        format!("{home}/.bun/bin:{home}/.elan/bin:{home}/.local/bin:{home}/.cargo/bin:{orig}")
    };
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .current_dir(cwd)
        .env("PATH", path_env)
        .output()
        .expect("failed to execute oven CLI")
}

fn parse_json(out: &Output) -> serde_json::Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\nexit={:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn parse_emitted_v2_certs(raw: &str) -> Vec<ProofCertificateV2> {
    if let Ok(single) = serde_json::from_str::<ProofCertificateV2>(raw) {
        vec![single]
    } else {
        serde_json::from_str::<Vec<ProofCertificateV2>>(raw)
            .expect("emitted V2 cert must parse as ProofCertificateV2 or Vec<ProofCertificateV2>")
    }
}

#[test]
fn gate1_all_12_easycrypt_specs_bake_v2_dual_and_verify_cert_offline() {
    let root = repo_root();
    let dir = temp_dir("gate1_all12");
    let _guard = DirGuard(dir.clone());

    // Confirm all 12 files on disk under tests/phase10_v2/ are covered.
    let mut disk_files: Vec<String> = fs::read_dir(root.join("tests/phase10_v2"))
        .expect("read tests/phase10_v2")
        .filter_map(|e| e.ok())
        .map(|e| format!("tests/phase10_v2/{}", e.file_name().to_string_lossy()))
        .filter(|p| p.ends_with(".oven"))
        .collect();
    disk_files.sort();
    assert_eq!(
        disk_files.len(),
        12,
        "expected exactly 12 Gate 1 specs under tests/phase10_v2/, found: {disk_files:?}"
    );
    for expected in GATE1_SPECS {
        assert!(
            disk_files.iter().any(|p| p == expected),
            "missing Gate 1 spec on disk: {expected}"
        );
    }

    for (idx, spec) in GATE1_SPECS.iter().enumerate() {
        let cert_path = dir.join(format!("ec_{idx:02}.cert.v2.json"));
        let cert_str = cert_path.to_str().unwrap();

        // 1) `oven bake <file> --level L3 --cert-v2 --certify-both --emit-cert <tmp.cert.json> --format json`
        let bake_out = run_oven(
            &root,
            &[
                "bake",
                spec,
                "--level",
                "L3",
                "--cert-v2",
                "--certify-both",
                "--emit-cert",
                cert_str,
                "--format",
                "json",
            ],
        );
        assert_eq!(
            bake_out.status.code(),
            Some(0),
            "[{spec}] oven bake --cert-v2 --certify-both failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&bake_out.stdout),
            String::from_utf8_lossy(&bake_out.stderr)
        );
        let bj = parse_json(&bake_out);
        assert_eq!(bj["ok"], true, "[{spec}] expected ok=true: {bj}");
        assert_eq!(bj["verdict"], "Baked", "[{spec}] expected Baked: {bj}");
        assert_eq!(bj["open_admits"], 0, "[{spec}] expected 0 admits: {bj}");
        assert_eq!(
            bj["cert_schema_version"], 2,
            "[{spec}] expected cert_schema_version=2: {bj}"
        );
        assert_eq!(
            bj["certification_backend"], "Dual-Certified (Rust + Lean 4)",
            "[{spec}] expected Dual-Certified backend: {bj}"
        );

        let diffs = bj["differential_certs"]
            .as_array()
            .unwrap_or_else(|| panic!("[{spec}] missing differential_certs: {bj}"));
        assert!(
            !diffs.is_empty(),
            "[{spec}] differential_certs must be non-empty"
        );
        for d in diffs {
            assert_eq!(d["rust_ok"], true, "[{spec}] rust_ok must be true: {d}");
            assert_eq!(d["lean_ok"], true, "[{spec}] lean_ok must be true: {d}");
            assert_eq!(
                d["agreed"], true,
                "[{spec}] 0 divergences required (agreed=true): {d}"
            );
        }

        // 2) Assert emitted `<tmp.cert.json>` parses as `schema_version == 2`
        assert!(cert_path.is_file(), "[{spec}] emitted V2 cert missing");
        let raw_cert = fs::read_to_string(&cert_path).expect("read emitted V2 cert");
        let parsed_certs = parse_emitted_v2_certs(&raw_cert);
        assert!(
            !parsed_certs.is_empty(),
            "[{spec}] parsed V2 certs must be non-empty"
        );
        for cert in &parsed_certs {
            assert_eq!(
                cert.schema_version, 2,
                "[{spec}] expected schema_version == 2"
            );
            assert!(!cert.games.is_empty(), "[{spec}] V2 cert must carry GameIr table");
        }

        // 3) Offline `oven verify-cert <tmp.cert.json> --source <file> --both --format json`
        let vc_out = run_oven(
            &root,
            &[
                "verify-cert",
                cert_str,
                "--source",
                spec,
                "--both",
                "--format",
                "json",
            ],
        );
        assert_eq!(
            vc_out.status.code(),
            Some(0),
            "[{spec}] offline verify-cert --source --both failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&vc_out.stdout),
            String::from_utf8_lossy(&vc_out.stderr)
        );
        let vj = parse_json(&vc_out);
        assert_eq!(vj["ok"], true, "[{spec}] verify-cert ok=true: {vj}");
        assert_eq!(vj["accepted"], true, "[{spec}] verify-cert accepted=true: {vj}");
        assert_eq!(
            vj["schema_version"], 2,
            "[{spec}] verify-cert schema_version=2: {vj}"
        );
        assert_eq!(vj["rust_ok"], true, "[{spec}] verify-cert rust_ok=true: {vj}");
        assert_eq!(vj["lean_ok"], true, "[{spec}] verify-cert lean_ok=true: {vj}");
        assert_eq!(vj["agreed"], true, "[{spec}] verify-cert agreed=true: {vj}");
        assert_eq!(
            vj["source_bound"], true,
            "[{spec}] verify-cert source_bound=true: {vj}"
        );
        assert_eq!(
            vj["source_matched"], true,
            "[{spec}] verify-cert source_matched=true: {vj}"
        );
    }
}

#[test]
fn bake_cert_v2_rust_lean_and_plain_receipt_display_v2_metadata() {
    let root = repo_root();
    let spec = "tests/phase10_v2/ec01_otp_perfect_secrecy.oven";

    // Pure-Rust `--cert-v2 --certify-rust` (works even without Lean on PATH)
    let empty_home = temp_dir("v2_no_lean_home");
    let _guard = DirGuard(empty_home.clone());
    let rust_out = Command::new(env!("CARGO_BIN_EXE_oven"))
        .args([
            "bake",
            spec,
            "--level",
            "L3",
            "--cert-v2",
            "--certify-rust",
            "--format",
            "plain",
        ])
        .current_dir(&root)
        .env("PATH", "")
        .env("HOME", &empty_home)
        .output()
        .expect("run oven bake --cert-v2 --certify-rust");
    assert_eq!(
        rust_out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&rust_out.stdout),
        String::from_utf8_lossy(&rust_out.stderr)
    );
    let rust_txt = String::from_utf8_lossy(&rust_out.stdout);
    assert!(
        rust_txt.contains("ProofCertificateV2")
            && rust_txt.contains("schema_version = 2")
            && rust_txt.contains("GameIr + pRHL"),
        "expected V2 kernel metadata in plain receipt:\n{rust_txt}"
    );
    assert!(
        rust_txt.contains("✓ BAKED"),
        "expected ✓ BAKED in plain receipt:\n{rust_txt}"
    );

    // Live Lean 4 `--cert-v2 --certify-lean`
    let lean_out = run_oven(
        &root,
        &[
            "bake",
            spec,
            "--level",
            "L3",
            "--cert-v2",
            "--certify-lean",
            "--format",
            "json",
        ],
    );
    assert_eq!(
        lean_out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&lean_out.stdout),
        String::from_utf8_lossy(&lean_out.stderr)
    );
    let lj = parse_json(&lean_out);
    assert_eq!(lj["ok"], true);
    assert_eq!(lj["verdict"], "Baked");
    assert_eq!(lj["cert_schema_version"], 2);
    assert_eq!(lj["certification_backend"], "Lean-Certified (Lean 4)");
    assert_eq!(lj["lean_cert"]["verified"], true);
    assert_eq!(lj["lean_cert"]["axiom_audit_clean"], true);
}

#[test]
fn adversarial_offline_tampering_on_emitted_v2_cert_and_source_binding() {
    let root = repo_root();
    let dir = temp_dir("v2_tamper");
    let _guard = DirGuard(dir.clone());

    let spec = "tests/phase10_v2/ec05_fo_mlkem_ind_cca2.oven";
    let cert_path = dir.join("ec05.cert.v2.json");
    let cert_str = cert_path.to_str().unwrap();

    // Emit valid V2 certificate for EC05 (FO / ML-KEM-768: BadEventV2 + StatisticalV2)
    let emit_out = run_oven(
        &root,
        &[
            "bake",
            spec,
            "--level",
            "L3",
            "--cert-v2",
            "--certify-rust",
            "--emit-cert",
            cert_str,
            "--format",
            "json",
        ],
    );
    assert_eq!(
        emit_out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&emit_out.stdout),
        String::from_utf8_lossy(&emit_out.stderr)
    );
    let raw_cert = fs::read_to_string(&cert_path).expect("read emitted V2 cert");
    let emitted_certs = parse_emitted_v2_certs(&raw_cert);
    let base_cert: ProofCertificateV2 = emitted_certs
        .into_iter()
        .find(|c| c.theorem_name == "fo_mlkem768_ind_cca2")
        .expect("EC05 emitted V2 certs must include fo_mlkem768_ind_cca2");
    let single_cert_raw = serde_json::to_string_pretty(&base_cert).unwrap();

    // 1) Tamper `proof_pure_digest` -> MUST fail with exit 3 (`E_CERT_PURE_DIGEST_MISMATCH`)
    {
        let mut c = base_cert.clone();
        c.proof_pure_digest = "f".repeat(64);
        let p = dir.join("tampered_digest.v2.json");
        fs::write(&p, serde_json::to_string_pretty(&c).unwrap()).unwrap();
        let out = run_oven(
            &root,
            &["verify-cert", p.to_str().unwrap(), "--both", "--format", "json"],
        );
        assert_eq!(
            out.status.code(),
            Some(3),
            "tampered pure digest must exit 3:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false);
        assert_eq!(j["accepted"], false);
        assert_eq!(j["rust_ok"], false);
        assert_eq!(j["lean_ok"], false);
        assert_eq!(j["agreed"], true);
        assert_eq!(j["diagnostic_code"], "E_CERT_PURE_DIGEST_MISMATCH");
    }

    // 2) Modify a game statement in `games[claim_start]` and reseal -> MUST fail with exit 3 under `--both`!
    {
        let mut c = base_cert.clone();
        let start_name = c.claim_start.clone();
        c.games.get_mut(&start_name).unwrap().stmts.insert(
            0,
            GameStmt::Assign {
                var: "_tampered_stmt".to_string(),
                expr: proofoven_certcheck::CryptoExpr::Const(CryptoConst::Nat(999)),
            },
        );
        c.seal_pure_digest();
        let p = dir.join("tampered_game_stmt.v2.json");
        fs::write(&p, serde_json::to_string_pretty(&c).unwrap()).unwrap();
        let out = run_oven(
            &root,
            &["verify-cert", p.to_str().unwrap(), "--both", "--format", "json"],
        );
        assert_eq!(
            out.status.code(),
            Some(3),
            "tampered game statement must exit 3:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false);
        assert_eq!(j["accepted"], false);
        assert_eq!(j["rust_ok"], false);
        assert_eq!(j["lean_ok"], false);
        assert_eq!(j["agreed"], true);
    }

    // 3) Flip `bad_flag` in a `BadEventV2` hop and reseal -> MUST fail with exit 3 under `--both`!
    {
        let mut c = base_cert.clone();
        let mut flipped = false;
        for hop in &mut c.hops {
            if let HopEvidenceV2::BadEventV2 {
                ref mut bad_flag, ..
            } = hop.evidence
            {
                *bad_flag = "forged_nonexistent_bad_flag".to_string();
                flipped = true;
                break;
            }
        }
        assert!(flipped, "EC05 must contain a BadEventV2 hop");
        c.seal_pure_digest();
        let p = dir.join("tampered_bad_flag.v2.json");
        fs::write(&p, serde_json::to_string_pretty(&c).unwrap()).unwrap();
        let out = run_oven(
            &root,
            &["verify-cert", p.to_str().unwrap(), "--both", "--format", "json"],
        );
        assert_eq!(
            out.status.code(),
            Some(3),
            "flipped bad_flag must exit 3:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false);
        assert_eq!(j["accepted"], false);
        assert_eq!(j["rust_ok"], false);
        assert_eq!(j["lean_ok"], false);
        assert_eq!(j["agreed"], true);
    }

    // 4) Delete a game from `games` map and reseal -> MUST fail with exit 3 (`E_CERT_V2_MISSING_GAME_IR`)!
    {
        let mut c = base_cert.clone();
        let start_name = c.claim_start.clone();
        c.games.remove(&start_name);
        c.seal_pure_digest();
        let p = dir.join("missing_game.v2.json");
        fs::write(&p, serde_json::to_string_pretty(&c).unwrap()).unwrap();
        let out = run_oven(
            &root,
            &["verify-cert", p.to_str().unwrap(), "--both", "--format", "json"],
        );
        assert_eq!(
            out.status.code(),
            Some(3),
            "missing game must exit 3:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false);
        assert_eq!(j["accepted"], false);
        assert_eq!(j["agreed"], true);
        assert_eq!(j["diagnostic_code"], "E_CERT_V2_MISSING_GAME_IR");
    }

    // 5) Inject duplicate JSON key into V2 cert (both single-object and array) -> MUST fail with exit 3 (`E_CERT_DUPLICATE_JSON_KEY`)!
    for (tag, src_json) in [("single", &single_cert_raw), ("array", &raw_cert)] {
        let dup_json = src_json.replacen(
            "\"schema_version\": 2,",
            "\"schema_version\": 2,\n  \"schema_version\": 2,",
            1,
        );
        assert_ne!(dup_json, *src_json);
        let p = dir.join(format!("duplicate_key_{tag}.v2.json"));
        fs::write(&p, dup_json).unwrap();
        let out = run_oven(
            &root,
            &["verify-cert", p.to_str().unwrap(), "--format", "json"],
        );
        assert_eq!(
            out.status.code(),
            Some(3),
            "duplicate JSON key ({tag}) must exit 3:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false);
        assert_eq!(j["accepted"], false);
        assert_eq!(j["diagnostic_code"], "E_CERT_DUPLICATE_JSON_KEY");
    }

    // 6) Flip 1 byte in a copy of the `.oven` source -> `verify-cert --source` MUST fail with `E_CERT_SOURCE_MISMATCH`!
    {
        let orig_src = fs::read_to_string(root.join(spec)).unwrap();
        let modified_src = orig_src.replace("lambda = 128", "lambda = 129");
        assert_ne!(orig_src, modified_src);
        let mod_oven = dir.join("ec05_modified.oven");
        fs::write(&mod_oven, modified_src).unwrap();

        let out = run_oven(
            &root,
            &[
                "verify-cert",
                cert_str,
                "--source",
                mod_oven.to_str().unwrap(),
                "--format",
                "json",
            ],
        );
        assert_eq!(
            out.status.code(),
            Some(3),
            "modified source must exit 3:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], false);
        assert_eq!(j["accepted"], false);
        assert_eq!(j["source_bound"], true);
        assert_eq!(j["source_matched"], false);
        assert_eq!(j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH");
    }
}

#[test]
fn mutation_suites_v2_soundness_soundness_and_all_achieve_100_percent_kill_rate() {
    let root = repo_root();

    // 1) `oven mutate --suite v2-soundness --format json` -> 12/12 killed (100%)
    let v2_out = run_oven(
        &root,
        &["mutate", "--suite", "v2-soundness", "--format", "json"],
    );
    assert_eq!(
        v2_out.status.code(),
        Some(0),
        "v2-soundness failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&v2_out.stdout),
        String::from_utf8_lossy(&v2_out.stderr)
    );
    let v2j = parse_json(&v2_out);
    assert_eq!(v2j["ok"], true);
    assert_eq!(v2j["suite"], "v2-soundness");
    assert_eq!(v2j["total"], 12);
    assert_eq!(v2j["killed"], 12);
    assert_eq!(v2j["survived"], 0);
    assert!((v2j["kill_rate"].as_f64().unwrap() - 100.0).abs() < 1e-6);

    // 2) `oven mutate --suite soundness --format json` -> 22/22 killed (100%)
    let v1_out = run_oven(
        &root,
        &["mutate", "--suite", "soundness", "--format", "json"],
    );
    assert_eq!(
        v1_out.status.code(),
        Some(0),
        "soundness failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&v1_out.stdout),
        String::from_utf8_lossy(&v1_out.stderr)
    );
    let v1j = parse_json(&v1_out);
    assert_eq!(v1j["ok"], true);
    assert_eq!(v1j["suite"], "soundness");
    assert_eq!(v1j["total"], 22);
    assert_eq!(v1j["killed"], 22);
    assert_eq!(v1j["survived"], 0);
    assert!((v1j["kill_rate"].as_f64().unwrap() - 100.0).abs() < 1e-6);

    // 3) `oven mutate --suite all --format json` -> 34/34 killed (100%)
    let all_out = run_oven(&root, &["mutate", "--suite", "all", "--format", "json"]);
    assert_eq!(
        all_out.status.code(),
        Some(0),
        "all suite failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&all_out.stdout),
        String::from_utf8_lossy(&all_out.stderr)
    );
    let allj = parse_json(&all_out);
    assert_eq!(allj["ok"], true);
    assert_eq!(allj["suite"], "all");
    assert_eq!(allj["total"], 34);
    assert_eq!(allj["killed"], 34);
    assert_eq!(allj["survived"], 0);
    assert!((allj["kill_rate"].as_f64().unwrap() - 100.0).abs() < 1e-6);
}
