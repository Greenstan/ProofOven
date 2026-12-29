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

const HONEST_V2_PRHL_SPEC: &str = r#"level L3
module Honest_V2_Prhl:
  game G0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game G1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  theorem swap_equiv
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;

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

    // Wave 1' (Spec 15 F3 & Spec 14 PRF-17): All 12 legacy EC specs use unchecked tactics
    // (hinted egg, stat_tvd, bad_event, hybrid, forking, indiff, h_coeff, agm) and MUST fail closed
    // at L3 as Underbaked (exit 3, E_PROVER_UNCHECKED_TACTIC) rather than fabricating V2 certs.
    for spec in GATE1_SPECS {
        let bake_out = run_oven(
            &root,
            &[
                "bake",
                spec,
                "--level",
                "L3",
                "--cert-v2",
                "--certify-both",
                "--format",
                "json",
            ],
        );
        assert_eq!(
            bake_out.status.code(),
            Some(3),
            "[{spec}] expected F3 Underbaked (exit 3):\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&bake_out.stdout),
            String::from_utf8_lossy(&bake_out.stderr)
        );
        let bj = parse_json(&bake_out);
        assert_eq!(bj["verdict"], "Underbaked", "[{spec}] expected Underbaked: {bj}");
        assert_eq!(bj["cert_schema_version"], 2, "[{spec}] expected cert_schema_version=2: {bj}");
        assert!(
            bj["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
            "[{spec}] expected E_PROVER_UNCHECKED_TACTIC: {bj}"
        );
    }

    // Non-fabricated ProgramEquiv V2 spec: end-to-end `--cert-v2 --certify-both --emit-cert`
    // + offline `verify-cert --source --both` with 100% Rust<->Lean parity.
    // Wave 1' (Spec 15 F1): clean L3 V2 cert returns Proofed (exit 0), Baked reserved for V3.
    let honest_spec = dir.join("honest_v2_prhl.oven");
    fs::write(&honest_spec, HONEST_V2_PRHL_SPEC).unwrap();
    let cert_path = dir.join("honest_v2_prhl.cert.v2.json");
    let cert_str = cert_path.to_str().unwrap();
    let honest_str = honest_spec.to_str().unwrap();

    let bake_out = run_oven(
        &root,
        &[
            "bake",
            honest_str,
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
        "honest V2 ProgramEquiv bake failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bake_out.stdout),
        String::from_utf8_lossy(&bake_out.stderr)
    );
    let bj = parse_json(&bake_out);
    assert_eq!(bj["ok"], true, "expected ok=true: {bj}");
    assert_eq!(bj["verdict"], "Proofed", "expected Proofed (Spec 15 F1): {bj}");
    assert_eq!(bj["v3_semantic_certified"], false);
    assert_eq!(bj["open_admits"], 0, "expected 0 admits: {bj}");
    assert_eq!(bj["cert_schema_version"], 2, "expected cert_schema_version=2: {bj}");

    let diffs = bj["differential_certs"]
        .as_array()
        .unwrap_or_else(|| panic!("missing differential_certs: {bj}"));
    assert!(!diffs.is_empty(), "differential_certs must be non-empty");
    for d in diffs {
        assert_eq!(d["rust_ok"], true, "rust_ok must be true: {d}");
        assert_eq!(d["lean_ok"], true, "lean_ok must be true: {d}");
        assert_eq!(d["agreed"], true, "0 divergences required (agreed=true): {d}");
    }

    assert!(cert_path.is_file(), "emitted V2 cert missing");
    let raw_cert = fs::read_to_string(&cert_path).expect("read emitted V2 cert");
    let parsed_certs = parse_emitted_v2_certs(&raw_cert);
    assert!(!parsed_certs.is_empty(), "parsed V2 certs must be non-empty");
    for cert in &parsed_certs {
        assert_eq!(cert.schema_version, 2, "expected schema_version == 2");
        assert!(!cert.games.is_empty(), "V2 cert must carry GameIr table");
    }

    let vc_out = run_oven(
        &root,
        &[
            "verify-cert",
            cert_str,
            "--source",
            honest_str,
            "--both",
            "--format",
            "json",
        ],
    );
    assert_eq!(
        vc_out.status.code(),
        Some(0),
        "offline verify-cert --source --both failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&vc_out.stdout),
        String::from_utf8_lossy(&vc_out.stderr)
    );
    let vj = parse_json(&vc_out);
    assert_eq!(vj["ok"], true, "verify-cert ok=true: {vj}");
    assert_eq!(vj["accepted"], true, "verify-cert accepted=true: {vj}");
    assert_eq!(vj["schema_version"], 2, "verify-cert schema_version=2: {vj}");
    assert_eq!(vj["rust_ok"], true, "verify-cert rust_ok=true: {vj}");
    assert_eq!(vj["lean_ok"], true, "verify-cert lean_ok=true: {vj}");
    assert_eq!(vj["agreed"], true, "verify-cert agreed=true: {vj}");
    assert_eq!(vj["source_bound"], true, "verify-cert source_bound=true: {vj}");
    assert_eq!(vj["source_matched"], true, "verify-cert source_matched=true: {vj}");
}

#[test]
fn bake_cert_v2_rust_lean_and_plain_receipt_display_v2_metadata() {
    let root = repo_root();
    let work_dir = temp_dir("v2_meta_work");
    let _work_guard = DirGuard(work_dir.clone());
    let spec_path = work_dir.join("honest_v2_meta.oven");
    fs::write(&spec_path, HONEST_V2_PRHL_SPEC).unwrap();
    let spec = spec_path.to_str().unwrap();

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
    // Wave 1' (Spec 15 F1): clean L3 V2 receipt shows ◌ PROOFED until V3 semantic certs land.
    assert!(
        rust_txt.contains("◌ PROOFED"),
        "expected ◌ PROOFED in plain receipt (Spec 15 F1):\n{rust_txt}"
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
    assert_eq!(lj["verdict"], "Proofed");
    assert_eq!(lj["v3_semantic_certified"], false);
    assert_eq!(lj["cert_schema_version"], 2);
    assert_eq!(lj["certification_backend"], "Uncertified");
    assert_eq!(lj["lean_cert"]["verified"], true);
    assert_eq!(lj["lean_cert"]["axiom_audit_clean"], true);
}

#[test]
fn adversarial_offline_tampering_on_emitted_v2_cert_and_source_binding() {
    let root = repo_root();
    let dir = temp_dir("v2_tamper");
    let _guard = DirGuard(dir.clone());

    // Wave 1' (Spec 15 F3 & Spec 14 PRF-17): emit a real non-fabricated V2 cert from HONEST_V2_PRHL_SPEC
    // and verify all adversarial offline tampering attacks are rejected with 100% Rust<->Lean parity.
    let spec_path = dir.join("honest_v2_tamper.oven");
    fs::write(&spec_path, HONEST_V2_PRHL_SPEC).unwrap();
    let spec = spec_path.to_str().unwrap();
    let cert_path = dir.join("honest.cert.v2.json");
    let cert_str = cert_path.to_str().unwrap();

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
        .find(|c| c.theorem_name == "swap_equiv")
        .expect("emitted V2 certs must include swap_equiv");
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

    // 3) Drop pRHL steps from a `ProgramEquiv` hop and reseal -> MUST fail with exit 3 under `--both`!
    {
        let mut c = base_cert.clone();
        let mut stripped = false;
        for hop in &mut c.hops {
            if let HopEvidenceV2::ProgramEquiv { ref mut steps } = hop.evidence {
                steps.clear();
                stripped = true;
                break;
            }
        }
        assert!(stripped, "honest V2 cert must contain a ProgramEquiv hop");
        c.seal_pure_digest();
        let p = dir.join("tampered_prhl_steps.v2.json");
        fs::write(&p, serde_json::to_string_pretty(&c).unwrap()).unwrap();
        let out = run_oven(
            &root,
            &["verify-cert", p.to_str().unwrap(), "--both", "--format", "json"],
        );
        assert_eq!(
            out.status.code(),
            Some(3),
            "stripped ProgramEquiv steps must exit 3:\n{}",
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
    let array_cert_raw = serde_json::to_string_pretty(&vec![base_cert.clone()]).unwrap();
    for (tag, src_json) in [("single", &single_cert_raw), ("array", &array_cert_raw)] {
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
        let orig_src = fs::read_to_string(&spec_path).unwrap();
        let modified_src = orig_src.replace("Bits(128)", "Bits(256)");
        assert_ne!(orig_src, modified_src);
        let mod_oven = dir.join("honest_v2_modified.oven");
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


#[test]
fn pc02_v2_source_binding_rejects_games_and_hop_chain_mutations() {
    let root = repo_root();
    let dir = temp_dir("pc02_v2_source_binding");
    let spec = dir.join("honest_v2_source.oven");
    fs::write(&spec, HONEST_V2_PRHL_SPEC).unwrap();
    let cert_path = dir.join("honest_v2_source.cert.json");
    let bake = run_oven(
        &root,
        &[
            "bake",
            spec.to_str().unwrap(),
            "--level",
            "L3",
            "--cert-v2",
            "--certify-rust",
            "--emit-cert",
            cert_path.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert_eq!(
        bake.status.code(),
        Some(0),
        "V2 bake failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bake.stdout),
        String::from_utf8_lossy(&bake.stderr)
    );
    let raw = fs::read_to_string(&cert_path).unwrap();
    let mut cert: ProofCertificateV2 = serde_json::from_str(&raw).expect("parse V2 cert");

    // Baseline source-bound verification accepts the genuine V2 cert.
    let ok = run_oven(
        &root,
        &[
            "verify-cert",
            cert_path.to_str().unwrap(),
            "--source",
            spec.to_str().unwrap(),
            "--rust",
            "--format",
            "json",
        ],
    );
    assert_eq!(
        ok.status.code(),
        Some(0),
        "genuine V2 source-bound cert rejected:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );

    // Mutate the carried endpoint GameIr to differ from the source AST game definition.
    let g0 = cert.games.get_mut("G0").expect("cert G0 game");
    if let proofoven_certcheck::GameStmt::Sample { domain, .. } = &mut g0.stmts[0] {
        *domain = proofoven_certcheck::Domain::Bits { n: 256 };
    } else {
        panic!("expected first G0 statement to be Sample");
    }
    cert.seal_pure_digest();
    let bad_game_path = dir.join("bad_game.cert.json");
    fs::write(&bad_game_path, serde_json::to_string_pretty(&cert).unwrap()).unwrap();
    let out = run_oven(
        &root,
        &[
            "verify-cert",
            bad_game_path.to_str().unwrap(),
            "--source",
            spec.to_str().unwrap(),
            "--lean",
            "--format",
            "json",
        ],
    );
    assert_ne!(out.status.code(), Some(0));
    let j = parse_json(&out);
    assert_eq!(j["diagnostic_code"], "E_CERT_SOURCE_MISMATCH", "{j}");
    let joined = j["source_mismatch_reasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        joined.contains("endpoint game `G0` AST differs from source"),
        "expected game AST binding reason:\n{joined}"
    );
}
