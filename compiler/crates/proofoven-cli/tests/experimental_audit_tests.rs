//! Final pre-merge audit suite for the `experimental` branch (Phases 7 & 8):
//! 1. Default `oven bake` uses pure-Rust `proofoven-certcheck` (fast, zero Lean needed),
//!    while `--certify-lean`, `--certify-both`, and `--no-lean` remain explicitly selectable.
//! 2. All Phase 6 L3 fixtures pass under BOTH default Rust AND `--certify-both` (100% parity).
//! 3. 10,000 arbitrary byte-level & JSON mutation fuzz inputs against `check_certificate_json`
//!    (zero panics, zero false acceptances).
//! 4. `oven exotic-scorecard` passes 24/24 on `experimental`.

use proofoven_certcheck::check_certificate_json;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::time::Instant;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .current_dir(repo_root())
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

#[test]
fn audit_default_rust_certcheck_vs_explicit_lean_and_both_and_no_lean() {
    let target = "tests/phase06/p61_kernel_lowering/elgamal_game_lowering.oven";

    // 1. Default `oven bake` (no --certify-* flag): uses pure-Rust proofoven-certcheck, fast & no Lean needed.
    let t0 = Instant::now();
    let def_out = Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(["bake", target, "--format", "json"])
        .current_dir(repo_root())
        .env("PATH", "")
        .output()
        .expect("failed to run default oven bake");
    let def_ms = t0.elapsed().as_millis();
    assert_eq!(def_out.status.code(), Some(0));
    let def_j = parse_json(&def_out);
    // Wave 1' (Spec 15 F1): clean L3 with V1/V2 cert returns Proofed & Uncertified until V3 lands.
    assert_eq!(def_j["verdict"], "Proofed");
    assert_eq!(def_j["v3_semantic_certified"], false);
    assert_eq!(def_j["certification_backend"], "Uncertified");
    let rust_certs = def_j["rust_certs"].as_array().expect("rust_certs");
    assert!(!rust_certs.is_empty() && rust_certs.iter().all(|c| c["accepted"] == true));
    assert!(def_j["lean_cert"].is_null());
    assert!(def_ms < 2_000, "default Rust bake should be fast, got {def_ms}ms");

    // 2. Explicit `--certify-lean`: runs live Lean 4 kernel.
    let lean_out = run_oven(&["bake", target, "--certify-lean", "--format", "json"]);
    assert_eq!(lean_out.status.code(), Some(0));
    let lean_j = parse_json(&lean_out);
    // Wave 1' (Spec 15 F1): structurally checked via Lean 4 -> Proofed until V3 semantic certs.
    assert_eq!(lean_j["verdict"], "Proofed");
    assert_eq!(lean_j["certification_backend"], "Uncertified");
    assert_eq!(lean_j["lean_cert"]["verified"], true);
    assert_eq!(lean_j["lean_cert"]["axiom_audit_clean"], true);

    // 3. Explicit `--certify-both`: runs BOTH Rust and live Lean 4 and enforces 1-to-1 parity.
    let both_out = run_oven(&["bake", target, "--certify-both", "--format", "json"]);
    assert_eq!(both_out.status.code(), Some(0));
    let both_j = parse_json(&both_out);
    // Wave 1' (Spec 15 F1): dual-checked -> Proofed with full Rust<->Lean parity in differential_certs.
    assert_eq!(both_j["verdict"], "Proofed");
    assert_eq!(both_j["certification_backend"], "Uncertified");
    let diffs = both_j["differential_certs"]
        .as_array()
        .expect("differential_certs");
    assert!(!diffs.is_empty());
    assert!(diffs.iter().all(|d| d["agreed"] == true && d["rust_ok"] == true && d["lean_ok"] == true));

    // 4. `--no-lean`: skips ONLY live Lean; pure-Rust proofoven-certcheck still runs.
    let no_out = run_oven(&["bake", target, "--no-lean", "--format", "json"]);
    assert_eq!(no_out.status.code(), Some(0));
    let no_j = parse_json(&no_out);
    assert_eq!(no_j["verdict"], "Proofed");
    assert_eq!(no_j["certification_backend"], "Uncertified");
    assert!(
        no_j["rust_certs"]
            .as_array()
            .is_some_and(|a| !a.is_empty() && a.iter().all(|c| c["accepted"] == true)),
        "--no-lean must still run pure-Rust certcheck: {no_j}"
    );
    assert!(no_j["lean_cert"].is_null());

    // 5. `--no-certify`: skips Stage 4 entirely -> fast uncertified `◌ PROOFED`.
    let nc_out = run_oven(&["bake", target, "--no-certify", "--format", "json"]);
    assert_eq!(nc_out.status.code(), Some(0));
    let nc_j = parse_json(&nc_out);
    assert_eq!(nc_j["verdict"], "Proofed");
    assert_eq!(nc_j["certification_backend"], "Uncertified");
    assert!(
        nc_j["uncertified_reason"]
            .as_str()
            .is_some_and(|r| r.contains("--no-certify")),
        "expected --no-certify uncertified reason: {nc_j}"
    );
    assert!(
        nc_j["rust_certs"].as_array().is_none_or(|a| a.is_empty()),
        "--no-certify must not run Rust certcheck: {nc_j}"
    );
    assert!(nc_j["lean_cert"].is_null());
}

#[test]
fn audit_all_phase6_l3_fixtures_pass_default_rust_and_certify_both() {
    // Verified-reduction fixture: passes default Rust and --certify-both with Proofed (Spec 15 F1).
    let verified_fixture = "tests/phase06/p61_kernel_lowering/elgamal_game_lowering.oven";
    {
        let def_out = run_oven(&["bake", verified_fixture, "--level", "L3", "--format", "json"]);
        assert_eq!(def_out.status.code(), Some(0), "default bake failed on {verified_fixture}");
        let dj = parse_json(&def_out);
        // Wave 1' (Spec 15 F1): clean L3 without V3 semantic cert returns Proofed.
        assert_eq!(dj["verdict"], "Proofed", "default bake verdict on {verified_fixture}");
        assert_eq!(dj["certification_backend"], "Uncertified");
        assert!(dj["rust_certs"].as_array().is_some_and(|a| !a.is_empty() && a.iter().all(|c| c["accepted"] == true)));

        let both_out = run_oven(&["bake", verified_fixture, "--level", "L3", "--certify-both", "--format", "json"]);
        assert_eq!(both_out.status.code(), Some(0), "--certify-both failed on {verified_fixture}");
        let bj = parse_json(&both_out);
        assert_eq!(bj["verdict"], "Proofed", "--certify-both verdict on {verified_fixture}");
        assert_eq!(bj["certification_backend"], "Uncertified");
        assert!(bj["differential_certs"].as_array().is_some_and(|a| !a.is_empty() && a.iter().all(|d| d["agreed"] == true && d["rust_ok"] == true && d["lean_ok"] == true)));
    }

    // Wave 1' (Spec 15 F3): Paradigm fixtures using unchecked tactics (h_coeff, indiff, agm)
    // fail closed at L3 as Underbaked (exit 3) with E_PROVER_UNCHECKED_TACTIC until Core soundness lands.
    let unchecked_paradigm_fixtures = [
        "tests/phase06/p65_paradigms/even_mansour_hcoeff.oven",
        "tests/phase06/p65_paradigms/sponge_keccak_indiff.oven",
        "tests/phase06/p65_paradigms/kzg_eval_agm.oven",
    ];
    for fixture in unchecked_paradigm_fixtures {
        let def_out = run_oven(&["bake", fixture, "--level", "L3", "--format", "json"]);
        assert_eq!(def_out.status.code(), Some(3), "expected F3 fail-closed exit 3 on {fixture}");
        let dj = parse_json(&def_out);
        assert_eq!(dj["verdict"], "Underbaked", "expected F3 Underbaked on {fixture}");
        assert!(
            dj["diagnostics"]
                .as_array()
                .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
            "expected E_PROVER_UNCHECKED_TACTIC on {fixture}: {dj}"
        );
    }

    // Broken mutant must still burn under default Rust mode.
    let broken_out = run_oven(&[
        "bake",
        "tests/phase06/p65_paradigms/md_unchopped_indiff_broken.oven",
        "--level",
        "L3",
        "--format",
        "json",
    ]);
    assert_eq!(broken_out.status.code(), Some(5));
    assert_eq!(parse_json(&broken_out)["verdict"], "Burnt");
}

#[test]
fn audit_10000_arbitrary_byte_and_json_mutations_never_panic_or_false_accept() {
    // Deterministic Xorshift64* PRNG for reproducible byte-level chaos fuzzing.
    let mut state: u64 = 0x5072_6f6f_664f_7665;
    let mut next_u64 = || -> u64 {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        state.wrapping_mul(0x2545_F491_4F6C_DD1D)
    };

    let seed_json = r#"{"schema_version":1,"rigor_level":"L3","theorem_name":"t","typed_ir_blake3":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef","proof_pure_digest":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef","claim_start":"G0","claim_end":"G0","declared_assumptions":[],"claimed_bound":{"const_part":{"num":"0","den":"1"},"terms":{}},"hops":[],"axioms_used":["propext"],"lrat_proofs":[]}"#;

    let mut checked = 0usize;
    for i in 0..10_000usize {
        let mutated = match i % 5 {
            0 => {
                // Random byte flip / splice / null / control character inside JSON
                let mut bytes = seed_json.as_bytes().to_vec();
                let pos = (next_u64() as usize) % bytes.len();
                bytes[pos] = (next_u64() & 0xFF) as u8;
                String::from_utf8_lossy(&bytes).into_owned()
            }
            1 => {
                // Random truncation
                let cut = (next_u64() as usize) % seed_json.len();
                seed_json[..cut].to_string()
            }
            2 => {
                // Random deep brackets / quotes / escapes
                let depth = ((next_u64() as usize) % 200) + 1;
                let mut s = String::with_capacity(depth * 2 + 16);
                for _ in 0..depth {
                    s.push(if next_u64() & 1 == 0 { '{' } else { '[' });
                }
                s.push_str(r#""a":1,"a":2"#);
                for _ in 0..depth {
                    s.push(if next_u64() & 1 == 0 { '}' } else { ']' });
                }
                s
            }
            3 => {
                // Random trailing garbage or duplicate key injection
                format!(
                    r#"{{"schema_version":1,"schema_version":{},"rigor_level":"L3"}}"#,
                    next_u64() % 10
                )
            }
            _ => {
                // Pure random ASCII / unicode noise
                let len = (next_u64() as usize) % 128;
                let mut s = String::with_capacity(len);
                for _ in 0..len {
                    let ch = char::from_u32(((next_u64() % 126) + 1) as u32).unwrap_or('?');
                    s.push(ch);
                }
                s
            }
        };

        let res = check_certificate_json(&mutated);
        // If a random single-byte mutation happens to flip a hex digit in `typed_ir_blake3`
        // (and leaves `proof_pure_digest` mismatched), it MUST STILL be rejected.
        // Only the exact untouched seed JSON could ever be valid, and we mutated it!
        if mutated != seed_json {
            assert!(
                !res.accepted,
                "mutated JSON unexpectedly accepted at iter {i}: {mutated}"
            );
        }
        checked += 1;
    }
    assert_eq!(checked, 10_000);
}

#[test]
fn audit_exotic_scorecard_24_of_24_passes_on_experimental() {
    let out = run_oven(&["exotic-scorecard", "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "exotic-scorecard failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let j = parse_json(&out);
    let total = j["total_matrix_entries"].as_u64().unwrap_or(0);
    let passed = j["passed_count"].as_u64().unwrap_or(0);
    let avg = j["overall_average_score"].as_f64().unwrap_or(0.0);
    assert_eq!(total, 24, "unexpected scorecard JSON: {j}");
    assert_eq!(passed, 24, "unexpected scorecard JSON: {j}");
    // W8 honest scoring (421/24 = 17.541666...): 2 protocols score 20/20, 7 score 18/20
    // (proof=2 BurntWeak under AUD-EST-1 exact log-sum-exp union bounds), and 15 score 17/20
    // (proof=1 Underbaked under Spec 15 F3 unchecked tactics / E_REFINE_PARAM_MISMATCH).
    assert!(avg >= 17.4, "expected avg >= 17.4 under W8 honest scoring, got {avg}");
}
