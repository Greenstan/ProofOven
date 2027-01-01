#![forbid(unsafe_code)]

//! Wave 2 End-to-End Integration Tests:
//! 1. Claim-gated `oven bake` (`OvenVerdict::NoClaims` on bare functions, `W_BAKE_NO_CLAIMS`,
//!    `W_UNCLAIMED_ATTACK_FOUND`) vs claim-free `oven attack` (`Burnt`, `reexecuted_verified: true`).
//! 2. Explicit `claim: S is N` scheme security notions (an `is <Kind>` scheme with no
//!    claim returns `NoClaims`).
//! 3. Threat-model soundness: 3-round Feistel CPA-PRP (`a04b`) certifies `Baked` with
//!    `W_ATTACK_OUTSIDE_THREAT_MODEL` while CCA-SPRP (`b03c`) burns via `BRK-21-CCA`.
//! 4. Property-dependent legacy hash burning: critical MD5 (`e05`) burns with honest
//!    `reexecuted_verified: false` / `StaticAudit`, while non-critical MD5 in AES-GCM AAD (`e05b`)
//!    emits `W_BROKEN_PRIMITIVE` warning (escalated to `E_BROKEN_PRIMITIVE` under `--strict`).
//! 5. Unconditional L3 `E_PROVER_UNBOUND_GAME` even without `--strict` and without any `game` blocks.
//! 6. Witness card rendering (`Goal:`, `Access:`, `Queries:`, `VERIFIED (re-executed)` vs
//!    `HEURISTIC (static)`).

use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_wave2_claim_gate_{tag}_{}_{}",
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

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .current_dir(repo_root())
        .output()
        .expect("failed to execute oven CLI")
}

fn parse_json(out: &Output) -> Value {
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
fn bake_on_bare_cipher_files_returns_no_claims_while_attack_burns_reexecuted() {
    for (path, expected_id) in [
        ("tests/phase01/algorithms/caesar.oven", "BRK-19"),
        ("tests/phase01/algorithms/vigenere.oven", "BRK-20"),
        (
            "benchmarks/v2/correctness_suite/cases/broken/b02_vigenere_repeating.oven",
            "BRK-20",
        ),
    ] {
        // 1. `oven bake` non-strict -> exit 0, verdict NoClaims, W_BAKE_NO_CLAIMS + W_UNCLAIMED_ATTACK_FOUND
        let bake_out = run_oven(&["bake", path, "--format", "json"]);
        assert_eq!(
            bake_out.status.code(),
            Some(0),
            "bare {path} must return exit 0 (NoClaims):\n{}",
            String::from_utf8_lossy(&bake_out.stdout)
        );
        let bj = parse_json(&bake_out);
        assert_eq!(bj["verdict"], "NoClaims", "{path}: {bj}");
        let diags = bj["diagnostics"].as_array().expect("diagnostics array");
        assert!(
            diags.iter().any(|d| d["code"] == "W_BAKE_NO_CLAIMS"),
            "{path}: missing W_BAKE_NO_CLAIMS in {diags:?}"
        );
        assert!(
            diags
                .iter()
                .any(|d| d["code"] == "W_UNCLAIMED_ATTACK_FOUND"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains(expected_id))),
            "{path}: missing W_UNCLAIMED_ATTACK_FOUND for {expected_id} in {diags:?}"
        );

        // 2. `oven bake --strict` on NoClaims -> exit 2
        let strict_out = run_oven(&["bake", path, "--strict", "--format", "json"]);
        assert_eq!(strict_out.status.code(), Some(2), "{path} strict");
        assert_eq!(parse_json(&strict_out)["verdict"], "NoClaims");

        // 3. `oven bake --format plain` shows `○ NO CLAIMS`
        let plain_out = run_oven(&["bake", path, "--format", "plain"]);
        let plain = String::from_utf8_lossy(&plain_out.stdout);
        assert!(plain.contains("○ NO CLAIMS"), "{path} plain:\n{plain}");

        // 4. `oven attack` returns exit 5 (Burnt) with reexecuted_verified == true
        let atk_out = run_oven(&["attack", path, "--format", "json"]);
        assert_eq!(
            atk_out.status.code(),
            Some(5),
            "attack on {path} must exit 5:\n{}",
            String::from_utf8_lossy(&atk_out.stdout)
        );
        let aj = parse_json(&atk_out);
        assert_eq!(aj["report"]["verdict"], "Burnt", "{path}: {aj}");
        let wits = aj["report"]["witnesses"].as_array().expect("witnesses");
        assert!(
            wits.iter().any(|w| {
                w["attack_id"] == expected_id && w["reexecuted_verified"] == true
            }),
            "{path}: expected verified {expected_id} witness, got {wits:?}"
        );

        // 5. `oven attack --format plain` renders Goal, Access, Queries, and VERIFIED (re-executed)
        let atk_plain_out = run_oven(&["attack", path, "--format", "plain"]);
        let atk_plain = String::from_utf8_lossy(&atk_plain_out.stdout);
        assert!(
            atk_plain.contains("VERIFIED (re-executed)"),
            "{path} attack plain:\n{atk_plain}"
        );
        assert!(atk_plain.contains("Goal:"), "{path} attack plain:\n{atk_plain}");
        assert!(atk_plain.contains("Access:"), "{path} attack plain:\n{atk_plain}");
        assert!(atk_plain.contains("Queries:"), "{path} attack plain:\n{atk_plain}");
    }
}

#[test]
fn bake_on_claimed_broken_cases_burns_with_verified_witnesses() {
    for (path, expected_id, expect_default_notion) in [
        (
            "benchmarks/v2/correctness_suite/cases/broken/b01b_caesar_scheme_claim.oven",
            "BRK-19",
            None,
        ),
        (
            "benchmarks/v2/correctness_suite/cases/broken/b02b_vigenere_ind_eav_claim.oven",
            "BRK-20",
            None,
        ),
        (
            "benchmarks/v2/correctness_suite/cases/broken/b03b_feistel_2r_prp_claim.oven",
            "BRK-21",
            None,
        ),
        (
            "benchmarks/v2/correctness_suite/cases/broken/b03c_feistel_3r_sprp_cca_burnt.oven",
            "BRK-21-CCA",
            None,
        ),
    ] {
        let out = run_oven(&["bake", path, "--format", "json"]);
        assert_eq!(
            out.status.code(),
            Some(5),
            "bake on {path} must exit 5 (Burnt):\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let j = parse_json(&out);
        assert_eq!(j["verdict"], "Burnt", "{path}: {j}");
        let wits = j["report"]["witnesses"].as_array().expect("witnesses");
        assert!(
            wits.iter().any(|w| {
                w["attack_id"] == expected_id && w["reexecuted_verified"] == true
            }),
            "{path}: expected verified {expected_id}, got {wits:?}"
        );
        if let Some(notion) = expect_default_notion {
            let notions = j["checked_default_notions"]
                .as_array()
                .expect("checked_default_notions");
            assert!(
                notions.iter().any(|n| n.as_str() == Some(notion)),
                "{path}: expected `{notion}` in {notions:?}"
            );
        }
    }
}

#[test]
fn feistel_3r_cpa_prp_certifies_baked_with_outside_threat_model_warning() {
    let path = "benchmarks/v2/correctness_suite/cases/strong/a04b_feistel_3r_prp_cpa_valid.oven";
    let out = run_oven(&["bake", path, "--format", "json"]);
    // Wave 1' (Spec 15 F3): a04b uses unchecked tactics (fail-closed Underbaked / exit 3 at L3),
    // while still reporting W_ATTACK_OUTSIDE_THREAT_MODEL for BRK-21-CCA without burning.
    assert_eq!(
        out.status.code(),
        Some(3),
        "a04b CPA-PRP 3r Feistel must fail-closed Underbaked under F3 (not Burnt):\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked", "a04b: {j}");
    let diags = j["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diags.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC"),
        "expected E_PROVER_UNCHECKED_TACTIC on a04b in {diags:?}"
    );
    assert!(
        diags.iter().any(|d| {
            d["code"] == "W_ATTACK_OUTSIDE_THREAT_MODEL"
                && d["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("BRK-21-CCA"))
        }),
        "expected W_ATTACK_OUTSIDE_THREAT_MODEL for BRK-21-CCA in {diags:?}"
    );
}

#[test]
fn property_dependent_md5_critical_burns_static_while_noncritical_aad_warns() {
    // 1. E05: security-critical MD5 (CRHF(MD5) + verify MD5(...) == tag) -> Burnt with honest static audit
    let e05 = "benchmarks/v2/correctness_suite/cases/perturbations/e05_channel_swap_to_md5.oven";
    let e05_out = run_oven(&["bake", e05, "--format", "json"]);
    assert_eq!(
        e05_out.status.code(),
        Some(5),
        "e05 must burn:\n{}",
        String::from_utf8_lossy(&e05_out.stdout)
    );
    let e05_j = parse_json(&e05_out);
    assert_eq!(e05_j["verdict"], "Burnt");
    let wits = e05_j["report"]["witnesses"].as_array().expect("witnesses");
    let md5_w = wits
        .iter()
        .find(|w| w["attack_id"] == "LEG-MD5")
        .expect("expected LEG-MD5 witness");
    assert_eq!(md5_w["reexecuted_verified"], false);
    assert_eq!(md5_w["goal"], "PolicyViolation");
    assert_eq!(md5_w["access_model"], "StaticAudit");

    let e05_plain = run_oven(&["bake", e05, "--format", "plain"]);
    let e05_text = String::from_utf8_lossy(&e05_plain.stdout);
    assert!(
        e05_text.contains("HEURISTIC (static)"),
        "legacy static audit must render HEURISTIC (static):\n{e05_text}"
    );

    // 2. E05b: non-critical MD5 in AES-GCM AAD -> NOT Burnt on MD5, emits W_BROKEN_PRIMITIVE warning.
    //    (e05b also triggers infoflow / uncovered-protocol / symbolic lowering Underbaked rc=3.)
    let e05b = "benchmarks/v2/correctness_suite/cases/perturbations/e05b_md5_noncritical_aad.oven";
    let e05b_out = run_oven(&["bake", e05b, "--format", "json"]);
    assert_eq!(
        e05b_out.status.code(),
        Some(3),
        "e05b non-critical MD5 must NOT burn (expected Underbaked rc=3 from infoflow/uncovered protocol/lowering):\n{}",
        String::from_utf8_lossy(&e05b_out.stdout)
    );
    let e05b_j = parse_json(&e05b_out);
    assert_ne!(e05b_j["verdict"], "Burnt", "e05b must not burn: {e05b_j}");
    assert_eq!(e05b_j["verdict"], "Underbaked", "e05b: {e05b_j}");
    assert_eq!(e05b_j["v3_semantic_certified"], false);
    let diags = e05b_j["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diags
            .iter()
            .any(|d| d["code"] == "W_BROKEN_PRIMITIVE" && d["severity"] == "Warning"),
        "expected W_BROKEN_PRIMITIVE warning on e05b: {diags:?}"
    );
    assert!(
        !diags.iter().any(|d| d["code"] == "E_BROKEN_PRIMITIVE"),
        "non-critical MD5 must not emit E_BROKEN_PRIMITIVE: {diags:?}"
    );

    // 2b. Clean non-critical MD5 inside an AEAD protocol without threat/infoflow errors -> NoClaims (rc=0) + Warning.
    let dir_nc = temp_dir("noncrit_md5_clean");
    let _guard_nc = DirGuard(dir_nc.clone());
    let nc_path = dir_nc.join("noncrit_md5_clean.oven");
    fs::write(
        &nc_path,
        r#"level L2
import std.crypto.AES_GCM
import std.legacy.MD5

protocol CleanMD5AAD:
  parties: [Alice, Bob]
  round 1:
    Alice:
      nonce <-$ Bits(96)
      aad = MD5("clean-aad" || nonce)
      ct = AES_GCM.encrypt(k_session, nonce, aad, payload)
    Alice -> Bob: ct
"#,
    )
    .expect("write clean non-critical MD5 fixture");
    let nc_out = run_oven(&["bake", nc_path.to_str().unwrap(), "--format", "json"]);
    let nc_j = parse_json(&nc_out);
    assert_eq!(
        nc_out.status.code(),
        Some(0),
        "clean non-critical MD5 should not fail:\n{nc_j}"
    );
    assert_ne!(nc_j["verdict"], "Burnt", "{nc_j}");
    let nc_diags = nc_j["diagnostics"].as_array().expect("diagnostics");
    assert!(
        nc_diags
            .iter()
            .any(|d| d["code"] == "W_BROKEN_PRIMITIVE" && d["severity"] == "Warning"),
        "expected W_BROKEN_PRIMITIVE warning on clean fixture: {nc_diags:?}"
    );
    assert!(
        !nc_diags.iter().any(|d| d["code"] == "E_BROKEN_PRIMITIVE"),
        "clean non-critical MD5 must not emit E_BROKEN_PRIMITIVE: {nc_diags:?}"
    );

    // 3. E05b under `--strict` escalates W_BROKEN_PRIMITIVE -> E_BROKEN_PRIMITIVE (Burnt, exit 5)
    let e05b_strict = run_oven(&["bake", e05b, "--strict", "--format", "json"]);
    assert_eq!(
        e05b_strict.status.code(),
        Some(5),
        "e05b --strict must escalate to Burnt:\n{}",
        String::from_utf8_lossy(&e05b_strict.stdout)
    );
    assert_eq!(parse_json(&e05b_strict)["verdict"], "Burnt");
}

#[test]
fn l3_unbound_claim_endpoint_fails_unconditionally_without_strict_or_games() {
    let dir = temp_dir("l3_unbound");
    let _guard = DirGuard(dir.clone());
    let path = dir.join("l3_unbound_no_games.oven");
    fs::write(
        &path,
        r#"level L3
theorem unbound_l3_no_games
  assuming DDH(G)
  claim: Ghost_Real ~= Ghost_Ideal
  bound: Adv(DDH(G))
proof:
  Ghost_Real ~> Ghost_Ideal by reduce DDH(G) using Red_Ghost | loss: Adv(DDH(G))
"#,
    )
    .unwrap();

    // Non-strict `oven bake` without any `game` blocks in the file MUST STILL return Underbaked (exit 3).
    let out = run_oven(&["bake", path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "L3 unbound endpoint must unconditionally exit 3 (Underbaked):\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked");
    let diags = j["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diags.iter().any(|d| d["code"] == "E_PROVER_UNBOUND_GAME"),
        "expected E_PROVER_UNBOUND_GAME in {diags:?}"
    );
}

#[test]
fn clean_typed_scheme_without_theorem_returns_no_claims() {
    let dir = temp_dir("clean_scheme");
    let _guard = DirGuard(dir.clone());
    let path = dir.join("clean_scheme.oven");
    fs::write(
        &path,
        r#"level L3
import std.crypto.AES_GCM

scheme CleanAead: AEAD:
  fn enc(k: Bytes, n: Bytes, aad: Bytes, pt: Bytes):
    return AES_GCM.encrypt(k, n, aad, pt)
"#,
    )
    .unwrap();

    let out = run_oven(&["bake", path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "clean typed scheme without a claim should exit 0 (NoClaims):\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(
        j["verdict"], "NoClaims",
        "scheme is <Kind> alone must not imply a security claim: {j}"
    );
    let diags = j["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diags.iter().any(|d| d["code"] == "W_BAKE_NO_CLAIMS"),
        "expected W_BAKE_NO_CLAIMS in {diags:?}"
    );
    let notions = j["checked_default_notions"]
        .as_array()
        .expect("checked_default_notions");
    assert!(
        notions.is_empty(),
        "no implicit default scheme notions should be checked: {notions:?}"
    );
}
