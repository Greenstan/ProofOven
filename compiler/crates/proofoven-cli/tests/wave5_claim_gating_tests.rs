#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 4 CLI tests:
//! 1. `claim: S is N` resolves N strictly against `std.notions` / declared games
//!    (`E_PROVER_UNKNOWN_NOTION`, Underbaked) and S against declared schemes
//!    (`E_PROVER_UNBOUND_GAME`, Underbaked).
//! 2. `scheme S is <Kind>` alone does not imply a security claim: broken schemes
//!    return `NoClaims` + `W_UNCLAIMED_ATTACK_FOUND`, while round-trip correctness
//!    failures still fail with `E_SCHEME_ROUNDTRIP_FAILED`.
//! 3. Bare `protocol P:` without security headers is not a claim; an explicit
//!    `threat:` header makes the replay witness burn.
//! 4. Witness-to-notion gating: 3-round Feistel burns under `claim: F3 is SPRP`
//!    via `BRK-21-CCA` but not under `claim: F3 is PRP`.

use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .current_dir(repo_root())
        .args(args)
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

fn diag_codes(j: &Value) -> Vec<String> {
    j["diagnostics"]
        .as_array()
        .map(|ds| {
            ds.iter()
                .filter_map(|d| d["code"].as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}

fn write_temp(name: &str, content: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("oven_wave5_claim_gating_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join(name);
    fs::write(&path, content).expect("write temp fixture");
    path
}

#[test]
fn unknown_notion_is_rejected_with_e_prover_unknown_notion() {
    let out = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/not_a_notion.oven",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "unknown notion must return Underbaked (exit 3):\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked", "{j}");
    let diag = j["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .find(|d| d["code"] == "E_PROVER_UNKNOWN_NOTION")
        .unwrap_or_else(|| panic!("missing E_PROVER_UNKNOWN_NOTION in {j}"));
    assert_eq!(diag["severity"], "Error");
    assert_eq!(diag["verdict_impact"], "Underbaked");
    let msg = diag["message"].as_str().unwrap_or("");
    assert!(msg.contains("NOT_A_NOTION"), "message must name notion: {msg}");
    assert!(
        msg.contains("std.notions") && msg.contains("IND_CPA"),
        "message must explain registry/suggestions: {msg}"
    );
    assert!(
        !diag_codes(&j).contains(&"E_CA_ATTACK_VERIFIED".to_string()),
        "unknown notion must fail before burning an attack: {j}"
    );
}

#[test]
fn mistyped_notion_suggests_close_match() {
    let path = write_temp(
        "mistyped_notion.oven",
        r#"level L1

scheme S is SymEnc:
  fn encrypt(pt: Byte[16], k: Byte[16]) -> Byte[16]:
    return [ pt[i] xor k[i] | i in 0..16 ]
  fn decrypt(ct: Byte[16], k: Byte[16]) -> Byte[16]:
    return [ ct[i] xor k[i] | i in 0..16 ]

theorem s_cpa
  claim: S is IND_CP
proof:
  by admit("stub")
"#,
    );
    let out = run_oven(&["bake", path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(out.status.code(), Some(3));
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked");
    let msg = j["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .find(|d| d["code"] == "E_PROVER_UNKNOWN_NOTION")
        .and_then(|d| d["message"].as_str())
        .unwrap_or_else(|| panic!("missing E_PROVER_UNKNOWN_NOTION: {j}"));
    assert!(msg.contains("IND_CP"), "{msg}");
    assert!(
        msg.contains("IND_CPA") && msg.to_ascii_lowercase().contains("did you mean"),
        "typo must suggest IND_CPA: {msg}"
    );
}

#[test]
fn unknown_scheme_is_rejected_with_existing_unbound_game_error() {
    let out = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/unknown_scheme.oven",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(3));
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Underbaked", "{j}");
    let msg = j["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .find(|d| d["code"] == "E_PROVER_UNBOUND_GAME")
        .and_then(|d| d["message"].as_str())
        .unwrap_or_else(|| panic!("missing E_PROVER_UNBOUND_GAME: {j}"));
    assert!(msg.contains("GhostScheme"), "{msg}");
}

#[test]
fn ind_cpa_claim_on_broken_shift_burns() {
    let out = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/broken_shift_ind_cpa.oven",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(5),
        "explicit IND_CPA claim on broken shift must burn:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Burnt", "{j}");
    let witnesses = j["report"]["witnesses"].as_array().expect("witnesses");
    assert!(
        witnesses
            .iter()
            .any(|w| w["attack_id"] == "BRK-19" && w["reexecuted_verified"] == true),
        "expected BRK-19 witness: {witnesses:?}"
    );
}

#[test]
fn scheme_kind_alone_returns_no_claims_with_unclaimed_warning() {
    let out = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/broken_shift_symenc_only.oven",
        "--format",
        "json",
    ]);
    assert_eq!(out.status.code(), Some(0));
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "NoClaims", "{j}");
    let diags = j["diagnostics"].as_array().expect("diagnostics");
    assert!(diags.iter().any(|d| d["code"] == "W_BAKE_NO_CLAIMS"));
    let warn = diags
        .iter()
        .find(|d| d["code"] == "W_UNCLAIMED_ATTACK_FOUND")
        .unwrap_or_else(|| panic!("missing W_UNCLAIMED_ATTACK_FOUND: {j}"));
    let msg = warn["message"].as_str().unwrap_or("");
    assert!(msg.contains("BRK-19"), "{msg}");
    assert!(msg.contains("oven attack"), "warning must point to oven attack: {msg}");
}

#[test]
fn bare_protocol_is_no_claims_and_threat_header_burns() {
    let bare = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/bare_protocol_replay.oven",
        "--format",
        "json",
    ]);
    assert_eq!(bare.status.code(), Some(0));
    let bj = parse_json(&bare);
    assert_eq!(bj["verdict"], "NoClaims", "{bj}");
    let bwarn = bj["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .find(|d| d["code"] == "W_UNCLAIMED_ATTACK_FOUND")
        .and_then(|d| d["message"].as_str())
        .unwrap_or_else(|| panic!("missing W_UNCLAIMED_ATTACK_FOUND: {bj}"));
    assert!(bwarn.contains("PROTO-REPLAY"), "{bwarn}");
    assert!(bwarn.contains("oven attack"), "{bwarn}");

    let threat = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/threat_protocol_replay.oven",
        "--format",
        "json",
    ]);
    // Spec 16 D5: a static replay heuristic is a warning (W_HEURISTIC_FINDING), never BURNT.
    // Under R2-UX-02, an uncovered `threat` protocol with 0 proved theorems fails closed as Underbaked (rc=3).
    assert_eq!(threat.status.code(), Some(3));
    let tj = parse_json(&threat);
    assert_eq!(tj["verdict"], "Underbaked", "{tj}");
    assert_ne!(tj["verdict"], "Burnt", "{tj}");
    assert!(diag_codes(&tj).contains(&"W_HEURISTIC_FINDING".to_string()));
    assert!(diag_codes(&tj).contains(&"E_PROVER_EMPTY_PROOF".to_string()));
}

#[test]
fn feistel3_sprp_burns_via_cca_witness_while_prp_does_not() {
    let sprp = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/feistel3_sprp.oven",
        "--format",
        "json",
    ]);
    assert_eq!(
        sprp.status.code(),
        Some(5),
        "F3 SPRP must burn via BRK-21-CCA:\n{}",
        String::from_utf8_lossy(&sprp.stdout)
    );
    let sj = parse_json(&sprp);
    assert_eq!(sj["verdict"], "Burnt", "{sj}");
    let witnesses = sj["report"]["witnesses"].as_array().expect("witnesses");
    assert!(
        witnesses
            .iter()
            .any(|w| w["attack_id"] == "BRK-21-CCA" && w["reexecuted_verified"] == true),
        "expected verified BRK-21-CCA witness: {witnesses:?}"
    );

    let prp = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/feistel3_prp.oven",
        "--format",
        "json",
    ]);
    assert_ne!(prp.status.code(), Some(5), "F3 PRP must not burn");
    let pj = parse_json(&prp);
    assert_ne!(pj["verdict"], "Burnt", "F3 PRP must not burn: {pj}");
    let diags = pj["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diags.iter().any(|d| {
            d["code"] == "W_ATTACK_OUTSIDE_THREAT_MODEL"
                && d["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("BRK-21-CCA"))
        }),
        "BRK-21-CCA must be reported outside the PRP threat model: {diags:?}"
    );
}

#[test]
fn roundtrip_failure_still_burns_without_security_claim() {
    let out = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/correct_scheme_broken_roundtrip.oven",
        "--format",
        "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(5),
        "broken round-trip contract must still burn:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "Burnt", "{j}");
    assert!(
        diag_codes(&j).contains(&"E_SCHEME_ROUNDTRIP_FAILED".to_string()),
        "expected E_SCHEME_ROUNDTRIP_FAILED: {j}"
    );
    let witnesses = j["report"]["witnesses"].as_array().expect("witnesses");
    assert!(witnesses
        .iter()
        .any(|w| w["attack_id"] == "E_SCHEME_ROUNDTRIP_FAILED"));
}

#[test]
fn declared_game_notion_is_accepted_by_strict_resolution() {
    let path = write_temp(
        "declared_game_notion.oven",
        r#"level L1

module DeclaredGameNotion:
  game MyNotion(S: SymEnc, A: adversary):
    return true

  scheme X is SymEnc:
    fn encrypt(pt: Byte[16], k: Byte[16]) -> Byte[16]:
      return AES128.encrypt(key = k, pt = pt)
    fn decrypt(ct: Byte[16], k: Byte[16]) -> Byte[16]:
      return AES128.decrypt(key = k, ct = ct)

  theorem x_my_notion
    claim: X is MyNotion
  proof:
    by admit("stub")
"#,
    );
    let out = run_oven(&["bake", path.to_str().unwrap(), "--format", "json"]);
    let j = parse_json(&out);
    assert!(
        !diag_codes(&j).contains(&"E_PROVER_UNKNOWN_NOTION".to_string()),
        "declared game notion must resolve: {j}"
    );
    assert_ne!(j["verdict"], "Burnt", "declared game notion claim must not burn: {j}");
}

#[test]
fn scheme_kind_is_not_extracted_as_security_claim_in_json() {
    let out = run_oven(&[
        "bake",
        "tests/phase11_wave5/claims/broken_shift_symenc_only.oven",
        "--format",
        "json",
    ]);
    let j = parse_json(&out);
    assert_eq!(j["verdict"], "NoClaims");
    assert_eq!(j["checked_default_notions"], serde_json::json!([]));
    assert_eq!(
        j["uncertified_reason"],
        "no security claims (no theorem/lemma claim, protocol with security headers, or zk_tx contract) found to bake"
    );
}
