//! Canonical `ProofCertificateV2` schema (Phase 10 — EasyCrypt-Grade Kernel Soundness),
//! BLAKE3 digest sealing, and pure-Rust L3 V2 certificate verifier.

use crate::cert::{
    check_certificate, is_valid_blake3_hex, map_rat_err, prescan_strict_json, AttachedLratProof,
    CertCheckResult, CheckLimits, ProofCertificateV1, RejectReason, RigorLevel,
    ALLOWED_LEAN_AXIOMS,
};
use crate::game_ir::{validate_game_limits, GameIr};
use crate::hop_v2::{validate_hop_v2_with_games, HopProofV2};
use crate::lrat::check_lrat_with_limits;
use crate::rat::RatBound;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Canonical Phase 10 ProofOven L3 proof certificate (`ProofCertificateV2`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV2 {
    pub schema_version: u32,
    pub rigor_level: RigorLevel,
    pub protocol_name: String,
    pub theorem_name: String,
    pub typed_ir_blake3: String,
    pub proof_pure_digest: String,
    pub claim_start: String,
    pub claim_end: String,
    #[serde(default, deserialize_with = "crate::rat::deserialize_no_dup_btreemap")]
    pub games: BTreeMap<String, GameIr>,
    #[serde(default)]
    pub declared_assumptions: Vec<String>,
    pub claimed_bound: RatBound,
    #[serde(default)]
    pub hops: Vec<HopProofV2>,
    #[serde(default)]
    pub axioms: Vec<String>,
    #[serde(default)]
    pub lrat_proofs: Vec<AttachedLratProof>,
}

#[derive(Serialize)]
struct PureDigestV2Payload<'a> {
    schema_version: u32,
    rigor_level: RigorLevel,
    protocol_name: &'a str,
    theorem_name: &'a str,
    typed_ir_blake3: &'a str,
    claim_start: &'a str,
    claim_end: &'a str,
    games: &'a BTreeMap<String, GameIr>,
    declared_assumptions: &'a [String],
    claimed_bound: &'a RatBound,
    hops: &'a [HopProofV2],
    axioms: &'a [String],
    lrat_proofs: &'a [AttachedLratProof],
}

impl ProofCertificateV2 {
    /// Compute the deterministic BLAKE3 hex digest over the pure proof payload
    /// (all semantic certificate fields excluding `proof_pure_digest` itself).
    pub fn compute_pure_digest(&self) -> String {
        let payload = PureDigestV2Payload {
            schema_version: self.schema_version,
            rigor_level: self.rigor_level,
            protocol_name: &self.protocol_name,
            theorem_name: &self.theorem_name,
            typed_ir_blake3: &self.typed_ir_blake3,
            claim_start: &self.claim_start,
            claim_end: &self.claim_end,
            games: &self.games,
            declared_assumptions: &self.declared_assumptions,
            claimed_bound: &self.claimed_bound,
            hops: &self.hops,
            axioms: &self.axioms,
            lrat_proofs: &self.lrat_proofs,
        };
        let bytes = serde_json::to_vec(&payload).unwrap_or_default();
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"ProofOven.ProofCertificateV2.PureDigest:");
        hasher.update(&bytes);
        hasher.finalize().to_hex().to_string()
    }

    /// Populate `proof_pure_digest` with the canonical digest of this V2 certificate.
    pub fn seal_pure_digest(&mut self) {
        self.proof_pure_digest = self.compute_pure_digest();
    }
}

fn receipt_from_pure_digest(pure_digest: &str, claimed_pure_digest: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV2.Receipt:");
    hasher.update(pure_digest.as_bytes());
    hasher.update(b":");
    hasher.update(claimed_pure_digest.as_bytes());
    hasher.finalize().to_hex().to_string()
}

/// Compute a deterministic BLAKE3 receipt hash for a `ProofCertificateV2`.
pub fn compute_cert_v2_blake3(cert: &ProofCertificateV2) -> String {
    let pure_digest = cert.compute_pure_digest();
    receipt_from_pure_digest(&pure_digest, &cert.proof_pure_digest)
}

/// Verify a `ProofCertificateV2` under deterministic `CheckLimits`.
pub fn check_certificate_v2(cert: &ProofCertificateV2, limits: &CheckLimits) -> CertCheckResult {
    let computed_pure = cert.compute_pure_digest();
    let receipt = receipt_from_pure_digest(&computed_pure, &cert.proof_pure_digest);

    // 1. Schema version & rigor level
    if cert.schema_version != 2 {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::InvalidSchemaVersion {
                found: cert.schema_version,
                expected: 2,
            },
        );
    }
    if cert.rigor_level != RigorLevel::L3 {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::UnsupportedRigorLevel {
                found: cert.rigor_level,
            },
        );
    }

    // 2. Non-empty metadata & endpoints
    for (field, val) in [
        ("protocol_name", cert.protocol_name.as_str()),
        ("theorem_name", cert.theorem_name.as_str()),
        ("claim_start", cert.claim_start.as_str()),
        ("claim_end", cert.claim_end.as_str()),
    ] {
        if val.trim().is_empty() {
            return CertCheckResult::reject(
                receipt,
                0,
                0,
                RejectReason::EmptyCertificateField {
                    field: field.to_string(),
                },
            );
        }
    }

    // 3. Resource limits on hops, game table, and claimed bound
    if cert.hops.len() > limits.max_hops {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::ResourceLimitExceeded {
                resource: "max_hops".to_string(),
                actual: cert.hops.len() as u64,
                limit: limits.max_hops as u64,
            },
        );
    }
    if cert.games.len() > limits.max_expr_nodes {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::ResourceLimitExceeded {
                resource: "max_games".to_string(),
                actual: cert.games.len() as u64,
                limit: limits.max_expr_nodes as u64,
            },
        );
    }
    if let Err(err) = cert.claimed_bound.check_bits(limits.max_rat_bits) {
        return CertCheckResult::reject(receipt, 0, 0, map_rat_err(err));
    }

    // 4. Typed IR BLAKE3 digest & pure proof digest consistency
    if !is_valid_blake3_hex(&cert.typed_ir_blake3) {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::InvalidTypedIrDigest {
                digest: cert.typed_ir_blake3.clone(),
            },
        );
    }
    if !is_valid_blake3_hex(&cert.proof_pure_digest) || cert.proof_pure_digest != computed_pure {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::ProofPureDigestMismatch {
                claimed: cert.proof_pure_digest.clone(),
                computed: computed_pure,
            },
        );
    }

    // 5. Certificate-level Lean axiom cone check
    for ax in &cert.axioms {
        if !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()) {
            return CertCheckResult::reject(
                receipt,
                0,
                0,
                RejectReason::ForbiddenAxiom { axiom: ax.clone() },
            );
        }
    }

    // 6. Validate all games in the `games` table & verify claim endpoints exist
    for (game_name, game_ir) in &cert.games {
        if let Err(detail) = validate_game_limits(game_ir, limits) {
            return CertCheckResult::reject(
                receipt,
                0,
                0,
                RejectReason::InvalidGameIr {
                    game_name: game_name.clone(),
                    detail,
                },
            );
        }
    }
    if !cert.games.contains_key(&cert.claim_start) {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::MissingGameIr {
                game_name: cert.claim_start.clone(),
            },
        );
    }
    if !cert.games.contains_key(&cert.claim_end) {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::MissingGameIr {
                game_name: cert.claim_end.clone(),
            },
        );
    }

    // 7. Contiguous hop chain check
    if cert.hops.is_empty() {
        if cert.claim_start != cert.claim_end {
            return CertCheckResult::reject(
                receipt,
                0,
                0,
                RejectReason::EmptyChainEndpointMismatch {
                    claim_start: cert.claim_start.clone(),
                    claim_end: cert.claim_end.clone(),
                },
            );
        }
    } else {
        if cert.hops[0].from_game != cert.claim_start {
            return CertCheckResult::reject(
                receipt,
                0,
                0,
                RejectReason::HopDiscontinuity {
                    hop_index: 0,
                    expected: cert.claim_start.clone(),
                    found: cert.hops[0].from_game.clone(),
                },
            );
        }
        for i in 0..cert.hops.len() - 1 {
            if cert.hops[i].to_game != cert.hops[i + 1].from_game {
                return CertCheckResult::reject(
                    receipt,
                    i + 1,
                    0,
                    RejectReason::HopDiscontinuity {
                        hop_index: i + 1,
                        expected: cert.hops[i].to_game.clone(),
                        found: cert.hops[i + 1].from_game.clone(),
                    },
                );
            }
        }
        let last_idx = cert.hops.len() - 1;
        if cert.hops[last_idx].to_game != cert.claim_end {
            return CertCheckResult::reject(
                receipt,
                cert.hops.len(),
                0,
                RejectReason::HopDiscontinuity {
                    hop_index: last_idx,
                    expected: cert.claim_end.clone(),
                    found: cert.hops[last_idx].to_game.clone(),
                },
            );
        }
    }

    // 8. Per-hop structural GameIr evidence verification
    let declared_assumptions: BTreeSet<&str> = cert
        .declared_assumptions
        .iter()
        .map(String::as_str)
        .collect();

    for (idx, hop) in cert.hops.iter().enumerate() {
        if let Err(err) = hop.loss.check_bits(limits.max_rat_bits) {
            return CertCheckResult::reject(receipt, idx, 0, map_rat_err(err));
        }
        let Some(g_from) = cert.games.get(&hop.from_game) else {
            return CertCheckResult::reject(
                receipt,
                idx,
                0,
                RejectReason::MissingGameIr {
                    game_name: hop.from_game.clone(),
                },
            );
        };
        let Some(g_to) = cert.games.get(&hop.to_game) else {
            return CertCheckResult::reject(
                receipt,
                idx,
                0,
                RejectReason::MissingGameIr {
                    game_name: hop.to_game.clone(),
                },
            );
        };
        if let Err(reason) = validate_hop_v2_with_games(
            idx,
            g_from,
            g_to,
            &hop.loss,
            &hop.evidence,
            &cert.games,
            &declared_assumptions,
            limits,
            0,
        ) {
            return CertCheckResult::reject(receipt, idx, 0, reason);
        }
    }

    // 9. Exact accumulated hop loss <= claimed_bound
    let total_loss = match RatBound::sum_bounds(
        cert.hops.iter().map(|h| &h.loss),
        limits.max_rat_bits,
    ) {
        Ok(sum) => sum,
        Err(err) => {
            return CertCheckResult::reject(receipt, cert.hops.len(), 0, map_rat_err(err));
        }
    };

    if !cert.claimed_bound.dominates(&total_loss) {
        return CertCheckResult::reject(
            receipt,
            cert.hops.len(),
            0,
            RejectReason::ClaimedBoundViolated {
                detail: "accumulated V2 hop losses exceed claimed_bound".to_string(),
            },
        );
    }

    // 10. Attached LRAT UNSAT proofs
    for (idx, lrat) in cert.lrat_proofs.iter().enumerate() {
        if let Err(err) = check_lrat_with_limits(&lrat.cnf, &lrat.steps, limits.max_lrat_clauses) {
            return CertCheckResult::reject(
                receipt,
                cert.hops.len(),
                idx,
                RejectReason::LratInvalid {
                    detail: format!("attached LRAT proof `{}` failed: {err}", lrat.name),
                },
            );
        }
    }

    CertCheckResult::accept(receipt, cert.hops.len(), cert.lrat_proofs.len())
}

/// Deserialize and verify a `ProofCertificateV2` JSON payload under default `CheckLimits`.
///
/// Note: Any `LeanWitnessV2` hop with `live_verified: false` is rejected here; under
/// `--certify-both`, untrusted callers cannot forge `live_verified: true` because live
/// Lean 4 elaborates `theorem_name` and runs `CollectAxioms` directly.
pub fn check_certificate_v2_json(json: &str) -> CertCheckResult {
    check_certificate_v2_json_with_limits(json, &CheckLimits::default())
}

/// Deserialize and verify a `ProofCertificateV2` JSON payload under explicit `CheckLimits`.
pub fn check_certificate_v2_json_with_limits(json: &str, limits: &CheckLimits) -> CertCheckResult {
    let raw_hash = {
        let mut h = blake3::Hasher::new();
        h.update(b"ProofOven.ProofCertificateV2.RawJson:");
        h.update(json.as_bytes());
        h.finalize().to_hex().to_string()
    };

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResult::reject(raw_hash, 0, 0, reason);
    }

    match serde_json::from_str::<ProofCertificateV2>(json) {
        Ok(cert) => check_certificate_v2(&cert, limits),
        Err(err) => CertCheckResult::reject(
            raw_hash,
            0,
            0,
            RejectReason::MalformedJson {
                detail: err.to_string(),
            },
        ),
    }
}

/// Inspect `"schema_version"` after strict RFC 8259 JSON pre-scanning and automatically
/// dispatch to `ProofCertificateV1` (`schema_version == 1`) or `ProofCertificateV2`
/// (`schema_version == 2`), rejecting any unknown version.
pub fn check_certificate_json_auto(json: &str, limits: &CheckLimits) -> CertCheckResult {
    let raw_hash = {
        let mut h = blake3::Hasher::new();
        h.update(b"ProofOven.ProofCertificateAuto.RawJson:");
        h.update(json.as_bytes());
        h.finalize().to_hex().to_string()
    };

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResult::reject(raw_hash, 0, 0, reason);
    }

    let val = match serde_json::from_str::<serde_json::Value>(json) {
        Ok(v) => v,
        Err(err) => {
            return CertCheckResult::reject(
                raw_hash,
                0,
                0,
                RejectReason::MalformedJson {
                    detail: err.to_string(),
                },
            );
        }
    };

    let Some(version_u64) = val
        .as_object()
        .and_then(|obj| obj.get("schema_version"))
        .and_then(|v| v.as_u64())
    else {
        return CertCheckResult::reject(
            raw_hash,
            0,
            0,
            RejectReason::MalformedJson {
                detail: "missing or non-integer top-level `schema_version`".to_string(),
            },
        );
    };

    let Ok(version) = u32::try_from(version_u64) else {
        return CertCheckResult::reject(
            raw_hash,
            0,
            0,
            RejectReason::InvalidSchemaVersion {
                found: u32::MAX,
                expected: 2,
            },
        );
    };

    match version {
        1 => match serde_json::from_str::<ProofCertificateV1>(json) {
            Ok(cert) => check_certificate(&cert, limits),
            Err(err) => CertCheckResult::reject(
                raw_hash,
                0,
                0,
                RejectReason::MalformedJson {
                    detail: err.to_string(),
                },
            ),
        },
        2 => match serde_json::from_str::<ProofCertificateV2>(json) {
            Ok(cert) => check_certificate_v2(&cert, limits),
            Err(err) => CertCheckResult::reject(
                raw_hash,
                0,
                0,
                RejectReason::MalformedJson {
                    detail: err.to_string(),
                },
            ),
        },
        other => CertCheckResult::reject(
            raw_hash,
            0,
            0,
            RejectReason::InvalidSchemaVersion {
                found: other,
                expected: 2,
            },
        ),
    }
}
