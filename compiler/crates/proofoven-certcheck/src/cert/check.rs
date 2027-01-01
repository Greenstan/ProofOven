use super::digest::{compute_cert_blake3, is_valid_blake3_hex};
use super::json::prescan_strict_json;
use super::types::{
    CertCheckResult, CheckLimits, ProofCertificateV1, RejectReason, RigorLevel,
    VerifiedSourceBinding, ALLOWED_LEAN_AXIOMS,
};
use crate::hop::{validate_hop_evidence, HopEvidence};
use crate::lrat::check_lrat_with_limits;
use crate::rat::{RatBound, RatError};
use std::collections::BTreeSet;

fn hop_evidence_has_reduction(ev: &HopEvidence) -> bool {
    match ev {
        HopEvidence::Reduction(_) => true,
        HopEvidence::HybridLift { inner, .. } => hop_evidence_has_reduction(inner),
        HopEvidence::CaseSplit { branches } => branches.iter().any(hop_evidence_has_reduction),
        HopEvidence::CryptoExprEquiv { .. }
        | HopEvidence::LegacyRewriteEquiv { .. }
        | HopEvidence::BadEvent(_)
        | HopEvidence::Statistical(_)
        | HopEvidence::QromO2h(_)
        | HopEvidence::HCoeff(_)
        | HopEvidence::Indiff(_)
        | HopEvidence::Agm(_)
        | HopEvidence::LeanWitness(_)
        | HopEvidence::LratUnsat { .. }
        | HopEvidence::Admit { .. } => false,
    }
}

/// Return `true` if any hop in a V1 certificate carries `HopEvidence::Reduction`
/// (directly or nested inside `HybridLift` / `CaseSplit`).
/// Unbound V1 `Reduction` certificates cannot be accepted standalone without
/// `--source <file.oven>` binding.
pub fn has_v1_reduction_hop(cert: &ProofCertificateV1) -> bool {
    cert.hops
        .iter()
        .any(|h| hop_evidence_has_reduction(&h.evidence))
}

pub(crate) fn map_rat_err(err: RatError) -> RejectReason {
    match err {
        RatError::ZeroDenominator => RejectReason::InvalidRational {
            detail: err.to_string(),
        },
        RatError::BitWidthExceeded {
            actual_bits,
            max_bits,
        } => RejectReason::ResourceLimitExceeded {
            resource: "max_rat_bits".to_string(),
            actual: actual_bits,
            limit: max_bits,
        },
    }
}

/// Verify a `ProofCertificateV1` under deterministic `CheckLimits`.
/// Unbound V1 `Reduction` hops are unconditionally rejected.
pub fn check_certificate(cert: &ProofCertificateV1, limits: &CheckLimits) -> CertCheckResult {
    check_certificate_inner(cert, limits, None)
}

/// Verify a `ProofCertificateV1` under deterministic `CheckLimits` with a
/// caller-attested [`VerifiedSourceBinding`] capability token.
pub fn check_certificate_with_source_binding(
    cert: &ProofCertificateV1,
    limits: &CheckLimits,
    binding: &VerifiedSourceBinding,
) -> CertCheckResult {
    check_certificate_inner(cert, limits, Some(binding))
}

fn check_certificate_inner(
    cert: &ProofCertificateV1,
    limits: &CheckLimits,
    binding: Option<&VerifiedSourceBinding>,
) -> CertCheckResult {
    let receipt = compute_cert_blake3(cert);

    // 1. Schema version & rigor level
    if cert.schema_version != 1 {
        return CertCheckResult::reject(
            receipt,
            0,
            0,
            RejectReason::InvalidSchemaVersion {
                found: cert.schema_version,
                expected: 1,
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

    // 3. Hop count & claimed bound resource limits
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
    if let Err(err) = cert.claimed_bound.check_bits(limits.max_rat_bits) {
        return CertCheckResult::reject(receipt, 0, 0, map_rat_err(err));
    }

    // 4. Typed IR BLAKE3 digest (64 lowercase hex chars) & pure proof digest consistency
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
    let computed_pure = cert.compute_pure_digest();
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

    // 6. Contiguous hop chain check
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

    // 7. Per-hop evidence & bit-width verification
    let declared_assumptions: BTreeSet<&str> = cert
        .declared_assumptions
        .iter()
        .map(String::as_str)
        .collect();

    for (idx, hop) in cert.hops.iter().enumerate() {
        if let Err(err) = hop.loss.check_bits(limits.max_rat_bits) {
            return CertCheckResult::reject(receipt, idx, 0, map_rat_err(err));
        }
        if let Err(reason) = validate_hop_evidence(
            idx,
            &hop.loss,
            &hop.evidence,
            &declared_assumptions,
            limits,
            0,
        ) {
            return CertCheckResult::reject(receipt, idx, 0, reason);
        }
    }

    // 8. Exact accumulated hop loss <= claimed_bound
    let total_loss = match RatBound::sum_bounds(cert.hops.iter().map(|h| &h.loss), limits.max_rat_bits)
    {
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
                detail: "accumulated hop losses exceed claimed_bound".to_string(),
            },
        );
    }

    // 9. Attached LRAT UNSAT proofs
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

    // 10. Refuse standalone V1 `Reduction` hops unless the caller holds a `VerifiedSourceBinding`
    // whose attested digest matches `cert.typed_ir_blake3` (`Kimi:RT-2-1` / `FAM-43`).
    // Checked after evidence/bound/LRAT verification so malformed or opaque reduction forgeries
    // continue reporting their specific structural error code.
    if has_v1_reduction_hop(cert) {
        let binding_matches = binding
            .is_some_and(|b| b.source_digest_blake3().eq_ignore_ascii_case(&cert.typed_ir_blake3));
        if !binding_matches {
            let detail = match binding {
                None => "V1 Reduction hops require `--source <file.oven>` binding and cannot be accepted standalone".to_string(),
                Some(_) => "V1 Reduction hop `typed_ir_blake3` does not match the attested VerifiedSourceBinding digest".to_string(),
            };
            return CertCheckResult::reject(
                receipt,
                cert.hops.len(),
                cert.lrat_proofs.len(),
                RejectReason::UnboundV1Reduction { detail },
            );
        }
    }

    CertCheckResult::accept(receipt, cert.hops.len(), cert.lrat_proofs.len())
}

/// Deserialize and verify a `ProofCertificateV1` JSON payload under default `CheckLimits`,
/// refusing standalone unbound V1 `Reduction` hops (`E_CERT_SOURCE_MISMATCH`).
pub fn check_certificate_json(json: &str) -> CertCheckResult {
    check_certificate_json_with_limits(json, &CheckLimits::default())
}

/// Deserialize and verify a `ProofCertificateV1` JSON payload under explicit `CheckLimits`,
/// refusing standalone unbound V1 `Reduction` hops (`E_CERT_SOURCE_MISMATCH`).
pub fn check_certificate_json_with_limits(json: &str, limits: &CheckLimits) -> CertCheckResult {
    check_certificate_json_inner(json, limits, None)
}

/// Deserialize and verify a `ProofCertificateV1` JSON payload under explicit `CheckLimits`
/// with a caller-attested [`VerifiedSourceBinding`] capability token.
pub fn check_certificate_json_with_source_binding(
    json: &str,
    limits: &CheckLimits,
    binding: &VerifiedSourceBinding,
) -> CertCheckResult {
    check_certificate_json_inner(json, limits, Some(binding))
}

fn check_certificate_json_inner(
    json: &str,
    limits: &CheckLimits,
    binding: Option<&VerifiedSourceBinding>,
) -> CertCheckResult {
    let raw_hash = {
        let mut h = blake3::Hasher::new();
        h.update(b"ProofOven.ProofCertificateV1.RawJson:");
        h.update(json.as_bytes());
        h.finalize().to_hex().to_string()
    };

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResult::reject(raw_hash, 0, 0, reason);
    }

    match serde_json::from_str::<ProofCertificateV1>(json) {
        Ok(cert) => check_certificate_inner(&cert, limits, binding),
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
