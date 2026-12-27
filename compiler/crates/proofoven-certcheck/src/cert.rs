//! Canonical `ProofCertificateV1` schema, deterministic resource limits (`CheckLimits`),
//! structured `RejectReason` diagnostics, and pure-Rust L3 certificate verifier.

use crate::hop::{validate_hop_evidence, HopProof};
use crate::lrat::{check_lrat_with_limits, CnfFormula, LratStep};
use crate::rat::{RatBound, RatError};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

/// The ONLY Lean 4 foundational axioms permitted in L3 certificates.
pub const ALLOWED_LEAN_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Deterministic resource limits protecting against OOM, stack overflow, and CPU DoS
/// on untrusted certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckLimits {
    pub max_hops: usize,
    pub max_expr_depth: usize,
    pub max_expr_nodes: usize,
    pub max_rat_bits: u64,
    pub max_lrat_clauses: usize,
}

impl Default for CheckLimits {
    fn default() -> Self {
        Self {
            max_hops: 1024,
            max_expr_depth: 128,
            max_expr_nodes: 16_384,
            max_rat_bits: 4096,
            max_lrat_clauses: 65_536,
        }
    }
}

/// ProofOven rigor level matching `ProofOven.Kernel.RigorLevel`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum RigorLevel {
    L0,
    L1,
    L2,
    L3,
}

/// Optional standalone LRAT UNSAT proof attached to a certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AttachedLratProof {
    pub name: String,
    pub cnf: CnfFormula,
    pub steps: Vec<LratStep>,
}

/// Canonical ProofOven L3 proof certificate (`ProofCertificateV1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofCertificateV1 {
    pub schema_version: u32,
    pub rigor_level: RigorLevel,
    pub protocol_name: String,
    pub theorem_name: String,
    pub typed_ir_blake3: String,
    pub proof_pure_digest: String,
    pub claim_start: String,
    pub claim_end: String,
    #[serde(default)]
    pub declared_assumptions: Vec<String>,
    pub claimed_bound: RatBound,
    #[serde(default)]
    pub hops: Vec<HopProof>,
    #[serde(default)]
    pub axioms: Vec<String>,
    #[serde(default)]
    pub lrat_proofs: Vec<AttachedLratProof>,
}

#[derive(Serialize)]
struct PureDigestPayload<'a> {
    schema_version: u32,
    rigor_level: RigorLevel,
    protocol_name: &'a str,
    theorem_name: &'a str,
    typed_ir_blake3: &'a str,
    claim_start: &'a str,
    claim_end: &'a str,
    declared_assumptions: &'a [String],
    claimed_bound: &'a RatBound,
    hops: &'a [HopProof],
    axioms: &'a [String],
    lrat_proofs: &'a [AttachedLratProof],
}

impl ProofCertificateV1 {
    /// Compute the deterministic BLAKE3 hex digest over the pure proof payload
    /// (all semantic certificate fields excluding `proof_pure_digest` itself).
    pub fn compute_pure_digest(&self) -> String {
        let payload = PureDigestPayload {
            schema_version: self.schema_version,
            rigor_level: self.rigor_level,
            protocol_name: &self.protocol_name,
            theorem_name: &self.theorem_name,
            typed_ir_blake3: &self.typed_ir_blake3,
            claim_start: &self.claim_start,
            claim_end: &self.claim_end,
            declared_assumptions: &self.declared_assumptions,
            claimed_bound: &self.claimed_bound,
            hops: &self.hops,
            axioms: &self.axioms,
            lrat_proofs: &self.lrat_proofs,
        };
        let bytes = serde_json::to_vec(&payload).unwrap_or_default();
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"ProofOven.ProofCertificateV1.PureDigest:");
        hasher.update(&bytes);
        hasher.finalize().to_hex().to_string()
    }

    /// Populate `proof_pure_digest` with the canonical digest of this certificate.
    pub fn seal_pure_digest(&mut self) {
        self.proof_pure_digest = self.compute_pure_digest();
    }
}

/// Compute a deterministic BLAKE3 receipt hash for a `ProofCertificateV1`.
pub fn compute_cert_blake3(cert: &ProofCertificateV1) -> String {
    let bytes = serde_json::to_vec(cert).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV1.Receipt:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

/// Structured machine-readable rejection reason returned by `check_certificate`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "code", rename_all = "snake_case")]
pub enum RejectReason {
    MalformedJson {
        detail: String,
    },
    InvalidSchemaVersion {
        found: u32,
        expected: u32,
    },
    UnsupportedRigorLevel {
        found: RigorLevel,
    },
    EmptyCertificateField {
        field: String,
    },
    InvalidTypedIrDigest {
        digest: String,
    },
    ProofPureDigestMismatch {
        claimed: String,
        computed: String,
    },
    ForbiddenAxiom {
        axiom: String,
    },
    AdmitForbiddenAtL3 {
        hop_index: usize,
        reason: String,
    },
    LegacyRewriteForbiddenAtL3 {
        hop_index: usize,
    },
    UnknownRewriteRule {
        hop_index: usize,
        rule_id: String,
    },
    InvalidCryptoExprRewrite {
        hop_index: usize,
        step_index: Option<usize>,
        detail: String,
    },
    EmptyChainEndpointMismatch {
        claim_start: String,
        claim_end: String,
    },
    HopDiscontinuity {
        hop_index: usize,
        expected: String,
        found: String,
    },
    ClaimedBoundViolated {
        detail: String,
    },
    HopLossExceedsClaim {
        hop_index: usize,
        detail: String,
    },
    UndeclaredAssumption {
        hop_index: usize,
        assumption_name: String,
    },
    InvalidReductionEvidence {
        hop_index: usize,
        detail: String,
    },
    ZeroAdvantageFactor {
        hop_index: usize,
    },
    EmptyBadFlag {
        hop_index: usize,
    },
    BadEventNotIdenticalOutside {
        hop_index: usize,
    },
    InvalidStatisticalEvidence {
        hop_index: usize,
        detail: String,
    },
    InvalidQromO2h {
        hop_index: usize,
        detail: String,
    },
    InvalidHCoeff {
        hop_index: usize,
        detail: String,
    },
    VacuousHCoeffBound {
        hop_index: usize,
    },
    InvalidIndiff {
        hop_index: usize,
        detail: String,
    },
    IndiffSimulatorNotIsolated {
        hop_index: usize,
    },
    IndiffUnchoppedMerkleDamgard {
        hop_index: usize,
        construction: String,
    },
    InvalidAgm {
        hop_index: usize,
        detail: String,
    },
    AgmQuantumThreatWithoutPqHybrid {
        hop_index: usize,
    },
    InvalidLeanWitness {
        hop_index: usize,
        detail: String,
    },
    InvalidHybridLift {
        hop_index: usize,
        detail: String,
    },
    InvalidCaseSplit {
        hop_index: usize,
        detail: String,
    },
    InvalidRational {
        detail: String,
    },
    LratInvalid {
        detail: String,
    },
    ResourceLimitExceeded {
        resource: String,
        actual: u64,
        limit: u64,
    },
}

impl RejectReason {
    /// Machine-readable ProofOven diagnostic code for CLI/WASM/CI consumers.
    pub fn diagnostic_code(&self) -> &'static str {
        match self {
            RejectReason::MalformedJson { .. } => "E_CERT_MALFORMED_JSON",
            RejectReason::InvalidSchemaVersion { .. } => "E_CERT_SCHEMA_VERSION",
            RejectReason::UnsupportedRigorLevel { .. } => "E_CERT_RIGOR_LEVEL",
            RejectReason::EmptyCertificateField { .. } => "E_CERT_EMPTY_FIELD",
            RejectReason::InvalidTypedIrDigest { .. } => "E_CERT_TYPED_IR_DIGEST",
            RejectReason::ProofPureDigestMismatch { .. } => "E_CERT_PURE_DIGEST_MISMATCH",
            RejectReason::ForbiddenAxiom { .. } => "E_CERT_FORBIDDEN_AXIOM",
            RejectReason::AdmitForbiddenAtL3 { .. } => "E_CERT_ADMIT_FORBIDDEN_L3",
            RejectReason::LegacyRewriteForbiddenAtL3 { .. } => "E_CERT_LEGACY_REWRITE_L3",
            RejectReason::UnknownRewriteRule { .. } => "E_CERT_UNKNOWN_RULE",
            RejectReason::InvalidCryptoExprRewrite { .. } => "E_CERT_REWRITE_REPLAY_FAILED",
            RejectReason::EmptyChainEndpointMismatch { .. } => "E_CERT_EMPTY_CHAIN_MISMATCH",
            RejectReason::HopDiscontinuity { .. } => "E_CERT_HOP_DISCONTINUITY",
            RejectReason::ClaimedBoundViolated { .. } => "E_CERT_BOUND_EXCEEDED",
            RejectReason::HopLossExceedsClaim { .. } => "E_CERT_HOP_LOSS_EXCEEDED",
            RejectReason::UndeclaredAssumption { .. } => "E_CERT_UNDECLARED_ASSUMPTION",
            RejectReason::InvalidReductionEvidence { .. } => "E_CERT_REDUCTION_INVALID",
            RejectReason::ZeroAdvantageFactor { .. } => "E_CERT_ZERO_ADVANTAGE_FACTOR",
            RejectReason::EmptyBadFlag { .. } => "E_CERT_BAD_EVENT_EMPTY_FLAG",
            RejectReason::BadEventNotIdenticalOutside { .. } => "E_CERT_BAD_EVENT_NOT_IDENTICAL",
            RejectReason::InvalidStatisticalEvidence { .. } => "E_CERT_STATISTICAL_INVALID",
            RejectReason::InvalidQromO2h { .. } => "E_CERT_QROM_O2H_INVALID",
            RejectReason::InvalidHCoeff { .. } => "E_CERT_HCOEFF_INVALID",
            RejectReason::VacuousHCoeffBound { .. } => "E_CERT_HCOEFF_VACUOUS",
            RejectReason::InvalidIndiff { .. } => "E_CERT_INDIFF_INVALID",
            RejectReason::IndiffSimulatorNotIsolated { .. } => "E_CERT_INDIFF_SIM_NOT_ISOLATED",
            RejectReason::IndiffUnchoppedMerkleDamgard { .. } => "E_CERT_INDIFF_UNCHOPPED_MD",
            RejectReason::InvalidAgm { .. } => "E_CERT_AGM_INVALID",
            RejectReason::AgmQuantumThreatWithoutPqHybrid { .. } => "E_CERT_AGM_QUANTUM_THREAT",
            RejectReason::InvalidLeanWitness { .. } => "E_CERT_LEAN_WITNESS_INVALID",
            RejectReason::InvalidHybridLift { .. } => "E_CERT_HYBRID_LIFT_INVALID",
            RejectReason::InvalidCaseSplit { .. } => "E_CERT_CASE_SPLIT_INVALID",
            RejectReason::InvalidRational { .. } => "E_CERT_RATIONAL_INVALID",
            RejectReason::LratInvalid { .. } => "E_CERT_LRAT_INVALID",
            RejectReason::ResourceLimitExceeded { .. } => "E_CERT_RESOURCE_LIMIT",
        }
    }
}

impl fmt::Display for RejectReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {:?}", self.diagnostic_code(), self)
    }
}

/// Deterministic verification verdict returned by `check_certificate`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CertCheckResult {
    pub accepted: bool,
    pub cert_blake3: String,
    pub hops_checked: usize,
    pub lrat_proofs_checked: usize,
    pub reject_reason: Option<RejectReason>,
    pub diagnostic_code: Option<String>,
}

impl CertCheckResult {
    fn accept(cert_blake3: String, hops_checked: usize, lrat_proofs_checked: usize) -> Self {
        Self {
            accepted: true,
            cert_blake3,
            hops_checked,
            lrat_proofs_checked,
            reject_reason: None,
            diagnostic_code: None,
        }
    }

    fn reject(
        cert_blake3: String,
        hops_checked: usize,
        lrat_proofs_checked: usize,
        reason: RejectReason,
    ) -> Self {
        let code = reason.diagnostic_code().to_string();
        Self {
            accepted: false,
            cert_blake3,
            hops_checked,
            lrat_proofs_checked,
            reject_reason: Some(reason),
            diagnostic_code: Some(code),
        }
    }
}

fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn map_rat_err(err: RatError) -> RejectReason {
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
pub fn check_certificate(cert: &ProofCertificateV1, limits: &CheckLimits) -> CertCheckResult {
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

    CertCheckResult::accept(receipt, cert.hops.len(), cert.lrat_proofs.len())
}

/// Deserialize and verify a `ProofCertificateV1` JSON payload under default `CheckLimits`.
pub fn check_certificate_json(json: &str) -> CertCheckResult {
    check_certificate_json_with_limits(json, &CheckLimits::default())
}

/// Deserialize and verify a `ProofCertificateV1` JSON payload under explicit `CheckLimits`.
pub fn check_certificate_json_with_limits(json: &str, limits: &CheckLimits) -> CertCheckResult {
    let raw_hash = {
        let mut h = blake3::Hasher::new();
        h.update(b"ProofOven.ProofCertificateV1.RawJson:");
        h.update(json.as_bytes());
        h.finalize().to_hex().to_string()
    };

    match serde_json::from_str::<ProofCertificateV1>(json) {
        Ok(cert) => check_certificate(&cert, limits),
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
