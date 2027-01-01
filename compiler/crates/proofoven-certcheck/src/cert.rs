//! Canonical `ProofCertificateV1` schema, deterministic resource limits (`CheckLimits`),
//! structured `RejectReason` diagnostics, and pure-Rust L3 certificate verifier.

use crate::hop::{validate_hop_evidence, HopEvidence, HopProof};
use crate::lrat::{check_lrat_with_limits, CnfFormula, LratStep};
use crate::rat::{RatBound, RatError};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::fmt;

/// The ONLY Lean 4 foundational axioms permitted in L3 certificates.
pub const ALLOWED_LEAN_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Maximum allowed raw JSON payload size in bytes (16 MiB).
pub const MAX_JSON_BYTES: usize = 16 * 1024 * 1024;

/// Maximum allowed raw JSON nesting depth (objects and arrays combined).
pub const MAX_JSON_DEPTH: usize = 128;

/// Deterministic resource limits protecting against OOM, stack overflow, and CPU DoS
/// on untrusted certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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

/// Capability token proving the caller has independently verified source binding
/// for a V1 certificate against the actual `.oven` source BLAKE3 digest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedSourceBinding {
    source_digest_blake3: String,
}

impl VerifiedSourceBinding {
    /// Construct a verified source-binding token only from a valid 64-char hex BLAKE3 digest.
    pub fn attest_verified_source(source_digest_blake3: impl Into<String>) -> Result<Self, String> {
        let d = source_digest_blake3.into();
        if d.len() != 64 || !d.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!(
                "invalid BLAKE3 source digest for VerifiedSourceBinding: expected 64 hex chars, got len={}",
                d.len()
            ));
        }
        Ok(Self {
            source_digest_blake3: d.to_ascii_lowercase(),
        })
    }

    pub fn source_digest_blake3(&self) -> &str {
        &self.source_digest_blake3
    }
}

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

/// ProofOven rigor level matching `ProofOven.Kernel.RigorLevel`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum RigorLevel {
    L0,
    L1,
    L2,
    L3,
}

/// Optional standalone LRAT UNSAT proof attached to a certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttachedLratProof {
    pub name: String,
    pub cnf: CnfFormula,
    pub steps: Vec<LratStep>,
}

/// Canonical ProofOven L3 proof certificate (`ProofCertificateV1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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
#[serde(tag = "code", rename_all = "snake_case", deny_unknown_fields)]
pub enum RejectReason {
    MalformedJson {
        detail: String,
    },
    DuplicateJsonKey {
        key: String,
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
    InvalidReductionEndpointTrace {
        hop_index: usize,
        endpoint: String,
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
    MissingGameIr {
        game_name: String,
    },
    InvalidGameIr {
        game_name: String,
        detail: String,
    },
    PrhlReplayFailed {
        hop_index: usize,
        step_index: Option<usize>,
        detail: String,
    },
    IdenticalUntilBadFailed {
        hop_index: usize,
        detail: String,
    },
    PrBadProofFailed {
        hop_index: usize,
        detail: String,
    },
    ReductionInliningFailed {
        hop_index: usize,
        detail: String,
    },
    ReductionPrivateStateLeak {
        hop_index: usize,
        detail: String,
    },
    ReductionEndpointEquivFailed {
        hop_index: usize,
        endpoint: String,
        detail: String,
    },
    StatisticalProofFailed {
        hop_index: usize,
        detail: String,
    },
    HybridTemplateFailed {
        hop_index: usize,
        detail: String,
    },
    TreeForkingInvalid {
        hop_index: usize,
        detail: String,
    },
    LeanWitnessUnverified {
        hop_index: usize,
        theorem_name: String,
    },
    UnboundV1Reduction {
        detail: String,
    },
}

impl RejectReason {
    /// Machine-readable ProofOven diagnostic code for CLI/WASM/CI consumers.
    pub fn diagnostic_code(&self) -> &'static str {
        match self {
            RejectReason::MalformedJson { .. } => "E_CERT_MALFORMED_JSON",
            RejectReason::DuplicateJsonKey { .. } => "E_CERT_DUPLICATE_JSON_KEY",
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
            RejectReason::InvalidReductionEndpointTrace { .. } => {
                "E_CERT_REDUCTION_ENDPOINT_INVALID"
            }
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
            RejectReason::MissingGameIr { .. } => "E_CERT_V2_MISSING_GAME_IR",
            RejectReason::InvalidGameIr { .. } => "E_CERT_V2_INVALID_GAME_IR",
            RejectReason::PrhlReplayFailed { .. } => "E_CERT_V2_PRHL_REPLAY_FAILED",
            RejectReason::IdenticalUntilBadFailed { .. } => {
                "E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED"
            }
            RejectReason::PrBadProofFailed { .. } => "E_CERT_V2_PR_BAD_PROOF_FAILED",
            RejectReason::ReductionInliningFailed { .. } => {
                "E_CERT_V2_REDUCTION_INLINING_FAILED"
            }
            RejectReason::ReductionPrivateStateLeak { .. } => {
                "E_CERT_V2_REDUCTION_PRIVATE_STATE_LEAK"
            }
            RejectReason::ReductionEndpointEquivFailed { .. } => {
                "E_CERT_V2_REDUCTION_ENDPOINT_EQUIV_FAILED"
            }
            RejectReason::StatisticalProofFailed { .. } => "E_CERT_V2_STATISTICAL_PROOF_FAILED",
            RejectReason::HybridTemplateFailed { .. } => "E_CERT_V2_HYBRID_TEMPLATE_FAILED",
            RejectReason::TreeForkingInvalid { .. } => "E_CERT_V2_TREE_FORKING_INVALID",
            RejectReason::LeanWitnessUnverified { .. } => "E_CERT_V2_LEAN_WITNESS_UNVERIFIED",
            RejectReason::UnboundV1Reduction { .. } => "E_CERT_SOURCE_MISMATCH",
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
#[serde(deny_unknown_fields)]
pub struct CertCheckResult {
    pub accepted: bool,
    pub cert_blake3: String,
    pub hops_checked: usize,
    pub lrat_proofs_checked: usize,
    pub reject_reason: Option<RejectReason>,
    pub diagnostic_code: Option<String>,
}

impl CertCheckResult {
    pub(crate) fn accept(
        cert_blake3: String,
        hops_checked: usize,
        lrat_proofs_checked: usize,
    ) -> Self {
        Self {
            accepted: true,
            cert_blake3,
            hops_checked,
            lrat_proofs_checked,
            reject_reason: None,
            diagnostic_code: None,
        }
    }

    pub(crate) fn reject(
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

pub(crate) fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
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

/// Key set optimized for typical small JSON objects while staying O(log n) for large ones.
enum KeySet<'a> {
    Small(Vec<Cow<'a, str>>),
    Large(BTreeSet<Cow<'a, str>>),
}

impl<'a> KeySet<'a> {
    fn new() -> Self {
        KeySet::Small(Vec::new())
    }

    fn insert(&mut self, key: Cow<'a, str>) -> Result<(), Cow<'a, str>> {
        match self {
            KeySet::Small(vec) => {
                if vec.iter().any(|existing| existing.as_ref() == key.as_ref()) {
                    return Err(key);
                }
                if vec.len() >= 32 {
                    let mut set: BTreeSet<Cow<'a, str>> = vec.drain(..).collect();
                    set.insert(key);
                    *self = KeySet::Large(set);
                } else {
                    vec.push(key);
                }
                Ok(())
            }
            KeySet::Large(set) => {
                if set.contains(key.as_ref()) {
                    Err(key)
                } else {
                    set.insert(key);
                    Ok(())
                }
            }
        }
    }
}

enum ScanFrame<'a> {
    Object(KeySet<'a>),
    Array,
}

struct StrictJsonScanner<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> StrictJsonScanner<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, RejectReason> {
        if self.pos + 4 > self.bytes.len() {
            return Err(RejectReason::MalformedJson {
                detail: format!("truncated \\u escape at byte offset {}", self.pos),
            });
        }
        let mut val: u16 = 0;
        for i in 0..4 {
            let b = self.bytes[self.pos + i];
            let digit = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => {
                    return Err(RejectReason::MalformedJson {
                        detail: format!(
                            "invalid hex digit 0x{:02x} in \\u escape at byte offset {}",
                            b,
                            self.pos + i
                        ),
                    });
                }
            };
            val = (val << 4) | digit;
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<Cow<'a, str>, RejectReason> {
        if self.peek() != Some(b'"') {
            return Err(RejectReason::MalformedJson {
                detail: format!("expected '\"' at byte offset {}", self.pos),
            });
        }
        self.pos += 1;
        let start = self.pos;

        // Zero-copy fast path for strings without escape sequences.
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' {
                let s = &self.src[start..self.pos];
                self.pos += 1;
                return Ok(Cow::Borrowed(s));
            }
            if b == b'\\' {
                break;
            }
            if b < 0x20 {
                return Err(RejectReason::MalformedJson {
                    detail: format!(
                        "unescaped control character 0x{:02x} in JSON string at byte offset {}",
                        b, self.pos
                    ),
                });
            }
            self.pos += 1;
        }

        if self.pos >= self.bytes.len() {
            return Err(RejectReason::MalformedJson {
                detail: "unterminated JSON string".to_string(),
            });
        }

        // Slow path: decode escape sequences so e.g. `"a"` and `"\u0061"` collide identically.
        let mut out = String::from(&self.src[start..self.pos]);
        let mut chunk_start = self.pos;

        loop {
            let Some(&b) = self.bytes.get(self.pos) else {
                return Err(RejectReason::MalformedJson {
                    detail: "unterminated JSON string".to_string(),
                });
            };
            if b == b'"' {
                out.push_str(&self.src[chunk_start..self.pos]);
                self.pos += 1;
                return Ok(Cow::Owned(out));
            }
            if b < 0x20 {
                return Err(RejectReason::MalformedJson {
                    detail: format!(
                        "unescaped control character 0x{:02x} in JSON string at byte offset {}",
                        b, self.pos
                    ),
                });
            }
            if b != b'\\' {
                self.pos += 1;
                continue;
            }

            out.push_str(&self.src[chunk_start..self.pos]);
            self.pos += 1;
            let esc = self.peek().ok_or_else(|| RejectReason::MalformedJson {
                detail: "unterminated escape sequence in JSON string".to_string(),
            })?;
            self.pos += 1;
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\u{0008}'),
                b'f' => out.push('\u{000C}'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    let code = self.parse_hex4()?;
                    if (0xD800..=0xDBFF).contains(&code) {
                        if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                            return Err(RejectReason::MalformedJson {
                                detail: format!(
                                    "unpaired high UTF-16 surrogate 0x{:04x} at byte offset {}",
                                    code, self.pos
                                ),
                            });
                        }
                        self.pos += 2;
                        let lo = self.parse_hex4()?;
                        if !(0xDC00..=0xDFFF).contains(&lo) {
                            return Err(RejectReason::MalformedJson {
                                detail: format!(
                                    "invalid low UTF-16 surrogate 0x{:04x} at byte offset {}",
                                    lo, self.pos
                                ),
                            });
                        }
                        let cp =
                            0x10000 + (((code as u32) - 0xD800) << 10) + ((lo as u32) - 0xDC00);
                        let ch = char::from_u32(cp).ok_or_else(|| RejectReason::MalformedJson {
                            detail: format!("invalid Unicode scalar value 0x{:x}", cp),
                        })?;
                        out.push(ch);
                    } else if (0xDC00..=0xDFFF).contains(&code) {
                        return Err(RejectReason::MalformedJson {
                            detail: format!(
                                "lone low UTF-16 surrogate 0x{:04x} at byte offset {}",
                                code, self.pos
                            ),
                        });
                    } else {
                        let ch = char::from_u32(code as u32).ok_or_else(|| {
                            RejectReason::MalformedJson {
                                detail: format!("invalid Unicode scalar value 0x{:x}", code),
                            }
                        })?;
                        out.push(ch);
                    }
                }
                other => {
                    return Err(RejectReason::MalformedJson {
                        detail: format!(
                            "invalid JSON escape \\0x{:02x} at byte offset {}",
                            other, self.pos
                        ),
                    });
                }
            }
            chunk_start = self.pos;
        }
    }

    fn parse_object_key(&mut self) -> Result<Cow<'a, str>, RejectReason> {
        if self.peek() != Some(b'"') {
            return Err(RejectReason::MalformedJson {
                detail: format!("expected JSON object key string at byte offset {}", self.pos),
            });
        }
        let key = self.parse_string()?;
        self.skip_ws();
        if self.peek() != Some(b':') {
            return Err(RejectReason::MalformedJson {
                detail: format!(
                    "expected ':' after JSON object key at byte offset {}",
                    self.pos
                ),
            });
        }
        self.pos += 1;
        Ok(key)
    }

    fn parse_literal(&mut self, lit: &[u8]) -> Result<(), RejectReason> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(RejectReason::MalformedJson {
                detail: format!("invalid JSON literal at byte offset {}", self.pos),
            })
        }
    }

    fn parse_number(&mut self) -> Result<(), RejectReason> {
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(RejectReason::MalformedJson {
                    detail: format!("invalid JSON number at byte offset {}", self.pos),
                });
            }
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(RejectReason::MalformedJson {
                    detail: format!("expected digit after '.' at byte offset {}", self.pos),
                });
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(RejectReason::MalformedJson {
                    detail: format!("expected exponent digit at byte offset {}", self.pos),
                });
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(())
    }
}

/// Iterative, `#![forbid(unsafe_code)]` strict RFC 8259 JSON pre-scanner enforcing:
/// - raw payload size `<= MAX_JSON_BYTES` (16 MiB),
/// - raw container nesting depth `<= MAX_JSON_DEPTH` (128),
/// - zero duplicate object keys at any nesting level (post-escape decoding),
/// - zero trailing non-whitespace bytes after the root JSON value.
pub(crate) fn prescan_strict_json(json: &str) -> Result<(), RejectReason> {
    if json.len() > MAX_JSON_BYTES {
        return Err(RejectReason::ResourceLimitExceeded {
            resource: "max_json_bytes".to_string(),
            actual: json.len() as u64,
            limit: MAX_JSON_BYTES as u64,
        });
    }

    let mut sc = StrictJsonScanner::new(json);
    let mut stack: Vec<ScanFrame<'_>> = Vec::with_capacity(16);

    'parse_value: loop {
        sc.skip_ws();
        let b = sc.peek().ok_or_else(|| RejectReason::MalformedJson {
            detail: "unexpected end of JSON input while expecting value".to_string(),
        })?;

        match b {
            b'{' => {
                sc.pos += 1;
                let next_depth = stack.len() + 1;
                if next_depth > MAX_JSON_DEPTH {
                    return Err(RejectReason::ResourceLimitExceeded {
                        resource: "max_json_depth".to_string(),
                        actual: next_depth as u64,
                        limit: MAX_JSON_DEPTH as u64,
                    });
                }
                sc.skip_ws();
                if sc.peek() == Some(b'}') {
                    sc.pos += 1;
                } else {
                    let mut keys = KeySet::new();
                    let key = sc.parse_object_key()?;
                    let _ = keys.insert(key);
                    stack.push(ScanFrame::Object(keys));
                    continue 'parse_value;
                }
            }
            b'[' => {
                sc.pos += 1;
                let next_depth = stack.len() + 1;
                if next_depth > MAX_JSON_DEPTH {
                    return Err(RejectReason::ResourceLimitExceeded {
                        resource: "max_json_depth".to_string(),
                        actual: next_depth as u64,
                        limit: MAX_JSON_DEPTH as u64,
                    });
                }
                sc.skip_ws();
                if sc.peek() == Some(b']') {
                    sc.pos += 1;
                } else {
                    stack.push(ScanFrame::Array);
                    continue 'parse_value;
                }
            }
            b'"' => {
                sc.parse_string()?;
            }
            b't' => sc.parse_literal(b"true")?,
            b'f' => sc.parse_literal(b"false")?,
            b'n' => sc.parse_literal(b"null")?,
            b'-' | b'0'..=b'9' => sc.parse_number()?,
            other => {
                return Err(RejectReason::MalformedJson {
                    detail: format!(
                        "unexpected byte 0x{:02x} at offset {} while expecting JSON value",
                        other, sc.pos
                    ),
                });
            }
        }

        loop {
            let Some(top) = stack.last_mut() else {
                sc.skip_ws();
                if sc.pos != sc.bytes.len() {
                    return Err(RejectReason::MalformedJson {
                        detail: format!(
                            "trailing non-whitespace bytes after root JSON value at offset {}",
                            sc.pos
                        ),
                    });
                }
                return Ok(());
            };

            sc.skip_ws();
            let b = sc.peek().ok_or_else(|| RejectReason::MalformedJson {
                detail: "unexpected end of JSON input inside container".to_string(),
            })?;

            match top {
                ScanFrame::Object(keys) => match b {
                    b',' => {
                        sc.pos += 1;
                        sc.skip_ws();
                        let key = sc.parse_object_key()?;
                        if let Err(dup) = keys.insert(key) {
                            return Err(RejectReason::DuplicateJsonKey {
                                key: dup.into_owned(),
                            });
                        }
                        continue 'parse_value;
                    }
                    b'}' => {
                        sc.pos += 1;
                        stack.pop();
                    }
                    other => {
                        return Err(RejectReason::MalformedJson {
                            detail: format!(
                                "expected ',' or '}}' in JSON object at offset {}, found 0x{:02x}",
                                sc.pos, other
                            ),
                        });
                    }
                },
                ScanFrame::Array => match b {
                    b',' => {
                        sc.pos += 1;
                        continue 'parse_value;
                    }
                    b']' => {
                        sc.pos += 1;
                        stack.pop();
                    }
                    other => {
                        return Err(RejectReason::MalformedJson {
                            detail: format!(
                                "expected ',' or ']' in JSON array at offset {}, found 0x{:02x}",
                                sc.pos, other
                            ),
                        });
                    }
                },
            }
        }
    }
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
