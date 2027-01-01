use crate::hop::HopProof;
use crate::lrat::{CnfFormula, LratStep};
use crate::rat::RatBound;
use serde::{Deserialize, Serialize};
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
