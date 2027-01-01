use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_rewrite::{RewriteProofTrace, RewriteStep};
use serde::{Deserialize, Serialize};

use crate::game_lower::DeepCryptoExpr;
use crate::verdict_status::EstimateStatus;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SecurityMetric {
    BrFixed,
    MwWorkfactor,
}

impl Default for SecurityMetric {
    fn default() -> Self {
        Self::BrFixed
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SecurityRegime {
    PerfectIT,
    StatisticalIT,
    Computational,
}

/// Deep-embedded equivalence trace for one endpoint (`real` or `ideal`) of a verified
/// `reduction` hop, carrying the canonical `DeepCryptoExpr` endpoints and replayable
/// rewrite steps (empty `steps` for 0-step reflexivity).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReductionEndpointTraceIR {
    pub lhs: DeepCryptoExpr,
    pub rhs: DeepCryptoExpr,
    pub steps: Vec<RewriteStep>,
    #[serde(default)]
    pub used_rules: Vec<String>,
    #[serde(default)]
    pub replayed_valid: bool,
    #[serde(default)]
    pub reversed: bool,
}

impl ReductionEndpointTraceIR {
    /// Convert this endpoint trace into a `RewriteProofTrace` suitable for bridge/kernel replay.
    pub fn to_rewrite_trace(&self) -> RewriteProofTrace {
        RewriteProofTrace {
            lhs: self.lhs.to_sexp(),
            rhs: self.rhs.to_sexp(),
            steps: self.steps.clone(),
            used_rules: self.used_rules.clone(),
            replayed_valid: self.replayed_valid,
            reversed: self.reversed,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HopVerification {
    pub case_name: String,
    pub from_game: String,
    pub to_game: String,
    pub strategy: String,
    pub loss_expr: String,
    pub status: HopStatus,
    pub proof_trace: Option<RewriteProofTrace>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reduction_real_trace: Option<ReductionEndpointTraceIR>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reduction_ideal_trace: Option<ReductionEndpointTraceIR>,
    pub detail: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HopStatus {
    Verified,
    Admitted,
    Failed,
    Inconclusive,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AssumptionBitSecurity {
    pub assumption: String,
    pub estimator: String,
    /// Typed verdict status corresponding to this component estimate.
    #[serde(default)]
    pub status: EstimateStatus,
    /// True when this component's bound was lowered by an assumption-game keyspace cap.
    #[serde(default)]
    pub key_cap_derived: bool,
    /// Canonical resolved assumption-family id (e.g. `ddh`, `mlwe`, `prf`, `rsa`).
    #[serde(default)]
    pub family_id: String,
    pub direct_classical_bits: f64,
    pub tightness_loss_bits: f64,
    pub provable_classical_bits: f64,
    pub direct_quantum_bits: Option<f64>,
    pub provable_quantum_bits: Option<f64>,
    pub meets_target: bool,
    /// Unverified dependencies that make this estimate conditional
    /// (admitted/opaque hops, user-defined primitives, etc.).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conditional_on: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ComplexityEstimate {
    pub target_name: String,
    pub regime: SecurityRegime,
    pub metric: SecurityMetric,
    pub target_bits: f64,
    #[serde(default)]
    pub quantum_mode: bool,
    #[serde(default)]
    pub meets_target: bool,
    pub overall_provable_bits: f64,
    pub tightness_gap_bits: f64,
    pub bottleneck: String,
    pub components: Vec<AssumptionBitSecurity>,
    pub param_fix_suggestions: Vec<String>,
    /// Unverified dependencies that make the overall estimate conditional.
    /// When non-empty the CLI prints `conditional on <list>` instead of
    /// `✓ MEETS TARGET`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conditional_on: Vec<String>,
}

/// Metadata for a validated `claim: <Scheme> is <Notion>` theorem proved via
/// `by reduce <Assump> using <Reduction>` or functor `by hybrid` (Spec 15 Slices 1, 2, 4).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SchemeNotionClaimInfo {
    pub scheme_name: String,
    pub notion_name: String,
    pub assumption_name: String,
    pub reduction_name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
    #[serde(default)]
    pub has_bad_event_hop: bool,
    #[serde(default)]
    pub is_hybrid_kem_dem: bool,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub claimed_bound: String,
}

/// Metadata for a validated `claim: <Protocol> realizes <Functionality>` theorem
/// backed by declared isolated `simulator` declaration(s) (Spec 15 Slice 3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimClaimInfo {
    pub protocol_name: String,
    pub functionality_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub threat: Option<String>,
    #[serde(default)]
    pub simulator_names: Vec<String>,
    #[serde(default)]
    pub covered_cases: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TheoremProofReport {
    pub theorem_name: String,
    pub protocol_blake3: String,
    pub verdict: OvenVerdict,
    pub regime: SecurityRegime,
    pub claimed_bound: String,
    pub summed_hop_bound: String,
    pub bound_algebra_valid: bool,
    pub hops: Vec<HopVerification>,
    pub admit_count: usize,
    pub complexity: Option<ComplexityEstimate>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub linkage_note: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scheme_notion_claim: Option<SchemeNotionClaimInfo>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sim_claim: Option<SimClaimInfo>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProverConfig {
    pub target_bits: f64,
    #[serde(default)]
    pub target_bits_explicit: bool,
    pub metric: SecurityMetric,
    pub quantum: bool,
    pub strict_l3: bool,
    #[serde(default)]
    pub cli_strict: bool,
}

impl Default for ProverConfig {
    fn default() -> Self {
        Self {
            target_bits: 128.0,
            target_bits_explicit: false,
            metric: SecurityMetric::BrFixed,
            quantum: false,
            strict_l3: false,
            cli_strict: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProverReport {
    pub verdict: OvenVerdict,
    pub theorems: Vec<TheoremProofReport>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}
