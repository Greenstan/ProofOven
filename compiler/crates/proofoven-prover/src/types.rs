use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_rewrite::RewriteProofTrace;
use serde::{Deserialize, Serialize};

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

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HopVerification {
    pub case_name: String,
    pub from_game: String,
    pub to_game: String,
    pub strategy: String,
    pub loss_expr: String,
    pub status: HopStatus,
    pub proof_trace: Option<RewriteProofTrace>,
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
    pub direct_classical_bits: f64,
    pub tightness_loss_bits: f64,
    pub provable_classical_bits: f64,
    pub direct_quantum_bits: Option<f64>,
    pub provable_quantum_bits: Option<f64>,
    pub meets_target: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ComplexityEstimate {
    pub target_name: String,
    pub regime: SecurityRegime,
    pub metric: SecurityMetric,
    pub target_bits: f64,
    #[serde(default)]
    pub quantum_mode: bool,
    pub overall_provable_bits: f64,
    pub tightness_gap_bits: f64,
    pub bottleneck: String,
    pub components: Vec<AssumptionBitSecurity>,
    pub param_fix_suggestions: Vec<String>,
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
    pub diagnostics: Vec<DiagnosticEnvelope>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProverConfig {
    pub target_bits: f64,
    pub metric: SecurityMetric,
    pub quantum: bool,
    pub strict_l3: bool,
}

impl Default for ProverConfig {
    fn default() -> Self {
        Self {
            target_bits: 128.0,
            metric: SecurityMetric::BrFixed,
            quantum: false,
            strict_l3: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProverReport {
    pub verdict: OvenVerdict,
    pub theorems: Vec<TheoremProofReport>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}
