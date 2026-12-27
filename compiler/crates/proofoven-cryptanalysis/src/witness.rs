use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::Span;
use serde::{Deserialize, Serialize};

pub const NO_ATTACK_VERDICT_LABEL: &str = "NO ATTACK FOUND WITHIN MODEL";
pub const ATTACK_FOUND_VERDICT_LABEL: &str = "ATTACK FOUND & RE-EXECUTED WITHIN MODEL";

/// Independently re-executed attack or reduction-counterexample witness.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackWitness {
    pub attack_id: String,
    pub attack_class: String,
    pub target_name: String,
    pub summary: String,
    /// Must be `true` for every emitted witness (Zero False-Positive Contract).
    pub reexecuted_verified: bool,
    pub trace_steps: Vec<String>,
    pub recovered_secret: Option<String>,
    pub observed_advantage: Option<f64>,
    pub claimed_bound: Option<f64>,
    pub repair_recipe: Vec<String>,
    pub diagnostic: DiagnosticEnvelope,
}

/// Strict epistemic horizon receipt ensuring bounded falsification never claims "Secure".
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EpistemicHorizonReceipt {
    pub verdict_label: String,
    pub searched_attacks: Vec<String>,
    pub horizon_bounds: String,
    pub unmodeled_classes: Vec<String>,
}

impl EpistemicHorizonReceipt {
    pub fn for_l1(
        has_witness: bool,
        proto_count: usize,
        theorem_count: usize,
        cipher_count: usize,
    ) -> Self {
        let verdict_label = if has_witness {
            ATTACK_FOUND_VERDICT_LABEL.to_string()
        } else {
            NO_ATTACK_VERDICT_LABEL.to_string()
        };

        Self {
            verdict_label,
            searched_attacks: vec![
                "BRK-19 Caesar shift key recovery".to_string(),
                "BRK-20 Repeating-key Vigenere IoC + chi-squared".to_string(),
                "BRK-21 1-round / 2-round Feistel CPA distinguisher".to_string(),
                "BRK-ECB Repeated-block ECB distinguisher".to_string(),
                "PROTO-REPLAY Multi-round missing replay guard".to_string(),
                "PROTO-MISSING-ZKP Missing dominating zkpVfy check".to_string(),
                "PROTO-FROZEN-HEART Weak Fiat-Shamir transcript binding".to_string(),
                "NONCE-REUSE Duplicate pinned coins / loop-invariant nonce".to_string(),
                "RED-FINITE-TVD Exact-rational finite-domain reduction falsifier".to_string(),
            ],
            horizon_bounds: format!(
                "L1 bounded falsifier: {proto_count} protocol(s) (k <= 2 replay rounds), \
                 {theorem_count} theorem/lemma(s) (finite-domain exact rational TVD), \
                 {cipher_count} cipher/fn target(s) (classical keys <= 26, Vigenere period <= len/6, Feistel rounds <= 4)"
            ),
            unmodeled_classes: vec![
                "Unbounded concurrent session interleavings (e.g., ROS / Wagner k-sum)".to_string(),
                "Deep differential/linear/boomerang trails on >= 3-round ciphers (L2/SAT/MILP)"
                    .to_string(),
                "Lattice, number-theoretic & algebraic-geometry attacks (HNP, Coppersmith, Groebner)"
                    .to_string(),
                "Nonlinear invariants and weak-key subspace trails".to_string(),
                "Under-constrained ZK R1CS/PLONKish witness collisions (cvc5 QF_FF)".to_string(),
                "Quantum QROM/O2H attacks and physical side-channel / fault injection".to_string(),
            ],
        }
    }
}

/// Complete output of the L1 falsifier and cryptanalysis engine.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AnalysisReport {
    pub verdict: OvenVerdict,
    pub witnesses: Vec<AttackWitness>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub horizon: EpistemicHorizonReceipt,
}

/// Build a standardized `DiagnosticEnvelope` tied to a verified `AttackWitness`.
pub fn make_witness_diagnostic(
    code: &str,
    verdict: OvenVerdict,
    span: Span,
    message: String,
    cause: BurnCause,
    attack_id: &str,
    repairs: &[String],
) -> DiagnosticEnvelope {
    let mut diag = DiagnosticEnvelope::error(code, verdict, span, message).with_cause(cause);
    diag.witness_artifact = Some(attack_id.to_string());
    for tip in repairs {
        diag = diag.with_repair(tip.clone());
    }
    diag
}
