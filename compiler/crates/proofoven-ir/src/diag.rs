use proofoven_syntax::Span;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum OvenVerdict {
    /// Certified secure. Only `oven bake` may award this to a user, and only for
    /// an L3 run whose Lean 4 certificate verified with a clean axiom audit. Inside
    /// the analysis crates it means "no obstruction found at this stage"; the CLI
    /// bake gate downgrades it to `Proofed` when certification did not happen.
    Baked,
    /// Ran cleanly with no attack or broken hop found, but not certified
    /// (L0–L2 run, or L3 without a verified Lean 4 certificate).
    Proofed,
    /// Ran cleanly with no attacks or errors, but the specification declares no
    /// security theorem, lemma, or protocol realization claim to verify.
    NoClaims,
    ParBaked,
    Underbaked,
    BurntWeak,
    Burnt,
    Raw,
}

impl OvenVerdict {
    pub fn exit_code(self, strict: bool) -> i32 {
        match self {
            OvenVerdict::Baked => 0,
            OvenVerdict::Proofed | OvenVerdict::NoClaims | OvenVerdict::ParBaked => {
                if strict { 2 } else { 0 }
            }
            OvenVerdict::Raw => 1,
            OvenVerdict::Underbaked => 3,
            OvenVerdict::BurntWeak => 4,
            OvenVerdict::Burnt => 5,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            OvenVerdict::Baked => "✓ BAKED",
            OvenVerdict::Proofed => "◌ PROOFED",
            OvenVerdict::NoClaims => "○ NO CLAIMS",
            OvenVerdict::ParBaked => "◐ PAR-BAKED",
            OvenVerdict::Underbaked => "◔ UNDERBAKED",
            OvenVerdict::BurntWeak => "⚠ BURNT (WEAK)",
            OvenVerdict::Burnt => "🔥 BURNT",
            OvenVerdict::Raw => "✗ RAW",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BurnCause {
    SyntaxOrTypeError,
    CapabilityGap,
    SecretEscape,
    BoundFalsified,
    AttackWitness,
    AdequacyCollapse,
    WeakBitSecurity,
    TightnessCollapse,
    ImpureIoInProof,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagnosticEnvelope {
    pub code: String,
    pub severity: Severity,
    pub verdict_impact: OvenVerdict,
    pub primary_span: Span,
    pub secondary_spans: Vec<(Span, String)>,
    pub message: String,
    pub failing_hop: Option<String>,
    pub burn_cause: Option<BurnCause>,
    pub witness_artifact: Option<String>,
    pub repair_recipe: Vec<String>,
}

impl DiagnosticEnvelope {
    pub fn error(code: impl Into<String>, verdict: OvenVerdict, span: Span, msg: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            severity: Severity::Error,
            verdict_impact: verdict,
            primary_span: span,
            secondary_spans: Vec::new(),
            message: msg.into(),
            failing_hop: None,
            burn_cause: None,
            witness_artifact: None,
            repair_recipe: Vec::new(),
        }
    }

    /// Construct a non-certifying warning diagnostic.
    ///
    /// Warnings never carry `OvenVerdict::Baked` or `OvenVerdict::Proofed`
    /// (which are reserved for actual certifying verdicts); they default to the
    /// neutral `OvenVerdict::NoClaims` impact so `check`, `estimate`, and other
    /// commands never emit misleading verdict badges on warning diagnostics.
    pub fn warning(code: impl Into<String>, span: Span, msg: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            severity: Severity::Warning,
            verdict_impact: OvenVerdict::NoClaims,
            primary_span: span,
            secondary_spans: Vec::new(),
            message: msg.into(),
            failing_hop: None,
            burn_cause: None,
            witness_artifact: None,
            repair_recipe: Vec::new(),
        }
    }

    pub fn with_cause(mut self, cause: BurnCause) -> Self {
        self.burn_cause = Some(cause);
        self
    }

    pub fn with_repair(mut self, tip: impl Into<String>) -> Self {
        self.repair_recipe.push(tip.into());
        self
    }
}
