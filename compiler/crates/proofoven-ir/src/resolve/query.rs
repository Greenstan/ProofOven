use std::collections::BTreeSet;

use proofoven_syntax::{Level, Span, StubConstraints, TypeExpr};
use serde::{Deserialize, Serialize};

use crate::diag::DiagnosticEnvelope;
use crate::lower::format_expr;
use crate::primitives::{CapTag, PrimitiveKind, PrimitiveStatus, ViewTrait};

// ---------------------------------------------------------------------------
// Query & Resolution Result Types (Serde JSON-serializable for CLI & WASM)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThreatLevel {
    Ppt,
    Qpt,
    Unbounded,
}

impl ThreatLevel {
    pub fn label(self) -> &'static str {
        match self {
            ThreatLevel::Ppt => "PPT",
            ThreatLevel::Qpt => "QPT",
            ThreatLevel::Unbounded => "Unbounded",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        let lower = raw.trim().to_ascii_lowercase();
        if lower.contains("unbounded")
            || lower.contains("information-theoretic")
            || lower.contains("information_theoretic")
            || lower == "it"
        {
            Some(Self::Unbounded)
        } else if lower.contains("qpt") || lower.contains("quantum") {
            Some(Self::Qpt)
        } else if lower.contains("ppt") || lower.contains("classical") {
            Some(Self::Ppt)
        } else {
            None
        }
    }
}

/// Property-directed query for L0 -> L1 primitive resolution.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolveQuery {
    pub stub_name: Option<String>,
    pub kind: Option<PrimitiveKind>,
    pub required_caps: Vec<CapTag>,
    pub required_views: Vec<ViewTrait>,
    pub forbidden_caps: Vec<CapTag>,
    pub threat: Option<ThreatLevel>,
    pub min_classical_bits: Option<u16>,
    pub min_quantum_bits: Option<u16>,
    pub require_constant_time: bool,
    pub require_runtime_backed: bool,
    pub allow_legacy: bool,
    pub allow_combinators: bool,
    pub max_assumptions: Option<usize>,
    pub laws: Vec<String>,
    #[serde(default)]
    pub unknown_constraints: Vec<String>,
}

impl ResolveQuery {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_kind(mut self, kind: PrimitiveKind) -> Self {
        self.kind = Some(kind);
        self
    }

    pub fn with_cap(mut self, cap: CapTag) -> Self {
        if !self.required_caps.contains(&cap) {
            self.required_caps.push(cap);
        }
        if cap == CapTag::ConstantTime {
            self.require_constant_time = true;
        }
        self
    }

    pub fn with_caps(mut self, caps: impl IntoIterator<Item = CapTag>) -> Self {
        for c in caps {
            self = self.with_cap(c);
        }
        self
    }

    pub fn with_view(mut self, view: ViewTrait) -> Self {
        if !self.required_views.contains(&view) {
            self.required_views.push(view);
        }
        self
    }

    pub fn with_forbid(mut self, cap: CapTag) -> Self {
        if !self.forbidden_caps.contains(&cap) {
            self.forbidden_caps.push(cap);
        }
        self
    }

    pub fn with_threat(mut self, threat: ThreatLevel) -> Self {
        self.threat = Some(threat);
        self
    }

    pub fn with_min_classical_bits(mut self, bits: u16) -> Self {
        self.min_classical_bits = Some(bits);
        self
    }

    pub fn with_min_quantum_bits(mut self, bits: u16) -> Self {
        self.min_quantum_bits = Some(bits);
        self
    }

    pub fn with_constant_time(mut self, ct: bool) -> Self {
        self.require_constant_time = ct;
        self
    }

    pub fn with_runtime_backed(mut self, rb: bool) -> Self {
        self.require_runtime_backed = rb;
        self
    }

    pub fn with_allow_legacy(mut self, allow: bool) -> Self {
        self.allow_legacy = allow;
        self
    }

    pub fn with_allow_combinators(mut self, allow: bool) -> Self {
        self.allow_combinators = allow;
        self
    }

    pub fn with_max_assumptions(mut self, max: usize) -> Self {
        self.max_assumptions = Some(max);
        self
    }

    /// Construct a [`ResolveQuery`] from a parsed `TopDecl::Stub` header and constraints.
    pub fn from_stub(
        name: &str,
        ty: Option<&TypeExpr>,
        constraints: &StubConstraints,
        opts: &ResolveOptions,
    ) -> Self {
        let mut q = ResolveQuery {
            stub_name: Some(name.to_string()),
            require_runtime_backed: opts.require_runtime_backed,
            allow_legacy: opts.allow_legacy,
            allow_combinators: opts.allow_combinators,
            ..Default::default()
        };

        if let Some(TypeExpr::Named { path, .. }) = ty {
            if let Some(last) = path.last() {
                if let Some(k) = PrimitiveKind::parse(last) {
                    q.kind = Some(k);
                }
            }
        }

        for p in &constraints.properties {
            if let Some(cap) = CapTag::parse(&p.node) {
                if !q.required_caps.contains(&cap) {
                    q.required_caps.push(cap);
                }
                if cap == CapTag::ConstantTime {
                    q.require_constant_time = true;
                }
            } else {
                q.unknown_constraints.push(format!("property:{}", p.node));
            }
        }

        for v in &constraints.view {
            if let Some(vt) = ViewTrait::parse(&v.node) {
                if !q.required_views.contains(&vt) {
                    q.required_views.push(vt);
                }
            } else {
                q.unknown_constraints.push(format!("view:{}", v.node));
            }
        }

        for f in &constraints.forbid {
            if let Some(cap) = CapTag::parse(&f.node) {
                if !q.forbidden_caps.contains(&cap) {
                    q.forbidden_caps.push(cap);
                }
            } else {
                q.unknown_constraints.push(format!("forbid:{}", f.node));
            }
        }

        if let Some(t) = &constraints.threat {
            if let Some(lvl) = ThreatLevel::parse(&t.node) {
                q.threat = Some(lvl);
            } else {
                q.unknown_constraints.push(format!("threat:{}", t.node));
            }
        }

        if let Some(mb) = &constraints.min_bits {
            q.min_classical_bits = mb.classical;
            q.min_quantum_bits = mb.quantum;
        }

        for law in &constraints.laws {
            let params: Vec<&str> = law.params.iter().map(|p| p.name.as_str()).collect();
            q.laws.push(format!(
                "law {}({}): {}",
                law.name,
                params.join(", "),
                format_expr(&law.expr.node)
            ));
        }

        q
    }
}

/// A ranked candidate returned by [`super::resolve_primitive`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RankedCandidate {
    pub name: String,
    pub kind: PrimitiveKind,
    pub is_combinator: bool,
    pub components: Vec<String>,
    pub status: PrimitiveStatus,
    pub classical_bits: u16,
    pub quantum_bits: u16,
    pub assumptions: Vec<String>,
    pub constant_time: bool,
    pub runtime_backed: bool,
    pub perf_tier: u8,
    pub rank: usize,
    pub tradeoff_notes: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub self_hosted_module: Option<String>,
}

/// A near-miss candidate rejected by one or more exact hard constraints.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RejectedCandidate {
    pub name: String,
    pub kind: PrimitiveKind,
    pub is_combinator: bool,
    pub status: PrimitiveStatus,
    pub failed_constraints: Vec<String>,
}

/// Three-way unsatisfiable diagnosis + deterministic ranked resolution outcome.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum ResolveOutcome {
    Resolved {
        candidates: Vec<RankedCandidate>,
    },
    Impossible {
        code: String,
        theorem_ref: String,
        reason: String,
    },
    LegacyOnly {
        code: String,
        legacy_candidates: Vec<RankedCandidate>,
        reason: String,
    },
    NoMatch {
        code: String,
        minimal_unsat_subset: Vec<String>,
        rejected_near_misses: Vec<RejectedCandidate>,
        reason: String,
    },
}

impl ResolveOutcome {
    pub fn candidates(&self) -> &[RankedCandidate] {
        match self {
            ResolveOutcome::Resolved { candidates } => candidates,
            _ => &[],
        }
    }

    pub fn candidate_names(&self) -> BTreeSet<String> {
        self.candidates().iter().map(|c| c.name.clone()).collect()
    }
}

/// Options controlling program-level stub resolution and L3 pinning checks.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolveOptions {
    pub allow_legacy: bool,
    pub allow_combinators: bool,
    pub require_runtime_backed: bool,
    pub strict: bool,
    pub auto_resolve: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StubResolutionEntry {
    pub stub_name: String,
    pub span: Span,
    pub query: ResolveQuery,
    pub outcome: ResolveOutcome,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProgramResolveReport {
    pub level: Level,
    pub entries: Vec<StubResolutionEntry>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}
