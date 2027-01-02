use std::cmp::Reverse;
use std::collections::BTreeSet;

use super::catalog::{expand_cap_closure, lookup_self_hosted_certified, CombinatorRecipe};
use super::query::{RankedCandidate, ResolveQuery, ThreatLevel};
use crate::primitives::{CapTag, PrimitiveInfo, PrimitiveKind, PrimitiveStatus, ViewTrait};

// ---------------------------------------------------------------------------
// Internal Candidate View & Atomic Constraint Decomposition
// ---------------------------------------------------------------------------

pub(super) struct CandidateView {
    pub(super) name: &'static str,
    pub(super) kind: PrimitiveKind,
    pub(super) is_combinator: bool,
    pub(super) components: &'static [&'static str],
    pub(super) status: PrimitiveStatus,
    pub(super) closed_caps: BTreeSet<CapTag>,
    pub(super) views: &'static [ViewTrait],
    pub(super) classical_bits_num: u16,
    pub(super) quantum_bits_num: u16,
    pub(super) assumptions: &'static [&'static str],
    pub(super) constant_time: bool,
    pub(super) runtime_backed: bool,
    pub(super) perf_tier: u8,
    pub(super) extra_note: Option<&'static str>,
}

impl CandidateView {
    pub(super) fn from_primitive(p: &'static PrimitiveInfo) -> Self {
        Self {
            name: p.name,
            kind: p.kind,
            is_combinator: false,
            components: &[],
            status: p.status,
            closed_caps: expand_cap_closure(p.caps),
            views: p.views,
            classical_bits_num: p.classical_bits_num,
            quantum_bits_num: p.quantum_bits_num,
            assumptions: p.assumptions,
            constant_time: p.constant_time,
            runtime_backed: p.runtime_backed,
            perf_tier: p.perf_tier,
            extra_note: None,
        }
    }

    pub(super) fn from_combinator(c: &'static CombinatorRecipe) -> Self {
        Self {
            name: c.name,
            kind: c.kind,
            is_combinator: true,
            components: c.components,
            status: PrimitiveStatus::Recommended,
            closed_caps: expand_cap_closure(c.caps),
            views: c.views,
            classical_bits_num: c.classical_bits_num,
            quantum_bits_num: c.quantum_bits_num,
            assumptions: c.assumptions,
            constant_time: c.constant_time,
            runtime_backed: c.runtime_backed,
            perf_tier: c.perf_tier,
            extra_note: Some(c.rationale),
        }
    }

    pub(super) fn rank_key(&self) -> (usize, bool, Reverse<u16>, u8, bool, bool, &'static str) {
        (
            self.assumptions.len(),
            !self.constant_time,
            Reverse(self.quantum_bits_num),
            self.perf_tier,
            self.is_combinator,
            !self.runtime_backed,
            self.name,
        )
    }

    pub(super) fn to_ranked(&self, rank: usize) -> RankedCandidate {
        let mut notes = Vec::new();
        if self.assumptions.is_empty() {
            notes.push("information-theoretic (0 computational assumptions)".to_string());
        } else {
            notes.push(format!(
                "{} assumption(s): {}",
                self.assumptions.len(),
                self.assumptions.join(", ")
            ));
        }
        if self.quantum_bits_num == 0 {
            notes.push("0-bit quantum security (Shor-broken)".to_string());
        } else if self.quantum_bits_num == u16::MAX {
            notes.push("unconditional / infinite quantum security margin".to_string());
        } else if self.quantum_bits_num < 128 {
            notes.push(format!(
                "{}-bit quantum security margin (Grover/BHT)",
                self.quantum_bits_num
            ));
        } else {
            notes.push(format!(
                "{}-bit post-quantum security margin",
                self.quantum_bits_num
            ));
        }
        if !self.constant_time {
            notes.push("not guaranteed constant-time".to_string());
        }
        if !self.runtime_backed {
            notes.push("metadata-only (not yet runtime-backed in proofoven-eval)".to_string());
        }
        if self.is_combinator {
            notes.push(format!(
                "composite combinator ({} components: {})",
                self.components.len(),
                self.components.join(" + ")
            ));
        }
        if let Some(extra) = self.extra_note {
            notes.push(extra.to_string());
        }
        if self.status != PrimitiveStatus::Recommended {
            notes.push(format!(
                "status: {:?} (allowed via --allow-legacy)",
                self.status
            ));
        }
        let self_hosted_meta = if self.is_combinator {
            None
        } else {
            lookup_self_hosted_certified(self.name)
        };
        if let Some(meta) = self_hosted_meta {
            notes.push(format!(
                "self-hosted .oven stdlib (uncertified / V3 pending): {} ({})",
                meta.module, meta.theorem
            ));
        }

        RankedCandidate {
            name: self.name.to_string(),
            kind: self.kind,
            is_combinator: self.is_combinator,
            components: self.components.iter().map(|s| (*s).to_string()).collect(),
            status: self.status,
            classical_bits: self.classical_bits_num,
            quantum_bits: self.quantum_bits_num,
            assumptions: self.assumptions.iter().map(|s| (*s).to_string()).collect(),
            constant_time: self.constant_time,
            runtime_backed: self.runtime_backed,
            perf_tier: self.perf_tier,
            rank,
            tradeoff_notes: notes,
            self_hosted_module: self_hosted_meta.map(|m| m.module.to_string()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum AtomicConstraint {
    Kind(PrimitiveKind),
    RequireCap(CapTag),
    RequireView(ViewTrait),
    ForbidCap(CapTag),
    Threat(ThreatLevel),
    MinClassicalBits(u16),
    MinQuantumBits(u16),
    ConstantTime,
    RuntimeBacked,
    MaxAssumptions(usize),
    Unknown(String),
}

impl AtomicConstraint {
    pub(super) fn describe(&self) -> String {
        match self {
            AtomicConstraint::Kind(k) => format!("kind == {}", k.label()),
            AtomicConstraint::RequireCap(c) => format!("property({})", c.label()),
            AtomicConstraint::RequireView(v) => format!("view({})", v.label()),
            AtomicConstraint::ForbidCap(c) => format!("forbid({})", c.label()),
            AtomicConstraint::Threat(t) => format!("threat({})", t.label()),
            AtomicConstraint::MinClassicalBits(b) => format!("min_bits.classical >= {b}"),
            AtomicConstraint::MinQuantumBits(b) => format!("min_bits.quantum >= {b}"),
            AtomicConstraint::ConstantTime => "constant_time == true".to_string(),
            AtomicConstraint::RuntimeBacked => "runtime_backed == true".to_string(),
            AtomicConstraint::MaxAssumptions(m) => format!("assumptions <= {m}"),
            AtomicConstraint::Unknown(s) => format!("unknown_constraint({s})"),
        }
    }

    pub(super) fn satisfied_by(&self, c: &CandidateView) -> bool {
        match self {
            AtomicConstraint::Kind(k) => c.kind == *k,
            AtomicConstraint::RequireCap(cap) => c.closed_caps.contains(cap),
            AtomicConstraint::RequireView(v) => c.views.contains(v),
            AtomicConstraint::ForbidCap(cap) => !c.closed_caps.contains(cap),
            AtomicConstraint::Threat(ThreatLevel::Ppt) => true,
            AtomicConstraint::Threat(ThreatLevel::Qpt) => {
                !c.closed_caps.contains(&CapTag::QuantumBroken)
                    && c.closed_caps.contains(&CapTag::PqSafe)
                    && c.quantum_bits_num >= 64
            }
            AtomicConstraint::Threat(ThreatLevel::Unbounded) => {
                c.closed_caps.contains(&CapTag::UnconditionalIt)
            }
            AtomicConstraint::MinClassicalBits(b) => c.classical_bits_num >= *b,
            AtomicConstraint::MinQuantumBits(b) => c.quantum_bits_num >= *b,
            AtomicConstraint::ConstantTime => c.constant_time,
            AtomicConstraint::RuntimeBacked => c.runtime_backed,
            AtomicConstraint::MaxAssumptions(m) => c.assumptions.len() <= *m,
            AtomicConstraint::Unknown(_) => false,
        }
    }
}

pub(super) fn decompose_constraints(query: &ResolveQuery) -> Vec<AtomicConstraint> {
    let mut out = Vec::new();
    if let Some(k) = query.kind {
        out.push(AtomicConstraint::Kind(k));
    }
    for &c in &query.required_caps {
        let atom = AtomicConstraint::RequireCap(c);
        if !out.contains(&atom) {
            out.push(atom);
        }
    }
    for &v in &query.required_views {
        let atom = AtomicConstraint::RequireView(v);
        if !out.contains(&atom) {
            out.push(atom);
        }
    }
    for &f in &query.forbidden_caps {
        let atom = AtomicConstraint::ForbidCap(f);
        if !out.contains(&atom) {
            out.push(atom);
        }
    }
    if let Some(t) = query.threat {
        out.push(AtomicConstraint::Threat(t));
    }
    if let Some(b) = query.min_classical_bits {
        out.push(AtomicConstraint::MinClassicalBits(b));
    }
    if let Some(b) = query.min_quantum_bits {
        out.push(AtomicConstraint::MinQuantumBits(b));
    }
    if query.require_constant_time {
        out.push(AtomicConstraint::ConstantTime);
    }
    if query.require_runtime_backed {
        out.push(AtomicConstraint::RuntimeBacked);
    }
    if let Some(m) = query.max_assumptions {
        out.push(AtomicConstraint::MaxAssumptions(m));
    }
    for u in &query.unknown_constraints {
        out.push(AtomicConstraint::Unknown(u.clone()));
    }
    out
}
