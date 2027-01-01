use proofoven_syntax::{Expr, Span};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type SampleId = usize;

/// Freshness policy violated by a reuse finding (Spec 18 Phase 3/6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReusePolicy {
    OneTimeMask,
    UniqueNonce,
}

/// Operation that consumed the one-time mask (for attack re-execution checks).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReuseOperation {
    Xor,
    Additive,
    Unknown,
}

/// Structured finding exposed to the attack engine (`BRK-25`, Spec 18 Phase 6).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyReuseFinding {
    pub target: String,
    pub in_function: bool,
    pub var_name: String,
    pub policy: ReusePolicy,
    pub operation: ReuseOperation,
    pub modulus: Option<u64>,
    pub span: Span,
}

/// Half-open slice range `[start, end)` relative to the sampled value.
/// `start == None` means unknown bounds (conservatively the whole sample).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct SliceRange {
    pub(super) start: Option<u64>,
    pub(super) end: Option<u64>,
}

impl SliceRange {
    pub(super) fn full() -> Self {
        Self {
            start: Some(0),
            end: None,
        }
    }

    pub(super) fn unknown() -> Self {
        Self {
            start: None,
            end: None,
        }
    }

    pub(super) fn overlaps(&self, other: &SliceRange) -> bool {
        let (Some(as_), Some(bs)) = (self.start, other.start) else {
            return true;
        };
        let ae = self.end.unwrap_or(u64::MAX);
        let be = other.end.unwrap_or(u64::MAX);
        as_ < be && bs < ae
    }

    pub(super) fn union(&self, other: &SliceRange) -> SliceRange {
        let (Some(a_start), Some(b_start)) = (self.start, other.start) else {
            return SliceRange::unknown();
        };
        let start = Some(a_start.min(b_start));
        let end = match (self.end, other.end) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };
        SliceRange { start, end }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Binding {
    pub(super) sample: SampleId,
    pub(super) range: SliceRange,
}

#[derive(Debug, Clone)]
pub(super) struct NonceSampleInfo {
    pub(super) var_name: String,
    pub(super) loop_depth: usize,
    /// Constant modulus for additive masks when the sample distribution names one.
    pub(super) modulus: Option<u64>,
    /// Nonce/randomness sink calls: (span, description, range).
    pub(super) sink_uses: Vec<(Span, String, SliceRange)>,
    /// Distinct plaintext expressions masked by this pad: (span, repr, range).
    pub(super) otp_plaintexts: Vec<(Span, String, SliceRange)>,
    /// Variables known to hold ciphertexts produced with this pad.
    pub(super) otp_ciphertexts: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
pub(super) struct NonceEnv {
    pub(super) samples: BTreeMap<SampleId, NonceSampleInfo>,
    pub(super) bindings: BTreeMap<String, Binding>,
    /// Ciphertext variables -> sample ids whose pad encrypted them.
    pub(super) ct_bindings: BTreeMap<String, BTreeSet<SampleId>>,
    /// Local constant environment for slice-bound folding.
    pub(super) consts: BTreeMap<String, i64>,
    /// Most recent protocol wire value (`A -> B: msg`) for renamed `Recv` aliases.
    pub(super) last_sent: Option<Expr>,
}

impl NonceEnv {
    /// Merge only recorded uses from another environment (comprehension/lambda bodies).
    pub(super) fn absorb_uses_from(&mut self, other: &NonceEnv) {
        for (id, info) in &other.samples {
            let Some(entry) = self.samples.get_mut(id) else {
                self.samples.insert(*id, info.clone());
                continue;
            };
            for (sp, desc, range) in &info.sink_uses {
                if !entry
                    .sink_uses
                    .iter()
                    .any(|(s, d, r)| s.start == sp.start && s.end == sp.end && d == desc && r == range)
                {
                    entry.sink_uses.push((*sp, desc.clone(), *range));
                }
            }
            for (sp, pt, range) in &info.otp_plaintexts {
                if !entry
                    .otp_plaintexts
                    .iter()
                    .any(|(s, p, r)| s.start == sp.start && s.end == sp.end && p == pt && r == range)
                {
                    entry.otp_plaintexts.push((*sp, pt.clone(), *range));
                }
            }
            entry
                .otp_ciphertexts
                .extend(info.otp_ciphertexts.iter().cloned());
        }
        for (k, v) in &other.ct_bindings {
            self.ct_bindings
                .entry(k.clone())
                .or_default()
                .extend(v.iter().copied());
        }
    }

    pub(super) fn merge_branches(&mut self, a: &NonceEnv, b: &NonceEnv) {
        // Merge sample use records from both branches without duplicating pre-existing
        // records already present in `self`.
        self.absorb_uses_from(a);
        self.absorb_uses_from(b);

        // Variable aliases survive only if both branches agree on the identical binding.
        let mut next_bindings = BTreeMap::new();
        for (k, ab) in &a.bindings {
            if b.bindings.get(k) == Some(ab) {
                next_bindings.insert(k.clone(), *ab);
            }
        }
        self.bindings = next_bindings;

        let mut next_ct = BTreeMap::new();
        for (k, av) in &a.ct_bindings {
            if let Some(bv) = b.ct_bindings.get(k) {
                let mut merged = av.clone();
                merged.extend(bv.iter().copied());
                next_ct.insert(k.clone(), merged);
            }
        }
        self.ct_bindings = next_ct;

        let mut next_consts = BTreeMap::new();
        for (k, av) in &a.consts {
            if b.consts.get(k) == Some(av) {
                next_consts.insert(k.clone(), *av);
            }
        }
        self.consts = next_consts;
    }
}
