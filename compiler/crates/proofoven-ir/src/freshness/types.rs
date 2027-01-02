use proofoven_syntax::{Expr, LambdaBody, Param, Span};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type SampleId = usize;

/// Freshness policy violated by a reuse finding (Spec 18 Phase 3/6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReusePolicy {
    OneTimeMask,
    UniqueNonce,
}

/// Operation that produced a ciphertext binding (for decrypt-exemption coupling).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CtOrigin {
    Xor,
    Add,
    Sub,
    ModAdd(i64),
    ModSub(i64),
}

/// Outer masking operation being checked for decryption exemption.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum MaskOp {
    Xor,
    Add,
    Sub,
    Unknown,
}

pub(super) type CtMap = BTreeMap<SampleId, BTreeSet<CtOrigin>>;

pub(super) fn merge_ct_map(dst: &mut CtMap, src: &CtMap) {
    for (&sid, origs) in src {
        dst.entry(sid).or_default().extend(origs.iter().copied());
    }
}

pub(super) fn intersect_ct_map(a: &CtMap, b: &CtMap) -> CtMap {
    let mut out = CtMap::new();
    for (&sid, oa) in a {
        if let Some(ob) = b.get(&sid) {
            let inter: BTreeSet<CtOrigin> = oa.intersection(ob).copied().collect();
            if !inter.is_empty() {
                out.insert(sid, inter);
            }
        }
    }
    out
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
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Binding {
    pub(super) sample: SampleId,
    pub(super) range: SliceRange,
    pub(super) may_alias: bool,
}

impl Binding {
    pub(super) fn must(sample: SampleId, range: SliceRange) -> Self {
        Self {
            sample,
            range,
            may_alias: false,
        }
    }
}

pub(super) fn mark_may_alias(mut bs: Vec<Binding>) -> Vec<Binding> {
    for b in &mut bs {
        b.may_alias = true;
    }
    bs
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ContainerKey {
    Index(i64),
    Str(String),
    Unknown,
}

pub(super) fn merge_binding_list(dst: &mut Vec<Binding>, src: &[Binding]) {
    for &b in src {
        if let Some(existing) = dst.iter_mut().find(|e| e.sample == b.sample) {
            existing.range = existing.range.union(&b.range);
            existing.may_alias |= b.may_alias;
        } else {
            dst.push(b);
        }
    }
    dst.sort();
}

#[derive(Debug, Clone, PartialEq)]
pub(super) struct LambdaClosure {
    pub(super) params: Vec<Param>,
    pub(super) body: LambdaBody,
    pub(super) captured_bindings: BTreeMap<String, Vec<Binding>>,
    pub(super) captured_reprs: BTreeMap<String, String>,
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
    /// If true, every XOR derivation of this sample is an RFC 8446 §5.3 nonce schedule.
    pub(super) verified_nonce_schedule: bool,
}

#[derive(Debug, Clone, Default)]
pub(super) struct NonceEnv {
    pub(super) samples: BTreeMap<SampleId, NonceSampleInfo>,
    /// May-alias map from variable name to sample bindings (supports `if sel then r1 else r2`).
    pub(super) bindings: BTreeMap<String, Vec<Binding>>,
    /// Nested container bindings (`box[0]`, `xs[0]`, `tup[0]`).
    pub(super) containers: BTreeMap<String, BTreeMap<Vec<ContainerKey>, Vec<Binding>>>,
    /// Ciphertext variables -> sample ids and origins whose pad encrypted them.
    pub(super) ct_bindings: BTreeMap<String, CtMap>,
    /// Nested container ciphertext bindings.
    pub(super) container_cts: BTreeMap<String, BTreeMap<Vec<ContainerKey>, CtMap>>,
    /// Known concrete lengths of list containers (for concat and `.push()` indexing).
    pub(super) container_lens: BTreeMap<String, usize>,
    /// Local constant environment for slice-bound and dead-branch folding.
    pub(super) consts: BTreeMap<String, i64>,
    /// Monotone per-variable write generation counter (distinguishes `m = m1` from `m = m2`).
    pub(super) var_versions: BTreeMap<String, usize>,
    /// Local lambda closures evaluated at call site `loop_depth` (`R5-SYN-01` / `EXT-GW5-198`).
    pub(super) lambdas: BTreeMap<String, Vec<LambdaClosure>>,
    /// Call-site expression representation overrides for lambda parameter substitution.
    pub(super) repr_overrides: BTreeMap<String, String>,
    /// Most recent protocol wire value (`A -> B: msg`) for renamed `Recv` aliases.
    pub(super) last_sent: Option<Expr>,
    /// Cross-function domain-separated constant-XOR pad uses: `(sample, const_key) -> callees`.
    pub(super) domain_pad_uses: BTreeMap<(SampleId, String), BTreeSet<String>>,
}

impl NonceEnv {
    /// Merge only recorded uses for all samples from another environment.
    pub(super) fn absorb_uses_from(&mut self, other: &NonceEnv) {
        self.absorb_sample_uses(other, false);
        for (k, v) in &other.ct_bindings {
            merge_ct_map(self.ct_bindings.entry(k.clone()).or_default(), v);
        }
    }

    /// Merge only recorded uses for samples already present in `self` (used by `OnHandler`).
    pub(super) fn absorb_sample_uses_only(&mut self, other: &NonceEnv) {
        self.absorb_sample_uses(other, true);
    }

    fn absorb_sample_uses(&mut self, other: &NonceEnv, existing_only: bool) {
        for (id, info) in &other.samples {
            let Some(entry) = self.samples.get_mut(id) else {
                if !existing_only {
                    self.samples.insert(*id, info.clone());
                }
                continue;
            };
            for (sp, desc, range) in &info.sink_uses {
                if !entry.sink_uses.iter().any(|(s, d, r)| {
                    s.start == sp.start && s.end == sp.end && d == desc && r == range
                }) {
                    entry.sink_uses.push((*sp, desc.clone(), *range));
                }
            }
            for (sp, pt, range) in &info.otp_plaintexts {
                if !entry.otp_plaintexts.iter().any(|(s, p, r)| {
                    s.start == sp.start && s.end == sp.end && p == pt && r == range
                }) {
                    entry.otp_plaintexts.push((*sp, pt.clone(), *range));
                }
            }
            entry
                .otp_ciphertexts
                .extend(info.otp_ciphertexts.iter().cloned());
        }
        for ((sid, ck), callees) in &other.domain_pad_uses {
            if !existing_only || self.samples.contains_key(sid) {
                self.domain_pad_uses
                    .entry((*sid, ck.clone()))
                    .or_default()
                    .extend(callees.iter().cloned());
            }
        }
    }

    /// Commutative, arm-order-independent merge across 2+ control-flow branches (`EXT-GW5-135`).
    pub(super) fn merge_multi_branches(
        &mut self,
        branches: &[NonceEnv],
        next_var_version: &mut usize,
    ) {
        if branches.is_empty() {
            return;
        }
        for br in branches {
            self.absorb_uses_from(br);
        }

        // Union bindings/containers, preserving `may_alias = false` only for exact must-aliases.
        let mut next_bindings: BTreeMap<String, Vec<Binding>> = BTreeMap::new();
        let mut all_bind_keys = BTreeSet::new();
        for br in branches {
            all_bind_keys.extend(br.bindings.keys().cloned());
        }
        for k in all_bind_keys {
            let mut merged = merge_branch_binding_lists(
                branches.iter().map(|br| br.bindings.get(&k).map(Vec::as_slice)),
            );
            merged.sort();
            if !merged.is_empty() {
                next_bindings.insert(k, merged);
            }
        }
        self.bindings = next_bindings;

        let mut next_containers: BTreeMap<String, BTreeMap<Vec<ContainerKey>, Vec<Binding>>> =
            BTreeMap::new();
        let mut all_container_keys: BTreeSet<(String, Vec<ContainerKey>)> = BTreeSet::new();
        for br in branches {
            for (var, entries) in &br.containers {
                for path in entries.keys() {
                    all_container_keys.insert((var.clone(), path.clone()));
                }
            }
        }
        for (var, path) in all_container_keys {
            let merged = merge_branch_binding_lists(
                branches
                    .iter()
                    .map(|br| br.containers.get(&var).and_then(|m| m.get(&path)).map(Vec::as_slice)),
            );
            if !merged.is_empty() {
                next_containers.entry(var).or_default().insert(path, merged);
            }
        }
        self.containers = next_containers;

        // Must-be-ciphertext intersection across all branches.
        let first = &branches[0];
        let mut next_ct: BTreeMap<String, CtMap> = BTreeMap::new();
        for (k, fv) in &first.ct_bindings {
            let mut inter = fv.clone();
            for br in &branches[1..] {
                match br.ct_bindings.get(k) {
                    Some(bv) => inter = intersect_ct_map(&inter, bv),
                    None => {
                        inter.clear();
                        break;
                    }
                }
            }
            if !inter.is_empty() {
                next_ct.insert(k.clone(), inter);
            }
        }
        self.ct_bindings = next_ct;

        let mut next_container_cts: BTreeMap<String, BTreeMap<Vec<ContainerKey>, CtMap>> =
            BTreeMap::new();
        for (var, fentries) in &first.container_cts {
            for (path, fv) in fentries {
                let mut inter = fv.clone();
                for br in &branches[1..] {
                    match br.container_cts.get(var).and_then(|m| m.get(path)) {
                        Some(bv) => inter = intersect_ct_map(&inter, bv),
                        None => {
                            inter.clear();
                            break;
                        }
                    }
                }
                if !inter.is_empty() {
                    next_container_cts
                        .entry(var.clone())
                        .or_default()
                        .insert(path.clone(), inter);
                }
            }
        }
        self.container_cts = next_container_cts;

        // Must-agree constants and container lengths intersection.
        let mut next_consts = BTreeMap::new();
        for (k, fv) in &first.consts {
            if branches[1..].iter().all(|br| br.consts.get(k) == Some(fv)) {
                next_consts.insert(k.clone(), *fv);
            }
        }
        self.consts = next_consts;

        let mut next_lens = BTreeMap::new();
        for (k, fv) in &first.container_lens {
            if branches[1..].iter().all(|br| br.container_lens.get(k) == Some(fv)) {
                next_lens.insert(k.clone(), *fv);
            }
        }
        self.container_lens = next_lens;

        // Union lambda closures across branches (arm-order independent, deduped).
        let mut next_lambdas: BTreeMap<String, Vec<LambdaClosure>> = BTreeMap::new();
        for br in branches {
            for (name, closures) in &br.lambdas {
                let dst = next_lambdas.entry(name.clone()).or_default();
                for c in closures {
                    if !dst.contains(c) {
                        dst.push(c.clone());
                    }
                }
            }
        }
        self.lambdas = next_lambdas;

        // Assign a fresh generation if branches disagree on a variable's version.
        let mut all_ver_keys = BTreeSet::new();
        for br in branches {
            all_ver_keys.extend(br.var_versions.keys().cloned());
        }
        let mut next_versions = BTreeMap::new();
        for k in all_ver_keys {
            let fv = first.var_versions.get(&k).copied().unwrap_or(0);
            if branches[1..]
                .iter()
                .all(|br| br.var_versions.get(&k).copied().unwrap_or(0) == fv)
            {
                next_versions.insert(k, fv);
            } else {
                *next_var_version += 1;
                next_versions.insert(k, *next_var_version);
            }
        }
        self.var_versions = next_versions;
    }
}

fn merge_branch_binding_lists<'a>(
    lists: impl IntoIterator<Item = Option<&'a [Binding]>>,
) -> Vec<Binding> {
    let all: Vec<Option<&[Binding]>> = lists.into_iter().collect();
    let mut sample_ids = BTreeSet::new();
    for bs in all.iter().flatten() {
        for b in *bs {
            sample_ids.insert(b.sample);
        }
    }
    let mut out = Vec::new();
    for sid in sample_ids {
        let mut in_all = true;
        let mut ref_range: Option<SliceRange> = None;
        let mut exact_same = true;
        let mut combined_range: Option<SliceRange> = None;
        for slot in &all {
            match slot.and_then(|bs| bs.iter().find(|b| b.sample == sid)) {
                Some(b) => {
                    if b.may_alias {
                        exact_same = false;
                    }
                    match ref_range {
                        None => ref_range = Some(b.range),
                        Some(rr) if rr != b.range => exact_same = false,
                        _ => {}
                    }
                    combined_range = Some(match combined_range {
                        None => b.range,
                        Some(cr) => cr.union(&b.range),
                    });
                }
                None => {
                    in_all = false;
                    exact_same = false;
                }
            }
        }
        if let Some(range) = combined_range {
            out.push(Binding {
                sample: sid,
                range,
                may_alias: !(in_all && exact_same),
            });
        }
    }
    out
}
