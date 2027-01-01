use super::builders::var;
use crate::lang::{
    bitvec_width_at_least, bitvec_width_covers, is_const_tag_symbol, is_untyped_free_symbol,
    parse_dist_token, parse_group_order_tag, CryptoAnalysis, CryptoLang, DomainSize, DomainType,
    Sort, DEFAULT_GAME_MESSAGE_BITS,
};
use egg::{Condition, EGraph, Subst, Var};

// ── Semantic Side-Condition Checkers for `egg` ──────────────────────────────

/// Guard enforcing sort soundness on algebraic, group, and package rules so that
/// `BitVec` rules never fire on `Group`/`ZMod`/`Pkg`/`Conflict`, `Group` rules never fire
/// on `BitVec`/`ZMod`/`Pkg`/`Conflict`, `ZMod` rules never fire on `Group`/`BitVec`/`Pkg`/`Conflict`,
/// and `Pkg` rules never fire on non-`Pkg`/`Conflict` e-classes.
#[derive(Debug, Clone)]
pub(super) struct SortGuard {
    root_sort: Sort,
    var_sorts: Option<Vec<(Var, Sort)>>,
}

impl SortGuard {
    pub(super) fn uniform(sort: Sort, vars: &[&str]) -> Self {
        Self {
            root_sort: sort,
            var_sorts: vars.iter().map(|v| var(v).map(|vr| (vr, sort))).collect(),
        }
    }

    pub(super) fn mixed(root_sort: Sort, vars: &[(&str, Sort)]) -> Self {
        Self {
            root_sort,
            var_sorts: vars.iter().map(|(v, s)| var(v).map(|vr| (vr, *s))).collect(),
        }
    }
}

impl Condition<CryptoLang, CryptoAnalysis> for SortGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        let Some(var_sorts) = &self.var_sorts else {
            return false;
        };
        let is_gid_class = |id: egg::Id| -> bool {
            egraph[id].nodes.iter().any(|n| matches!(n, CryptoLang::GId))
        };
        let eff_sort = |id: egg::Id, expected: Sort| {
            let d = &egraph[id].data;
            if d.constant.is_some()
                && !d.const_conflict
                && d.sort == Sort::Conflict
                && matches!(expected, Sort::BitVec | Sort::ZMod)
            {
                Sort::Unknown
            } else if matches!(expected, Sort::Group | Sort::GroupGT) && is_gid_class(id) {
                expected
            } else {
                d.sort
            }
        };
        // For general group rules (root_sort == Sort::Group), allow homogeneous Group OR
        // homogeneous GroupGT, while pairing rules specify Sort::GroupGT explicitly so
        // GroupGT inputs cannot enter Pairing.
        let target_group_sort = if self.root_sort == Sort::Group
            && (egraph[eclass].data.sort == Sort::GroupGT
                || var_sorts
                    .iter()
                    .any(|(v, s)| *s == Sort::Group && egraph[subst[*v]].data.sort == Sort::GroupGT))
        {
            Sort::GroupGT
        } else {
            self.root_sort
        };
        let resolve_expected = |expected: Sort| {
            if self.root_sort == Sort::Group && expected == Sort::Group {
                target_group_sort
            } else {
                expected
            }
        };

        let root_expected = resolve_expected(self.root_sort);
        if !eff_sort(eclass, root_expected).is_compatible(root_expected) {
            return false;
        }
        let mut seen_bitvec_width: Option<DomainSize> = None;
        let mut seen_zmod: Option<DomainSize> = None;
        let mut check_domain = |id: egg::Id, expected: Sort| -> bool {
            let d = &egraph[id].data;
            match (expected, d.domain) {
                (Sort::BitVec, Some(DomainType::BitVec(w))) => {
                    if let Some(prev) = seen_bitvec_width {
                        if prev != w {
                            return false;
                        }
                    } else {
                        seen_bitvec_width = Some(w);
                    }
                }
                (Sort::ZMod, Some(DomainType::ZMod(q) | DomainType::ZqStar(q))) => {
                    if let Some(prev) = seen_zmod {
                        if prev != q {
                            return false;
                        }
                    } else {
                        seen_zmod = Some(q);
                    }
                }
                _ => {}
            }
            true
        };
        if matches!(root_expected, Sort::BitVec | Sort::ZMod)
            && !check_domain(eclass, root_expected)
        {
            return false;
        }
        for (v, expected) in var_sorts {
            let exp = resolve_expected(*expected);
            if !eff_sort(subst[*v], exp).is_compatible(exp) {
                return false;
            }
            if matches!(exp, Sort::BitVec | Sort::ZMod) && !check_domain(subst[*v], exp) {
                return false;
            }
        }
        true
    }
}

/// Fail-closed guard for rules lacking required semantic preconditions in untyped syntax.
#[derive(Debug, Clone)]
pub(super) struct NeverGuard;

impl Condition<CryptoLang, CryptoAnalysis> for NeverGuard {
    fn check(
        &self,
        _egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        _subst: &Subst,
    ) -> bool {
        false
    }
}

/// Guard for `rw_gexp_add`, `rw_gexp_mul`, `rw_grp_exp_neg`, `rw_commit_pedersen_hom`:
/// enforces `SortGuard` plus group-order compatibility (concrete small `ZMod(q)` exponents
/// require an explicit matching `$grp$q` order tag on the group base).
#[derive(Debug, Clone)]
pub(super) struct GroupExpOrderGuard {
    pub(super) sort_guard: SortGuard,
    pub(super) base_var: Option<Option<Var>>,
    pub(super) exp_vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for GroupExpOrderGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        if !self.sort_guard.check(egraph, eclass, subst) {
            return false;
        }
        let base_order = match self.base_var {
            Some(Some(bv)) => egraph[subst[bv]]
                .data
                .symbol
                .and_then(|s| parse_group_order_tag(s.as_str())),
            Some(None) => return false,
            None => None,
        };
        for &ev in &self.exp_vars {
            let Some(ev) = ev else {
                return false;
            };
            if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = egraph[subst[ev]].data.domain {
                if let DomainSize::Concrete(c) = q {
                    if base_order != Some(c) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// Guard for `rw_ntt_intt_inv` / `rw_intt_ntt_inv`: requires `?x` to be a canonical
/// NTT polynomial/vector domain (never a bare integer scalar, `0`, or arbitrary untyped list).
#[derive(Debug, Clone)]
pub(super) struct NttPolyGuard {
    pub(super) x: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for NttPolyGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        let Some(x) = self.x else {
            return false;
        };
        let sg = SortGuard::uniform(Sort::ZMod, &["?x"]);
        if !sg.check(egraph, eclass, subst) {
            return false;
        }
        let xid = subst[x];
        if egraph[xid].data.constant.is_some() {
            return false;
        }
        // Only allow explicitly canonical NTT-ring polynomial symbols/terms (e.g. tagged `$ntt$`
        // or produced by `ntt`/`intt`), never arbitrary untyped lists or scalar integers.
        egraph[xid].nodes.iter().any(|n| match n {
            CryptoLang::Ntt(_) | CryptoLang::Intt(_) => true,
            CryptoLang::Symbol(sym) => sym.as_str().contains("$ntt$"),
            _ => false,
        })
    }
}

/// Guard for `rw_aead_aad_mismatch_reject`: requires `?ad1` and `?ad2` to be provably distinct
/// concrete constant values (numeric constants or literal string/bytes tags), NEVER unconstrained
/// free variables that could alias at runtime (`R3-PRV-05`), and requires dropped arguments
/// (`pure_vars`) to be pure (`RT2-2-3`).
#[derive(Debug, Clone)]
pub(super) struct DistinctConstTagsGuard {
    pub(super) t1: Option<Var>,
    pub(super) t2: Option<Var>,
    pub(super) pure_vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for DistinctConstTagsGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        for &pv in &self.pure_vars {
            let Some(pv) = pv else {
                return false;
            };
            if !egraph.analysis.facts.is_pure_eclass(egraph, subst[pv]) {
                return false;
            }
        }
        let (Some(t1), Some(t2)) = (self.t1, self.t2) else {
            return false;
        };
        let id1 = subst[t1];
        let id2 = subst[t2];
        if id1 == id2 {
            return false;
        }
        let d1 = &egraph[id1].data;
        let d2 = &egraph[id2].data;
        if let (Some(c1), Some(c2)) = (d1.constant, d2.constant) {
            return !d1.const_conflict && !d2.const_conflict && c1 != c2;
        }
        if let (Some(s1), Some(s2)) = (d1.symbol, d2.symbol) {
            return is_const_tag_symbol(s1.as_str())
                && is_const_tag_symbol(s2.as_str())
                && s1 != s2;
        }
        false
    }
}

/// Guard requiring all specified metavariables to be pure (`RT2-2-3`).
#[derive(Debug, Clone)]
pub(super) struct PureVarsGuard {
    pub(super) vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for PureVarsGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        self.vars.iter().all(|&v| {
            v.is_some_and(|v| egraph.analysis.facts.is_pure_eclass(egraph, subst[v]))
        })
    }
}

/// Extract canonical key-pair provenance `<id>` from `<role>$kp$<id>` where `<id>` is
/// non-empty ASCII alphanumeric/underscore (exact 1-to-1 mirror of `CryptoExpr.lean`, `RT3-2-1`).
pub(crate) fn extract_canonical_key_pair_id<'a>(role: &str, name: &'a str) -> Option<&'a str> {
    let rest = name.strip_prefix(role)?.strip_prefix("$kp$")?;
    if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        Some(rest)
    } else {
        None
    }
}

/// Guard for key-pair dependent rules (`rw_tdp_*`, `rw_kem_encaps_decaps_roundtrip`,
/// `rw_*_rerand_dec`): requires `?pk` and `?sk` to carry exact canonical `<role>$kp$<id>`
/// provenance tags with matching `<id>`, AND requires all `pure_vars` to be pure (`DEEP-KRN-13`, `RT3-2-1`).
#[derive(Debug, Clone)]
pub(super) struct KeyPairGuard {
    pub(super) pk: Option<Var>,
    pub(super) sk: Option<Var>,
    pub(super) pk_role: &'static str,
    pub(super) sk_role: &'static str,
    pub(super) pure_vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for KeyPairGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        for &pv in &self.pure_vars {
            let Some(pv) = pv else {
                return false;
            };
            if !egraph.analysis.facts.is_pure_eclass(egraph, subst[pv]) {
                return false;
            }
        }
        let (Some(pk), Some(sk)) = (self.pk, self.sk) else {
            return false;
        };
        let Some(pk_sym) = egraph[subst[pk]].data.symbol else {
            return false;
        };
        let Some(sk_sym) = egraph[subst[sk]].data.symbol else {
            return false;
        };
        match (
            extract_canonical_key_pair_id(self.pk_role, pk_sym.as_str()),
            extract_canonical_key_pair_id(self.sk_role, sk_sym.as_str()),
        ) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
    }
}

/// Guard for `rw_effect_sample_swap` (`KI-02` Part 1):
/// `(effect_bind ?y ?e (sample ?x ?d ?b))` <-> `(sample ?x ?d (effect_bind ?y ?e ?b))`
/// when `?x != ?y`, `?x ∉ fv(?e)`, and `?y ∉ fv(?d)`.
#[derive(Debug, Clone)]
pub(super) struct EffectSampleSwapGuard {
    pub(super) x: Option<Var>,
    pub(super) d: Option<Var>,
    pub(super) y: Option<Var>,
    pub(super) e: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for EffectSampleSwapGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        let (Some(x), Some(d), Some(y), Some(e)) = (self.x, self.d, self.y, self.e) else {
            return false;
        };
        let Some(sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        let Some(sy) = egraph[subst[y]].data.symbol else {
            return false;
        };
        if sx == sy || subst[x] == subst[y] {
            return false;
        }
        if egraph[subst[e]].data.free_vars.contains(&sx) {
            return false;
        }
        if egraph[subst[d]].data.free_vars.contains(&sy) {
            return false;
        }
        true
    }
}

/// Guard for typed uniform-mask elimination (`rw_otp_mask_elim`, add/mul mask rules,
/// and `rw_kem_implicit_reject_uniform`). Requires a bare key symbol, independence from
/// the message, a *known typed* uniform distribution, and matching width/modulus.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum MaskElimKind {
    Xor,
    Add,
    Mul,
}

#[derive(Debug, Clone)]
pub(super) struct MaskElimGuard {
    pub(super) key: Option<Var>,
    pub(super) msg: Option<Var>,
    pub(super) dist: Option<Var>,
    pub(super) kind: MaskElimKind,
}

impl Condition<CryptoLang, CryptoAnalysis> for MaskElimGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(key), Some(msg), Some(dist)) = (self.key, self.msg, self.dist) else {
            return false;
        };
        let key_id = subst[key];
        let msg_id = subst[msg];
        let Some(key_sym) = egraph[key_id].data.symbol else {
            return false;
        };
        if egraph[msg_id].data.free_vars.contains(&key_sym) {
            return false;
        }
        let msg_count = egraph[msg_id].data.var_counts.get(&key_sym).copied().unwrap_or(0);
        if msg_count != 0 {
            return false;
        }
        let Some(dist_sym) = egraph[subst[dist]].data.symbol else {
            return false;
        };
        let Some(key_dom) = parse_dist_token(dist_sym.as_str()) else {
            return false;
        };
        let msg_dom = egraph[msg_id].data.domain;
        match self.kind {
            MaskElimKind::Xor => {
                let DomainType::BitVec(kw) = key_dom else { return false };
                match msg_dom {
                    Some(DomainType::BitVec(mw)) => bitvec_width_covers(kw, mw),
                    None => egraph[msg_id]
                        .data
                        .symbol
                        .is_some_and(|s| is_untyped_free_symbol(s.as_str()))
                        && bitvec_width_at_least(kw, DEFAULT_GAME_MESSAGE_BITS),
                    _ => false,
                }
            }
            MaskElimKind::Add => {
                let DomainType::ZMod(kq) = key_dom else { return false };
                match msg_dom {
                    Some(DomainType::ZMod(mq)) => mq == kq,
                    _ => false,
                }
            }
            MaskElimKind::Mul => {
                let DomainType::ZqStar(q) = key_dom else { return false };
                let domain_ok = match msg_dom {
                    Some(DomainType::ZMod(mq) | DomainType::ZqStar(mq)) => mq == q,
                    None => true,
                    _ => false,
                };
                // W1-P2-27: Never run `gcd` on a symbolic modulus hash tag!
                let Some(concrete_q) = q.concrete() else {
                    return false;
                };
                concrete_q > 0
                    && domain_ok
                    && egraph[msg_id]
                        .data
                        .constant
                        .is_some_and(|c| c != 0 && gcd_u64(c.unsigned_abs(), concrete_q) == 1)
            }
        }
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
