use super::guards_basic::SortGuard;
use crate::lang::{
    parse_dist_token, parse_group_order_tag, CryptoAnalysis, CryptoLang, DomainSize, DomainType,
    Sort,
};
use egg::{Condition, EGraph, Subst, Symbol, Var};

/// Guard for `rw_gexp_blind`:
/// `?r` must be a bare symbol, not free in `?g` or `?x`, and multiplicity == 1 in body.
#[derive(Debug, Clone)]
pub(super) struct GExpBlindGuard {
    pub(super) rand: Option<Var>,
    pub(super) base: Option<Var>,
    pub(super) exp_other: Option<Var>,
    pub(super) dist: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for GExpBlindGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(rand), Some(base), Some(exp_other), Some(dist)) =
            (self.rand, self.base, self.exp_other, self.dist)
        else {
            return false;
        };
        let Some(r_sym) = egraph[subst[rand]].data.symbol else {
            return false;
        };
        let base_d = &egraph[subst[base]].data;
        let other_d = &egraph[subst[exp_other]].data;
        if base_d.free_vars.contains(&r_sym) || other_d.free_vars.contains(&r_sym) {
            return false;
        }
        let extra = base_d.var_counts.get(&r_sym).copied().unwrap_or(0)
            + other_d.var_counts.get(&r_sym).copied().unwrap_or(0);
        if extra != 0 {
            return false;
        }
        let Some(dist_sym) = egraph[subst[dist]].data.symbol else {
            return false;
        };
        let Some(DomainType::ZMod(q)) = parse_dist_token(dist_sym.as_str()) else {
            return false;
        };
        if !matches!(other_d.domain, Some(DomainType::ZMod(qm)) if qm == q) {
            return false;
        }
        // Require `ord(g) == q`: symbolic `Z_q` matches the group's scalar order;
        // concrete `ZMod(q)` requires an explicit matching `$grp$q` order tag on `?g`.
        match q {
            DomainSize::Symbolic(_) => true,
            DomainSize::Concrete(c) => {
                base_d
                    .symbol
                    .and_then(|s| parse_group_order_tag(s.as_str()))
                    == Some(c)
            }
        }
    }
}

/// Guard for `rw_dead_sample_elim` / `rw_dead_sample_elim_zq`:
/// `?k` must be a bare symbol and must not appear free in `?body`.
#[derive(Debug, Clone)]
pub(super) struct DeadSampleGuard {
    pub(super) key: Option<Var>,
    pub(super) body: Option<Var>,
    pub(super) dist: Option<Var>,
    pub(super) bitvec: bool,
}

impl Condition<CryptoLang, CryptoAnalysis> for DeadSampleGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(key), Some(body), Some(dist)) = (self.key, self.body, self.dist) else {
            return false;
        };
        let Some(k_sym) = egraph[subst[key]].data.symbol else {
            return false;
        };
        if egraph[subst[body]].data.free_vars.contains(&k_sym) {
            return false;
        }
        let Some(dist_sym) = egraph[subst[dist]].data.symbol else {
            return false;
        };
        match (self.bitvec, parse_dist_token(dist_sym.as_str())) {
            (true, Some(DomainType::BitVec(w))) => w.is_positive_or_symbolic(),
            (false, Some(DomainType::ZMod(q))) => q.is_positive_or_symbolic(),
            _ => false,
        }
    }
}

/// Guard for `rw_sample_unused_elim`:
/// `?k` must be a bare symbol, `?d` must be a non-uniform general distribution (so `U`/`Zq`
/// continue to fire `rw_dead_sample_elim` / `rw_dead_sample_elim_zq`), and `?k` must not
/// appear free in `?body`.
#[derive(Debug, Clone)]
pub(super) struct UnusedSampleGuard {
    pub(super) key: Option<Var>,
    pub(super) dist: Option<Var>,
    pub(super) body: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for UnusedSampleGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(key), Some(dist), Some(body)) = (self.key, self.dist, self.body) else {
            return false;
        };
        let Some(k_sym) = egraph[subst[key]].data.symbol else {
            return false;
        };
        let dist_id = subst[dist];
        if egraph[dist_id].data.is_uniform {
            return false;
        }
        if egraph[subst[body]].data.free_vars.contains(&k_sym) {
            return false;
        }
        // Only eliminate non-uniform unused samples when the distribution is provably pure
        // and explicitly marked non-empty (never drop effectful calls or empty/arbitrary dists).
        if !egraph.analysis.facts.is_pure_eclass(egraph, dist_id) {
            return false;
        }
        egraph[dist_id]
            .data
            .symbol
            .is_some_and(|s| s.as_str().starts_with("$dist$nonempty$"))
    }
}

/// Guard for `rw_bv_rotl_rotr_inv`: root and `?x` must be BitVec-compatible, and `?k` must be
/// Unknown / ZMod / BitVec (not Group / Dist / Pkg / Conflict).
#[derive(Debug, Clone)]
pub(super) struct RotGuard {
    pub(super) val: Option<Var>,
    pub(super) shift: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RotGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(val), Some(shift)) = (self.val, self.shift) else {
            return false;
        };
        if !egraph[eclass].data.sort.is_compatible(Sort::BitVec) {
            return false;
        }
        if !egraph[subst[val]].data.sort.is_compatible(Sort::BitVec) {
            return false;
        }
        matches!(
            egraph[subst[shift]].data.sort,
            Sort::Unknown | Sort::ZMod | Sort::BitVec
        )
    }
}

/// Guard for `rw_sample_commute`:
/// `?a` and `?b` must be distinct bare symbols, `?a` not free in `?db`, `?b` not free in `?da`.
#[derive(Debug, Clone)]
pub(super) struct SampleCommuteGuard {
    pub(super) a: Option<Var>,
    pub(super) da: Option<Var>,
    pub(super) b: Option<Var>,
    pub(super) db: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for SampleCommuteGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(a), Some(da), Some(b), Some(db)) = (self.a, self.da, self.b, self.db) else {
            return false;
        };
        let Some(sa) = egraph[subst[a]].data.symbol else {
            return false;
        };
        let Some(sb) = egraph[subst[b]].data.symbol else {
            return false;
        };
        if sa == sb || subst[a] == subst[b] {
            return false;
        }
        if egraph[subst[db]].data.free_vars.contains(&sa) {
            return false;
        }
        if egraph[subst[da]].data.free_vars.contains(&sb) {
            return false;
        }
        true
    }
}

/// Guard for `rw_ro_domain_split`:
/// `?t1` and `?t2` must be distinct domain tag symbols (rejects colliding tags `t == t`).
#[derive(Debug, Clone)]
pub(super) struct DistinctTagsGuard {
    pub(super) t1: Option<Var>,
    pub(super) t2: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for DistinctTagsGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(t1), Some(t2)) = (self.t1, self.t2) else {
            return false;
        };
        let Some(s1) = egraph[subst[t1]].data.symbol else {
            return false;
        };
        let Some(s2) = egraph[subst[t2]].data.symbol else {
            return false;
        };
        s1 != s2 && subst[t1] != subst[t2]
    }
}

/// Anti-explosion guard for expanding MBA BitVec identities:
/// enforces `Sort::BitVec`, caps total MBA expansions per e-graph, and ensures each
/// `(rule, canonical_eclass)` expands at most once (skipping e-classes that already
/// contain the target operator shape).
#[derive(Debug, Clone)]
pub(super) struct MbaExpandGuard {
    rule_sym: Symbol,
    sort_guard: SortGuard,
    skip_if_has: MbaTargetKind,
}

#[derive(Debug, Clone, Copy)]
pub(super) enum MbaTargetKind {
    BAddWithMul2,
    BSubWithMul2,
    BAdd,
    BSub,
}

impl MbaExpandGuard {
    pub(super) fn new(rule_name: &str, vars: &[&str], skip_if_has: MbaTargetKind) -> Self {
        Self {
            rule_sym: Symbol::from(rule_name),
            sort_guard: SortGuard::uniform(Sort::BitVec, vars),
            skip_if_has,
        }
    }
}

impl Condition<CryptoLang, CryptoAnalysis> for MbaExpandGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        if !egraph.analysis.has_mba_arith {
            return false;
        }
        if !self.sort_guard.check(egraph, eclass, subst) {
            return false;
        }
        if egraph.analysis.mba_expansions_used >= egraph.analysis.mba_expand_budget {
            return false;
        }
        if egraph.total_size() >= 400 {
            return false;
        }
        let canon = egraph.find(eclass);
        if egraph.analysis.mba_expanded_classes.contains(&(self.rule_sym, canon)) {
            return false;
        }
        let already_present = match self.skip_if_has {
            MbaTargetKind::BAdd => egraph[canon]
                .nodes
                .iter()
                .any(|n| matches!(n, CryptoLang::BAdd(_))),
            MbaTargetKind::BSub => egraph[canon]
                .nodes
                .iter()
                .any(|n| matches!(n, CryptoLang::BSub(_))),
            MbaTargetKind::BAddWithMul2 => egraph[canon].nodes.iter().any(|n| {
                if let CryptoLang::BAdd([_, rhs]) = n {
                    egraph[*rhs]
                        .nodes
                        .iter()
                        .any(|rn| matches!(rn, CryptoLang::BMul(_)))
                } else {
                    false
                }
            }),
            MbaTargetKind::BSubWithMul2 => egraph[canon].nodes.iter().any(|n| {
                if let CryptoLang::BSub([_, rhs]) = n {
                    egraph[*rhs]
                        .nodes
                        .iter()
                        .any(|rn| matches!(rn, CryptoLang::BMul(_)))
                } else {
                    false
                }
            }),
        };
        if already_present {
            return false;
        }
        egraph.analysis.mba_expanded_classes.insert((self.rule_sym, canon));
        egraph.analysis.mba_expansions_used += 1;
        true
    }
}

/// Relational stateful-frame guard for `rw_frame_fresh_comm`:
/// requires distinct bare symbols `?a != ?b`, no data dependency between `?a`/`?eb` or `?b`/`?ea`,
/// AND `fresh(?a) ∧ fresh(?b) ∧ indep(?a, ?b)` provably derived in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
pub(super) struct RelationalFreshCommGuard {
    pub(super) a: Option<Var>,
    pub(super) ea: Option<Var>,
    pub(super) b: Option<Var>,
    pub(super) eb: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalFreshCommGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(a), Some(ea), Some(b), Some(eb)) = (self.a, self.ea, self.b, self.eb) else {
            return false;
        };
        let Some(sa) = egraph[subst[a]].data.symbol else {
            return false;
        };
        let Some(sb) = egraph[subst[b]].data.symbol else {
            return false;
        };
        if sa == sb || subst[a] == subst[b] {
            return false;
        }
        if egraph[subst[eb]].data.free_vars.contains(&sa) {
            return false;
        }
        if egraph[subst[ea]].data.free_vars.contains(&sb) {
            return false;
        }
        let facts = &egraph.analysis.facts;
        facts.is_fresh(sa) && facts.is_fresh(sb) && facts.are_indep(sa, sb)
    }
}

/// Relational guard for `rw_frame_disjoint_table_swap` and `rw_presample_reprogram_disjoint`:
/// requires distinct bare table/oracle symbols `?t1 != ?t2` AND `disjoint(dom(?t1), dom(?t2))`
/// provably derived in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
pub(super) struct RelationalDisjointTablesGuard {
    pub(super) t1: Option<Var>,
    pub(super) t2: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalDisjointTablesGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(t1), Some(t2)) = (self.t1, self.t2) else {
            return false;
        };
        let Some(s1) = egraph[subst[t1]].data.symbol else {
            return false;
        };
        let Some(s2) = egraph[subst[t2]].data.symbol else {
            return false;
        };
        if s1 == s2 || subst[t1] == subst[t2] {
            return false;
        }
        egraph.analysis.facts.are_disjoint(s1, s2)
    }
}

/// Relational guard for `rw_frame_indep_drop_unused`:
/// requires `?x` unused in `?body`, `?e` provably `pure`, and `?x` provably independent of
/// all free variables of `?body` in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
pub(super) struct RelationalIndepDropGuard {
    pub(super) x: Option<Var>,
    pub(super) e: Option<Var>,
    pub(super) body: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalIndepDropGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(x), Some(e), Some(body)) = (self.x, self.e, self.body) else {
            return false;
        };
        let Some(sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        let body_fvs = &egraph[subst[body]].data.free_vars;
        if body_fvs.contains(&sx) {
            return false;
        }
        let facts = &egraph.analysis.facts;
        facts.is_pure_eclass(egraph, subst[e]) && facts.is_indep_of_vars(sx, body_fvs)
    }
}

/// Relational guard for `rw_game_dead_assign_elim`:
/// requires `?x` unused in `?body` AND `?e` provably `pure` in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
pub(super) struct RelationalPureDeadAssignGuard {
    pub(super) x: Option<Var>,
    pub(super) e: Option<Var>,
    pub(super) body: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalPureDeadAssignGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(x), Some(e), Some(body)) = (self.x, self.e, self.body) else {
            return false;
        };
        let Some(sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        if egraph[subst[body]].data.free_vars.contains(&sx) {
            return false;
        }
        egraph.analysis.facts.is_pure_eclass(egraph, subst[e])
    }
}

/// Guard for `rw_game_alpha_rename`:
/// `?x` and `?y` must be bare symbols, `?y` not free in `?e`, and `?y` fresh (not reused).
#[derive(Debug, Clone)]
pub(super) struct GameAlphaRenameGuard {
    pub(super) x: Option<Var>,
    pub(super) y: Option<Var>,
    pub(super) e: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for GameAlphaRenameGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(x), Some(y), Some(e)) = (self.x, self.y, self.e) else {
            return false;
        };
        let Some(_sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        let Some(sy) = egraph[subst[y]].data.symbol else {
            return false;
        };
        if egraph[subst[e]].data.free_vars.contains(&sy) {
            return false;
        }
        !egraph.analysis.facts.is_reused(sy)
    }
}

/// Bounded single-step unroll guard for `rw_itree_reject_unroll` to prevent infinite recursion.
#[derive(Debug, Clone)]
pub(super) struct ItreeUnrollGuard;

impl Condition<CryptoLang, CryptoAnalysis> for ItreeUnrollGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, _subst: &Subst) -> bool {
        let canon = egraph.find(eclass);
        if egraph.analysis.itree_unrolled_classes.contains(&canon) {
            return false;
        }
        if egraph[canon]
            .nodes
            .iter()
            .any(|n| matches!(n, CryptoLang::ItreeBranch(_)))
        {
            return false;
        }
        egraph.analysis.itree_unrolled_classes.insert(canon);
        true
    }
}
