use crate::lang::{CryptoAnalysis, CryptoLang};
use egg::{
    Applier, Condition, ConditionalApplier, EGraph, ENodeOrVar, Language, Pattern, PatternAst,
    Rewrite, Subst, Symbol, Var,
};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

pub(super) fn var(name: &str) -> Option<Var> {
    Var::from_str(name).ok()
}

fn pat(s: &str) -> Option<Pattern<CryptoLang>> {
    s.parse().ok()
}

fn count_pat_vars_rec(
    pat: &PatternAst<CryptoLang>,
    id: egg::Id,
    counts: &mut BTreeMap<Var, usize>,
) {
    match &pat[id] {
        ENodeOrVar::Var(v) => {
            *counts.entry(*v).or_insert(0) += 1;
        }
        ENodeOrVar::ENode(node) => {
            for &ch in node.children() {
                count_pat_vars_rec(pat, ch, counts);
            }
        }
    }
}

/// Returns every metavariable whose syntactic occurrence count differs from 1 on either side
/// (i.e. duplicated, contracted, or erased by the rewrite). Traverses from the root rather
/// than iterating the hash-consed `PatternAst` slice so repeated `Var` nodes are counted
/// accurately (`RT-W14-13`).
pub(crate) fn non_linear_meta_vars_ast(
    lhs: &PatternAst<CryptoLang>,
    rhs: &PatternAst<CryptoLang>,
) -> Vec<Var> {
    let mut lc: BTreeMap<Var, usize> = BTreeMap::new();
    let mut rc: BTreeMap<Var, usize> = BTreeMap::new();
    if let Some(len) = lhs.as_ref().len().checked_sub(1) {
        count_pat_vars_rec(lhs, egg::Id::from(len), &mut lc);
    }
    if let Some(len) = rhs.as_ref().len().checked_sub(1) {
        count_pat_vars_rec(rhs, egg::Id::from(len), &mut rc);
    }
    let mut all_vars: BTreeSet<Var> = BTreeSet::new();
    all_vars.extend(lc.keys().copied());
    all_vars.extend(rc.keys().copied());
    all_vars
        .into_iter()
        .filter(|v| lc.get(v).copied().unwrap_or(0) != 1 || rc.get(v).copied().unwrap_or(0) != 1)
        .collect()
}

struct PureNonLinearGuard<C> {
    pure_vars: Vec<Var>,
    inner: C,
}

impl<C: Condition<CryptoLang, CryptoAnalysis>> Condition<CryptoLang, CryptoAnalysis>
    for PureNonLinearGuard<C>
{
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        if !self
            .pure_vars
            .iter()
            .all(|v| egraph.analysis.facts.is_pure_eclass(egraph, subst[*v]))
        {
            return false;
        }
        self.inner.check(egraph, eclass, subst)
    }
}

struct TrueGuard;

impl Condition<CryptoLang, CryptoAnalysis> for TrueGuard {
    fn check(
        &self,
        _egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        _subst: &Subst,
    ) -> bool {
        true
    }
}

pub(super) fn mk_rw(name: &str, lhs: &str, rhs: &str) -> Option<Rewrite<CryptoLang, CryptoAnalysis>> {
    let lhs_pat = pat(lhs)?;
    let rhs_pat = pat(rhs)?;
    let pure_vars = non_linear_meta_vars_ast(&lhs_pat.ast, &rhs_pat.ast);
    if pure_vars.is_empty() {
        Rewrite::new(name, lhs_pat, rhs_pat).ok()
    } else {
        let applier = ConditionalApplier {
            condition: PureNonLinearGuard {
                pure_vars,
                inner: TrueGuard,
            },
            applier: rhs_pat,
        };
        Rewrite::new(name, lhs_pat, applier).ok()
    }
}

pub(super) fn mk_cond_rw<C>(
    name: &str,
    lhs: &str,
    rhs: &str,
    cond: C,
) -> Option<Rewrite<CryptoLang, CryptoAnalysis>>
where
    C: Condition<CryptoLang, CryptoAnalysis> + Send + Sync + 'static,
{
    let lhs_pat = pat(lhs)?;
    let rhs_pat = pat(rhs)?;
    let pure_vars = non_linear_meta_vars_ast(&lhs_pat.ast, &rhs_pat.ast);
    if pure_vars.is_empty() {
        let applier = ConditionalApplier {
            condition: cond,
            applier: rhs_pat,
        };
        Rewrite::new(name, lhs_pat, applier).ok()
    } else {
        let applier = ConditionalApplier {
            condition: PureNonLinearGuard {
                pure_vars,
                inner: cond,
            },
            applier: rhs_pat,
        };
        Rewrite::new(name, lhs_pat, applier).ok()
    }
}

/// Suffix appended to reverse direction rules inside `egg` so explanations cleanly map
/// back to `(canonical_rule_id, "backward")`.
pub const REV_SUFFIX: &str = "__rev";

/// Map an internal `egg` rule symbol back to `(canonical_rule_id, direction)`.
pub fn decode_egg_rule_name(sym: Symbol) -> (String, &'static str) {
    let raw = sym.as_str();
    if let Some(base) = raw.strip_suffix(REV_SUFFIX) {
        (base.to_string(), "backward")
    } else {
        (raw.to_string(), "forward")
    }
}

// Keep unused import check clean if Applier isn't directly referenced elsewhere.
#[allow(dead_code)]
fn _check_applier_bound<A: Applier<CryptoLang, CryptoAnalysis>>() {}
