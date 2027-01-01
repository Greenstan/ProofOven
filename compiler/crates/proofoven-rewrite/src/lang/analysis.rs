use super::ast::CryptoLang;
use super::domain::{parse_dist_token, parse_typed_literal, parse_var_type_tag, DomainSize, DomainType, Sort};
use super::infer::infer_node_sort;
use crate::relational::RelationalFactStore;
use egg::{Analysis, DidMerge, EGraph, Id, Language, Symbol};
use std::collections::{BTreeMap, BTreeSet};

/// Semantic metadata carried by every e-class in `CryptoAnalysis`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CryptoData {
    /// Bare symbol name if this e-class represents a single syntactic symbol.
    pub symbol: Option<Symbol>,
    /// Minimal (intersection-sound) set of free variables across equivalent terms in this e-class.
    /// If `v` is NOT in `free_vars`, some equivalent term in this e-class has zero free uses of `v`.
    pub free_vars: BTreeSet<Symbol>,
    /// Lower bound on free syntactic multiplicity per variable across equivalent terms in this e-class.
    /// Missing key represents `0`.
    pub var_counts: BTreeMap<Symbol, usize>,
    /// Whether ANY term in this e-class contains an unguarded secret-like symbol escape (union-sound).
    pub has_secret_escape: bool,
    /// Whether ANY term in this e-class contains an effectful/impure operator or known impure symbol (union-sound).
    pub has_effect: bool,
    /// Domain tags observed inside oracle expressions in this e-class.
    pub domain_tags: BTreeSet<Symbol>,
    /// Constant integer value if uniquely known (flat lattice with `const_conflict` as top).
    pub constant: Option<i64>,
    /// True if two distinct constant values were merged into this e-class.
    pub const_conflict: bool,
    /// True if this e-class is a uniform distribution token (`U` or `Zq`).
    pub is_uniform: bool,
    /// Inferred cryptographic sort of this e-class.
    pub sort: Sort,
    /// Known typed domain (width/modulus) when all merged terms agree; `None` = unknown/conflicting.
    pub domain: Option<DomainType>,
}

/// E-class analysis tracking free variables, exact/minimal variable multiplicities,
/// domain tags, cryptographic sorts, secret-escape information, and the relational
/// stateful-frame Datalog fact store for guarded rewrites.
#[derive(Debug, Clone)]
pub struct CryptoAnalysis {
    /// Datalog-style relational fact store synchronized across saturation rounds.
    pub facts: RelationalFactStore,
    /// Hard ceiling on expanding MBA rule applications to prevent e-graph explosion.
    pub mba_expand_budget: usize,
    /// Number of expanding MBA rule applications executed so far in this e-graph.
    pub mba_expansions_used: usize,
    /// Tracks `(rule_symbol, canonical_eclass)` pairs already expanded by MBA rules.
    pub mba_expanded_classes: BTreeSet<(Symbol, Id)>,
    /// Tracks canonical e-classes already unrolled by `rw_itree_reject_unroll`.
    pub itree_unrolled_classes: BTreeSet<Id>,
    /// True when the e-graph contains explicit MBA arithmetic ops (`badd`/`bmul`/`bneg`).
    pub has_mba_arith: bool,
    /// True when the e-graph contains relational frame/table/game operators requiring Datalog sync.
    pub has_relational_ops: bool,
}

impl Default for CryptoAnalysis {
    fn default() -> Self {
        Self {
            facts: RelationalFactStore::new(),
            mba_expand_budget: 6,
            mba_expansions_used: 0,
            mba_expanded_classes: BTreeSet::new(),
            itree_unrolled_classes: BTreeSet::new(),
            has_mba_arith: false,
            has_relational_ops: false,
        }
    }
}

impl CryptoAnalysis {
    /// Create a `CryptoAnalysis` initialized with an explicit relational fact store.
    pub fn with_facts(facts: RelationalFactStore) -> Self {
        Self {
            facts,
            ..Self::default()
        }
    }
    fn add_counts(a: &BTreeMap<Symbol, usize>, b: &BTreeMap<Symbol, usize>) -> BTreeMap<Symbol, usize> {
        let mut out = a.clone();
        for (sym, count) in b {
            *out.entry(*sym).or_insert(0) += *count;
        }
        out
    }

    fn union_sets(a: &BTreeSet<Symbol>, b: &BTreeSet<Symbol>) -> BTreeSet<Symbol> {
        let mut out = a.clone();
        out.extend(b.iter().copied());
        out
    }

    fn intersect_sets(a: &BTreeSet<Symbol>, b: &BTreeSet<Symbol>) -> BTreeSet<Symbol> {
        a.intersection(b).copied().collect()
    }

    fn min_counts(a: &BTreeMap<Symbol, usize>, b: &BTreeMap<Symbol, usize>) -> BTreeMap<Symbol, usize> {
        let mut out = BTreeMap::new();
        for (sym, c1) in a {
            if let Some(c2) = b.get(sym) {
                let m = (*c1).min(*c2);
                if m > 0 {
                    out.insert(*sym, m);
                }
            }
        }
        out
    }

    /// Commutative, associative, idempotent join-semilattice merge of two `CryptoData` values.
    pub fn merge_data(a: &CryptoData, b: &CryptoData) -> CryptoData {
        let symbol = match (a.symbol, b.symbol) {
            (Some(x), Some(y)) => {
                if x.as_str() <= y.as_str() {
                    Some(x)
                } else {
                    Some(y)
                }
            }
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        };
        let free_vars = Self::intersect_sets(&a.free_vars, &b.free_vars);
        let var_counts = Self::min_counts(&a.var_counts, &b.var_counts);
        // Secret escape and effectfulness MUST use union (`||`) so merging an escaping or
        // impure term with a pure term never erases either property!
        let has_secret_escape = a.has_secret_escape || b.has_secret_escape;
        let has_effect = a.has_effect || b.has_effect;
        let domain_tags = Self::union_sets(&a.domain_tags, &b.domain_tags);
        let (constant, const_conflict) = if a.const_conflict || b.const_conflict {
            (None, true)
        } else {
            match (a.constant, b.constant) {
                (None, c) | (c, None) => (c, false),
                (Some(x), Some(y)) if x == y => (Some(x), false),
                (Some(_), Some(_)) => (None, true),
            }
        };
        let is_uniform = a.is_uniform || b.is_uniform;
        let sort = a.sort.join(b.sort);
        let domain = match (a.domain, b.domain) {
            (Some(x), Some(y)) if x == y => Some(x),
            _ => None,
        };
        CryptoData {
            symbol,
            free_vars,
            var_counts,
            has_secret_escape,
            has_effect,
            domain_tags,
            constant,
            const_conflict,
            is_uniform,
            sort,
            domain,
        }
    }
}

impl Analysis<CryptoLang> for CryptoAnalysis {
    type Data = CryptoData;

    fn make(egraph: &EGraph<CryptoLang, Self>, enode: &CryptoLang) -> Self::Data {
        let d = |id: &Id| &egraph[*id].data;
        let sort = infer_node_sort(enode, |id| {
            let cd = d(id);
            // Polymorphic numeric literals (0, 1, Const) may legitimately inhabit both
            // BitVec and ZMod e-classes in a shared multi-stratum e-graph.
            if cd.constant.is_some() && !cd.const_conflict && cd.sort == Sort::Conflict {
                Sort::Unknown
            } else if matches!(
                enode,
                CryptoLang::Pairing(_)
                    | CryptoLang::GMul(_)
                    | CryptoLang::GInv(_)
                    | CryptoLang::GExp(_)
            ) && matches!(cd.sort, Sort::GroupGT | Sort::Conflict)
                && egraph[*id].nodes.iter().any(|n| matches!(n, CryptoLang::GId))
            {
                if matches!(enode, CryptoLang::Pairing(_)) {
                    Sort::GroupId
                } else if cd.sort == Sort::Conflict {
                    Sort::GroupId
                } else {
                    cd.sort
                }
            } else {
                cd.sort
            }
        });
        let equal_bitvec = |ids: &[Id]| -> Option<DomainType> {
            let mut out: Option<DomainType> = None;
            for id in ids {
                let dom = d(id).domain?;
                match (out, dom) {
                    (None, DomainType::BitVec(n)) => out = Some(DomainType::BitVec(n)),
                    (Some(DomainType::BitVec(n1)), DomainType::BitVec(n2)) if n1 == n2 => {}
                    _ => return None,
                }
            }
            out
        };
        let equal_zmod = |ids: &[Id]| -> Option<DomainType> {
            let mut out: Option<DomainType> = None;
            for id in ids {
                let dom = d(id).domain?;
                let q = match dom {
                    DomainType::ZMod(q) | DomainType::ZqStar(q) => q,
                    _ => return None,
                };
                match out {
                    None => out = Some(DomainType::ZMod(q)),
                    Some(DomainType::ZMod(q1)) if q1 == q => {}
                    _ => return None,
                }
            }
            out
        };
        let const_u64 = |id: &Id| -> Option<u64> {
            let data = d(id);
            data.constant.and_then(|c| u64::try_from(c).ok())
        };
        let inferred_domain = match enode {
            CryptoLang::Symbol(sym) => parse_var_type_tag(sym.as_str())
                .or_else(|| parse_typed_literal(sym.as_str())),
            CryptoLang::BvLit([w_id, _]) => const_u64(w_id)
                .filter(|w| *w > 0)
                .map(|w| DomainType::BitVec(DomainSize::Concrete(w))),
            CryptoLang::Xor([a, b])
            | CryptoLang::And([a, b])
            | CryptoLang::Or([a, b])
            | CryptoLang::BAdd([a, b])
            | CryptoLang::BSub([a, b])
            | CryptoLang::BMul([a, b])
            | CryptoLang::GlBit([a, b]) => equal_bitvec(&[*a, *b]),
            CryptoLang::BNot(a) | CryptoLang::BNeg(a) => equal_bitvec(&[*a]),
            CryptoLang::Add([a, b])
            | CryptoLang::Sub([a, b])
            | CryptoLang::Mul([a, b])
            | CryptoLang::Mod([a, b]) => equal_zmod(&[*a, *b]),
            CryptoLang::Neg(a) | CryptoLang::Inv(a) | CryptoLang::Ntt(a) | CryptoLang::Intt(a) => {
                equal_zmod(&[*a])
            }
            _ => None,
        };

        let has_effect = crate::relational::is_effectful_node(enode)
            || enode.children().iter().any(|c| d(c).has_effect)
            || matches!(
                enode,
                CryptoLang::Symbol(sym) if egraph.analysis.facts.impure_exprs.contains(sym.as_str())
            );

        match enode {
            CryptoLang::Zero => CryptoData {
                constant: Some(0),
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::One => CryptoData {
                constant: Some(1),
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Const(c) => CryptoData {
                constant: Some(*c),
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Gen | CryptoLang::GId | CryptoLang::IdPkg => CryptoData {
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Uniform | CryptoLang::UniformZq | CryptoLang::UniformZqStar => CryptoData {
                is_uniform: true,
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Symbol(sym) => {
                let mut free_vars = BTreeSet::new();
                free_vars.insert(*sym);
                let mut var_counts = BTreeMap::new();
                var_counts.insert(*sym, 1);
                let has_secret_escape = sym.as_str().starts_with("secret_");
                CryptoData {
                    symbol: Some(*sym),
                    free_vars,
                    var_counts,
                    has_secret_escape,
                    has_effect,
                    domain_tags: BTreeSet::new(),
                    constant: None,
                    const_conflict: false,
                    is_uniform: parse_dist_token(sym.as_str()).is_some(),
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::Sample([var, dist, body])
            | CryptoLang::FrameBind([var, dist, body])
            | CryptoLang::GameLet([var, dist, body])
            | CryptoLang::EffectBind([var, dist, body]) => {
                let dist_d = d(dist);
                let body_d = d(body);
                let mut free_vars = body_d.free_vars.clone();
                let mut var_counts = body_d.var_counts.clone();
                // Remove binder variable from body scope only (dist is evaluated in outer scope).
                if let Some(binder) = d(var).symbol {
                    free_vars.remove(&binder);
                    var_counts.remove(&binder);
                }
                free_vars = Self::union_sets(&free_vars, &dist_d.free_vars);
                var_counts = Self::add_counts(&var_counts, &dist_d.var_counts);
                let domain_tags = Self::union_sets(&dist_d.domain_tags, &body_d.domain_tags);
                let has_secret_escape = dist_d.has_secret_escape || body_d.has_secret_escape;
                CryptoData {
                    symbol: None,
                    free_vars,
                    var_counts,
                    has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::DeadSample(body) => {
                let mut out = d(body).clone();
                out.has_effect = has_effect;
                out.sort = sort;
                out
            }
            CryptoLang::RO([tag, x])
            | CryptoLang::LazyRO([tag, x])
            | CryptoLang::EagerRO([tag, x])
            | CryptoLang::Presample([tag, x])
            | CryptoLang::RoRepeat([tag, x]) => {
                let td = d(tag);
                let xd = d(x);
                let mut domain_tags = Self::union_sets(&td.domain_tags, &xd.domain_tags);
                if let Some(tsym) = td.symbol {
                    domain_tags.insert(tsym);
                }
                CryptoData {
                    symbol: None,
                    free_vars: Self::union_sets(&td.free_vars, &xd.free_vars),
                    var_counts: Self::add_counts(&td.var_counts, &xd.var_counts),
                    has_secret_escape: td.has_secret_escape || xd.has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::IndepRO([t1, t2]) => {
                let d1 = d(t1);
                let d2 = d(t2);
                let mut domain_tags = Self::union_sets(&d1.domain_tags, &d2.domain_tags);
                if let Some(s1) = d1.symbol {
                    domain_tags.insert(s1);
                }
                if let Some(s2) = d2.symbol {
                    domain_tags.insert(s2);
                }
                CryptoData {
                    symbol: None,
                    free_vars: Self::union_sets(&d1.free_vars, &d2.free_vars),
                    var_counts: Self::add_counts(&d1.var_counts, &d2.var_counts),
                    has_secret_escape: d1.has_secret_escape || d2.has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::GExp([base, exp]) => {
                let bd = d(base);
                let ed = d(exp);
                let domain_tags = Self::union_sets(&bd.domain_tags, &ed.domain_tags);
                // Exponentiating a secret hides it (only base exposure escapes).
                let has_secret_escape = bd.has_secret_escape;
                CryptoData {
                    symbol: None,
                    free_vars: Self::union_sets(&bd.free_vars, &ed.free_vars),
                    var_counts: Self::add_counts(&bd.var_counts, &ed.var_counts),
                    has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            other => {
                let mut free_vars = BTreeSet::new();
                let mut var_counts = BTreeMap::new();
                let mut domain_tags = BTreeSet::new();
                let mut has_secret_escape = false;
                for child in other.children() {
                    let cd = d(child);
                    free_vars.extend(cd.free_vars.iter().copied());
                    for (sym, count) in &cd.var_counts {
                        *var_counts.entry(*sym).or_insert(0) += *count;
                    }
                    domain_tags.extend(cd.domain_tags.iter().copied());
                    has_secret_escape |= cd.has_secret_escape;
                }
                CryptoData {
                    symbol: None,
                    free_vars,
                    var_counts,
                    has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
        }
    }

    fn merge(&mut self, to: &mut Self::Data, from: Self::Data) -> DidMerge {
        let merged = Self::merge_data(to, &from);
        let did_to = merged != *to;
        let did_from = merged != from;
        *to = merged;
        DidMerge(did_to, did_from)
    }
}
