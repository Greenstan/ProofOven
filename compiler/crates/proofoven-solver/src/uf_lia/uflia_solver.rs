use std::collections::{BTreeMap, BTreeSet};

use super::congruence::{
    CongruenceClosure, InternedNode, UfConstraint, UfliaResult, shared_term_is_int,
    shared_term_to_linexpr,
};
use super::linexpr::{ArithConstraint, LinExpr, LraResult};
use super::rat::Rat;
use super::simplex::solve_lra;
use crate::SolverBudget;

/// Solve a combined `QF_UFLIA` problem (Linear Integer/Real Arithmetic +
/// Uninterpreted Functions with equality/disequality) via Congruence Closure
/// coupled with integer Branch-and-Bound and Nelson-Oppen equality sharing.
///
/// Every returned `Sat(model)` is independently verified against all arithmetic
/// constraints, integrality constraints, and EUF equalities/disequalities.
pub fn solve_uflia(
    arith: &[ArithConstraint],
    uf: &[UfConstraint],
    int_vars: &[String],
    budget: SolverBudget,
) -> UfliaResult {
    let int_var_set: BTreeSet<String> = int_vars.iter().cloned().collect();

    // 1. Build base Congruence Closure from `uf`.
    let mut base_cc = CongruenceClosure::new();
    for c in uf {
        match c {
            UfConstraint::Eq(a, b) => {
                let ia = base_cc.intern(a);
                let ib = base_cc.intern(b);
                base_cc.add_eq(ia, ib);
            }
            UfConstraint::Ne(a, b) => {
                let ia = base_cc.intern(a);
                let ib = base_cc.intern(b);
                base_cc.add_ne(ia, ib);
            }
        }
    }

    if let Err(msg) = base_cc.propagate_and_check() {
        return UfliaResult::Unsat(msg);
    }

    // 2. Collect shared arithmetic terms (Var/Const in `base_cc`) and propagate
    //    EUF-entailed equalities into the arithmetic constraint set.
    let mut base_arith = arith.to_vec();
    let mut class_shared: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut shared_ids: Vec<usize> = Vec::new();
    for id in 0..base_cc.nodes.len() {
        if shared_term_to_linexpr(&base_cc.nodes[id]).is_some() {
            shared_ids.push(id);
            let r = base_cc.find(id);
            class_shared.entry(r).or_default().push(id);
        }
    }
    for members in class_shared.values() {
        if members.len() >= 2 {
            let Some(first_expr) = shared_term_to_linexpr(&base_cc.nodes[members[0]]) else {
                return UfliaResult::Unknown;
            };
            for &m in &members[1..] {
                let Some(m_expr) = shared_term_to_linexpr(&base_cc.nodes[m]) else {
                    return UfliaResult::Unknown;
                };
                base_arith.push(ArithConstraint::eq(first_expr.clone(), m_expr));
            }
        }
    }

    // 3. Branch-and-Bound + Nelson-Oppen splitting DFS.
    let mut stack: Vec<Vec<ArithConstraint>> = vec![base_arith];
    let mut nodes_visited = 0usize;
    let mut hit_budget = false;

    while let Some(node_arith) = stack.pop() {
        if nodes_visited >= budget.max_nodes {
            hit_budget = true;
            break;
        }
        nodes_visited += 1;

        let lra_model = match solve_lra(&node_arith, budget) {
            LraResult::Sat(m) => m,
            LraResult::Unsat(_) => continue,
            LraResult::Unknown => {
                hit_budget = true;
                continue;
            }
        };

        // 3a. Check integrality of all `int_vars`.
        let mut frac_var: Option<(String, Rat)> = None;
        for v in &int_var_set {
            if let Some(val) = lra_model.get(v)
                && !val.is_integer()
            {
                frac_var = Some((v.clone(), val.clone()));
                break;
            }
        }

        if let Some((v, val)) = frac_var {
            let fl = val.floor();
            let cl = val.ceil();

            let mut right = node_arith.clone();
            right.push(ArithConstraint::ge(
                LinExpr::var(v.clone()),
                LinExpr::constant(Rat::from_bigint(cl)),
            ));
            stack.push(right);

            let mut left = node_arith;
            left.push(ArithConstraint::le(
                LinExpr::var(v),
                LinExpr::constant(Rat::from_bigint(fl)),
            ));
            stack.push(left);
            continue;
        }

        // 3b. Check EUF consistency under the arithmetic model's equality partition.
        let mut val_groups: BTreeMap<Rat, Vec<usize>> = BTreeMap::new();
        for &sid in &shared_ids {
            let val = match &base_cc.nodes[sid] {
                InternedNode::Var(name) => lra_model.get(name).cloned(),
                InternedNode::Const(c) => Some(Rat::from_bigint(c.clone())),
                InternedNode::App(_, _) => None,
            };
            if let Some(v) = val {
                val_groups.entry(v).or_default().push(sid);
            }
        }

        let mut cc = base_cc.clone();
        let mut model_merges: Vec<(usize, usize)> = Vec::new();
        for group in val_groups.values() {
            if group.len() >= 2 {
                let head = group[0];
                for &other in &group[1..] {
                    if cc.find(head) != cc.find(other) {
                        cc.add_eq(head, other);
                        model_merges.push((head, other));
                    }
                }
            }
        }

        // Complete Nelson-Oppen arrangement: assert disequalities between
        // representatives of distinct LRA value groups so EUF congruence merges
        // between distinct arithmetic values are caught instead of failing verify().
        let group_reps: Vec<usize> = val_groups
            .values()
            .filter_map(|g| g.first().copied())
            .collect();
        let mut arrangement_diseqs: Vec<(usize, usize)> = Vec::new();
        for i in 0..group_reps.len() {
            for j in (i + 1)..group_reps.len() {
                let pair = (group_reps[i], group_reps[j]);
                cc.add_ne(pair.0, pair.1);
                arrangement_diseqs.push(pair);
            }
        }

        match cc.propagate_and_check() {
            Ok(()) => {
                let model = cc.build_model(&lra_model, &int_var_set);
                if model.verify(arith, uf, int_vars) {
                    return UfliaResult::Sat(model);
                }
                hit_budget = true;
            }
            Err(_) => {
                // Sound Nelson-Oppen conflict lemma: extract a minimal conflicting
                // subset of (eq_lits ++ ne_lits) and branch over ALL its negated disjuncts.
                #[derive(Clone, Copy)]
                enum ArrLit {
                    Eq(usize, usize),
                    Ne(usize, usize),
                }

                let is_unsat = |lits: &[ArrLit]| -> bool {
                    let mut p = base_cc.clone();
                    for &lit in lits {
                        match lit {
                            ArrLit::Eq(a, b) => p.add_eq(a, b),
                            ArrLit::Ne(a, b) => p.add_ne(a, b),
                        }
                    }
                    p.propagate_and_check().is_err()
                };

                // Test pure equality merges against `base_cc` first so pure-EUF conflicts
                // avoid pulling in unnecessary arrangement disequalities.
                let eq_only: Vec<ArrLit> = model_merges
                    .iter()
                    .map(|&(a, b)| ArrLit::Eq(a, b))
                    .collect();
                let mut candidates: Vec<ArrLit> = if is_unsat(&eq_only) {
                    eq_only
                } else {
                    let mut all = eq_only;
                    for &(a, b) in &arrangement_diseqs {
                        all.push(ArrLit::Ne(a, b));
                    }
                    all
                };

                // First truncate to a short failing prefix, then deletion-minimize to a
                // minimal unsatisfiable core.
                let mut probe = base_cc.clone();
                let mut prefix_len = candidates.len();
                for (idx, &lit) in candidates.iter().enumerate() {
                    match lit {
                        ArrLit::Eq(a, b) => probe.add_eq(a, b),
                        ArrLit::Ne(a, b) => probe.add_ne(a, b),
                    }
                    if probe.propagate_and_check().is_err() {
                        prefix_len = idx + 1;
                        break;
                    }
                }
                candidates.truncate(prefix_len);

                let mut i = 0usize;
                while i < candidates.len() {
                    let mut without = Vec::with_capacity(candidates.len() - 1);
                    without.extend_from_slice(&candidates[..i]);
                    without.extend_from_slice(&candidates[i + 1..]);
                    if is_unsat(&without) {
                        candidates = without;
                    } else {
                        i += 1;
                    }
                }

                if candidates.is_empty() {
                    // Should not occur since base_cc passed propagate_and_check(); fail closed.
                    hit_budget = true;
                    continue;
                }

                // Sound disjunction: !L_0 || (L_0 && !L_1) || ... (for Eq L_j, keep a_j == b_j
                // in subsequent branches to avoid redundant overlap; for Ne L_j, keeping the
                // rest without a_j != b_j remains a sound covering superset).
                let mut prefix_eqs: Vec<ArithConstraint> = Vec::new();
                for lit in candidates {
                    match lit {
                        ArrLit::Eq(a, b) => {
                            let (Some(ea), Some(eb)) = (
                                shared_term_to_linexpr(&base_cc.nodes[a]),
                                shared_term_to_linexpr(&base_cc.nodes[b]),
                            ) else {
                                hit_budget = true;
                                break;
                            };
                            let both_int = shared_term_is_int(&base_cc.nodes[a], &int_var_set)
                                && shared_term_is_int(&base_cc.nodes[b], &int_var_set);

                            let (lt_c, gt_c) = if both_int {
                                (
                                    ArithConstraint::le(ea.clone(), eb.sub(&LinExpr::from_int(1))),
                                    ArithConstraint::ge(
                                        ea.clone(),
                                        eb.add(&LinExpr::from_int(1)),
                                    ),
                                )
                            } else {
                                (
                                    ArithConstraint::lt(ea.clone(), eb.clone()),
                                    ArithConstraint::gt(ea.clone(), eb.clone()),
                                )
                            };

                            let mut right = node_arith.clone();
                            right.extend(prefix_eqs.iter().cloned());
                            right.push(gt_c);
                            stack.push(right);

                            let mut left = node_arith.clone();
                            left.extend(prefix_eqs.iter().cloned());
                            left.push(lt_c);
                            stack.push(left);

                            prefix_eqs.push(ArithConstraint::eq(ea, eb));
                        }
                        ArrLit::Ne(a, b) => {
                            let (Some(ea), Some(eb)) = (
                                shared_term_to_linexpr(&base_cc.nodes[a]),
                                shared_term_to_linexpr(&base_cc.nodes[b]),
                            ) else {
                                hit_budget = true;
                                break;
                            };

                            let mut eq_branch = node_arith.clone();
                            eq_branch.extend(prefix_eqs.iter().cloned());
                            eq_branch.push(ArithConstraint::eq(ea, eb));
                            stack.push(eq_branch);
                        }
                    }
                }
            }
        }
    }

    if hit_budget {
        UfliaResult::Unknown
    } else {
        UfliaResult::Unsat("QF_UFLIA branch-and-bound + congruence closure proved UNSAT".into())
    }
}
