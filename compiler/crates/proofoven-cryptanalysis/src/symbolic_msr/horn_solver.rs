use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::horn::{
    clause_subsumes, dolev_yao_horn_clauses, rename_clause_vars, unify_horn_facts,
    ClauseOrigin, DerivationStep, HornBudget, HornClause, HornFact, InternalClause,
    SymbolicVerdict,
};
use super::term::Term;
use super::unify::{compose_subst, Subst};

/// Engine A: Verify secrecy via Blanchet/ProVerif-style ordered Horn-clause resolution
/// with subsumption pruning, safety budgets, and derivation-tree reconstruction.
pub fn verify_horn_secrecy(
    clauses: &[HornClause],
    secret_query: &HornFact,
    budget: &HornBudget,
) -> SymbolicVerdict {
    const GOAL_EVENT: &str = "__PROOFOVEN_QUERY_REACHED__";

    let mut all_input = dolev_yao_horn_clauses();

    // Dynamically add Kdf intruder constructor for any Kdf arity > 3 used in user clauses.
    let mut extra_kdf_arities = BTreeSet::new();
    for c in clauses {
        collect_kdf_arities_fact(&c.conclusion, &mut extra_kdf_arities);
        for p in &c.premises {
            collect_kdf_arities_fact(p, &mut extra_kdf_arities);
        }
    }
    collect_kdf_arities_fact(secret_query, &mut extra_kdf_arities);
    for arity in extra_kdf_arities {
        if arity > 3 {
            let vars: Vec<Term> = (0..arity).map(|i| Term::var(format!("k{i}"))).collect();
            let prems = vars.iter().cloned().map(HornFact::Attacker).collect();
            all_input.push(HornClause::new(
                format!("dy_kdf{arity}"),
                prems,
                HornFact::Attacker(Term::kdf(vars)),
            ));
        }
    }

    all_input.extend(clauses.iter().cloned());

    let mut store: Vec<InternalClause> = Vec::new();
    let mut saturated_ids: Vec<usize> = Vec::new();
    let mut selected_ids: Vec<usize> = Vec::new();
    let mut seen_sigs: BTreeSet<(Vec<HornFact>, HornFact)> = BTreeSet::new();
    let mut worklist: VecDeque<usize> = VecDeque::new();
    let mut steps = 0usize;
    let mut depth_truncated = false;

    for raw in all_input {
        let mut ic = InternalClause {
            id: store.len(),
            premises: raw.premises,
            conclusion: raw.conclusion,
            depth: 0,
            origin: ClauseOrigin::Base {
                rule_name: raw.name,
            },
        };
        ic.simplify();
        if ic.is_tautology() {
            continue;
        }
        let sig = ic.canonical_signature();
        if seen_sigs.insert(sig) {
            let id = ic.id;
            store.push(ic);
            worklist.push_back(id);
        }
    }

    let mut query_ic = InternalClause {
        id: store.len(),
        premises: vec![secret_query.normalize()],
        conclusion: HornFact::Event(GOAL_EVENT.to_string(), Vec::new()),
        depth: 0,
        origin: ClauseOrigin::Query,
    };
    query_ic.simplify();
    if !query_ic.is_tautology() {
        let sig = query_ic.canonical_signature();
        if seen_sigs.insert(sig) {
            let id = query_ic.id;
            store.push(query_ic);
            worklist.push_back(id);
        }
    }

    while let Some(cid) = worklist.pop_front() {
        if steps >= budget.max_steps {
            return SymbolicVerdict::BudgetExhausted {
                clauses_explored: store.len(),
                steps,
                reason: format!("exceeded max_steps ({})", budget.max_steps),
            };
        }
        if store.len() >= budget.max_clauses {
            return SymbolicVerdict::BudgetExhausted {
                clauses_explored: store.len(),
                steps,
                reason: format!("exceeded max_clauses ({})", budget.max_clauses),
            };
        }

        let clause = store[cid].clone();
        let sel = clause.select_premise();

        if sel.is_none() {
            // Check if query goal was derived!
            if matches!(&clause.conclusion, HornFact::Event(n, a) if n == GOAL_EVENT && a.is_empty())
            {
                let (trace, derived_fact) =
                    reconstruct_horn_derivation(&store, cid, secret_query);
                return SymbolicVerdict::AttackFound {
                    trace,
                    derived_fact,
                };
            }

            // Subsumption check against already saturated clauses
            if saturated_ids
                .iter()
                .any(|&rid| clause_subsumes(&store[rid], &clause))
            {
                continue;
            }
            // Remove any previously saturated clauses subsumed by the newly saturated clause
            saturated_ids.retain(|&rid| !clause_subsumes(&clause, &store[rid]));
            saturated_ids.push(cid);

            // Resolve newly saturated clause against all clauses with a selected premise
            let targets = selected_ids.clone();
            for tid in targets {
                steps += 1;
                if steps >= budget.max_steps {
                    return SymbolicVerdict::BudgetExhausted {
                        clauses_explored: store.len(),
                        steps,
                        reason: format!("exceeded max_steps ({})", budget.max_steps),
                    };
                }
                let target_clause = store[tid].clone();
                if let Some(sel_idx) = target_clause.select_premise() {
                    let derived = resolve_pair(
                        &target_clause,
                        sel_idx,
                        &clause,
                        store.len(),
                        budget.max_depth,
                        &mut depth_truncated,
                    );
                    for mut nc in derived {
                        if store.len() >= budget.max_clauses {
                            return SymbolicVerdict::BudgetExhausted {
                                clauses_explored: store.len(),
                                steps,
                                reason: format!("exceeded max_clauses ({})", budget.max_clauses),
                            };
                        }
                        nc.simplify();
                        if nc.is_tautology() {
                            continue;
                        }
                        if nc.max_term_depth() > budget.max_depth {
                            depth_truncated = true;
                            continue;
                        }
                        let sig = nc.canonical_signature();
                        if seen_sigs.insert(sig) {
                            nc.id = store.len();
                            let nid = nc.id;
                            store.push(nc);
                            worklist.push_back(nid);
                        }
                    }
                }
            }
        } else {
            let sel_idx = sel.unwrap();
            // Subsumption check against existing selected clauses
            if selected_ids
                .iter()
                .any(|&sid| clause_subsumes(&store[sid], &clause))
            {
                continue;
            }
            selected_ids.push(cid);

            // Resolve selected premise against all currently saturated clauses
            let sources = saturated_ids.clone();
            for rid in sources {
                steps += 1;
                if steps >= budget.max_steps {
                    return SymbolicVerdict::BudgetExhausted {
                        clauses_explored: store.len(),
                        steps,
                        reason: format!("exceeded max_steps ({})", budget.max_steps),
                    };
                }
                let source_clause = store[rid].clone();
                let derived = resolve_pair(
                    &clause,
                    sel_idx,
                    &source_clause,
                    store.len(),
                    budget.max_depth,
                    &mut depth_truncated,
                );
                for mut nc in derived {
                    if store.len() >= budget.max_clauses {
                        return SymbolicVerdict::BudgetExhausted {
                            clauses_explored: store.len(),
                            steps,
                            reason: format!("exceeded max_clauses ({})", budget.max_clauses),
                        };
                    }
                    nc.simplify();
                    if nc.is_tautology() {
                        continue;
                    }
                    if nc.max_term_depth() > budget.max_depth {
                        depth_truncated = true;
                        continue;
                    }
                    let sig = nc.canonical_signature();
                    if seen_sigs.insert(sig) {
                        nc.id = store.len();
                        let nid = nc.id;
                        store.push(nc);
                        worklist.push_back(nid);
                    }
                }
            }
        }
    }

    if depth_truncated {
        return SymbolicVerdict::BudgetExhausted {
            clauses_explored: store.len(),
            steps,
            reason: format!("clauses pruned by max_depth ({})", budget.max_depth),
        };
    }

    SymbolicVerdict::SecrecyVerified {
        clauses_explored: store.len(),
        steps,
    }
}

fn collect_kdf_arities_fact(fact: &HornFact, out: &mut BTreeSet<usize>) {
    match fact {
        HornFact::Attacker(t) | HornFact::Msg(_, t) => collect_kdf_arities_term(t, out),
        HornFact::Event(_, args) | HornFact::State(_, args) => {
            for a in args {
                collect_kdf_arities_term(a, out);
            }
        }
    }
}

fn collect_kdf_arities_term(term: &Term, out: &mut BTreeSet<usize>) {
    match term {
        Term::Kdf(args) => {
            out.insert(args.len());
            for a in args {
                collect_kdf_arities_term(a, out);
            }
        }
        Term::Hash(a) => collect_kdf_arities_term(a, out),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            collect_kdf_arities_term(a, out);
            collect_kdf_arities_term(b, out);
        }
        Term::App(_, args) => {
            for a in args {
                collect_kdf_arities_term(a, out);
            }
        }
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => {}
    }
}

fn resolve_pair(
    target: &InternalClause,
    sel_idx: usize,
    source: &InternalClause,
    next_id: usize,
    max_depth: usize,
    depth_truncated: &mut bool,
) -> Vec<InternalClause> {
    let new_depth = target.depth.max(source.depth) + 1;
    if new_depth > max_depth {
        *depth_truncated = true;
        return Vec::new();
    }

    let (t_prems, t_conc, t_ren) = rename_clause_vars(&target.premises, &target.conclusion, "L");
    let (s_prems, s_conc, s_ren) = rename_clause_vars(&source.premises, &source.conclusion, "R");

    let unifiers = unify_horn_facts(&t_prems[sel_idx], &s_conc);
    let mut out = Vec::new();
    for u in unifiers {
        let mut new_prems = Vec::with_capacity(t_prems.len() - 1 + s_prems.len());
        for p in &s_prems {
            new_prems.push(p.apply_subst(&u));
        }
        for (i, p) in t_prems.iter().enumerate() {
            if i != sel_idx {
                new_prems.push(p.apply_subst(&u));
            }
        }
        let new_conc = t_conc.apply_subst(&u);
        let resolved_fact = s_conc.apply_subst(&u);

        out.push(InternalClause {
            id: next_id + out.len(),
            premises: new_prems,
            conclusion: new_conc,
            depth: new_depth,
            origin: ClauseOrigin::Resolved {
                target_clause: target.id,
                source_clause: source.id,
                subst_on_target: compose_subst(&t_ren, &u),
                subst_on_source: compose_subst(&s_ren, &u),
                resolved_fact,
            },
        });
    }
    out
}

fn ground_free_vars(fact: &HornFact) -> Subst {
    let mut vars = Vec::new();
    fact.collect_vars_ordered(&mut vars);
    let mut s = BTreeMap::new();
    for (i, v) in vars.into_iter().enumerate() {
        s.insert(v, Term::Pub(format!("att_c{i}")));
    }
    s
}

fn reconstruct_horn_derivation(
    store: &[InternalClause],
    goal_id: usize,
    secret_query: &HornFact,
) -> (Vec<DerivationStep>, HornFact) {
    let mut steps = Vec::new();
    let mut seen_facts = BTreeSet::new();
    let goal = &store[goal_id];

    // Ground any remaining `Attacker(Var(v))` premises to attacker public constants.
    let mut grounding = BTreeMap::new();
    for (i, p) in goal.premises.iter().enumerate() {
        if let HornFact::Attacker(Term::Var(v)) = p {
            grounding.insert(v.clone(), Term::Pub(format!("att_c{i}")));
        }
    }

    let derived = collect_derivation_steps(store, goal_id, &grounding, &mut steps, &mut seen_facts)
        .unwrap_or_else(|| secret_query.normalize());

    // Synthetic query clauses have `ClauseOrigin::Query` and are never emitted into `steps`.
    (steps, derived)
}

fn collect_derivation_steps(
    store: &[InternalClause],
    cid: usize,
    inst: &Subst,
    out: &mut Vec<DerivationStep>,
    seen: &mut BTreeSet<HornFact>,
) -> Option<HornFact> {
    let clause = &store[cid];
    match &clause.origin {
        ClauseOrigin::Query => {
            let mut full_inst = inst.clone();
            let conc_partial = clause.conclusion.apply_subst(&full_inst);
            let extra = ground_free_vars(&conc_partial);
            full_inst = compose_subst(&full_inst, &extra);
            for p in &clause.premises {
                let pp = p.apply_subst(&full_inst);
                let ex = ground_free_vars(&pp);
                full_inst = compose_subst(&full_inst, &ex);
            }
            Some(clause.conclusion.apply_subst(&full_inst))
        }
        ClauseOrigin::Base { rule_name } => {
            let mut full_inst = inst.clone();
            let conc_partial = clause.conclusion.apply_subst(&full_inst);
            let extra = ground_free_vars(&conc_partial);
            full_inst = compose_subst(&full_inst, &extra);
            for p in &clause.premises {
                let pp = p.apply_subst(&full_inst);
                let ex = ground_free_vars(&pp);
                full_inst = compose_subst(&full_inst, &ex);
            }
            let prems: Vec<HornFact> = clause
                .premises
                .iter()
                .map(|p| p.apply_subst(&full_inst))
                .collect();
            let conc = clause.conclusion.apply_subst(&full_inst);
            if seen.insert(conc.clone()) {
                out.push(DerivationStep {
                    rule_name: rule_name.clone(),
                    premises: prems,
                    conclusion: conc.clone(),
                });
            }
            Some(conc)
        }
        ClauseOrigin::Resolved {
            target_clause,
            source_clause,
            subst_on_target,
            subst_on_source,
            resolved_fact,
        } => {
            let src_inst = compose_subst(subst_on_source, inst);
            let tgt_inst = compose_subst(subst_on_target, inst);
            let src_conc =
                collect_derivation_steps(store, *source_clause, &src_inst, out, seen);
            let tgt_conc =
                collect_derivation_steps(store, *target_clause, &tgt_inst, out, seen);

            // If target was the synthetic query clause, return the concrete resolved secret fact.
            if matches!(&store[*target_clause].origin, ClauseOrigin::Query) {
                return Some(resolved_fact.apply_subst(inst));
            }
            tgt_conc.or(src_conc)
        }
    }
}
