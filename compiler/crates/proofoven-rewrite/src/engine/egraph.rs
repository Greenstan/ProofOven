use super::check::detect_side_condition_violation;
use super::trace::build_proved_trace;
use crate::lang::{
    alpha_equiv, alpha_normalize, bound_var_names, parse_expr, rename_bound_vars, CryptoAnalysis,
    CryptoLang,
};
use crate::relational::RelationalFactStore;
use crate::rules::{all_rules, effect_sample_swap_rules, rules_for_stratum};
use crate::types::{EggBudget, EquivOutcome, MbaSimplification, RewriteProofTrace, RewriteStratum};
use egg::{AstSize, BackoffScheduler, EGraph, Extractor, Id, RecExpr, Runner, StopReason};
use std::time::Duration;
use web_time::Instant;

/// Deterministic memory footprint estimate (in bytes) of an `EGraph<CryptoLang, CryptoAnalysis>`,
/// used to enforce strict `max_mem_bytes` ceilings identically across native and `wasm32` targets.
pub fn estimate_egraph_mem_bytes(egraph: &EGraph<CryptoLang, CryptoAnalysis>) -> usize {
    let class_overhead = egraph.number_of_classes().saturating_mul(192);
    let node_overhead = egraph.total_size().saturating_mul(64);
    let mut data_bytes = 0usize;
    for class in egraph.classes() {
        data_bytes = data_bytes
            .saturating_add(class.data.free_vars.len().saturating_mul(24))
            .saturating_add(class.data.var_counts.len().saturating_mul(32))
            .saturating_add(class.data.domain_tags.len().saturating_mul(24));
    }
    let facts_bytes = egraph.analysis.facts.estimated_mem_bytes();
    let book_bytes = egraph
        .analysis
        .mba_expanded_classes
        .len()
        .saturating_mul(24)
        .saturating_add(egraph.analysis.itree_unrolled_classes.len().saturating_mul(16));
    class_overhead
        .saturating_add(node_overhead)
        .saturating_add(data_bytes)
        .saturating_add(facts_bytes)
        .saturating_add(book_bytes)
}

/// Attempt to prove equivalence of two cryptographic s-expressions using the 4-stratum `egg` e-graph.
pub fn prove_equiv(lhs: &str, rhs: &str, budget: EggBudget) -> EquivOutcome {
    prove_equiv_inner(lhs, rhs, None, budget)
}

/// Attempt to prove equivalence of two cryptographic s-expressions under an explicit
/// relational stateful-frame fact store (`fresh`, `disjoint`, `indep`, `pure`).
///
/// Relational rules (`rw_frame_fresh_comm`, `rw_frame_disjoint_table_swap`,
/// `rw_frame_indep_drop_unused`, `rw_presample_reprogram_disjoint`, `rw_game_dead_assign_elim`)
/// ONLY fire when their relational side-conditions are provably derived in `facts` across
/// synchronized Datalog + e-graph saturation rounds.
pub fn prove_equiv_relational(
    lhs: &str,
    rhs: &str,
    facts: &RelationalFactStore,
    budget: EggBudget,
) -> EquivOutcome {
    prove_equiv_inner(lhs, rhs, Some(facts), budget)
}

fn prove_equiv_inner(
    lhs: &str,
    rhs: &str,
    explicit_facts: Option<&RelationalFactStore>,
    budget: EggBudget,
) -> EquivOutcome {
    let lhs_expr = match parse_expr(lhs) {
        Ok(e) => e,
        Err(reason) => return EquivOutcome::NotEquivalent { reason },
    };
    let rhs_expr = match parse_expr(rhs) {
        Ok(e) => e,
        Err(reason) => return EquivOutcome::NotEquivalent { reason },
    };

    // Fast path: exact capture-avoiding alpha-equivalence (0 rewrite steps).
    if alpha_equiv(&lhs_expr, &rhs_expr) {
        return EquivOutcome::Proved(RewriteProofTrace {
            lhs: lhs_expr.to_string(),
            rhs: rhs_expr.to_string(),
            steps: Vec::new(),
            used_rules: Vec::new(),
            replayed_valid: true,
            reversed: false,
        });
    }

    let mut seeded_facts = explicit_facts.cloned().unwrap_or_default();
    seeded_facts.seed_from_expr(&lhs_expr);
    seeded_facts.seed_from_expr(&rhs_expr);
    seeded_facts.saturate_datalog();
    let replay_facts = Some(&seeded_facts);

    let deadline = Instant::now() + Duration::from_millis(budget.time_limit_ms);

    // Phase A: Search on exact user variable names (preserves exact binder names in traces,
    // e.g. `(sample a U (sample b Zq (pair a b))) == (sample b Zq (sample a U (pair a b)))`).
    let first = run_stratified(
        &lhs_expr,
        &rhs_expr,
        &lhs_expr,
        &rhs_expr,
        &seeded_facts,
        replay_facts,
        budget,
        deadline,
    );
    match first {
        EquivOutcome::Proved(trace) => return EquivOutcome::Proved(trace),
        EquivOutcome::BudgetExhausted { nodes, iterations, reason } => {
            return EquivOutcome::BudgetExhausted { nodes, iterations, reason };
        }
        EquivOutcome::SideConditionRejected { rule_id, code, reason } => {
            return EquivOutcome::SideConditionRejected { rule_id, code, reason };
        }
        EquivOutcome::NotEquivalent { .. } => {}
    }

    // Phase B: Retry on De Bruijn alpha-normalized terms so renamed binders match
    // (e.g. `(sample k U (xor k m)) == (sample x_99 U x_99)`).
    if Instant::now() < deadline {
        let norm_lhs = alpha_normalize(&lhs_expr);
        let norm_rhs = alpha_normalize(&rhs_expr);
        let mut norm_facts = seeded_facts.clone();
        norm_facts.seed_from_expr(&norm_lhs);
        norm_facts.seed_from_expr(&norm_rhs);
        let second = run_stratified(
            &lhs_expr,
            &rhs_expr,
            &norm_lhs,
            &norm_rhs,
            &norm_facts,
            replay_facts,
            budget,
            deadline,
        );
        match second {
            EquivOutcome::Proved(trace) => return EquivOutcome::Proved(trace),
            EquivOutcome::BudgetExhausted { nodes, iterations, reason } => {
                return EquivOutcome::BudgetExhausted { nodes, iterations, reason };
            }
            other => {
                if let Some(rej) = detect_side_condition_violation(&lhs_expr, &rhs_expr) {
                    return rej;
                }
                return other;
            }
        }
    }

    if let Some(rej) = detect_side_condition_violation(&lhs_expr, &rhs_expr) {
        return rej;
    }

    EquivOutcome::NotEquivalent {
        reason: format!("no sound rewrite derivation found between '{lhs}' and '{rhs}'"),
    }
}

#[allow(clippy::too_many_arguments)]
fn run_stratified(
    orig_lhs: &RecExpr<CryptoLang>,
    orig_rhs: &RecExpr<CryptoLang>,
    search_lhs: &RecExpr<CryptoLang>,
    search_rhs: &RecExpr<CryptoLang>,
    init_facts: &RelationalFactStore,
    replay_facts: Option<&RelationalFactStore>,
    budget: EggBudget,
    deadline: Instant,
) -> EquivOutcome {
    let mut analysis = CryptoAnalysis::with_facts(init_facts.clone());
    analysis.has_mba_arith = expr_has_mba_arith(search_lhs) || expr_has_mba_arith(search_rhs);
    analysis.has_relational_ops =
        expr_has_relational_ops(search_lhs) || expr_has_relational_ops(search_rhs);
    let mut egraph: EGraph<CryptoLang, CryptoAnalysis> =
        EGraph::new(analysis).with_explanations_enabled();
    let lhs_id = egraph.add_expr(search_lhs);
    let rhs_id = egraph.add_expr(search_rhs);
    egraph.rebuild();
    if egraph.analysis.has_relational_ops {
        let mut synced_facts = egraph.analysis.facts.clone();
        synced_facts.sync_with_egraph(&egraph);
        egraph.analysis.facts = synced_facts;
    }

    let s1 = rules_for_stratum(RewriteStratum::Algebraic);
    let mut s2 = rules_for_stratum(RewriteStratum::Distributional);
    let s3 = rules_for_stratum(RewriteStratum::OracleRom);
    let s4 = rules_for_stratum(RewriteStratum::PackageHop);
    let all = all_rules();
    if expr_has_effect_bind(search_lhs) || expr_has_effect_bind(search_rhs) {
        s2.extend(effect_sample_swap_rules());
    }

    // Schedule: S1 -> S2 -> S3 -> S4 -> Combined (for cross-stratum interplay).
    let phases: Vec<(&str, &[egg::Rewrite<CryptoLang, CryptoAnalysis>], usize)> = vec![
        ("S1:Algebraic", &s1, (budget.iter_limit / 4).max(1)),
        ("S2:Distributional", &s2, (budget.iter_limit / 4).max(1)),
        ("S3:OracleRom", &s3, (budget.iter_limit / 4).max(1)),
        ("S4:PackageHop", &s4, (budget.iter_limit / 4).max(1)),
        ("S1-S4:Combined", &all, budget.iter_limit),
    ];

    let mut total_iters = 0usize;
    let mut exhausted_reason: Option<String> = None;

    for (phase_name, rules, phase_cap) in phases {
        if egraph.find(lhs_id) == egraph.find(rhs_id) {
            break;
        }
        if total_iters >= budget.iter_limit {
            exhausted_reason = Some(format!(
                "iteration limit ({}) reached before {phase_name}",
                budget.iter_limit
            ));
            break;
        }
        if egraph.total_size() >= budget.node_limit {
            exhausted_reason = Some(format!(
                "node limit ({}) reached before {phase_name}",
                budget.node_limit
            ));
            break;
        }
        let est_mem = estimate_egraph_mem_bytes(&egraph);
        if est_mem > budget.max_mem_bytes {
            exhausted_reason = Some(format!(
                "memory limit ({est_mem} > {} bytes) reached before {phase_name}",
                budget.max_mem_bytes
            ));
            break;
        }
        let now = Instant::now();
        if now >= deadline {
            exhausted_reason = Some(format!(
                "time limit ({} ms) reached before {phase_name}",
                budget.time_limit_ms
            ));
            break;
        }

        let rem_iters = (budget.iter_limit - total_iters).min(phase_cap);
        let rem_time = deadline.saturating_duration_since(now);
        let max_nodes = budget.node_limit;
        let max_mem = budget.max_mem_bytes;
        let mut runner = Runner::default()
            .with_scheduler(BackoffScheduler::default())
            .with_egraph(egraph)
            .with_iter_limit(rem_iters)
            .with_node_limit(max_nodes)
            .with_time_limit(rem_time)
            .with_hook(move |r| {
                // Synchronize relational Datalog fact store on every saturation round when
                // relational frame/table/game operators are present.
                if r.egraph.analysis.has_relational_ops {
                    let mut f = r.egraph.analysis.facts.clone();
                    f.sync_with_egraph(&r.egraph);
                    r.egraph.analysis.facts = f;
                }

                if r.egraph.find(lhs_id) == r.egraph.find(rhs_id) {
                    Err("PROVED".to_string())
                } else if r.egraph.total_size() > max_nodes {
                    Err(format!("NODE_LIMIT:{}", r.egraph.total_size()))
                } else {
                    let mem = estimate_egraph_mem_bytes(&r.egraph);
                    if mem > max_mem {
                        Err(format!("MEM_LIMIT:{mem}"))
                    } else {
                        Ok(())
                    }
                }
            })
            .run(rules);

        total_iters += runner.iterations.len();
        let stop = runner.stop_reason.take();
        egraph = runner.egraph;

        if egraph.find(lhs_id) == egraph.find(rhs_id) {
            break;
        }

        // Stop immediately on hard resource limit in any phase so pathological AC terms return fast.
        match stop {
            Some(StopReason::NodeLimit(lim)) => {
                exhausted_reason = Some(format!("node limit ({lim}) reached in {phase_name}"));
                break;
            }
            Some(StopReason::TimeLimit(secs)) => {
                exhausted_reason = Some(format!(
                    "time limit ({secs:.3} s) reached in {phase_name}"
                ));
                break;
            }
            Some(StopReason::IterationLimit(lim)) => {
                if phase_name == "S1-S4:Combined" || total_iters >= budget.iter_limit {
                    exhausted_reason = Some(format!("iteration limit ({lim}) reached in {phase_name}"));
                    break;
                }
            }
            Some(StopReason::Other(msg)) if msg.starts_with("MEM_LIMIT:") => {
                exhausted_reason = Some(format!(
                    "memory limit ({msg} > {} bytes) reached in {phase_name}",
                    budget.max_mem_bytes
                ));
                break;
            }
            Some(StopReason::Other(msg)) if msg.starts_with("NODE_LIMIT:") => {
                exhausted_reason = Some(format!(
                    "node limit ({msg} > {max_nodes}) reached in {phase_name}"
                ));
                break;
            }
            Some(StopReason::Saturated) | Some(StopReason::Other(_)) | None => {}
        }
    }

    // Direct e-class equality check.
    if egraph.find(lhs_id) == egraph.find(rhs_id) {
        return build_proved_trace(
            orig_lhs,
            orig_rhs,
            search_lhs,
            search_rhs,
            replay_facts,
            &mut egraph,
        );
    }

    // Alpha-permuted RHS/LHS check for commuted binders under alpha-normalization
    // (e.g. `(sample a U (sample b Zq (pair a b)))` vs `(sample y Zq (sample x U (pair x y)))`).
    if let Some(alt_rhs) = find_alpha_permuted_match(&egraph, lhs_id, search_rhs) {
        return build_proved_trace(
            orig_lhs,
            orig_rhs,
            search_lhs,
            &alt_rhs,
            replay_facts,
            &mut egraph,
        );
    }
    if let Some(alt_lhs) = find_alpha_permuted_match(&egraph, rhs_id, search_lhs) {
        return build_proved_trace(
            orig_lhs,
            orig_rhs,
            &alt_lhs,
            search_rhs,
            replay_facts,
            &mut egraph,
        );
    }

    if let Some(reason) = exhausted_reason {
        return EquivOutcome::BudgetExhausted {
            nodes: egraph.total_size(),
            iterations: total_iters,
            reason,
        };
    }

    EquivOutcome::NotEquivalent {
        reason: format!(
            "e-graph saturated ({} nodes, {} iters) without proving equivalence",
            egraph.total_size(),
            total_iters
        ),
    }
}

/// Simplify a Mixed Boolean-Arithmetic (MBA) BitVec s-expression via bounded e-graph saturation
/// and minimum-AST-size extraction (`egg::AstSize`), enforcing strict `node_limit`,
/// `max_mem_bytes`, `iter_limit`, and `time_limit_ms` ceilings.
pub fn simplify_mba(expr: &str, budget: EggBudget) -> Result<MbaSimplification, String> {
    let parsed = parse_expr(expr)?;
    let original_ast_size = parsed.as_ref().len();
    let mut analysis = CryptoAnalysis::default();
    analysis.has_mba_arith = expr_has_mba_arith(&parsed);
    let mut egraph: EGraph<CryptoLang, CryptoAnalysis> =
        EGraph::new(analysis).with_explanations_enabled();
    let root = egraph.add_expr(&parsed);
    egraph.rebuild();

    let algebraic_rules = rules_for_stratum(RewriteStratum::Algebraic);
    let max_nodes = budget.node_limit;
    let max_mem = budget.max_mem_bytes;
    let runner = Runner::default()
        .with_scheduler(BackoffScheduler::default())
        .with_egraph(egraph)
        .with_iter_limit(budget.iter_limit)
        .with_node_limit(max_nodes)
        .with_time_limit(Duration::from_millis(budget.time_limit_ms))
        .with_hook(move |r| {
            if r.egraph.total_size() > max_nodes {
                Err("NODE_LIMIT".to_string())
            } else if estimate_egraph_mem_bytes(&r.egraph) > max_mem {
                Err("MEM_LIMIT".to_string())
            } else {
                Ok(())
            }
        })
        .run(&algebraic_rules);

    let iterations = runner.iterations.len();
    let mut egraph = runner.egraph;
    let nodes_used = egraph.total_size();
    let extractor = Extractor::new(&egraph, AstSize);
    let (best_cost, best_expr) = extractor.find_best(root);

    let trace = if best_expr.to_string() != parsed.to_string() {
        match build_proved_trace(&parsed, &best_expr, &parsed, &best_expr, None, &mut egraph) {
            EquivOutcome::Proved(tr) => Some(tr),
            _ => None,
        }
    } else {
        None
    };

    Ok(MbaSimplification {
        original: parsed.to_string(),
        simplified: best_expr.to_string(),
        original_ast_size,
        simplified_ast_size: best_cost,
        nodes_used,
        iterations,
        trace,
    })
}

/// Search bounded permutations of `rhs`'s bound variable names (only for small binder counts <= 4)
/// to catch alpha-renamed commuted `sample` chains without adding unsound renaming rules.
fn find_alpha_permuted_match(
    egraph: &EGraph<CryptoLang, CryptoAnalysis>,
    lhs_id: Id,
    rhs: &RecExpr<CryptoLang>,
) -> Option<RecExpr<CryptoLang>> {
    let binders = bound_var_names(rhs);
    if binders.len() < 2 || binders.len() > 4 {
        return None;
    }
    let mut perms = Vec::new();
    let mut cur = binders.clone();
    permute(&mut cur, 0, &mut perms);
    for p in perms {
        if p == binders {
            continue;
        }
        let candidate = rename_bound_vars(rhs, &p);
        if let Some(cid) = egraph.lookup_expr(&candidate) {
            if egraph.find(cid) == egraph.find(lhs_id) {
                return Some(candidate);
            }
        }
    }
    None
}

fn permute<T: Clone>(items: &mut [T], start: usize, out: &mut Vec<Vec<T>>) {
    if start == items.len() {
        out.push(items.to_vec());
        return;
    }
    for i in start..items.len() {
        items.swap(start, i);
        permute(items, start + 1, out);
        items.swap(start, i);
    }
}

fn expr_has_mba_arith(expr: &RecExpr<CryptoLang>) -> bool {
    expr.as_ref()
        .iter()
        .any(|n| matches!(n, CryptoLang::BAdd(_) | CryptoLang::BMul(_) | CryptoLang::BNeg(_)))
}

fn expr_has_effect_bind(expr: &RecExpr<CryptoLang>) -> bool {
    expr.as_ref()
        .iter()
        .any(|n| matches!(n, CryptoLang::EffectBind(_)))
}

fn expr_has_relational_ops(expr: &RecExpr<CryptoLang>) -> bool {
    expr.as_ref().iter().any(|n| {
        matches!(
            n,
            CryptoLang::FrameBind(_)
                | CryptoLang::FreshFrame(_)
                | CryptoLang::UnusedFrame(_)
                | CryptoLang::TablePut(_)
                | CryptoLang::RoReprogram(_)
                | CryptoLang::GameLet(_)
                | CryptoLang::GameRename(_)
        )
    })
}
