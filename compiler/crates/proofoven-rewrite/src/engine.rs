use crate::lang::{
    alpha_equiv, alpha_normalize, bitvec_width_at_least, bitvec_width_covers, bound_var_names,
    extract_subtree, infer_dist_domain, infer_subtree_domain, infer_subtree_sort,
    is_const_tag_symbol, is_untyped_free_symbol, parse_expr, parse_group_order_tag,
    recexpr_free_vars, rename_bound_vars, root_id, subtree_free_vars, subtree_var_counts,
    CryptoAnalysis, CryptoLang, DomainSize, DomainType, Sort, DEFAULT_GAME_MESSAGE_BITS,
};
use crate::relational::RelationalFactStore;
use crate::rules::{
    all_rules, decode_egg_rule_name, effect_sample_swap_rules, extract_canonical_key_pair_id,
    rule_manifest, rules_for_stratum,
};
use crate::types::{
    EggBudget, EquivOutcome, MbaSimplification, RewriteProofTrace, RewriteStep, RewriteStratum,
};
use egg::{
    AstSize, BackoffScheduler, EGraph, ENodeOrVar, Extractor, FlatTerm, Id, Language, Pattern,
    PatternAst, RecExpr, Runner, StopReason, Symbol, Var,
};
use proofoven_syntax::{BinOp, Expr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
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

fn extract_trace_steps(
    search_from: &RecExpr<CryptoLang>,
    search_to: &RecExpr<CryptoLang>,
    egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
) -> Result<(Vec<RewriteStep>, Vec<String>), String> {
    let mut explanation = egraph.explain_equivalence(search_from, search_to);
    let flat = explanation.make_flat_explanation();

    let mut steps = Vec::new();
    let mut used_rules = Vec::new();
    let flat_strs: Vec<String> = flat.iter().map(|t| t.remove_rewrites().to_string()).collect();
    let mut i = 0usize;
    while i + 1 < flat.len() {
        let before = flat_strs[i].clone();
        let after = flat_strs[i + 1].clone();
        let Some((raw_rule, direction)) = extract_rule_annotation(&flat[i + 1]) else {
            return Err(format!(
                "internal error: missing rule annotation between '{before}' and '{after}'"
            ));
        };
        let (rule_id, dir_str) = match direction {
            "forward" => decode_egg_rule_name(raw_rule),
            "backward" => {
                let (base, orig_dir) = decode_egg_rule_name(raw_rule);
                let flipped = if orig_dir == "forward" { "backward" } else { "forward" };
                (base, flipped)
            }
            _ => unreachable!(),
        };
        // If `rw_dead_sample_elim` picks a dirty representative `B` that simplifies to `clean_expr`
        // matching a later node `flat_strs[j]` (`j > i + 1`), splice `B => clean_expr` inside the
        // `sample` body, eliminate the dead sample, and skip the redundant detour up to `j`!
        if let Some((expanded, jump_to)) = try_expand_dead_sample(
            &rule_id,
            dir_str,
            &before,
            &flat_strs,
            i + 1,
            egraph,
        ) {
            for st in expanded {
                if !used_rules.contains(&st.rule_id) {
                    used_rules.push(st.rule_id.clone());
                }
                steps.push(st);
            }
            i = jump_to;
            continue;
        }
        if !used_rules.contains(&rule_id) {
            used_rules.push(rule_id.clone());
        }
        steps.push(RewriteStep {
            rule_id,
            direction: dir_str.to_string(),
            before,
            after,
        });
        i += 1;
    }

    Ok((steps, used_rules))
}

fn build_proved_trace(
    orig_lhs: &RecExpr<CryptoLang>,
    orig_rhs: &RecExpr<CryptoLang>,
    search_lhs: &RecExpr<CryptoLang>,
    search_rhs: &RecExpr<CryptoLang>,
    replay_facts: Option<&RelationalFactStore>,
    egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
) -> EquivOutcome {
    // 1. Primary direction: extract `search_lhs ->* search_rhs` and verify forward-closed replay.
    let fwd_err = match extract_trace_steps(search_lhs, search_rhs, egraph) {
        Ok((steps, used_rules)) => {
            let trace = RewriteProofTrace {
                lhs: orig_lhs.to_string(),
                rhs: orig_rhs.to_string(),
                steps,
                used_rules,
                replayed_valid: false,
                reversed: false,
            };
            match replay_trace_with_facts(&trace, replay_facts) {
                Ok(()) => {
                    return EquivOutcome::Proved(RewriteProofTrace {
                        replayed_valid: true,
                        ..trace
                    });
                }
                Err(reason) => format!("extracted proof trace failed independent replay: {reason}"),
            }
        }
        Err(reason) => reason,
    };

    // 2. G13 (RT-5-1): Symmetric reverse extraction `search_rhs ->* search_lhs`.
    // When forward extraction walks a metavariable-dropping rule backward (e.g. `0` ~>
    // `(sample a $zq$q (sub a a))`), extracting in the reverse direction yields a clean,
    // closed-metavariable trace (`(sub a a) -> 0`, `(sample a $zq$q 0) -> 0`) with `reversed: true`.
    if let Ok((rev_steps, rev_used_rules)) = extract_trace_steps(search_rhs, search_lhs, egraph) {
        let rev_trace = RewriteProofTrace {
            lhs: orig_lhs.to_string(),
            rhs: orig_rhs.to_string(),
            steps: rev_steps,
            used_rules: rev_used_rules,
            replayed_valid: false,
            reversed: true,
        };
        if replay_trace_with_facts(&rev_trace, replay_facts).is_ok() {
            return EquivOutcome::Proved(RewriteProofTrace {
                replayed_valid: true,
                ..rev_trace
            });
        }
    }

    EquivOutcome::NotEquivalent { reason: fwd_err }
}

/// When `egg` fires `rw_dead_sample_elim` / `rw_dead_sample_elim_zq` on a body `B` that shares
/// an e-class with a syntactically `k`-free representative `B'` (e.g. `(xor k k)` and `0`),
/// splice the congruence proof `B => ... => B'` inside `(sample k U _)` BEFORE eliminating the
/// dead sample, so every emitted step is syntactically valid under `replay_trace`.
/// Returns `(steps, next_flat_index)`.
fn try_expand_dead_sample(
    rule_id: &str,
    dir_str: &str,
    before_s: &str,
    flat_strs: &[String],
    after_idx: usize,
    egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
) -> Option<(Vec<RewriteStep>, usize)> {
    if rule_id != "rw_dead_sample_elim"
        && rule_id != "rw_dead_sample_elim_zq"
        && rule_id != "rw_sample_unused_elim"
    {
        return None;
    }
    if dir_str != "forward" {
        return None;
    }
    let before = parse_expr(before_s).ok()?;
    let br = root_id(&before);
    let CryptoLang::Sample([var_id, dist_id, body_id]) = before[br] else {
        return None;
    };
    let CryptoLang::Symbol(k_sym) = before[var_id] else {
        return None;
    };
    let body_expr = extract_subtree(&before, body_id);
    if !recexpr_free_vars(&body_expr).contains(&k_sym) {
        return None;
    }
    let body_eid = egraph.lookup_expr(&body_expr)?;
    let dist_tok = before[dist_id].to_string();
    let body_canonical = egraph.find(body_eid);
    let mut best_clean: Option<RecExpr<CryptoLang>> = None;
    for node in &egraph[body_canonical].nodes {
        if node.children().is_empty() {
            let mut cand = RecExpr::default();
            cand.add(node.clone());
            if !recexpr_free_vars(&cand).contains(&k_sym) {
                best_clean = Some(cand);
                break;
            }
        }
    }
    if best_clean.is_none() {
        // General case: the body e-class has a clean representative of its own
        // (e.g. an inner masked sample simplified to `(sample k d k)`), not just a
        // childless representative. Extract the smallest term from the e-class and
        // verify it no longer depends on the dead binder.
        let extractor = Extractor::new(egraph, AstSize);
        let (_cost, cand) = extractor.find_best(body_canonical);
        if !recexpr_free_vars(&cand).contains(&k_sym) {
            best_clean = Some(cand);
        }
    }
    let clean_expr = best_clean?;
    let clean_str = clean_expr.to_string();

    let mut out = Vec::new();
    let mut sub_expl = egraph.explain_equivalence(&body_expr, &clean_expr);
    for pair in sub_expl.make_flat_explanation().windows(2) {
        let sb = pair[0].remove_rewrites().to_string();
        let sa = pair[1].remove_rewrites().to_string();
        let (raw_rule, direction) = extract_rule_annotation(&pair[1])?;
        let (rid, d) = match direction {
            "forward" => decode_egg_rule_name(raw_rule),
            "backward" => {
                let (base, od) = decode_egg_rule_name(raw_rule);
                (base, if od == "forward" { "backward" } else { "forward" })
            }
            _ => unreachable!(),
        };
        out.push(RewriteStep {
            rule_id: rid,
            direction: d.to_string(),
            before: format!("(sample {k_sym} {dist_tok} {sb})"),
            after: format!("(sample {k_sym} {dist_tok} {sa})"),
        });
    }
    out.push(RewriteStep {
        rule_id: rule_id.to_string(),
        direction: "forward".to_string(),
        before: format!("(sample {k_sym} {dist_tok} {clean_str})"),
        after: clean_str.clone(),
    });

    // If `clean_str` matches a later node in `flat_strs`, jump straight to it (avoiding any detour).
    if let Some(rel) = flat_strs[after_idx..].iter().rposition(|s| *s == clean_str) {
        return Some((out, after_idx + rel));
    }

    let after = parse_expr(&flat_strs[after_idx]).ok()?;
    let mut tail_expl = egraph.explain_equivalence(&clean_expr, &after);
    for pair in tail_expl.make_flat_explanation().windows(2) {
        let sb = pair[0].remove_rewrites().to_string();
        let sa = pair[1].remove_rewrites().to_string();
        let (raw_rule, direction) = extract_rule_annotation(&pair[1])?;
        let (rid, d) = match direction {
            "forward" => decode_egg_rule_name(raw_rule),
            "backward" => {
                let (base, od) = decode_egg_rule_name(raw_rule);
                (base, if od == "forward" { "backward" } else { "forward" })
            }
            _ => unreachable!(),
        };
        out.push(RewriteStep {
            rule_id: rid,
            direction: d.to_string(),
            before: sb,
            after: sa,
        });
    }
    Some((out, after_idx))
}

fn extract_rule_annotation(term: &FlatTerm<CryptoLang>) -> Option<(Symbol, &'static str)> {
    if let Some(sym) = term.forward_rule {
        return Some((sym, "forward"));
    }
    if let Some(sym) = term.backward_rule {
        return Some((sym, "backward"));
    }
    for child in &term.children {
        if let Some(found) = extract_rule_annotation(child) {
            return Some(found);
        }
    }
    None
}

/// Detect classic unsound rewrite attempts so callers receive sharp `SideConditionRejected` diagnostics.
fn detect_side_condition_violation(
    lhs: &RecExpr<CryptoLang>,
    rhs: &RecExpr<CryptoLang>,
) -> Option<EquivOutcome> {
    let lr = root_id(lhs);
    let rr = root_id(rhs);

    // Two-Time Pad / key reuse under `sample`.
    if let CryptoLang::Sample([lv, ld, lb]) = &lhs[lr] {
        if let (CryptoLang::Symbol(k), CryptoLang::Uniform | CryptoLang::UniformZq) =
            (&lhs[*lv], &lhs[*ld])
        {
            let counts = subtree_var_counts(lhs, *lb);
            let k_count = counts.get(k).copied().unwrap_or(0);
            if k_count >= 2 {
                // Distinguish self-canceling `(xor k k)` vs multi-use Two-Time Pad.
                if matches!(rhs[rr], CryptoLang::Sample(_))
                    && matches!(lhs[*lb], CryptoLang::Xor([a, b]) if lhs[a] == CryptoLang::Symbol(*k) && lhs[b] == CryptoLang::Symbol(*k))
                {
                    return Some(EquivOutcome::SideConditionRejected {
                        rule_id: "rw_otp_mask_elim".to_string(),
                        code: "E_REWRITE_SELF_DEP".to_string(),
                        reason: format!(
                            "variable '{k}' is self-dependent in body (appears {k_count} times); cannot eliminate OTP mask"
                        ),
                    });
                }
                if matches!(rhs[rr], CryptoLang::Sample(_)) {
                    return Some(EquivOutcome::SideConditionRejected {
                        rule_id: "rw_otp_mask_elim".to_string(),
                        code: "E_REWRITE_KEY_REUSE".to_string(),
                        reason: format!(
                            "key '{k}' is reused {k_count} times in sample body (Two-Time Pad violation)"
                        ),
                    });
                }
            }
        }
    }

    // Dependent `sample_commute`: `(sample a da (sample b db body))` where `a` is free in `db`.
    if let CryptoLang::Sample([av, da, inner]) = &lhs[lr] {
        if let CryptoLang::Sample([bv, db, _body]) = &lhs[*inner] {
            if let (CryptoLang::Symbol(sa), CryptoLang::Symbol(sb)) = (&lhs[*av], &lhs[*bv]) {
                let db_fv = subtree_free_vars(lhs, *db);
                let da_fv = subtree_free_vars(lhs, *da);
                if sa == sb || db_fv.contains(sa) || da_fv.contains(sb) {
                    if let CryptoLang::Sample([rbv, _, _]) = &rhs[rr] {
                        if rhs[*rbv] == CryptoLang::Symbol(*sb) {
                            return Some(EquivOutcome::SideConditionRejected {
                                rule_id: "rw_sample_commute".to_string(),
                                code: "E_REWRITE_DEPENDENT_SAMPLE".to_string(),
                                reason: format!(
                                    "samples '{sa}' and '{sb}' are dependent or shadowed and cannot commute"
                                ),
                            });
                        }
                    }
                }
            }
        }
    }

    None
}

// ── Independent Trace Replayer ──────────────────────────────────────────────

/// Independently replay and validate an extracted `RewriteProofTrace` without trusting `egg`.
/// Verifies:
/// - Every `rule_id` is registered in `rule_manifest()`.
/// - `used_rules` and step `rule_id`s are consistent.
/// - Step chain endpoints match `lhs` and `rhs` (up to capture-avoiding alpha-equivalence).
/// - Consecutive steps chain exactly (`steps[i].after == steps[i+1].before`).
/// - Every single step is a valid 1-position rewrite matching the rule pattern AND its semantic side-condition.
pub fn replay_trace(trace: &RewriteProofTrace) -> Result<(), String> {
    replay_trace_with_facts(trace, None)
}

/// Independently replay and validate an extracted `RewriteProofTrace`, additionally checking
/// relational stateful-frame predicates (`fresh`, `disjoint`, `indep`, `pure`) against `facts`
/// when provided.
pub fn replay_trace_with_facts(
    trace: &RewriteProofTrace,
    facts: Option<&RelationalFactStore>,
) -> Result<(), String> {
    let manifest: BTreeMap<String, _> = rule_manifest()
        .into_iter()
        .map(|m| (m.id.clone(), m))
        .collect();

    let is_known_rule = |id: &str| manifest.contains_key(id) || id == "rw_effect_sample_swap";

    for r in &trace.used_rules {
        if !is_known_rule(r) {
            return Err(format!("unregistered rule '{r}' in used_rules"));
        }
    }

    let lhs_expr = parse_expr(&trace.lhs)?;
    let rhs_expr = parse_expr(&trace.rhs)?;

    if trace.steps.is_empty() {
        if !alpha_equiv(&lhs_expr, &rhs_expr) {
            return Err(format!(
                "empty proof trace cannot equate non-alpha-equivalent terms '{}' and '{}'",
                trace.lhs, trace.rhs
            ));
        }
        return Ok(());
    }

    let (expected_start, expected_end) = if trace.reversed {
        (&rhs_expr, &lhs_expr)
    } else {
        (&lhs_expr, &rhs_expr)
    };

    let first_before = parse_expr(&trace.steps[0].before)?;
    if !alpha_equiv(expected_start, &first_before) {
        return Err(format!(
            "trace start '{}' does not match {} '{}'",
            trace.steps[0].before,
            if trace.reversed { "rhs" } else { "lhs" },
            if trace.reversed { &trace.rhs } else { &trace.lhs }
        ));
    }

    let last_step = trace
        .steps
        .last()
        .ok_or_else(|| "trace unexpectedly empty".to_string())?;
    let last_after = parse_expr(&last_step.after)?;
    if !alpha_equiv(expected_end, &last_after) {
        return Err(format!(
            "trace end '{}' does not match {} '{}'",
            last_step.after,
            if trace.reversed { "lhs" } else { "rhs" },
            if trace.reversed { &trace.lhs } else { &trace.rhs }
        ));
    }

    for (idx, step) in trace.steps.iter().enumerate() {
        let (lhs_pat_str, rhs_pat_str) = if let Some(meta) = manifest.get(&step.rule_id) {
            (meta.lhs_pattern.as_str(), meta.rhs_pattern.as_str())
        } else if step.rule_id == "rw_effect_sample_swap" {
            (
                "(effect_bind ?y ?e (sample ?x ?d ?b))",
                "(sample ?x ?d (effect_bind ?y ?e ?b))",
            )
        } else {
            return Err(format!("step {idx}: unregistered rule_id '{}'", step.rule_id));
        };
        if !trace.used_rules.contains(&step.rule_id) {
            return Err(format!(
                "step {idx}: rule_id '{}' missing from used_rules",
                step.rule_id
            ));
        }
        if step.direction != "forward" && step.direction != "backward" {
            return Err(format!(
                "step {idx}: invalid direction '{}' (expected 'forward' or 'backward')",
                step.direction
            ));
        }

        let before = parse_expr(&step.before)?;
        let after = parse_expr(&step.after)?;

        if idx > 0 {
            let prev_after = parse_expr(&trace.steps[idx - 1].after)?;
            if prev_after.to_string() != before.to_string() {
                return Err(format!(
                    "step {idx}: broken chain; previous after '{}' != current before '{}'",
                    trace.steps[idx - 1].after,
                    step.before
                ));
            }
        }

        let (src_pat_str, dst_pat_str) = if step.direction == "forward" {
            (lhs_pat_str, rhs_pat_str)
        } else {
            (rhs_pat_str, lhs_pat_str)
        };
        let src_pat: Pattern<CryptoLang> = src_pat_str
            .parse()
            .map_err(|e| format!("invalid rule lhs pattern '{src_pat_str}': {e}"))?;
        let dst_pat: Pattern<CryptoLang> = dst_pat_str
            .parse()
            .map_err(|e| format!("invalid rule rhs pattern '{dst_pat_str}': {e}"))?;

        // G13 (RT-5-1): Reject any step whose target pattern introduces metavariables absent
        // from its source pattern (e.g. backward application of `rw_sub_self`, `rw_xor_self`,
        // `rw_dead_sample_elim`, `rw_dead_sample_elim_zq`, `rw_mod_mul_zero`).
        if !pattern_is_metavar_closed(&src_pat.ast, &dst_pat.ast) {
            return Err(format!(
                "step {idx}: rule '{}' in '{}' direction introduces unbound metavariable(s) absent from source pattern",
                step.rule_id, step.direction
            ));
        }

        if !verify_single_step(
            &step.rule_id,
            &step.direction,
            &src_pat.ast,
            &dst_pat.ast,
            &before,
            root_id(&before),
            &after,
            root_id(&after),
            facts,
        ) {
            return Err(format!(
                "step {idx}: invalid {} application of '{}' from '{}' to '{}'",
                step.direction, step.rule_id, step.before, step.after
            ));
        }
    }

    Ok(())
}

fn pattern_is_metavar_closed(
    src_pat: &PatternAst<CryptoLang>,
    dst_pat: &PatternAst<CryptoLang>,
) -> bool {
    let mut src_vars = BTreeSet::new();
    for node in src_pat.as_ref() {
        if let ENodeOrVar::Var(v) = node {
            src_vars.insert(*v);
        }
    }
    for node in dst_pat.as_ref() {
        if let ENodeOrVar::Var(v) = node {
            if !src_vars.contains(v) {
                return false;
            }
        }
    }
    true
}

/// Verify that `after[a_id]` is obtained from `before[b_id]` by applying `(src_pat -> dst_pat)`
/// (with `rule_id`'s semantic side-condition) at **exactly one** subtree position, leaving all
/// surrounding context strictly identical.
#[allow(clippy::too_many_arguments)]
fn verify_single_step(
    rule_id: &str,
    direction: &str,
    src_pat: &PatternAst<CryptoLang>,
    dst_pat: &PatternAst<CryptoLang>,
    before: &RecExpr<CryptoLang>,
    b_id: Id,
    after: &RecExpr<CryptoLang>,
    a_id: Id,
    facts: Option<&RelationalFactStore>,
) -> bool {
    // Try matching the rewrite right at this node.
    let mut env = BTreeMap::new();
    let src_root = Id::from(src_pat.as_ref().len() - 1);
    let dst_root = Id::from(dst_pat.as_ref().len() - 1);
    let mut after_env = BTreeMap::new();
    if match_pattern(src_pat, src_root, before, b_id, &mut env)
        && check_pattern_instantiation(dst_pat, dst_root, after, a_id, before, &env)
        && match_pattern(dst_pat, dst_root, after, a_id, &mut after_env)
        && check_rule_side_condition(
            rule_id,
            direction,
            src_pat,
            dst_pat,
            before,
            &env,
            after,
            &after_env,
            facts,
        )
    {
        return true;
    }

    // Otherwise, recurse into exactly ONE differing child while all other children match identically.
    let bn = &before[b_id];
    let an = &after[a_id];
    if !bn.matches(an) {
        return false;
    }
    let bc = bn.children();
    let ac = an.children();
    if bc.len() != ac.len() {
        return false;
    }

    let mut diff_indices = Vec::new();
    for (i, (&bc_id, &ac_id)) in bc.iter().zip(ac.iter()).enumerate() {
        if !subtrees_equal(before, bc_id, after, ac_id) {
            diff_indices.push(i);
        }
    }

    if diff_indices.len() != 1 {
        return false;
    }
    let i = diff_indices[0];
    verify_single_step(
        rule_id,
        direction,
        src_pat,
        dst_pat,
        before,
        bc[i],
        after,
        ac[i],
        facts,
    )
}

fn subtrees_equal(e1: &RecExpr<CryptoLang>, id1: Id, e2: &RecExpr<CryptoLang>, id2: Id) -> bool {
    let n1 = &e1[id1];
    let n2 = &e2[id2];
    if !n1.matches(n2) {
        return false;
    }
    n1.children()
        .iter()
        .zip(n2.children().iter())
        .all(|(&c1, &c2)| subtrees_equal(e1, c1, e2, c2))
}

fn match_pattern(
    pat: &PatternAst<CryptoLang>,
    p_id: Id,
    expr: &RecExpr<CryptoLang>,
    e_id: Id,
    env: &mut BTreeMap<Var, Id>,
) -> bool {
    match &pat[p_id] {
        ENodeOrVar::Var(v) => {
            if let Some(&bound_id) = env.get(v) {
                subtrees_equal(expr, bound_id, expr, e_id)
            } else {
                env.insert(*v, e_id);
                true
            }
        }
        ENodeOrVar::ENode(pn) => {
            let en = &expr[e_id];
            if !pn.matches(en) {
                return false;
            }
            pn.children()
                .iter()
                .zip(en.children().iter())
                .all(|(&pc, &ec)| match_pattern(pat, pc, expr, ec, env))
        }
    }
}

fn check_pattern_instantiation(
    pat: &PatternAst<CryptoLang>,
    p_id: Id,
    after: &RecExpr<CryptoLang>,
    a_id: Id,
    before: &RecExpr<CryptoLang>,
    env: &BTreeMap<Var, Id>,
) -> bool {
    match &pat[p_id] {
        ENodeOrVar::Var(v) => {
            let Some(&expected_id) = env.get(v) else {
                return false;
            };
            subtrees_equal(before, expected_id, after, a_id)
        }
        ENodeOrVar::ENode(pn) => {
            let an = &after[a_id];
            if !pn.matches(an) {
                return false;
            }
            pn.children()
                .iter()
                .zip(an.children().iter())
                .all(|(&pc, &ac)| check_pattern_instantiation(pat, pc, after, ac, before, env))
        }
    }
}

fn get_var_id(env: &BTreeMap<Var, Id>, name: &str) -> Option<Id> {
    let v: Var = name.parse().ok()?;
    env.get(&v).copied()
}

fn get_bare_sym(expr: &RecExpr<CryptoLang>, id: Id) -> Option<Symbol> {
    match expr[id] {
        CryptoLang::Symbol(s) => Some(s),
        _ => None,
    }
}

fn gcd_u64_replay(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[allow(clippy::too_many_arguments)]
fn check_rule_side_condition(
    rule_id: &str,
    direction: &str,
    src_pat: &PatternAst<CryptoLang>,
    dst_pat: &PatternAst<CryptoLang>,
    before: &RecExpr<CryptoLang>,
    env: &BTreeMap<Var, Id>,
    after: &RecExpr<CryptoLang>,
    after_env: &BTreeMap<Var, Id>,
    facts: Option<&RelationalFactStore>,
) -> bool {
    let (expr, active_env) = if direction == "forward" {
        (before, env)
    } else {
        (after, after_env)
    };
    // Unified purity invariant for every non-linear (duplicating, contracting, or erasing)
    // rewrite rule (`RT-W14-13`), matching `rules::PureNonLinearGuard` 1-to-1.
    let pure_vars = crate::rules::non_linear_meta_vars_ast(src_pat, dst_pat);
    if !pure_vars.is_empty() {
        let empty_facts = RelationalFactStore::new();
        let active_facts = facts.unwrap_or(&empty_facts);
        if !pure_vars.iter().all(|v| {
            active_env
                .get(v)
                .is_some_and(|&id| active_facts.is_pure_subtree(expr, id))
        }) {
            return false;
        }
    }
    // Typed-domain conflict guard shared by single-domain algebraic / package rewrite rules:
    // known bit widths / moduli among matched operands must agree; unknown domains stay
    // unknown. Distributional rules manage their own typed side conditions (e.g. OTP key
    // width may exceed the message width), and heterogeneous multi-argument primitive rules
    // (such as AEAD with 128-bit key + 96-bit nonce + arbitrary AAD/message) legitimately
    // take distinct bit widths across different parameter slots.
    let skip_uniform_width_check = matches!(
        rule_id,
        "rw_otp_mask_elim"
            | "rw_add_mask_elim"
            | "rw_xor_mask_left_elim"
            | "rw_add_mask_left_elim"
            | "rw_mul_mask_left_elim"
            | "rw_gexp_blind"
            | "rw_dead_sample_elim"
            | "rw_dead_sample_elim_zq"
            | "rw_sample_commute"
            | "rw_sample_unused_elim"
            | "rw_frame_fresh_comm"
            | "rw_frame_indep_drop_unused"
            | "rw_itree_reject_unroll"
            | "rw_itree_reject_uniform"
            | "rw_kem_implicit_reject_uniform"
            | "rw_effect_sample_swap"
            | "rw_aead_enc_dec_roundtrip"
            | "rw_aead_aad_mismatch_reject"
            | "rw_kem_encaps_decaps_roundtrip"
            | "rw_ro_consistent"
            | "rw_ro_domain_split"
            | "rw_ro_lazy_eager"
            | "rw_ro_reprogram_hit"
            | "rw_ro_reprogram_miss"
            | "rw_prf_eval_consistent"
    );
    if !skip_uniform_width_check {
        let mut bv_width: Option<DomainSize> = None;
        let mut zm_mod: Option<DomainSize> = None;
        for &id in active_env.values() {
            if let Some(dom) = infer_subtree_domain(expr, id) {
                match dom {
                    DomainType::BitVec(w) => {
                        if let Some(prev) = bv_width {
                            if prev != w {
                                return false;
                            }
                        } else {
                            bv_width = Some(w);
                        }
                    }
                    DomainType::ZMod(q) | DomainType::ZqStar(q) => {
                        if let Some(prev) = zm_mod {
                            if prev != q {
                                return false;
                            }
                        } else {
                            zm_mod = Some(q);
                        }
                    }
                }
            }
        }
    }
    match rule_id {
        "rw_otp_mask_elim"
        | "rw_xor_mask_left_elim"
        | "rw_add_mask_elim"
        | "rw_add_mask_left_elim"
        | "rw_mul_mask_left_elim" => {
            let Some(k_id) = get_var_id(active_env, "?k") else { return false };
            let Some(m_id) = get_var_id(active_env, "?m") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(k_sym) = get_bare_sym(expr, k_id) else { return false };
            let fv = subtree_free_vars(expr, m_id);
            let counts = subtree_var_counts(expr, m_id);
            if fv.contains(&k_sym) || counts.get(&k_sym).copied().unwrap_or(0) != 0 {
                return false;
            }
            let Some(key_dom) = infer_dist_domain(expr, d_id) else {
                return false;
            };
            let msg_dom = infer_subtree_domain(expr, m_id);
            match rule_id {
                "rw_otp_mask_elim" | "rw_xor_mask_left_elim" => {
                    let DomainType::BitVec(kw) = key_dom else { return false };
                    match msg_dom {
                        Some(DomainType::BitVec(mw)) => bitvec_width_covers(kw, mw),
                        None => matches!(expr[m_id], CryptoLang::Symbol(s) if is_untyped_free_symbol(s.as_str()))
                            && bitvec_width_at_least(kw, DEFAULT_GAME_MESSAGE_BITS),
                        _ => false,
                    }
                }
                "rw_add_mask_elim" | "rw_add_mask_left_elim" => {
                    let DomainType::ZMod(kq) = key_dom else { return false };
                    matches!(msg_dom, Some(DomainType::ZMod(mq)) if mq == kq)
                }
                "rw_mul_mask_left_elim" => {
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
                    if !domain_ok || concrete_q == 0 {
                        return false;
                    }
                    // Invertibility check when the message multiplier is a known constant.
                    let constant = match &expr[m_id] {
                        CryptoLang::Const(c) => Some(*c),
                        CryptoLang::One => Some(1),
                        CryptoLang::Zero => Some(0),
                        _ => None,
                    };
                    constant
                        .is_some_and(|c| c != 0 && gcd_u64_replay(c.unsigned_abs(), concrete_q) == 1)
                }
                _ => false,
            }
        }
        "rw_kem_implicit_reject_uniform"
        | "rw_prf_prg_stretch_equiv"
        | "rw_ro_domain_sep_comm"
        | "rw_itree_reject_uniform"
        | "rw_ntt_zero"
        | "rw_intt_zero"
        | "rw_paillier_add_hom"
        | "rw_gm_xor_hom"
        | "rw_elgamal_mul_hom" => false,
        "rw_tdp_eval_invert" | "rw_tdp_invert_eval" => {
            let (Some(pk_id), Some(td_id)) =
                (get_var_id(active_env, "?pk"), get_var_id(active_env, "?td"))
            else {
                return false;
            };
            let (Some(pk_s), Some(td_s)) = (get_bare_sym(expr, pk_id), get_bare_sym(expr, td_id))
            else {
                return false;
            };
            match (
                extract_canonical_key_pair_id("pk", pk_s.as_str()),
                extract_canonical_key_pair_id("td", td_s.as_str()),
            ) {
                (Some(x), Some(y)) => x == y,
                _ => false,
            }
        }
        "rw_kem_encaps_decaps_roundtrip" => {
            let (Some(pk_id), Some(sk_id)) =
                (get_var_id(active_env, "?pk"), get_var_id(active_env, "?sk"))
            else {
                return false;
            };
            let (Some(pk_s), Some(sk_s)) = (get_bare_sym(expr, pk_id), get_bare_sym(expr, sk_id))
            else {
                return false;
            };
            let kp_ok = match (
                extract_canonical_key_pair_id("pk", pk_s.as_str()),
                extract_canonical_key_pair_id("sk", sk_s.as_str()),
            ) {
                (Some(x), Some(y)) => x == y,
                _ => false,
            };
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            kp_ok
                && ["?pk", "?r"]
                    .iter()
                    .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
        }
        "rw_paillier_rerand_dec" | "rw_elgamal_rerand_dec" | "rw_gm_rerand_dec" => {
            let (Some(pk_id), Some(sk_id)) =
                (get_var_id(active_env, "?pk"), get_var_id(active_env, "?sk"))
            else {
                return false;
            };
            let (Some(pk_s), Some(sk_s)) = (get_bare_sym(expr, pk_id), get_bare_sym(expr, sk_id))
            else {
                return false;
            };
            let kp_ok = match (
                extract_canonical_key_pair_id("pk", pk_s.as_str()),
                extract_canonical_key_pair_id("sk", sk_s.as_str()),
            ) {
                (Some(x), Some(y)) => x == y,
                _ => false,
            };
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            kp_ok
                && ["?pk", "?c", "?r"]
                    .iter()
                    .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
        }
        "rw_ntt_intt_inv" | "rw_intt_ntt_inv" => {
            let Some(x_id) = get_var_id(active_env, "?x") else { return false };
            if !infer_subtree_sort(expr, x_id).is_compatible(Sort::ZMod) {
                return false;
            }
            match &expr[x_id] {
                CryptoLang::Ntt(_) | CryptoLang::Intt(_) => true,
                CryptoLang::Symbol(sym) => sym.as_str().contains("$ntt$"),
                _ => false,
            }
        }
        "rw_effect_sample_swap" => {
            let (Some(x_id), Some(d_id), Some(y_id), Some(e_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?d"),
                get_var_id(active_env, "?y"),
                get_var_id(active_env, "?e"),
            ) else {
                return false;
            };
            let (Some(sx), Some(sy)) = (get_bare_sym(expr, x_id), get_bare_sym(expr, y_id)) else {
                return false;
            };
            sx != sy
                && !subtree_free_vars(expr, e_id).contains(&sx)
                && !subtree_free_vars(expr, d_id).contains(&sy)
        }
        "rw_gexp_blind" => {
            let Some(r_id) = get_var_id(active_env, "?r") else { return false };
            let Some(g_id) = get_var_id(active_env, "?g") else { return false };
            let Some(x_id) = get_var_id(active_env, "?x") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(r_sym) = get_bare_sym(expr, r_id) else { return false };
            if subtree_free_vars(expr, g_id).contains(&r_sym) {
                return false;
            }
            let fv = subtree_free_vars(expr, x_id);
            let counts = subtree_var_counts(expr, x_id);
            if fv.contains(&r_sym) || counts.get(&r_sym).copied().unwrap_or(0) != 0 {
                return false;
            }
            let Some(DomainType::ZMod(q)) = infer_dist_domain(expr, d_id) else {
                return false;
            };
            if !matches!(infer_subtree_domain(expr, x_id), Some(DomainType::ZMod(qm)) if qm == q) {
                return false;
            }
            match q {
                DomainSize::Symbolic(_) => true,
                DomainSize::Concrete(c) => {
                    get_bare_sym(expr, g_id)
                        .and_then(|s| parse_group_order_tag(s.as_str()))
                        == Some(c)
                }
            }
        }
        "rw_dead_sample_elim" | "rw_dead_sample_elim_zq" => {
            let Some(k_id) = get_var_id(active_env, "?k") else { return false };
            let Some(body_id) = get_var_id(active_env, "?body") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(k_sym) = get_bare_sym(expr, k_id) else { return false };
            if subtree_free_vars(expr, body_id).contains(&k_sym) {
                return false;
            }
            match (rule_id, infer_dist_domain(expr, d_id)) {
                ("rw_dead_sample_elim", Some(DomainType::BitVec(w))) => w.is_positive_or_symbolic(),
                ("rw_dead_sample_elim_zq", Some(DomainType::ZMod(q))) => q.is_positive_or_symbolic(),
                _ => false,
            }
        }
        "rw_sample_unused_elim" => {
            let Some(k_id) = get_var_id(active_env, "?k") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(body_id) = get_var_id(active_env, "?body") else { return false };
            let Some(k_sym) = get_bare_sym(expr, k_id) else { return false };
            if subtree_free_vars(expr, body_id).contains(&k_sym) {
                return false;
            }
            let pure_ok = if let Some(f) = facts {
                f.is_pure_subtree(expr, d_id)
            } else {
                RelationalFactStore::new().is_pure_subtree(expr, d_id)
            };
            pure_ok
                && get_bare_sym(expr, d_id)
                    .is_some_and(|s| s.as_str().starts_with("$dist$nonempty$"))
        }
        "rw_sample_commute" => {
            let (Some(a_id), Some(b_id), Some(da_id), Some(db_id)) = (
                get_var_id(env, "?a"),
                get_var_id(env, "?b"),
                get_var_id(env, "?da"),
                get_var_id(env, "?db"),
            ) else {
                return false;
            };
            let (Some(sa), Some(sb)) = (get_bare_sym(before, a_id), get_bare_sym(before, b_id)) else {
                return false;
            };
            sa != sb
                && !subtree_free_vars(before, db_id).contains(&sa)
                && !subtree_free_vars(before, da_id).contains(&sb)
        }
        "rw_ro_domain_split" => {
            let (Some(t1_id), Some(t2_id)) = (get_var_id(env, "?t1"), get_var_id(env, "?t2")) else {
                return false;
            };
            let (Some(s1), Some(s2)) = (get_bare_sym(before, t1_id), get_bare_sym(before, t2_id)) else {
                return false;
            };
            s1 != s2
        }
        "rw_aead_enc_dec_roundtrip" => {
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            ["?k", "?n", "?ad"]
                .iter()
                .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
        }
        "rw_aead_aad_mismatch_reject" => {
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            if !["?k", "?n", "?m"]
                .iter()
                .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
            {
                return false;
            }
            let (Some(ad1_id), Some(ad2_id)) =
                (get_var_id(active_env, "?ad1"), get_var_id(active_env, "?ad2"))
            else {
                return false;
            };
            let const_val = |id: Id| match expr[id] {
                CryptoLang::Zero => Some(0i64),
                CryptoLang::One => Some(1i64),
                CryptoLang::Const(c) => Some(c),
                _ => None,
            };
            if let (Some(c1), Some(c2)) = (const_val(ad1_id), const_val(ad2_id)) {
                return c1 != c2;
            }
            if let (Some(s1), Some(s2)) =
                (get_bare_sym(expr, ad1_id), get_bare_sym(expr, ad2_id))
            {
                return is_const_tag_symbol(s1.as_str())
                    && is_const_tag_symbol(s2.as_str())
                    && s1 != s2;
            }
            false
        }
        "rw_xor_comm"
        | "rw_xor_assoc"
        | "rw_xor_zero_right"
        | "rw_xor_zero_left"
        | "rw_xor_self"
        | "rw_xor_cancel_right"
        | "rw_bv_and_idemp"
        | "rw_bv_or_idemp"
        | "rw_bv_and_zero"
        | "rw_bv_or_zero"
        | "rw_bv_xor_cancel_right"
        | "rw_bv_xor_cancel_left"
        | "rw_bv_not_inv"
        | "rw_bv_and_comm"
        | "rw_bv_or_comm"
        | "rw_bv_and_assoc"
        | "rw_bv_or_assoc"
        | "rw_bv_and_absorb_or"
        | "rw_bv_or_absorb_and"
        | "rw_bv_demorgan_and"
        | "rw_bv_demorgan_or"
        | "rw_bv_xor_not_left"
        | "rw_bv_xor_not_right"
        | "rw_bv_rotl_zero"
        | "rw_bv_rotr_zero"
        | "rw_bv_shl_zero"
        | "rw_bv_shr_zero"
        | "rw_bv_and_mask_idemp"
        | "rw_bv_sub_self"
        | "rw_gl_bit_zero"
        | "rw_mba_add_to_xor_and"
        | "rw_mba_xor_and_to_add"
        | "rw_mba_or_to_xor_and"
        | "rw_mba_xor_to_or_sub_and"
        | "rw_mba_sub_to_xor_andnot"
        | "rw_mba_neg_to_not_inc"
        | "rw_mba_not_to_neg_dec"
        | "rw_mba_add_not_cancel"
        | "rw_mba_and_or_sum"
        | "rw_mba_xor_double_and" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::BitVec))
        }
        "rw_bv_rotl_rotr_inv" | "rw_mba_rotl_rotr_cancel" | "rw_mba_rotr_rotl_cancel" => {
            let x_ok = get_var_id(active_env, "?x")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::BitVec));
            let k_ok = get_var_id(active_env, "?k").is_some_and(|id| {
                matches!(
                    infer_subtree_sort(expr, id),
                    Sort::Unknown | Sort::ZMod | Sort::BitVec
                )
            });
            x_ok && k_ok
        }
        "rw_add_comm"
        | "rw_add_assoc"
        | "rw_add_zero_right"
        | "rw_sub_self"
        | "rw_mul_comm"
        | "rw_mul_assoc"
        | "rw_mul_one_right"
        | "rw_mod_add_zero"
        | "rw_mod_mul_one"
        | "rw_mod_mul_zero"
        | "rw_mod_neg_inv"
        | "rw_mod_sub_self"
        | "rw_mod_sub_cancel"
        | "rw_mod_add_zero_left"
        | "rw_mod_mul_one_left"
        | "rw_mod_mul_zero_left"
        | "rw_mod_sub_zero"
        | "rw_mod_neg_zero"
        | "rw_mod_add_neg_left"
        | "rw_mod_dist_left"
        | "rw_mod_dist_right"
        | "rw_ntt_add_hom"
        | "rw_lwe_sample_add_zero" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod))
        }
        "rw_gmul_comm"
        | "rw_gmul_assoc"
        | "rw_gmul_id_right"
        | "rw_gmul_inv_right"
        | "rw_gexp_zero"
        | "rw_grp_inv_inv"
        | "rw_grp_mul_inv_self"
        | "rw_grp_exp_zero"
        | "rw_grp_exp_one"
        | "rw_grp_mul_id_left"
        | "rw_grp_inv_id"
        | "rw_grp_mul_inv_left"
        | "rw_commit_pedersen_zero" => {
            let has_gt = active_env
                .values()
                .any(|&id| infer_subtree_sort(expr, id) == Sort::GroupGT);
            let target = if has_gt { Sort::GroupGT } else { Sort::Group };
            active_env.values().all(|&id| {
                if target == Sort::GroupGT && matches!(expr[id], CryptoLang::GId) {
                    true
                } else {
                    infer_subtree_sort(expr, id).is_compatible(target)
                }
            })
        }
        "rw_pairing_inv_left"
        | "rw_pairing_inv_right"
        | "rw_pairing_id_left"
        | "rw_pairing_id_right"
        | "rw_pairing_mul_left" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::Group))
        }
        "rw_gexp_add" | "rw_gexp_mul" => {
            let Some(g_id) = get_var_id(active_env, "?g") else { return false };
            let Some(a_id) = get_var_id(active_env, "?a") else { return false };
            let Some(b_id) = get_var_id(active_env, "?b") else { return false };
            let g_ok = infer_subtree_sort(expr, g_id).is_any_group();
            let a_ok = infer_subtree_sort(expr, a_id).is_compatible(Sort::ZMod);
            let b_ok = infer_subtree_sort(expr, b_id).is_compatible(Sort::ZMod);
            if !(g_ok && a_ok && b_ok) {
                return false;
            }
            let base_order = get_bare_sym(expr, g_id).and_then(|s| parse_group_order_tag(s.as_str()));
            for eid in [a_id, b_id] {
                if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = infer_subtree_domain(expr, eid) {
                    if let DomainSize::Concrete(c) = q {
                        if base_order != Some(c) {
                            return false;
                        }
                    }
                }
            }
            true
        }
        "rw_grp_exp_mul_dist" => {
            let g_ok = get_var_id(active_env, "?g")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_any_group());
            let h_ok = get_var_id(active_env, "?h")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_any_group());
            let a_ok = get_var_id(active_env, "?a")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod));
            g_ok && h_ok && a_ok
        }
        "rw_grp_exp_neg" => {
            let Some(g_id) = get_var_id(active_env, "?g") else { return false };
            let Some(a_id) = get_var_id(active_env, "?a") else { return false };
            if !(infer_subtree_sort(expr, g_id).is_any_group()
                && infer_subtree_sort(expr, a_id).is_compatible(Sort::ZMod))
            {
                return false;
            }
            let base_order = get_bare_sym(expr, g_id).and_then(|s| parse_group_order_tag(s.as_str()));
            if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = infer_subtree_domain(expr, a_id) {
                if let DomainSize::Concrete(c) = q {
                    if base_order != Some(c) {
                        return false;
                    }
                }
            }
            true
        }
        "rw_commit_pedersen_hom" => {
            ["?m1", "?r1", "?m2", "?r2"].iter().all(|v| {
                get_var_id(active_env, v).is_some_and(|id| {
                    if !infer_subtree_sort(expr, id).is_compatible(Sort::ZMod) {
                        return false;
                    }
                    if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = infer_subtree_domain(expr, id) {
                        q.is_symbolic()
                    } else {
                        true
                    }
                })
            })
        }
        "rw_pairing_bilin_left" => {
            let g1_ok = get_var_id(active_env, "?g1")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let g2_ok = get_var_id(active_env, "?g2")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let a_ok = get_var_id(active_env, "?a")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod));
            g1_ok && g2_ok && a_ok
        }
        "rw_pairing_bilin_right" => {
            let g1_ok = get_var_id(active_env, "?g1")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let g2_ok = get_var_id(active_env, "?g2")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let b_ok = get_var_id(active_env, "?b")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod));
            g1_ok && g2_ok && b_ok
        }
        "rw_ssp_comp_assoc"
        | "rw_ssp_comp_id_left"
        | "rw_ssp_comp_id_right"
        | "rw_ssp_par_comm"
        | "rw_pkg_seq_assoc"
        | "rw_pkg_seq_id_left"
        | "rw_pkg_seq_id_right"
        | "rw_hybrid_step_id" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::Pkg))
        }
        "rw_agm_linear_rep_expand" => {
            let g_ok = ["?g1", "?g2"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group))
            });
            let a_ok = ["?a1", "?a2"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod))
            });
            g_ok && a_ok
        }
        "rw_agm_pairing_poly_check" => {
            let g_ok = ["?g1", "?g2"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group))
            });
            let p_ok = ["?p", "?q"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod))
            });
            g_ok && p_ok
        }
        "rw_frame_fresh_comm" => {
            let (Some(a_id), Some(b_id), Some(ea_id), Some(eb_id)) = (
                get_var_id(env, "?a"),
                get_var_id(env, "?b"),
                get_var_id(env, "?ea"),
                get_var_id(env, "?eb"),
            ) else {
                return false;
            };
            let (Some(sa), Some(sb)) = (get_bare_sym(before, a_id), get_bare_sym(before, b_id)) else {
                return false;
            };
            if sa == sb
                || subtree_free_vars(before, eb_id).contains(&sa)
                || subtree_free_vars(before, ea_id).contains(&sb)
            {
                return false;
            }
            if let Some(f) = facts {
                f.is_fresh(sa) && f.is_fresh(sb) && f.are_indep(sa, sb)
            } else {
                false
            }
        }
        "rw_frame_disjoint_table_swap" | "rw_presample_reprogram_disjoint" => {
            let (Some(t1_id), Some(t2_id)) =
                (get_var_id(active_env, "?t1"), get_var_id(active_env, "?t2"))
            else {
                return false;
            };
            let (Some(s1), Some(s2)) = (get_bare_sym(expr, t1_id), get_bare_sym(expr, t2_id)) else {
                return false;
            };
            if s1 == s2 {
                return false;
            }
            if let Some(f) = facts {
                f.are_disjoint(s1, s2)
            } else {
                false
            }
        }
        "rw_frame_indep_drop_unused" => {
            let (Some(x_id), Some(e_id), Some(body_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?e"),
                get_var_id(active_env, "?body"),
            ) else {
                return false;
            };
            let Some(sx) = get_bare_sym(expr, x_id) else {
                return false;
            };
            let body_fv = subtree_free_vars(expr, body_id);
            if body_fv.contains(&sx) {
                return false;
            }
            if let Some(f) = facts {
                f.is_pure_subtree(expr, e_id) && f.is_indep_of_vars(sx, &body_fv)
            } else {
                false
            }
        }
        "rw_game_dead_assign_elim" => {
            let (Some(x_id), Some(e_id), Some(body_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?e"),
                get_var_id(active_env, "?body"),
            ) else {
                return false;
            };
            let Some(sx) = get_bare_sym(expr, x_id) else {
                return false;
            };
            if subtree_free_vars(expr, body_id).contains(&sx) {
                return false;
            }
            if let Some(f) = facts {
                f.is_pure_subtree(expr, e_id)
            } else {
                RelationalFactStore::new().is_pure_subtree(expr, e_id)
            }
        }
        "rw_game_alpha_rename" => {
            let (Some(x_id), Some(y_id), Some(e_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?y"),
                get_var_id(active_env, "?e"),
            ) else {
                return false;
            };
            let (Some(_sx), Some(sy)) = (get_bare_sym(expr, x_id), get_bare_sym(expr, y_id)) else {
                return false;
            };
            if subtree_free_vars(expr, e_id).contains(&sy) {
                return false;
            }
            if let Some(f) = facts {
                !f.is_reused(sy)
            } else {
                false
            }
        }
        _ => true,
    }
}

/// Explicitly check whether two ROM domain tags are distinct (disjoint domain separation).
pub fn check_domain_split(t1: &str, t2: &str) -> Result<(), String> {
    let a = t1.trim();
    let b = t2.trim();
    if a.is_empty() || b.is_empty() {
        return Err("E_REWRITE_DOMAIN_COLLISION: domain tag must be non-empty".to_string());
    }
    if a == b {
        return Err(format!(
            "E_REWRITE_DOMAIN_COLLISION: domain tags '{a}' and '{b}' collide; rw_ro_domain_split requires t1 != t2"
        ));
    }
    Ok(())
}

/// Check that a secret variable `secret_var` does NOT escape in `reduction_ctx`.
/// A secret variable is permitted only inside a shadowing `sample` binding or inside the
/// algebraic exponent of `(gexp <base> <exp>)` where `<base>` does not contain `secret_var`.
pub fn check_secret_escape(secret_var: &str, reduction_ctx: &str) -> Result<(), String> {
    let expr = parse_expr(reduction_ctx)?;
    let target = Symbol::from(secret_var.trim());
    let mut bound = BTreeMap::<Symbol, usize>::new();
    let mut escaped = false;
    check_escape_rec(&expr, root_id(&expr), target, false, &mut bound, &mut escaped);
    if escaped {
        return Err(format!(
            "E_PROVER_SECRET_ESCAPE: secret '{secret_var}' escapes unmasked in reduction context '{reduction_ctx}'"
        ));
    }
    Ok(())
}

fn check_escape_rec(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    target: Symbol,
    in_hidden_exp: bool,
    bound: &mut BTreeMap<Symbol, usize>,
    escaped: &mut bool,
) {
    if *escaped {
        return;
    }
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            if *sym == target && bound.get(sym).copied().unwrap_or(0) == 0 && !in_hidden_exp {
                *escaped = true;
            }
        }
        CryptoLang::GExp([base, exp]) => {
            // Base must never leak the secret.
            check_escape_rec(expr, *base, target, false, bound, escaped);
            // Exponent hides `target` inside algebraic group exponentiation.
            check_escape_rec(expr, *exp, target, true, bound, escaped);
        }
        // Only pure algebraic exponent ops preserve `in_hidden_exp`.
        CryptoLang::Add([a, b])
        | CryptoLang::Sub([a, b])
        | CryptoLang::Mul([a, b])
        | CryptoLang::Mod([a, b]) => {
            check_escape_rec(expr, *a, target, in_hidden_exp, bound, escaped);
            check_escape_rec(expr, *b, target, in_hidden_exp, bound, escaped);
        }
        CryptoLang::Neg(a) | CryptoLang::Inv(a) => {
            check_escape_rec(expr, *a, target, in_hidden_exp, bound, escaped);
        }
        CryptoLang::Sample([var, dist, body]) => {
            // Distribution is evaluated outside the binder scope.
            check_escape_rec(expr, *dist, target, false, bound, escaped);
            if let CryptoLang::Symbol(binder) = expr[*var] {
                *bound.entry(binder).or_insert(0) += 1;
                check_escape_rec(expr, *body, target, false, bound, escaped);
                if let Some(c) = bound.get_mut(&binder) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&binder);
                    }
                }
            } else {
                check_escape_rec(expr, *body, target, false, bound, escaped);
            }
        }
        other => {
            // Pair, RO, XOR, AND, OR, GMul, etc. never hide raw secrets.
            for child in other.children() {
                check_escape_rec(expr, *child, target, false, bound, escaped);
            }
        }
    }
}

/// Translate a `proofoven_syntax::Expr` AST node into a `CryptoLang` s-expression string.
pub fn expr_to_sexp(expr: &Expr) -> String {
    match expr {
        Expr::Int(0) => "0".to_string(),
        Expr::Int(1) => "1".to_string(),
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Bool(true) => "1".to_string(),
        Expr::Bool(false) => "0".to_string(),
        Expr::Float(f) => f.to_string(),
        Expr::Str(s) => sanitize_sym(s),
        Expr::Bits { raw, .. } => sanitize_sym(raw),
        Expr::HexBytes(bs) => {
            use std::fmt::Write as _;
            let mut hex = String::with_capacity(2 + bs.len() * 2);
            hex.push_str("0x");
            for b in bs {
                let _ = write!(&mut hex, "{b:02x}");
            }
            sanitize_sym(&hex)
        }
        Expr::Ident(name) => name.clone(),
        Expr::Unary { op, expr } => {
            let inner = expr_to_sexp(&expr.node);
            match op {
                UnaryOp::Neg => format!("(neg {inner})"),
                UnaryOp::BitNot => format!("(bnot {inner})"),
                UnaryOp::Not => format!("(xor {inner} 1)"),
                UnaryOp::Inv => format!("(pow {inner} (neg 1))"),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_sexp(&lhs.node);
            let r = expr_to_sexp(&rhs.node);
            let head = match op {
                BinOp::Xor => "xor",
                BinOp::BitAnd | BinOp::And => "and",
                BinOp::BitOr | BinOp::Or => "or",
                BinOp::RotL => "rotl",
                BinOp::RotR => "rotr",
                BinOp::Concat => "concat",
                BinOp::Add => "add",
                BinOp::Sub => "sub",
                BinOp::Mul | BinOp::ClMul => "mul",
                BinOp::Pow => "pow",
                BinOp::Mod => "mod",
                BinOp::Tensor => "par",
                BinOp::After => "comp",
                _ => "pair",
            };
            format!("({head} {l} {r})")
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_to_sexp(&callee.node);
            let rendered_args: Vec<String> = args.iter().map(|a| expr_to_sexp(&a.value.node)).collect();
            if rendered_args.is_empty() {
                name
            } else {
                format!("({name} {})", rendered_args.join(" "))
            }
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            if elems.is_empty() {
                "gid".to_string()
            } else if elems.len() == 1 {
                expr_to_sexp(&elems[0].node)
            } else {
                let mut acc = expr_to_sexp(&elems[elems.len() - 1].node);
                for elem in elems[..elems.len() - 1].iter().rev() {
                    acc = format!("(pair {} {acc})", expr_to_sexp(&elem.node));
                }
                acc
            }
        }
        Expr::InlineSample(dist) => format!("(sample __s {} __s)", expr_to_sexp(&dist.node)),
        Expr::Field { base, field } => format!("{}_{}", expr_to_sexp(&base.node), sanitize_sym(field)),
        Expr::Index { base, index } => format!("(pair {} {})", expr_to_sexp(&base.node), expr_to_sexp(&index.node)),
        _ => "0".to_string(),
    }
}

fn sanitize_sym(s: &str) -> String {
    let cleaned: String = s
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if cleaned.is_empty() {
        "tag".to_string()
    } else {
        cleaned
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

/// Extract the exact subtree at `id` from `expr` (re-exported utility).
pub fn subtree_string(expr: &RecExpr<CryptoLang>, id: Id) -> String {
    extract_subtree(expr, id).to_string()
}

/// Collect free variables as sorted strings (convenience helper for callers).
pub fn free_var_names(s: &str) -> Result<BTreeSet<String>, String> {
    let expr = parse_expr(s)?;
    Ok(recexpr_free_vars(&expr)
        .into_iter()
        .map(|sym| sym.as_str().to_string())
        .collect())
}
