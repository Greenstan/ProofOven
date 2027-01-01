use std::collections::{BTreeMap, BTreeSet};

#[cfg(all(feature = "parallel", not(target_arch = "wasm32")))]
use rayon::prelude::*;

use crate::symbolic_msr::{apply_subst, unify_equational, Subst, Term};

use super::biframe_closure::compute_biframe_closure;
use super::biterm::BiTerm;
use super::expand::expand_state;
use super::model::{
    BiAction, BiProcess, DistinguishKind, DistinguishingTrace, EquivBudget, EquivVerdict,
    SearchState, StepOutcome, ThreadState, WallClock,
};
use super::recipe::Recipe;
use super::reexec::reexecute_distinguishing_trace;
use super::static_equiv::{
    check_static_equivalence, synthesize_for_term, term_contains_dh, BiEntry, StaticEquivResult,
};

/// Verify observational / trace equivalence of a `BiProcess` under `budget`.
pub fn verify_trace_equivalence(proc: &BiProcess, budget: &EquivBudget) -> EquivVerdict {
    let clock = WallClock::now();

    // Validate initial frame term sizes up front.
    let mut init_left = Vec::with_capacity(proc.initial_frame.len());
    let mut init_right = Vec::with_capacity(proc.initial_frame.len());
    for bt in &proc.initial_frame {
        let n = bt.normalize();
        if n.left.size() > budget.max_term_size || n.right.size() > budget.max_term_size {
            return EquivVerdict::Inconclusive {
                reason: "initial frame term exceeds max_term_size".to_string(),
                nodes_explored: 0,
            };
        }
        init_left.push(n.left);
        init_right.push(n.right);
    }

    // Immediate static-equivalence check on initial frame.
    let mut static_checks = 1usize;
    match check_static_equivalence(
        &init_left,
        &init_right,
        &proc.public_names,
        proc.enable_pairings,
        budget.max_static_terms,
        budget.max_term_size,
    ) {
        StaticEquivResult::Distinguished(w) => {
            let mut trace = DistinguishingTrace {
                protocol_name: proc.name.clone(),
                steps: Vec::new(),
                kind: DistinguishKind::StaticEquivalence(w.clone()),
                left_frame: init_left,
                right_frame: init_right,
                nodes_explored: 1,
                reexecuted_verified: false,
                summary: format!(
                    "[{}] Initial frame distinguished: {}",
                    proc.name, w.explanation
                ),
            };
            trace.reexecuted_verified = reexecute_distinguishing_trace(proc, &trace, budget);
            return EquivVerdict::Distinguished(trace);
        }
        StaticEquivResult::Inconclusive { reason, .. } => {
            return EquivVerdict::Inconclusive {
                reason: format!(
                    "[{}] Initial frame static equivalence inconclusive: {reason}",
                    proc.name
                ),
                nodes_explored: 1,
            };
        }
        StaticEquivResult::Equivalent { .. } => {}
    }

    let init_state = SearchState {
        threads: proc
            .threads
            .iter()
            .map(|t| ThreadState {
                id: t.id.clone(),
                remaining: t.actions.clone(),
                left_env: BTreeMap::new(),
                right_env: BTreeMap::new(),
                blocked: false,
            })
            .collect(),
        left_frame: init_left,
        right_frame: init_right,
        next_fresh_id: 1,
        depth: 0,
        trace: Vec::new(),
    };

    let mut frontier: Vec<SearchState> = vec![init_state];
    let mut visited: BTreeSet<(Vec<(Vec<BiAction>, bool, Subst, Subst)>, Vec<Term>, Vec<Term>)> =
        BTreeSet::new();
    let mut nodes_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut states_pruned_por = 0usize;
    let mut approx_mem_bytes = 0usize;
    let max_mem_bytes = budget.max_mem_mb.max(1).saturating_mul(1024 * 1024);

    while !frontier.is_empty() {
        if budget.timeout_ms > 0 && clock.elapsed_ms() >= budget.timeout_ms {
            return EquivVerdict::Inconclusive {
                reason: format!("timeout_ms budget ({} ms) reached", budget.timeout_ms),
                nodes_explored,
            };
        }
        if approx_mem_bytes >= max_mem_bytes {
            return EquivVerdict::Inconclusive {
                reason: format!("max_mem_mb budget ({} MB) reached", budget.max_mem_mb),
                nodes_explored,
            };
        }

        // Deduplicate & respect max_nodes before expanding this BFS level.
        let mut batch: Vec<SearchState> = Vec::new();
        for st in frontier.drain(..) {
            let key = st.canonical_key();
            if !visited.insert(key) {
                continue;
            }
            if nodes_explored >= budget.max_nodes {
                return EquivVerdict::Inconclusive {
                    reason: format!("max_nodes budget ({}) reached", budget.max_nodes),
                    nodes_explored,
                };
            }
            nodes_explored += 1;
            max_depth_reached = max_depth_reached.max(st.depth);
            approx_mem_bytes = approx_mem_bytes.saturating_add(st.approx_bytes());
            batch.push(st);
        }
        if batch.is_empty() {
            break;
        }

        // Expand frontier batch (in parallel on native targets when batch has >= 2 states).
        #[cfg(all(feature = "parallel", not(target_arch = "wasm32")))]
        let outcomes: Vec<(StepOutcome, usize, usize)> = if batch.len() >= 2 {
            batch
                .into_par_iter()
                .map(|st| expand_state(proc, st, budget))
                .collect()
        } else {
            batch
                .into_iter()
                .map(|st| expand_state(proc, st, budget))
                .collect()
        };

        #[cfg(not(all(feature = "parallel", not(target_arch = "wasm32"))))]
        let outcomes: Vec<(StepOutcome, usize, usize)> = batch
            .into_iter()
            .map(|st| expand_state(proc, st, budget))
            .collect();

        for (outcome, por_saved, checks_run) in outcomes {
            states_pruned_por += por_saved;
            static_checks += checks_run;
            match outcome {
                StepOutcome::Distinguished(mut trace) => {
                    trace.nodes_explored = nodes_explored;
                    trace.reexecuted_verified =
                        reexecute_distinguishing_trace(proc, &trace, budget);
                    return EquivVerdict::Distinguished(trace);
                }
                StepOutcome::BudgetExceeded(reason) => {
                    return EquivVerdict::Inconclusive {
                        reason,
                        nodes_explored,
                    };
                }
                StepOutcome::NextStates(nexts) => {
                    frontier.extend(nexts);
                }
            }
        }
    }

    EquivVerdict::Equivalent {
        nodes_explored,
        max_depth_reached,
        states_pruned_por,
        static_checks,
    }
}

pub(super) fn is_negative_phase_action(action: &BiAction) -> bool {
    !matches!(action, BiAction::In { .. })
}

/// Equational one-way pattern matching: binds variables in `pattern` so it equals `concrete`.
pub(super) fn match_pattern_eq(pattern: &Term, concrete: &Term) -> Option<Subst> {
    let pnorm = pattern.normalize();
    let cnorm = concrete.normalize();
    for s in unify_equational(&pnorm, &cnorm) {
        let applied = apply_subst(&pnorm, &s);
        if applied.eq_modulo(&cnorm) {
            return Some(s);
        }
    }
    None
}

/// Generate a bounded, prioritized set of active attacker recipes for an `In` step:
/// 1. Pattern-guided synthesized recipes (if `pattern` is present),
/// 2. All derived recipes in the current bi-frame closure (handles, plaintexts, projections, publics),
/// 3. A fresh attacker nonce `adv_<depth>`.
#[allow(clippy::too_many_arguments)]
pub(super) fn generate_attacker_input_recipes(
    left_frame: &[Term],
    right_frame: &[Term],
    public_names: &[String],
    enable_pairings: bool,
    pattern: Option<&BiTerm>,
    left_env: &Subst,
    right_env: &Subst,
    depth: usize,
    budget: &EquivBudget,
) -> Vec<Recipe> {
    let (entries, _, _) = compute_biframe_closure(
        left_frame,
        right_frame,
        public_names,
        enable_pairings,
        budget.max_static_terms,
        budget.max_term_size,
    );

    let mut out = Vec::new();
    let mut seen: BTreeSet<Recipe> = BTreeSet::new();
    let mut push = |r: Recipe| {
        if out.len() < budget.max_recipes_per_input && seen.insert(r.clone()) {
            out.push(r);
        }
    };

    // 1. Frame handles first (enables immediate replay / reflection / forwarding attacks!).
    for i in 0..left_frame.len() {
        push(Recipe::Handle(i));
    }

    // 2. Pattern-guided synthesis if a pattern is given.
    if let Some(pat) = pattern {
        let pat_l = apply_subst(&pat.left, left_env);
        let pat_r = apply_subst(&pat.right, right_env);
        let mut pat_cands = Vec::new();
        pat_cands.extend(synthesize_recipes_for_pattern(&pat_l, true, &entries, depth, 0));
        pat_cands.extend(synthesize_recipes_for_pattern(&pat_r, false, &entries, depth, 0));
        // Keep synthesized recipes that match at least one side (or trigger destructor asymmetry)
        // first so budget slots are never wasted on non-matching constants.
        for r in pat_cands {
            let ok_l = r
                .eval(left_frame, budget.max_term_size)
                .ok()
                .is_some_and(|t| match_pattern_eq(&pat_l, &t).is_some());
            let ok_r = r
                .eval(right_frame, budget.max_term_size)
                .ok()
                .is_some_and(|t| match_pattern_eq(&pat_r, &t).is_some());
            if ok_l || ok_r {
                push(r);
            }
        }
    }

    // 3. Fresh attacker nonce.
    push(Recipe::fresh_adv(format!("{depth}")));

    // 4. Derived recipes from deductive closure (prioritizing non-builtin derived terms).
    for e in &entries {
        if !matches!(&e.recipe, Recipe::Pub(s) if matches!(s.as_str(), "zero" | "one" | "g" | "true"))
        {
            push(e.recipe.clone());
        }
    }

    // 5. Simple DH exponentiation by attacker nonce `exp(g, adv)` if DH is present.
    if left_frame.iter().any(term_contains_dh) || right_frame.iter().any(term_contains_dh) {
        push(Recipe::dh_exp(
            Recipe::pub_const("g"),
            Recipe::fresh_adv(format!("dh_{depth}")),
        ));
    }

    out
}

fn synthesize_recipes_for_pattern(
    pat: &Term,
    is_left: bool,
    entries: &[BiEntry],
    depth_id: usize,
    rec_depth: usize,
) -> Vec<Recipe> {
    if rec_depth > 4 {
        return Vec::new();
    }
    let mut out = Vec::new();
    match pat {
        Term::Var(_) => {
            // Prioritize decrypted / projected / fresh secrets before public constants!
            for e in entries {
                let side = if is_left { &e.left } else { &e.right };
                if matches!(side, Term::Fresh(_, _)) {
                    out.push(e.recipe.clone());
                }
            }
            out.push(Recipe::fresh_adv(format!("v_{depth_id}_{rec_depth}")));
            for e in entries {
                if !matches!(&e.recipe, Recipe::Pub(s) if matches!(s.as_str(), "zero" | "one" | "g" | "true"))
                {
                    if out.len() >= 12 {
                        break;
                    }
                    if !out.contains(&e.recipe) {
                        out.push(e.recipe.clone());
                    }
                }
            }
        }
        Term::Pub(_) | Term::Fresh(_, _) => {
            for e in entries {
                let side = if is_left { &e.left } else { &e.right };
                if side == pat {
                    out.push(e.recipe.clone());
                    break;
                }
            }
        }
        Term::Pair(a, b) => {
            let ras = synthesize_recipes_for_pattern(a, is_left, entries, depth_id, rec_depth + 1);
            let rbs = synthesize_recipes_for_pattern(b, is_left, entries, depth_id, rec_depth + 1);
            for ra in ras.iter().take(6) {
                for rb in rbs.iter().take(6) {
                    out.push(Recipe::pair(ra.clone(), rb.clone()));
                }
            }
        }
        Term::AEnc(m, pk) => {
            let rms = synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1);
            let rpks =
                synthesize_recipes_for_pattern(pk, is_left, entries, depth_id, rec_depth + 1);
            for rm in rms.iter().take(6) {
                for rpk in rpks.iter().take(3) {
                    out.push(Recipe::aenc(rm.clone(), rpk.clone()));
                }
            }
        }
        Term::SEnc(m, k) => {
            let rms = synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1);
            let rks = synthesize_recipes_for_pattern(k, is_left, entries, depth_id, rec_depth + 1);
            for rm in rms.iter().take(6) {
                for rk in rks.iter().take(3) {
                    out.push(Recipe::senc(rm.clone(), rk.clone()));
                }
            }
        }
        Term::Hash(m) => {
            for rm in
                synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1)
                    .into_iter()
                    .take(3)
            {
                out.push(Recipe::hash(rm));
            }
        }
        Term::DhExp(b, e) => {
            let rbs = synthesize_recipes_for_pattern(b, is_left, entries, depth_id, rec_depth + 1);
            let res = synthesize_recipes_for_pattern(e, is_left, entries, depth_id, rec_depth + 1);
            for rb in rbs.iter().take(2) {
                for re in res.iter().take(2) {
                    out.push(Recipe::dh_exp(rb.clone(), re.clone()));
                }
            }
        }
        Term::Sign(m, sk) => {
            let rms = synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1);
            let rsks =
                synthesize_recipes_for_pattern(sk, is_left, entries, depth_id, rec_depth + 1);
            for rm in rms.iter().take(2) {
                for rsk in rsks.iter().take(2) {
                    out.push(Recipe::sign(rm.clone(), rsk.clone()));
                }
            }
        }
        Term::Xor(a, b) => {
            let ras = synthesize_recipes_for_pattern(a, is_left, entries, depth_id, rec_depth + 1);
            let rbs = synthesize_recipes_for_pattern(b, is_left, entries, depth_id, rec_depth + 1);
            for ra in ras.iter().take(2) {
                for rb in rbs.iter().take(2) {
                    out.push(Recipe::xor(ra.clone(), rb.clone()));
                }
            }
        }
        Term::Kdf(_) | Term::App(_, _) => {
            if let Some(r) = synthesize_for_term(pat, is_left, entries, 1) {
                out.push(r);
            }
        }
    }
    out
}

fn term_has_incomplete_sentinel(t: &Term) -> bool {
    match t {
        Term::Pub(s) => matches!(
            s.as_str(),
            "unsupported_expr" | "opaque_call" | "opaque_user_fn" | "invalid_call"
        ),
        Term::Hash(a) => term_has_incomplete_sentinel(a),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => term_has_incomplete_sentinel(a) || term_has_incomplete_sentinel(b),
        Term::Kdf(args) | Term::App(_, args) => args.iter().any(term_has_incomplete_sentinel),
        Term::Var(_) | Term::Fresh(_, _) => false,
    }
}

fn action_has_incomplete_sentinel(a: &BiAction) -> bool {
    let bt_bad = |bt: &BiTerm| {
        term_has_incomplete_sentinel(&bt.left) || term_has_incomplete_sentinel(&bt.right)
    };
    match a {
        BiAction::New { .. } | BiAction::NewDiff { .. } => false,
        BiAction::Let { expr, .. } => bt_bad(expr),
        BiAction::Out { msg, .. } => bt_bad(msg),
        BiAction::In { pattern, .. } => pattern.as_ref().is_some_and(bt_bad),
        BiAction::Guard { lhs, rhs, .. } => bt_bad(lhs) || bt_bad(rhs),
        BiAction::Event { args, .. } => args.iter().any(bt_bad),
        BiAction::IfElse {
            lhs,
            rhs,
            then_branch,
            else_branch,
        } => {
            bt_bad(lhs)
                || bt_bad(rhs)
                || then_branch.iter().any(action_has_incomplete_sentinel)
                || else_branch.iter().any(action_has_incomplete_sentinel)
        }
    }
}

pub(super) fn biprocess_has_incomplete_sentinel(proc: &BiProcess) -> bool {
    proc.initial_frame
        .iter()
        .any(|b| term_has_incomplete_sentinel(&b.left) || term_has_incomplete_sentinel(&b.right))
        || proc
            .threads
            .iter()
            .any(|t| t.actions.iter().any(action_has_incomplete_sentinel))
}

