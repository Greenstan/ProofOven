use crate::symbolic_msr::{apply_subst, compose_subst, Term};

use super::biterm::is_unreduced_destructor;
use super::lower_zip::try_zip_divergent_branches;
use super::model::{
    BiAction, BiProcess, DistinguishKind, DistinguishingTrace, EquivBudget, SearchState,
    StepOutcome, TraceStep,
};
use super::recipe::RecipeTest;
use super::static_equiv::{check_static_equivalence, StaticEquivResult};
use super::verify::{generate_attacker_input_recipes, is_negative_phase_action, match_pattern_eq};

/// Expand a single search state according to POR (or full interleaving when `use_por == false`).
pub(super) fn expand_state(
    proc: &BiProcess,
    state: SearchState,
    budget: &EquivBudget,
) -> (StepOutcome, usize, usize) {
    let active_indices: Vec<usize> = state
        .threads
        .iter()
        .enumerate()
        .filter(|(_, t)| !t.blocked && !t.remaining.is_empty())
        .map(|(i, _)| i)
        .collect();

    if active_indices.is_empty() {
        return (StepOutcome::NextStates(Vec::new()), 0, 0);
    }
    if state.depth >= budget.max_depth {
        return (
            StepOutcome::BudgetExceeded(format!("max_depth budget ({}) reached", budget.max_depth)),
            0,
            0,
        );
    }

    // DeepSec Negative/Positive Phase POR:
    // If ANY active thread's next action is a negative-phase (non-input) action
    // (`New`, `NewDiff`, `Let`, `Guard`, `Event`, `Out`, `IfElse`), commit deterministically
    // to the lowest-index such thread (singleton ample set).
    let (chosen_threads, por_pruned) = if budget.use_por {
        if let Some(&neg_idx) = active_indices
            .iter()
            .find(|&&i| is_negative_phase_action(&state.threads[i].remaining[0]))
        {
            (vec![neg_idx], active_indices.len().saturating_sub(1))
        } else {
            (active_indices, 0)
        }
    } else {
        (active_indices, 0)
    };

    let mut next_states = Vec::new();
    let mut static_checks = 0usize;

    for tidx in chosen_threads {
        let action = state.threads[tidx].remaining[0].clone();
        let thread_id = state.threads[tidx].id.clone();

        match action {
            BiAction::New { var } => {
                let mut ns = state.clone();
                let fid = ns.next_fresh_id;
                ns.next_fresh_id += 1;
                let fresh = Term::fresh(format!("{thread_id}_{var}"), fid);
                ns.threads[tidx].remaining.remove(0);
                ns.threads[tidx].left_env.insert(var.clone(), fresh.clone());
                ns.threads[tidx].right_env.insert(var.clone(), fresh);
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "New".to_string(),
                    detail: format!("new {var}#{fid}"),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::NewDiff {
                var,
                left_name,
                right_name,
            } => {
                let mut ns = state.clone();
                let fid = ns.next_fresh_id;
                ns.next_fresh_id += 1;
                ns.threads[tidx].remaining.remove(0);
                ns.threads[tidx]
                    .left_env
                    .insert(var.clone(), Term::fresh(left_name.clone(), fid));
                ns.threads[tidx]
                    .right_env
                    .insert(var.clone(), Term::fresh(right_name.clone(), fid));
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "NewDiff".to_string(),
                    detail: format!("new {var} = diff[~{left_name}#{fid}, ~{right_name}#{fid}]"),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::Let { var, expr } => {
                let evaluated = match expr.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                // Check asymmetric destructor failure inside `let`:
                let l_fail = is_unreduced_destructor(&evaluated.left);
                let r_fail = is_unreduced_destructor(&evaluated.right);
                if l_fail != r_fail {
                    let mut trace_steps = state.trace.clone();
                    trace_steps.push(TraceStep {
                        thread_id: thread_id.clone(),
                        action_kind: "Let".to_string(),
                        detail: format!("let {var} destructor divergence"),
                        input_recipe: None,
                    });
                    return (
                        StepOutcome::Distinguished(DistinguishingTrace {
                            protocol_name: proc.name.clone(),
                            steps: trace_steps,
                            kind: DistinguishKind::BranchDivergence {
                                thread_id: thread_id.clone(),
                                reason: format!(
                                    "let `{var}` reduced on one side only (L={}, R={})",
                                    evaluated.left, evaluated.right
                                ),
                                left_passed: !l_fail,
                                right_passed: !r_fail,
                            },
                            left_frame: state.left_frame,
                            right_frame: state.right_frame,
                            nodes_explored: 0,
                            reexecuted_verified: false,
                            summary: format!(
                                "[{}] Thread `{thread_id}` diverged in `let {var}`",
                                proc.name
                            ),
                        }),
                        por_pruned,
                        static_checks,
                    );
                }
                if l_fail && r_fail {
                    // Both sides fail destructor -> thread blocks cleanly.
                    let mut ns = state.clone();
                    ns.threads[tidx].blocked = true;
                    ns.depth += 1;
                    next_states.push(ns);
                    continue;
                }
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                ns.threads[tidx]
                    .left_env
                    .insert(var.clone(), evaluated.left.clone());
                ns.threads[tidx]
                    .right_env
                    .insert(var.clone(), evaluated.right.clone());
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Let".to_string(),
                    detail: format!("let {var} = diff[{}, {}]", evaluated.left, evaluated.right),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::Out { channel, msg } => {
                let evaluated = match msg.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                let handle_idx = ns.left_frame.len();
                ns.left_frame.push(evaluated.left.clone());
                ns.right_frame.push(evaluated.right.clone());
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Out".to_string(),
                    detail: format!(
                        "out({channel}, ax_{handle_idx} := diff[{}, {}])",
                        evaluated.left, evaluated.right
                    ),
                    input_recipe: None,
                });

                static_checks += 1;
                match check_static_equivalence(
                    &ns.left_frame,
                    &ns.right_frame,
                    &proc.public_names,
                    proc.enable_pairings,
                    budget.max_static_terms,
                    budget.max_term_size,
                ) {
                    StaticEquivResult::Distinguished(w) => {
                        return (
                            StepOutcome::Distinguished(DistinguishingTrace {
                                protocol_name: proc.name.clone(),
                                steps: ns.trace,
                                kind: DistinguishKind::StaticEquivalence(w.clone()),
                                left_frame: ns.left_frame,
                                right_frame: ns.right_frame,
                                nodes_explored: 0,
                                reexecuted_verified: false,
                                summary: format!(
                                    "[{}] Static equivalence broken after `ax_{handle_idx}`: {}",
                                    proc.name, w.explanation
                                ),
                            }),
                            por_pruned,
                            static_checks,
                        );
                    }
                    StaticEquivResult::Inconclusive { reason, .. } => {
                        return (
                            StepOutcome::BudgetExceeded(format!(
                                "static equivalence inconclusive after `ax_{handle_idx}`: {reason}"
                            )),
                            por_pruned,
                            static_checks,
                        );
                    }
                    StaticEquivResult::Equivalent { .. } => {}
                }
                next_states.push(ns);
            }
            BiAction::Guard { lhs, rhs, negate } => {
                let l_eval = match lhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let r_eval = match rhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let mut pass_l = l_eval.left.eq_modulo(&r_eval.left);
                let mut pass_r = l_eval.right.eq_modulo(&r_eval.right);
                if negate {
                    pass_l = !pass_l;
                    pass_r = !pass_r;
                }
                if pass_l != pass_r {
                    let mut trace_steps = state.trace.clone();
                    trace_steps.push(TraceStep {
                        thread_id: thread_id.clone(),
                        action_kind: "Guard".to_string(),
                        detail: format!(
                            "guard diverged: L({} {} {})={}, R({} {} {})={}",
                            l_eval.left,
                            if negate { "!=" } else { "==" },
                            r_eval.left,
                            pass_l,
                            l_eval.right,
                            if negate { "!=" } else { "==" },
                            r_eval.right,
                            pass_r
                        ),
                        input_recipe: None,
                    });
                    return (
                        StepOutcome::Distinguished(DistinguishingTrace {
                            protocol_name: proc.name.clone(),
                            steps: trace_steps,
                            kind: DistinguishKind::BranchDivergence {
                                thread_id: thread_id.clone(),
                                reason: format!(
                                    "Guard evaluated to `{pass_l}` on Left vs `{pass_r}` on Right"
                                ),
                                left_passed: pass_l,
                                right_passed: pass_r,
                            },
                            left_frame: state.left_frame,
                            right_frame: state.right_frame,
                            nodes_explored: 0,
                            reexecuted_verified: false,
                            summary: format!(
                                "[{}] Thread `{thread_id}` guard diverged (L={pass_l}, R={pass_r})",
                                proc.name
                            ),
                        }),
                        por_pruned,
                        static_checks,
                    );
                }
                let mut ns = state.clone();
                if pass_l {
                    ns.threads[tidx].remaining.remove(0);
                } else {
                    ns.threads[tidx].blocked = true;
                }
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Guard".to_string(),
                    detail: format!("guard={pass_l}"),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::Event { label, args } => {
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Event".to_string(),
                    detail: format!("event {label}({} args)", args.len()),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::IfElse {
                lhs,
                rhs,
                then_branch,
                else_branch,
            } => {
                let l_eval = match lhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let r_eval = match rhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let cond_l = l_eval.left.eq_modulo(&r_eval.left);
                let cond_r = l_eval.right.eq_modulo(&r_eval.right);
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                let tail = ns.threads[tidx].remaining.clone();
                if cond_l != cond_r {
                    let chosen_l = if cond_l { &then_branch } else { &else_branch };
                    let chosen_r = if cond_r { &then_branch } else { &else_branch };
                    if let Some(zipped) = try_zip_divergent_branches(chosen_l, chosen_r) {
                        ns.threads[tidx].remaining = zipped;
                        ns.threads[tidx].remaining.extend(tail);
                        ns.depth += 1;
                        ns.trace.push(TraceStep {
                            thread_id,
                            action_kind: "IfElse".to_string(),
                            detail: format!(
                                "branch=zipped(L={}, R={})",
                                if cond_l { "then" } else { "else" },
                                if cond_r { "then" } else { "else" }
                            ),
                            input_recipe: None,
                        });
                        next_states.push(ns);
                    } else {
                        let mut trace_steps = state.trace.clone();
                        trace_steps.push(TraceStep {
                            thread_id: thread_id.clone(),
                            action_kind: "IfElse".to_string(),
                            detail: format!("branch diverged: L={cond_l}, R={cond_r}"),
                            input_recipe: None,
                        });
                        return (
                            StepOutcome::Distinguished(DistinguishingTrace {
                                protocol_name: proc.name.clone(),
                                steps: trace_steps,
                                kind: DistinguishKind::BranchDivergence {
                                    thread_id: thread_id.clone(),
                                    reason: format!(
                                        "IfElse condition was `{cond_l}` on Left vs `{cond_r}` on Right"
                                    ),
                                    left_passed: cond_l,
                                    right_passed: cond_r,
                                },
                                left_frame: state.left_frame,
                                right_frame: state.right_frame,
                                nodes_explored: 0,
                                reexecuted_verified: false,
                                summary: format!(
                                    "[{}] Thread `{thread_id}` IfElse diverged (L={cond_l}, R={cond_r})",
                                    proc.name
                                ),
                            }),
                            por_pruned,
                            static_checks,
                        );
                    }
                } else {
                    let chosen = if cond_l { then_branch } else { else_branch };
                    ns.threads[tidx].remaining = chosen;
                    ns.threads[tidx].remaining.extend(tail);
                    ns.depth += 1;
                    ns.trace.push(TraceStep {
                        thread_id,
                        action_kind: "IfElse".to_string(),
                        detail: format!("branch={}", if cond_l { "then" } else { "else" }),
                        input_recipe: None,
                    });
                    next_states.push(ns);
                }
            }
            BiAction::In {
                channel,
                var,
                pattern,
            } => {
                let recipes = generate_attacker_input_recipes(
                    &state.left_frame,
                    &state.right_frame,
                    &proc.public_names,
                    proc.enable_pairings,
                    pattern.as_ref(),
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    state.depth,
                    budget,
                );

                for recipe in recipes {
                    let val_l = recipe.eval(&state.left_frame, budget.max_term_size);
                    let val_r = recipe.eval(&state.right_frame, budget.max_term_size);
                    let (term_l, term_r) = match (val_l, val_r) {
                        (Ok(tl), Ok(tr)) => (tl, tr),
                        (Ok(_), Err(_)) | (Err(_), Ok(_)) => {
                            let test = RecipeTest::DestructorSuccess(recipe.clone());
                            if let Some(w) = test.verify_on_frames(
                                &state.left_frame,
                                &state.right_frame,
                                budget.max_term_size,
                            ) {
                                return (
                                    StepOutcome::Distinguished(DistinguishingTrace {
                                        protocol_name: proc.name.clone(),
                                        steps: state.trace,
                                        kind: DistinguishKind::StaticEquivalence(w.clone()),
                                        left_frame: state.left_frame,
                                        right_frame: state.right_frame,
                                        nodes_explored: 0,
                                        reexecuted_verified: false,
                                        summary: format!(
                                            "[{}] Input recipe `{recipe}` succeeded on one side only",
                                            proc.name
                                        ),
                                    }),
                                    por_pruned,
                                    static_checks,
                                );
                            }
                            continue;
                        }
                        (Err(_), Err(_)) => continue,
                    };

                    if let Some(pat) = &pattern {
                        let pat_l = apply_subst(&pat.left, &state.threads[tidx].left_env);
                        let pat_r = apply_subst(&pat.right, &state.threads[tidx].right_env);
                        let match_l = match_pattern_eq(&pat_l, &term_l);
                        let match_r = match_pattern_eq(&pat_r, &term_r);
                        let lm = match_l.is_some();
                        let rm = match_r.is_some();
                        match (match_l, match_r) {
                            (Some(_), None) | (None, Some(_)) => {
                                let mut trace_steps = state.trace.clone();
                                trace_steps.push(TraceStep {
                                    thread_id: thread_id.clone(),
                                    action_kind: "In".to_string(),
                                    detail: format!(
                                        "in({channel}, {var} := {recipe}) pattern diverged"
                                    ),
                                    input_recipe: Some(recipe.clone()),
                                });
                                return (
                                    StepOutcome::Distinguished(DistinguishingTrace {
                                        protocol_name: proc.name.clone(),
                                        steps: trace_steps,
                                        kind: DistinguishKind::InputPatternDivergence {
                                            thread_id: thread_id.clone(),
                                            recipe: recipe.clone(),
                                            left_matched: lm,
                                            right_matched: rm,
                                        },
                                        left_frame: state.left_frame,
                                        right_frame: state.right_frame,
                                        nodes_explored: 0,
                                        reexecuted_verified: false,
                                        summary: format!(
                                            "[{}] Thread `{thread_id}` input pattern diverged on \
                                             recipe `{recipe}` (L={lm}, R={rm})",
                                            proc.name
                                        ),
                                    }),
                                    por_pruned,
                                    static_checks,
                                );
                            }
                            (Some(bind_l), Some(bind_r)) => {
                                let mut ns = state.clone();
                                ns.threads[tidx].remaining.remove(0);
                                ns.threads[tidx].left_env =
                                    compose_subst(&ns.threads[tidx].left_env, &bind_l);
                                ns.threads[tidx].right_env =
                                    compose_subst(&ns.threads[tidx].right_env, &bind_r);
                                ns.threads[tidx].left_env.insert(var.clone(), term_l);
                                ns.threads[tidx].right_env.insert(var.clone(), term_r);
                                ns.depth += 1;
                                ns.trace.push(TraceStep {
                                    thread_id: thread_id.clone(),
                                    action_kind: "In".to_string(),
                                    detail: format!("in({channel}, {var} := {recipe})"),
                                    input_recipe: Some(recipe),
                                });
                                next_states.push(ns);
                            }
                            (None, None) => {}
                        }
                    } else {
                        let mut ns = state.clone();
                        ns.threads[tidx].remaining.remove(0);
                        ns.threads[tidx].left_env.insert(var.clone(), term_l);
                        ns.threads[tidx].right_env.insert(var.clone(), term_r);
                        ns.depth += 1;
                        ns.trace.push(TraceStep {
                            thread_id: thread_id.clone(),
                            action_kind: "In".to_string(),
                            detail: format!("in({channel}, {var} := {recipe})"),
                            input_recipe: Some(recipe),
                        });
                        next_states.push(ns);
                    }
                }
            }
        }
    }

    (StepOutcome::NextStates(next_states), por_pruned, static_checks)
}
