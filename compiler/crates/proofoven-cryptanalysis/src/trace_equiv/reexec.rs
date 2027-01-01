use std::collections::BTreeMap;

use crate::symbolic_msr::{apply_subst, compose_subst, Term};

use super::biterm::is_unreduced_destructor;
use super::lower_zip::try_zip_divergent_branches;
use super::model::{
    BiAction, BiProcess, DistinguishKind, DistinguishingTrace, EquivBudget, ThreadState,
};
use super::verify::{biprocess_has_incomplete_sentinel, match_pattern_eq};

/// Independently replay a `DistinguishingTrace` from scratch on `proc` and verify that the
/// reported distinguishing condition genuinely holds on concrete frames / branches.
pub fn reexecute_distinguishing_trace(
    proc: &BiProcess,
    trace: &DistinguishingTrace,
    budget: &EquivBudget,
) -> bool {
    if biprocess_has_incomplete_sentinel(proc) {
        return false;
    }
    let mut threads: Vec<ThreadState> = proc
        .threads
        .iter()
        .map(|t| ThreadState {
            id: t.id.clone(),
            remaining: t.actions.clone(),
            left_env: BTreeMap::new(),
            right_env: BTreeMap::new(),
            blocked: false,
        })
        .collect();
    let mut left_frame: Vec<Term> = proc
        .initial_frame
        .iter()
        .map(|b| b.left.normalize())
        .collect();
    let mut right_frame: Vec<Term> = proc
        .initial_frame
        .iter()
        .map(|b| b.right.normalize())
        .collect();
    let mut next_fresh_id = 1u32;

    let step_count = trace.steps.len();
    for (idx, step) in trace.steps.iter().enumerate() {
        let is_last = idx + 1 == step_count;
        let Some(tidx) = threads.iter().position(|t| t.id == step.thread_id) else {
            return false;
        };
        if threads[tidx].blocked || threads[tidx].remaining.is_empty() {
            return false;
        }
        let action = threads[tidx].remaining[0].clone();
        match action {
            BiAction::New { var } => {
                let fid = next_fresh_id;
                next_fresh_id += 1;
                let fresh = Term::fresh(format!("{}_{var}", step.thread_id), fid);
                threads[tidx].remaining.remove(0);
                threads[tidx].left_env.insert(var.clone(), fresh.clone());
                threads[tidx].right_env.insert(var, fresh);
            }
            BiAction::NewDiff {
                var,
                left_name,
                right_name,
            } => {
                let fid = next_fresh_id;
                next_fresh_id += 1;
                threads[tidx].remaining.remove(0);
                threads[tidx]
                    .left_env
                    .insert(var.clone(), Term::fresh(left_name, fid));
                threads[tidx]
                    .right_env
                    .insert(var, Term::fresh(right_name, fid));
            }
            BiAction::Let { var, expr } => {
                let Ok(ev) = expr.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let lf = is_unreduced_destructor(&ev.left);
                let rf = is_unreduced_destructor(&ev.right);
                if lf != rf {
                    return is_last
                        && matches!(
                            &trace.kind,
                            DistinguishKind::BranchDivergence {
                                left_passed,
                                right_passed,
                                ..
                            } if *left_passed == !lf && *right_passed == !rf
                        );
                }
                threads[tidx].remaining.remove(0);
                threads[tidx].left_env.insert(var.clone(), ev.left);
                threads[tidx].right_env.insert(var, ev.right);
            }
            BiAction::Out { msg, .. } => {
                let Ok(ev) = msg.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                threads[tidx].remaining.remove(0);
                left_frame.push(ev.left);
                right_frame.push(ev.right);
            }
            BiAction::Guard { lhs, rhs, negate } => {
                let Ok(le) = lhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let Ok(re) = rhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let mut pl = le.left.eq_modulo(&re.left);
                let mut pr = le.right.eq_modulo(&re.right);
                if negate {
                    pl = !pl;
                    pr = !pr;
                }
                if pl != pr {
                    return is_last
                        && matches!(
                            &trace.kind,
                            DistinguishKind::BranchDivergence {
                                left_passed,
                                right_passed,
                                ..
                            } if *left_passed == pl && *right_passed == pr
                        );
                }
                if pl {
                    threads[tidx].remaining.remove(0);
                } else {
                    threads[tidx].blocked = true;
                }
            }
            BiAction::Event { .. } => {
                threads[tidx].remaining.remove(0);
            }
            BiAction::IfElse {
                lhs,
                rhs,
                then_branch,
                else_branch,
            } => {
                let Ok(le) = lhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let Ok(re) = rhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let cl = le.left.eq_modulo(&re.left);
                let cr = le.right.eq_modulo(&re.right);
                threads[tidx].remaining.remove(0);
                let tail = threads[tidx].remaining.clone();
                if cl != cr {
                    let chosen_l = if cl { &then_branch } else { &else_branch };
                    let chosen_r = if cr { &then_branch } else { &else_branch };
                    if let Some(zipped) = try_zip_divergent_branches(chosen_l, chosen_r) {
                        threads[tidx].remaining = zipped;
                        threads[tidx].remaining.extend(tail);
                    } else {
                        return is_last
                            && matches!(
                                &trace.kind,
                                DistinguishKind::BranchDivergence {
                                    left_passed,
                                    right_passed,
                                    ..
                                } if *left_passed == cl && *right_passed == cr
                            );
                    }
                } else {
                    let chosen = if cl { then_branch } else { else_branch };
                    threads[tidx].remaining = chosen;
                    threads[tidx].remaining.extend(tail);
                }
            }
            BiAction::In { var, pattern, .. } => {
                let Some(recipe) = &step.input_recipe else {
                    return false;
                };
                let Ok(tl) = recipe.eval(&left_frame, budget.max_term_size) else {
                    return false;
                };
                let Ok(tr) = recipe.eval(&right_frame, budget.max_term_size) else {
                    return false;
                };
                if let Some(pat) = pattern {
                    let pat_l = apply_subst(&pat.left, &threads[tidx].left_env);
                    let pat_r = apply_subst(&pat.right, &threads[tidx].right_env);
                    let ml = match_pattern_eq(&pat_l, &tl);
                    let mr = match_pattern_eq(&pat_r, &tr);
                    let lm = ml.is_some();
                    let rm = mr.is_some();
                    match (ml, mr) {
                        (Some(_), None) | (None, Some(_)) => {
                            return is_last
                                && matches!(
                                    &trace.kind,
                                    DistinguishKind::InputPatternDivergence {
                                        left_matched,
                                        right_matched,
                                        ..
                                    } if *left_matched == lm && *right_matched == rm
                                );
                        }
                        (Some(bl), Some(br)) => {
                            threads[tidx].remaining.remove(0);
                            threads[tidx].left_env = compose_subst(&threads[tidx].left_env, &bl);
                            threads[tidx].right_env = compose_subst(&threads[tidx].right_env, &br);
                            threads[tidx].left_env.insert(var.clone(), tl);
                            threads[tidx].right_env.insert(var, tr);
                        }
                        (None, None) => return false,
                    }
                } else {
                    threads[tidx].remaining.remove(0);
                    threads[tidx].left_env.insert(var.clone(), tl);
                    threads[tidx].right_env.insert(var, tr);
                }
            }
        }
    }

    match &trace.kind {
        DistinguishKind::StaticEquivalence(w) => {
            if left_frame.len() == right_frame.len()
                && left_frame
                    .iter()
                    .zip(&right_frame)
                    .all(|(l, r)| l.eq_modulo(r))
            {
                return false;
            }
            if left_frame.len() != trace.left_frame.len()
                || right_frame.len() != trace.right_frame.len()
            {
                return false;
            }
            w.test
                .verify_on_frames(&left_frame, &right_frame, budget.max_term_size)
                .is_some()
        }
        _ => false,
    }
}
