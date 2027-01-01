//! Exact mirror step checker (`apply_step_v3`, `check_equiv_steps_v3`, `check_ideal_half_v3`).

use super::eval::{can_swap_adjacent_kinds, replace_group_mask_stmt, rewrite_expr_with_rule};
use super::subst::{
    expr_free_vars, expr_has_var, prog_has_bound_var, prog_has_free_var, stmt_bound_vars,
    stmt_read_free_vars, stmt_reads_var, subst_prog_free,
};
use super::typecheck::{
    is_group_expr, prog_well_typed, typecheck_prefix, validate_expr_limits_v3,
    validate_prog_limits_v3,
};
use super::types::{CoreExpr, CoreProg, CoreStepV3, CoreStmt, MAX_V3_STEPS};
use std::collections::BTreeSet;

/// Apply a single verified `CoreStepV3` to `prog`, enforcing exact `CoreV3.lean` preconditions.
pub fn apply_step_v3(prog: &CoreProg, step: &CoreStepV3) -> Result<CoreProg, String> {
    match step {
        CoreStepV3::AlphaRename { stmt_idx, new_name } => {
            if new_name.trim().is_empty() {
                return Err("AlphaRename: new_name must be non-empty".to_string());
            }
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("AlphaRename: stmt_idx {} out of bounds", stmt_idx))?;
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("AlphaRename: stmt_idx {} overflow", stmt_idx))?;
            let tail = &prog[next..];
            if prog_has_bound_var(new_name, tail) || prog_has_free_var(new_name, tail) {
                return Err(format!(
                    "AlphaRename: `{}` is bound or free in tail after stmt {}",
                    new_name, stmt_idx
                ));
            }
            let (old_name, renamed_stmt) = match stmt {
                CoreStmt::SampleScalar { var } => (
                    var.as_str(),
                    CoreStmt::SampleScalar {
                        var: new_name.clone(),
                    },
                ),
                CoreStmt::SampleBool { var } => (
                    var.as_str(),
                    CoreStmt::SampleBool {
                        var: new_name.clone(),
                    },
                ),
                CoreStmt::LetBind { var, expr } => (
                    var.as_str(),
                    CoreStmt::LetBind {
                        var: new_name.clone(),
                        expr: expr.clone(),
                    },
                ),
                _ => {
                    return Err(format!(
                        "AlphaRename: stmt {} is not SampleScalar/SampleBool/LetBind",
                        stmt_idx
                    ));
                }
            };
            let new_tail = subst_prog_free(old_name, &CoreExpr::Var(new_name.clone()), tail)?;
            let mut out = Vec::with_capacity(prog.len());
            out.extend_from_slice(&prog[..*stmt_idx]);
            out.push(renamed_stmt);
            out.extend(new_tail);
            Ok(out)
        }

        CoreStepV3::InlineLet { stmt_idx } => {
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("InlineLet: stmt_idx {} out of bounds", stmt_idx))?;
            let CoreStmt::LetBind { var, expr } = stmt else {
                return Err(format!("InlineLet: stmt {} is not a LetBind", stmt_idx));
            };
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("InlineLet: stmt_idx {} overflow", stmt_idx))?;
            let tail = &prog[next..];
            let new_tail = subst_prog_free(var, expr, tail)?;
            let mut out = Vec::with_capacity(prog.len().saturating_sub(1));
            out.extend_from_slice(&prog[..*stmt_idx]);
            out.extend(new_tail);
            Ok(out)
        }

        CoreStepV3::DropDeadLet { stmt_idx } => {
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("DropDeadLet: stmt_idx {} out of bounds", stmt_idx))?;
            let CoreStmt::LetBind { var, .. } = stmt else {
                return Err(format!("DropDeadLet: stmt {} is not a LetBind", stmt_idx));
            };
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("DropDeadLet: stmt_idx {} overflow", stmt_idx))?;
            let tail = &prog[next..];
            if prog_has_free_var(var, tail) {
                return Err(format!(
                    "DropDeadLet: `{}` is still free in tail after stmt {}",
                    var, stmt_idx
                ));
            }
            let mut out = Vec::with_capacity(prog.len().saturating_sub(1));
            out.extend_from_slice(&prog[..*stmt_idx]);
            out.extend_from_slice(tail);
            Ok(out)
        }

        CoreStepV3::RewriteExprAt { stmt_idx, rule } => {
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("RewriteExprAt: stmt_idx {} out of bounds", stmt_idx))?;
            let (new_stmt, changed) = match stmt {
                CoreStmt::LetBind { var, expr } => {
                    let (e2, ch) = rewrite_expr_with_rule(*rule, expr);
                    (
                        CoreStmt::LetBind {
                            var: var.clone(),
                            expr: e2,
                        },
                        ch,
                    )
                }
                CoreStmt::AdvChoose {
                    m0,
                    m1,
                    st_out,
                    st_in,
                    arg,
                } => {
                    let (s2, c1) = rewrite_expr_with_rule(*rule, st_in);
                    let (a2, c2) = rewrite_expr_with_rule(*rule, arg);
                    (
                        CoreStmt::AdvChoose {
                            m0: m0.clone(),
                            m1: m1.clone(),
                            st_out: st_out.clone(),
                            st_in: s2,
                            arg: a2,
                        },
                        c1 || c2,
                    )
                }
                CoreStmt::AdvGuess {
                    out,
                    st_out,
                    st_in,
                    c1,
                    c2,
                } => {
                    let (s2, cs) = rewrite_expr_with_rule(*rule, st_in);
                    let (x1, cx1) = rewrite_expr_with_rule(*rule, c1);
                    let (x2, cx2) = rewrite_expr_with_rule(*rule, c2);
                    (
                        CoreStmt::AdvGuess {
                            out: out.clone(),
                            st_out: st_out.clone(),
                            st_in: s2,
                            c1: x1,
                            c2: x2,
                        },
                        cs || cx1 || cx2,
                    )
                }
                CoreStmt::ReturnBool { expr } => {
                    let (e2, ch) = rewrite_expr_with_rule(*rule, expr);
                    (CoreStmt::ReturnBool { expr: e2 }, ch)
                }
                CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => {
                    return Err(format!(
                        "RewriteExprAt: stmt {} has no expressions to rewrite",
                        stmt_idx
                    ));
                }
            };
            if !changed {
                return Err(format!(
                    "RewriteExprAt: rule {:?} did not match any subexpression at stmt {}",
                    rule, stmt_idx
                ));
            }
            let mut out = prog.clone();
            out[*stmt_idx] = new_stmt;
            Ok(out)
        }

        CoreStepV3::SwapAdjacent { stmt_idx } => {
            let Some(next) = stmt_idx.checked_add(1) else {
                return Err(format!(
                    "SwapAdjacent: stmt_idx {} + 1 overflows usize (len {})",
                    stmt_idx,
                    prog.len()
                ));
            };
            if next >= prog.len() {
                return Err(format!(
                    "SwapAdjacent: stmt_idx {} + 1 out of bounds (len {})",
                    stmt_idx,
                    prog.len()
                ));
            }
            let s1 = &prog[*stmt_idx];
            let s2 = &prog[next];
            if !can_swap_adjacent_kinds(s1, s2) {
                return Err(format!(
                    "SwapAdjacent: forbidden swap between stmt {} and stmt {} (Adv<->Adv and ReturnBool swaps are forbidden)",
                    stmt_idx,
                    next
                ));
            }
            let w1: BTreeSet<&str> = stmt_bound_vars(s1).into_iter().collect();
            let w2: BTreeSet<&str> = stmt_bound_vars(s2).into_iter().collect();
            let r1 = stmt_read_free_vars(s1);
            let r2 = stmt_read_free_vars(s2);

            if w1.iter().any(|v| w2.contains(v)) {
                return Err(format!(
                    "SwapAdjacent: write-write conflict between stmt {} and stmt {}",
                    stmt_idx,
                    next
                ));
            }
            if w1.iter().any(|v| r2.contains(*v)) {
                return Err(format!(
                    "SwapAdjacent: read-after-write conflict between stmt {} and stmt {}",
                    stmt_idx,
                    next
                ));
            }
            if w2.iter().any(|v| r1.contains(*v)) {
                return Err(format!(
                    "SwapAdjacent: write-after-read conflict between stmt {} and stmt {}",
                    stmt_idx,
                    next
                ));
            }

            let mut out = prog.clone();
            out.swap(*stmt_idx, next);
            Ok(out)
        }

        CoreStepV3::UniformGroupMask {
            stmt_idx,
            mask_expr,
        } => {
            validate_expr_limits_v3(mask_expr)?;
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("UniformGroupMask: stmt_idx {} out of bounds", stmt_idx))?;
            let CoreStmt::SampleScalar { var: c } = stmt else {
                return Err(format!(
                    "UniformGroupMask: stmt {} must be SampleScalar",
                    stmt_idx
                ));
            };
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("UniformGroupMask: stmt_idx {} overflow", stmt_idx))?;
            let prefix = &prog[..*stmt_idx];
            let tail = &prog[next..];

            // Track (scalar_vars, bool_vars, group_vars, state_vars) through 0..stmt_idx.
            let env = typecheck_prefix(prefix)?;
            if !is_group_expr(&env, mask_expr) {
                return Err(format!(
                    "UniformGroupMask: mask_expr is not a well-typed Group expression before stmt {}",
                    stmt_idx
                ));
            }
            if expr_has_var(c, mask_expr) {
                return Err(format!(
                    "UniformGroupMask: sampled scalar `{}` must not appear free in mask_expr",
                    c
                ));
            }
            if prog_has_bound_var(c, tail) {
                return Err(format!(
                    "UniformGroupMask: sampled scalar `{}` must not be shadowed in tail",
                    c
                ));
            }

            let mask_fvs = expr_free_vars(mask_expr);
            let mut shadowed: BTreeSet<String> = BTreeSet::new();
            let mut new_tail = Vec::with_capacity(tail.len());
            let mut replaced_any = false;

            for tail_stmt in tail {
                if stmt_reads_var(c, tail_stmt) {
                    if let Some(sh) = mask_fvs.iter().find(|fv| shadowed.contains(*fv)) {
                        return Err(format!(
                            "UniformGroupMask: free var `{}` of mask_expr is shadowed before use of `{}`",
                            sh, c
                        ));
                    }
                    let transformed =
                        replace_group_mask_stmt(c, mask_expr, tail_stmt, &mut replaced_any)?;
                    new_tail.push(transformed);
                } else {
                    new_tail.push(tail_stmt.clone());
                }
                for b in stmt_bound_vars(tail_stmt) {
                    shadowed.insert(b.to_string());
                }
            }

            if !replaced_any {
                return Err(format!(
                    "UniformGroupMask: no GMul(mask_expr, GExp(Var({}))) occurrence found in tail",
                    c
                ));
            }

            let mut out = Vec::with_capacity(prog.len());
            out.extend_from_slice(&prog[..=*stmt_idx]);
            out.extend(new_tail);
            Ok(out)
        }
    }
}

/// Replay `steps` from `start` and verify exact equality with `target`.
pub fn check_equiv_steps_v3(
    start: &CoreProg,
    target: &CoreProg,
    steps: &[CoreStepV3],
) -> Result<(), String> {
    if steps.len() > MAX_V3_STEPS {
        return Err(format!(
            "step count {} exceeds limit {}",
            steps.len(),
            MAX_V3_STEPS
        ));
    }
    let mut cur = start.clone();
    for (idx, step) in steps.iter().enumerate() {
        cur = apply_step_v3(&cur, step).map_err(|e| format!("step {}: {}", idx, e))?;
        validate_prog_limits_v3("intermediate", &cur)
            .map_err(|e| format!("step {}: {}", idx, e))?;
    }
    if &cur != target {
        return Err(format!(
            "program equivalence mismatch after {} step(s): final program has {} stmt(s), expected {} stmt(s)",
            steps.len(),
            cur.len(),
            target.len()
        ));
    }
    Ok(())
}

/// Apply `ideal_steps` to `ddh_ideal` -> `p_final`, verify `prog_well_typed(&p_final)`,
/// and verify `p_final` ends with
/// `[SampleBool { var: b }, ReturnBool { expr: EqBool(Var(out), Var(b)) | EqBool(Var(b), Var(out)) }]`
/// where `out` is in `bool_vars` before the final `SampleBool`, `out != b`, and `b` is not free earlier.
pub fn check_ideal_half_v3(
    ddh_ideal: &CoreProg,
    ideal_steps: &[CoreStepV3],
) -> Result<CoreProg, String> {
    if ideal_steps.len() > MAX_V3_STEPS {
        return Err(format!(
            "ideal step count {} exceeds limit {}",
            ideal_steps.len(),
            MAX_V3_STEPS
        ));
    }
    let mut p_final = ddh_ideal.clone();
    for (idx, step) in ideal_steps.iter().enumerate() {
        p_final = apply_step_v3(&p_final, step).map_err(|e| format!("ideal step {}: {}", idx, e))?;
        validate_prog_limits_v3("ideal_intermediate", &p_final)
            .map_err(|e| format!("ideal step {}: {}", idx, e))?;
    }

    // Verify full syntactic well-typedness of `p_final`.
    let _ = prog_well_typed(&p_final).map_err(|e| format!("ideal p_final ill-typed: {}", e))?;

    if p_final.len() < 2 {
        return Err("ideal p_final must have at least 2 statements".to_string());
    }

    let prefix = &p_final[..p_final.len() - 2];
    let s_sample = &p_final[p_final.len() - 2];
    let s_ret = &p_final[p_final.len() - 1];

    let CoreStmt::SampleBool { var: b } = s_sample else {
        return Err(
            "ideal p_final penultimate statement must be SampleBool { var: b }".to_string(),
        );
    };
    let CoreStmt::ReturnBool { expr } = s_ret else {
        return Err("ideal p_final last statement must be ReturnBool".to_string());
    };

    let out_var = match expr {
        CoreExpr::EqBool(lhs, rhs) => match (lhs.as_ref(), rhs.as_ref()) {
            (CoreExpr::Var(a), CoreExpr::Var(c)) if c == b => a.as_str(),
            (CoreExpr::Var(a), CoreExpr::Var(c)) if a == b => c.as_str(),
            _ => {
                return Err(format!(
                    "ideal p_final ReturnBool must be EqBool(Var(out), Var({})) or EqBool(Var({}), Var(out))",
                    b, b
                ));
            }
        },
        _ => {
            return Err("ideal p_final ReturnBool expression must be EqBool".to_string());
        }
    };

    if out_var == b {
        return Err(format!(
            "ideal p_final coin-pairing requires out != b (both are `{}`)",
            b
        ));
    }
    if prog_has_free_var(b, prefix) {
        return Err(format!(
            "ideal p_final coin `{}` must not appear free earlier in prefix",
            b
        ));
    }

    let env_before_coin =
        typecheck_prefix(prefix).map_err(|e| format!("ideal prefix ill-typed: {}", e))?;
    if !env_before_coin.is_bool(out_var) {
        return Err(format!(
            "ideal p_final variable `{}` must be in bool_vars before SampleBool `{}`",
            out_var, b
        ));
    }

    Ok(p_final)
}
