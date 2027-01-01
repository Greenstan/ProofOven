//! Sound `CoreV3` rewrite step synthesis for the ideal half (`ddh_ideal_composed` blinding).

use super::steps_real::{normalize_lets_and_alg, push_step};
use proofoven_certcheck::core_v3::{
    check_ideal_half_v3, expr_free_vars, expr_has_var, AlgRule, CoreExpr, CoreProg, CoreStepV3,
    CoreStmt,
};
use std::collections::BTreeSet;

/// Search `expr` for `GMul(mask_expr, GExp(Var(c)))` (returns `(mask_expr, needs_comm = false)`)
/// or `GMul(GExp(Var(c)), mask_expr)` (returns `(mask_expr, needs_comm = true)`).
fn find_group_mask_in_expr(c: &str, expr: &CoreExpr) -> Option<(CoreExpr, bool)> {
    match expr {
        CoreExpr::GMul(lhs, rhs) => {
            if matches!(rhs.as_ref(), CoreExpr::GExp(inner) if matches!(inner.as_ref(), CoreExpr::Var(v) if v == c))
                && !expr_has_var(c, lhs)
            {
                return Some(((**lhs).clone(), false));
            }
            if matches!(lhs.as_ref(), CoreExpr::GExp(inner) if matches!(inner.as_ref(), CoreExpr::Var(v) if v == c))
                && !expr_has_var(c, rhs)
            {
                return Some(((**rhs).clone(), true));
            }
            find_group_mask_in_expr(c, lhs).or_else(|| find_group_mask_in_expr(c, rhs))
        }
        CoreExpr::GExp(a) | CoreExpr::GInv(a) | CoreExpr::Fst(a) | CoreExpr::Snd(a) => {
            find_group_mask_in_expr(c, a)
        }
        CoreExpr::GPow(a, b)
        | CoreExpr::NatAdd(a, b)
        | CoreExpr::NatMul(a, b)
        | CoreExpr::Pair(a, b)
        | CoreExpr::EqBool(a, b)
        | CoreExpr::EqGroup(a, b) => {
            find_group_mask_in_expr(c, a).or_else(|| find_group_mask_in_expr(c, b))
        }
        CoreExpr::Ite(cond, t, f) => find_group_mask_in_expr(c, cond)
            .or_else(|| find_group_mask_in_expr(c, t))
            .or_else(|| find_group_mask_in_expr(c, f)),
        _ => None,
    }
}

fn find_group_mask_in_stmt(c: &str, stmt: &CoreStmt) -> Option<(CoreExpr, bool)> {
    match stmt {
        CoreStmt::LetBind { expr, .. } | CoreStmt::ReturnBool { expr } => {
            find_group_mask_in_expr(c, expr)
        }
        CoreStmt::AdvChoose { st_in, arg, .. } => {
            find_group_mask_in_expr(c, st_in).or_else(|| find_group_mask_in_expr(c, arg))
        }
        CoreStmt::AdvGuess { st_in, c1, c2, .. } => find_group_mask_in_expr(c, st_in)
            .or_else(|| find_group_mask_in_expr(c, c1))
            .or_else(|| find_group_mask_in_expr(c, c2)),
        CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => None,
    }
}

fn stmt_binds_any(stmt: &CoreStmt, vars: &BTreeSet<String>) -> bool {
    match stmt {
        CoreStmt::SampleScalar { var }
        | CoreStmt::SampleBool { var }
        | CoreStmt::LetBind { var, .. } => vars.contains(var),
        CoreStmt::AdvChoose { m0, m1, st_out, .. } => {
            vars.contains(m0) || vars.contains(m1) || vars.contains(st_out)
        }
        CoreStmt::AdvGuess { out, st_out, .. } => vars.contains(out) || vars.contains(st_out),
        CoreStmt::ReturnBool { .. } => false,
    }
}

/// Synthesize verified `ideal_steps: Vec<CoreStepV3>` proving `Pr[ddh_ideal_composed] = 1/2`.
pub fn synthesize_ideal_steps(ddh_ideal_composed: &CoreProg) -> Result<Vec<CoreStepV3>, String> {
    let mut cur = ddh_ideal_composed.clone();
    let mut steps = Vec::new();
    normalize_lets_and_alg(&mut cur, &mut steps)?;

    if cur.len() < 2 {
        return Err("ddh_ideal_composed has fewer than 2 statements".to_string());
    }

    // Identify the challenge coin variable `b` from the final `ReturnBool(EqBool(out, b))`.
    let Some(CoreStmt::ReturnBool {
        expr: CoreExpr::EqBool(lhs, rhs),
    }) = cur.last()
    else {
        return Err(
            "ddh_ideal_composed must return `EqBool(out, b)` for ideal coin-pairing".to_string(),
        );
    };
    let (CoreExpr::Var(v1), CoreExpr::Var(v2)) = (lhs.as_ref(), rhs.as_ref()) else {
        return Err("ddh_ideal_composed ReturnBool operands must be variables".to_string());
    };
    let coin_var = if cur
        .iter()
        .any(|s| matches!(s, CoreStmt::SampleBool { var } if var == v2))
    {
        v2.clone()
    } else if cur
        .iter()
        .any(|s| matches!(s, CoreStmt::SampleBool { var } if var == v1))
    {
        v1.clone()
    } else {
        return Err("neither operand of ReturnBool EqBool is a SampleBool coin".to_string());
    };

    // Apply UniformGroupMask on any sampled scalar `c` masking a `coin_var`-dependent group expr.
    let scalar_vars: Vec<String> = cur
        .iter()
        .filter_map(|s| match s {
            CoreStmt::SampleScalar { var } => Some(var.clone()),
            _ => None,
        })
        .collect();

    for c_var in scalar_vars {
        let Some(mut c_idx) = cur
            .iter()
            .position(|s| matches!(s, CoreStmt::SampleScalar { var } if var == &c_var))
        else {
            continue;
        };

        // Search tail statements after `c_idx` for a masked occurrence involving `coin_var`.
        let found = ((c_idx + 1)..cur.len()).find_map(|use_idx| {
            let (mask_expr, needs_comm) = find_group_mask_in_stmt(&c_var, &cur[use_idx])?;
            if expr_has_var(&coin_var, &mask_expr) {
                Some((use_idx, mask_expr, needs_comm))
            } else {
                None
            }
        });
        let Some((use_idx, mask_expr, needs_comm)) = found else {
            continue;
        };

        if needs_comm {
            push_step(
                &mut cur,
                &mut steps,
                CoreStepV3::RewriteExprAt {
                    stmt_idx: use_idx,
                    rule: AlgRule::GMulComm,
                },
            )?;
        }

        // Move `SampleScalar { var: c_var }` past all binders of `mask_expr`'s free variables,
        // placing it immediately after the latest dependency (and before `use_idx`).
        let mask_fvs = expr_free_vars(&mask_expr);
        let latest_dep = (0..use_idx)
            .rfind(|&i| stmt_binds_any(&cur[i], &mask_fvs))
            .unwrap_or(c_idx);

        while c_idx < latest_dep {
            push_step(
                &mut cur,
                &mut steps,
                CoreStepV3::SwapAdjacent { stmt_idx: c_idx },
            )?;
            c_idx += 1;
        }

        push_step(
            &mut cur,
            &mut steps,
            CoreStepV3::UniformGroupMask {
                stmt_idx: c_idx,
                mask_expr,
            },
        )?;
    }

    // Bubble `SampleBool { var: coin_var }` down to penultimate position (`cur.len() - 2`).
    let mut coin_idx = cur
        .iter()
        .position(|s| matches!(s, CoreStmt::SampleBool { var } if var == &coin_var))
        .ok_or_else(|| format!("SampleBool `{coin_var}` disappeared during ideal synthesis"))?;

    while coin_idx + 2 < cur.len() {
        push_step(
            &mut cur,
            &mut steps,
            CoreStepV3::SwapAdjacent { stmt_idx: coin_idx },
        )?;
        coin_idx += 1;
    }

    check_ideal_half_v3(ddh_ideal_composed, &steps)?;
    Ok(steps)
}
