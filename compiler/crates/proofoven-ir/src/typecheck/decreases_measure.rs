use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::lower::callee_base_name;

pub(super) fn call_arg_for_param<'a>(
    param_name: &str,
    param_names: &[&str],
    call_args: &'a [(Option<String>, Expr)],
) -> Option<&'a Expr> {
    if let Some((_, expr)) = call_args
        .iter()
        .find(|(n, _)| n.as_deref() == Some(param_name))
    {
        return Some(expr);
    }
    let idx = param_names.iter().position(|&p| p == param_name)?;
    call_args.get(idx).map(|(_, e)| e)
}

pub(super) fn eval_const_i128(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => eval_const_i128(&inner.node)?.checked_neg(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_i128(&lhs.node)?;
            let r = eval_const_i128(&rhs.node)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn measure_strictly_decreases(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
    pos_vars: &BTreeSet<String>,
    signed_params: &BTreeSet<&str>,
) -> bool {
    match measure {
        Expr::Tuple(elems) => {
            for elem in elems {
                if measure_strictly_decreases(&elem.node, param_names, call_args, pos_vars, signed_params) {
                    return true;
                }
                if !measure_stays_unchanged(&elem.node, param_names, call_args) {
                    return false;
                }
            }
            false
        }
        Expr::Ident(p) => {
            let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                return false;
            };
            expr_strictly_smaller_than_var(arg, p, pos_vars, signed_params)
        }
        // Length measure: `decreases len(xs)` / `decreases |xs|` / `decreases xs.len`
        Expr::Call { callee, args, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "bit_len" | "bitlen")
            ) && args.len() == 1 =>
        {
            if let Expr::Ident(p) = &args[0].value.node {
                let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                    return false;
                };
                expr_strictly_smaller_collection(arg, p)
            } else {
                false
            }
        }
        Expr::Card(inner) => {
            if let Expr::Ident(p) = &inner.node {
                let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                    return false;
                };
                expr_strictly_smaller_collection(arg, p)
            } else {
                false
            }
        }
        Expr::Field { base, field } if field == "len" || field == "length" => {
            if let Expr::Ident(p) = &base.node {
                let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                    return false;
                };
                expr_strictly_smaller_collection(arg, p)
            } else {
                false
            }
        }
        Expr::Binary { op: BinOp::Sub, lhs, rhs } => {
            let lhs_dec = measure_strictly_decreases(&lhs.node, param_names, call_args, pos_vars, signed_params);
            let lhs_leq = lhs_dec || measure_stays_leq(&lhs.node, param_names, call_args, pos_vars, signed_params);
            let rhs_inc = measure_strictly_increases(&rhs.node, param_names, call_args);
            let rhs_geq = rhs_inc || measure_stays_unchanged(&rhs.node, param_names, call_args);
            (lhs_dec && rhs_geq) || (lhs_leq && rhs_inc)
        }
        Expr::Binary { op: BinOp::Add, lhs, rhs } => {
            let lhs_dec = measure_strictly_decreases(&lhs.node, param_names, call_args, pos_vars, signed_params);
            let rhs_dec = measure_strictly_decreases(&rhs.node, param_names, call_args, pos_vars, signed_params);
            let lhs_leq = lhs_dec || measure_stays_leq(&lhs.node, param_names, call_args, pos_vars, signed_params);
            let rhs_leq = rhs_dec || measure_stays_leq(&rhs.node, param_names, call_args, pos_vars, signed_params);
            (lhs_dec && rhs_leq) || (lhs_leq && rhs_dec)
        }
        _ => false,
    }
}

fn measure_stays_unchanged(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
) -> bool {
    match measure {
        Expr::Ident(p) => call_arg_for_param(p, param_names, call_args)
            .is_some_and(|arg| matches!(arg, Expr::Ident(v) if v == p)),
        Expr::Call { callee, args, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "bit_len" | "bitlen")
            ) && args.len() == 1 =>
        {
            measure_stays_unchanged(&args[0].value.node, param_names, call_args)
        }
        Expr::Card(inner) | Expr::Field { base: inner, .. } => {
            measure_stays_unchanged(&inner.node, param_names, call_args)
        }
        _ => false,
    }
}

fn measure_stays_leq(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
    pos_vars: &BTreeSet<String>,
    signed_params: &BTreeSet<&str>,
) -> bool {
    if measure_stays_unchanged(measure, param_names, call_args)
        || measure_strictly_decreases(measure, param_names, call_args, pos_vars, signed_params)
    {
        return true;
    }
    if let Expr::Ident(p) = measure {
        if let Some(arg) = call_arg_for_param(p, param_names, call_args) {
            return expr_leq_var(arg, p, pos_vars, signed_params);
        }
    }
    false
}

fn measure_strictly_increases(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
) -> bool {
    let Expr::Ident(p) = measure else {
        return false;
    };
    let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
        return false;
    };
    expr_strictly_greater_than_var(arg, p)
}

fn expr_leq_var(
    expr: &Expr,
    var: &str,
    pos_vars: &BTreeSet<String>,
    signed_params: &BTreeSet<&str>,
) -> bool {
    if matches!(expr, Expr::Ident(v) if v == var) {
        return true;
    }
    if expr_strictly_smaller_than_var(expr, var, pos_vars, signed_params) {
        return true;
    }
    match expr {
        Expr::Binary { op: BinOp::Sub, lhs, rhs } => {
            expr_leq_var(&lhs.node, var, pos_vars, signed_params)
                && eval_const_i128(&rhs.node).is_some_and(|k| k >= 0)
        }
        Expr::Binary { op: BinOp::Div, lhs, rhs } => {
            expr_leq_var(&lhs.node, var, pos_vars, signed_params)
                && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1)
                && (!signed_params.contains(var) || pos_vars.contains(var))
        }
        Expr::Binary { op: BinOp::Shr, lhs, rhs } => {
            expr_leq_var(&lhs.node, var, pos_vars, signed_params)
                && eval_const_i128(&rhs.node).is_some_and(|k| k >= 0)
                && (!signed_params.contains(var) || pos_vars.contains(var))
        }
        _ => false,
    }
}

pub(super) fn expr_strictly_smaller_than_var(
    expr: &Expr,
    var: &str,
    pos_vars: &BTreeSet<String>,
    signed_params: &BTreeSet<&str>,
) -> bool {
    match expr {
        // Subtraction: `var - k` with `k >= 1` (signed params must be proven `> 0`)
        Expr::Binary { op: BinOp::Sub, lhs, rhs } => {
            if signed_params.contains(var) && !pos_vars.contains(var) {
                return false;
            }
            if let Some(k) = eval_const_i128(&rhs.node) {
                if k >= 1 && expr_leq_var(&lhs.node, var, pos_vars, signed_params) {
                    return true;
                }
                if k >= 0 && expr_strictly_smaller_than_var(&lhs.node, var, pos_vars, signed_params) {
                    return true;
                }
            }
            false
        }
        // Division: `var / k` with `k >= 2` requires `var > 0` (`0 / 2 == 0` and `-1 / 2 == -1`)
        Expr::Binary { op: BinOp::Div, lhs, rhs } => {
            if !pos_vars.contains(var) {
                return false;
            }
            if let Some(k) = eval_const_i128(&rhs.node) {
                if k >= 2 && expr_leq_var(&lhs.node, var, pos_vars, signed_params) {
                    return true;
                }
                if k >= 1 && expr_strictly_smaller_than_var(&lhs.node, var, pos_vars, signed_params) {
                    return true;
                }
            }
            false
        }
        // Bit shift right: `var >> k` with `k >= 1` requires `var > 0` (`0 >> 1 == 0`)
        Expr::Binary { op: BinOp::Shr, lhs, rhs } => {
            if !pos_vars.contains(var) {
                return false;
            }
            if let Some(k) = eval_const_i128(&rhs.node) {
                if k >= 1 && expr_leq_var(&lhs.node, var, pos_vars, signed_params) {
                    return true;
                }
                if k >= 0 && expr_strictly_smaller_than_var(&lhs.node, var, pos_vars, signed_params) {
                    return true;
                }
            }
            false
        }
        // Remainder / Euclidean GCD: `a % var` is strictly `< var` only for `var > 0`
        Expr::Binary { op: BinOp::Mod, rhs, .. } => {
            pos_vars.contains(var) && expr_leq_var(&rhs.node, var, pos_vars, signed_params)
        }
        Expr::IfExpr { then_expr, else_expr, .. } => {
            expr_strictly_smaller_than_var(&then_expr.node, var, pos_vars, signed_params)
                && expr_strictly_smaller_than_var(&else_expr.node, var, pos_vars, signed_params)
        }
        other => expr_strictly_smaller_collection(other, var),
    }
}

pub(super) fn expr_strictly_smaller_collection(expr: &Expr, var: &str) -> bool {
    match expr {
        // Slice: `xs[1..]`, `xs[k..]` (k >= 1), `xs[..len(xs) - 1]`, `xs[0..len(xs) - k]`
        Expr::Slice { base, start, end, .. } if matches!(&base.node, Expr::Ident(v) if v == var) => {
            let start_advances = start
                .as_ref()
                .and_then(|s| eval_const_i128(&s.node))
                .is_some_and(|k| k >= 1);
            let end_shrinks = end
                .as_ref()
                .is_some_and(|e| expr_strictly_smaller_than_len_of(&e.node, var));
            start_advances || end_shrinks
        }
        // `tail(xs)`, `rest(xs)`, `pop(xs)`, `drop(xs, k>=1)`, `xs.tail()`, `xs.rest()`
        Expr::Call { callee, args, .. } => {
            match &callee.node {
                Expr::Ident(fn_name) => match fn_name.as_str() {
                    "tail" | "rest" | "init" | "pop" => {
                        args.first()
                            .is_some_and(|a| matches!(&a.value.node, Expr::Ident(v) if v == var))
                    }
                    "drop" | "skip" => {
                        args.len() >= 2
                            && matches!(&args[0].value.node, Expr::Ident(v) if v == var)
                            && eval_const_i128(&args[1].value.node).is_some_and(|k| k >= 1)
                    }
                    _ => false,
                },
                Expr::Field { base, field }
                    if matches!(&base.node, Expr::Ident(v) if v == var) =>
                {
                    matches!(field.as_str(), "tail" | "rest" | "init" | "pop")
                        || (matches!(field.as_str(), "drop" | "skip")
                            && args
                                .first()
                                .and_then(|a| eval_const_i128(&a.value.node))
                                .is_some_and(|k| k >= 1))
                }
                _ => false,
            }
        }
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            expr_strictly_smaller_collection(&then_expr.node, var)
                && expr_strictly_smaller_collection(&else_expr.node, var)
        }
        _ => false,
    }
}

fn is_len_of_var(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Call { callee, args, .. }
            if matches!(callee_base_name(&callee.node), Some("len" | "size" | "card"))
                && args.len() == 1 =>
        {
            matches!(&args[0].value.node, Expr::Ident(v) if v == var)
        }
        Expr::Card(inner) => matches!(&inner.node, Expr::Ident(v) if v == var),
        Expr::Field { base, field } if field == "len" || field == "length" => {
            matches!(&base.node, Expr::Ident(v) if v == var)
        }
        _ => false,
    }
}

fn expr_strictly_smaller_than_len_of(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => is_len_of_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => is_len_of_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 2),
        Expr::Binary {
            op: BinOp::Shr,
            lhs,
            rhs,
        } => is_len_of_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1),
        _ => false,
    }
}

fn expr_strictly_greater_than_var(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let lhs_is_var = matches!(&lhs.node, Expr::Ident(v) if v == var)
                || expr_strictly_greater_than_var(&lhs.node, var);
            let rhs_is_var = matches!(&rhs.node, Expr::Ident(v) if v == var)
                || expr_strictly_greater_than_var(&rhs.node, var);
            (lhs_is_var && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1))
                || (rhs_is_var && eval_const_i128(&lhs.node).is_some_and(|k| k >= 1))
        }
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            expr_strictly_greater_than_var(&then_expr.node, var)
                && expr_strictly_greater_than_var(&else_expr.node, var)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 16. Single top-level `level` directive (DCL-17, E_LEVEL_DUPLICATE)
// ---------------------------------------------------------------------------

