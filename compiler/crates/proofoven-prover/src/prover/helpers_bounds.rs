use std::collections::BTreeMap;

use proofoven_syntax::{BinOp, Expr, UnaryOp};

use crate::bound_algebra::{
    format_expr_compact,
    parse_bound_ast_lower_with_consts,
    parse_bound_ast_with_consts,
    BoundExpr,
    BoundMismatch,
};

/// Evaluate a `check_bound` expression recursively using polarity-sound exact `BoundExpr`
/// arithmetic (`W1-P2-21`), resolving `claimed_bound`, `summed_bound`, `max(...)`, and
/// `case <kind>(<parties>)` references.
/// - `upper == true`: sound upper-bound evaluation (for LHS of `<=` / RHS of `>=`).
/// - `upper == false`: sound lower-bound evaluation (for RHS of `<=` / LHS of `>=`).
pub(super) fn eval_check_bound_expr(
    expr: &Expr,
    case_bounds: &BTreeMap<String, BoundExpr>,
    claimed_upper: &BoundExpr,
    claimed_lower: &BoundExpr,
    summed: &BoundExpr,
    upper: bool,
    scoped_consts: &BTreeMap<String, Expr>,
) -> Result<BoundExpr, String> {
    match expr {
        Expr::Ident(id) if id == "claimed_bound" => Ok(if upper {
            claimed_upper.clone()
        } else {
            claimed_lower.clone()
        }),
        Expr::Ident(id) if id == "summed_bound" => Ok(summed.clone()),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let v = eval_check_bound_expr(
                &inner.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                !upper,
                scoped_consts,
            )?;
            Ok(v.negate())
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let l = eval_check_bound_expr(
                &lhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                upper,
                scoped_consts,
            )?;
            let r = eval_check_bound_expr(
                &rhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                upper,
                scoped_consts,
            )?;
            Ok(l.add(&r))
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let l = eval_check_bound_expr(
                &lhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                upper,
                scoped_consts,
            )?;
            let r = eval_check_bound_expr(
                &rhs.node,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                !upper,
                scoped_consts,
            )?;
            Ok(l.add(&r.negate()))
        }
        Expr::Call { callee, args, .. } => {
            let cname = format_expr_compact(&callee.node);
            if cname.eq_ignore_ascii_case("max") {
                if args.is_empty() {
                    return Ok(BoundExpr::zero());
                }
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    evaluated.push(eval_check_bound_expr(
                        &a.value.node,
                        case_bounds,
                        claimed_upper,
                        claimed_lower,
                        summed,
                        upper,
                        scoped_consts,
                    )?);
                }
                return Ok(BoundExpr::max_all_with_polarity(&evaluated, upper));
            }
            if cname.to_ascii_lowercase().starts_with("case_") {
                let party_args = args
                    .iter()
                    .map(|a| format_expr_compact(&a.value.node).trim().to_string())
                    .collect::<Vec<_>>()
                    .join(",");
                let key = format!("{}({party_args})", cname.to_ascii_lowercase());
                if let Some(b) = case_bounds.get(&key) {
                    return Ok(b.clone());
                }
                return Err(format!(
                    "unknown proof case '{key}' referenced in `check_bound` (available: {:?})",
                    case_bounds.keys().collect::<Vec<_>>()
                ));
            }
            Ok(if upper {
                parse_bound_ast_with_consts(expr, scoped_consts)
            } else {
                parse_bound_ast_lower_with_consts(expr, scoped_consts)
            })
        }
        _ => Ok(if upper {
            parse_bound_ast_with_consts(expr, scoped_consts)
        } else {
            parse_bound_ast_lower_with_consts(expr, scoped_consts)
        }),
    }
}

/// Sound polarity-aware checker for `check_bound` relations (`<=`, `>=`, `==`):
/// - `<=`: `eval(lhs, upper=true) <= eval(rhs, upper=false)` (with universal `max` splitting)
/// - `>=`: `eval(rhs, upper=true) <= eval(lhs, upper=false)`
/// - `==`: BOTH `<=` and `>=` directions must hold!
pub(super) fn eval_check_bound_le(
    lhs: &Expr,
    rhs: &Expr,
    case_bounds: &BTreeMap<String, BoundExpr>,
    claimed_upper: &BoundExpr,
    claimed_lower: &BoundExpr,
    summed: &BoundExpr,
    scoped_consts: &BTreeMap<String, Expr>,
) -> Result<(BoundExpr, BoundExpr, Vec<BoundMismatch>), String> {
    // Universal property of `max` on LHS: `max(a_1, ..., a_m) <= R` iff `forall i: a_i <= R`.
    if let Expr::Call { callee, args, .. } = lhs {
        if format_expr_compact(&callee.node).eq_ignore_ascii_case("max") && !args.is_empty() {
            let lb = eval_check_bound_expr(
                lhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                true,
                scoped_consts,
            )?;
            let rb = eval_check_bound_expr(
                rhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                false,
                scoped_consts,
            )?;
            let mut all_errs = Vec::new();
            for a in args {
                let (_, _, mms) = eval_check_bound_le(
                    &a.value.node,
                    rhs,
                    case_bounds,
                    claimed_upper,
                    claimed_lower,
                    summed,
                    scoped_consts,
                )?;
                all_errs.extend(mms);
            }
            return Ok((lb, rb, all_errs));
        }
    }
    let lb = eval_check_bound_expr(
        lhs,
        case_bounds,
        claimed_upper,
        claimed_lower,
        summed,
        true,
        scoped_consts,
    )?;
    let rb = eval_check_bound_expr(
        rhs,
        case_bounds,
        claimed_upper,
        claimed_lower,
        summed,
        false,
        scoped_consts,
    )?;
    // Sound sufficient check for `L <= max(b_1, ..., b_n)`: if all `b_j` are valid non-negative
    // bounds and there exists `j` such that `L <= b_j`, then `L <= max(b_1, ..., b_n)` holds.
    if let Expr::Call { callee, args, .. } = rhs {
        if format_expr_compact(&callee.node).eq_ignore_ascii_case("max") && !args.is_empty() {
            let mut rhs_evals = Vec::with_capacity(args.len());
            for a in args {
                rhs_evals.push(eval_check_bound_expr(
                    &a.value.node,
                    case_bounds,
                    claimed_upper,
                    claimed_lower,
                    summed,
                    false,
                    scoped_consts,
                )?);
            }
            let all_valid_nonneg = rhs_evals.iter().all(|b| {
                !b.has_negative_term()
                    && !b.exact_stat_terms.keys().any(|st| {
                        matches!(st, crate::bound_algebra::StatTerm::Raw(r) if r.starts_with("invalid_"))
                    })
            });
            if all_valid_nonneg && rhs_evals.iter().any(|b| lb.check_le(b).is_empty()) {
                return Ok((lb, rb, Vec::new()));
            }
        }
    }
    let mms = lb.check_le(&rb);
    Ok((lb, rb, mms))
}

pub(super) fn eval_check_bound_relation(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    case_bounds: &BTreeMap<String, BoundExpr>,
    claimed_upper: &BoundExpr,
    claimed_lower: &BoundExpr,
    summed: &BoundExpr,
    scoped_consts: &BTreeMap<String, Expr>,
) -> Result<(BoundExpr, BoundExpr, Vec<BoundMismatch>), String> {
    match op {
        BinOp::Le => eval_check_bound_le(
            lhs,
            rhs,
            case_bounds,
            claimed_upper,
            claimed_lower,
            summed,
            scoped_consts,
        ),
        BinOp::Ge => {
            let (rb, lb, mms) = eval_check_bound_le(
                rhs,
                lhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                scoped_consts,
            )?;
            Ok((lb, rb, mms))
        }
        BinOp::Eq => {
            let (lb1, rb1, mut mms1) = eval_check_bound_le(
                lhs,
                rhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                scoped_consts,
            )?;
            let (_, _, mms2) = eval_check_bound_le(
                rhs,
                lhs,
                case_bounds,
                claimed_upper,
                claimed_lower,
                summed,
                scoped_consts,
            )?;
            mms1.extend(mms2);
            Ok((lb1, rb1, mms1))
        }
        _ => eval_check_bound_le(
            lhs,
            rhs,
            case_bounds,
            claimed_upper,
            claimed_lower,
            summed,
            scoped_consts,
        ),
    }
}

