//! Range-check helpers, loop trip evaluation, and auxiliary witness freedom checks.

use super::circuit_exprs::is_pure_range_constraint;
use super::field_fp::{eval_const_bigint, fp_add, fp_neg, fp_norm};
use super::fp_eval::substitute_expr_locals;
use super::linear_fp::{parse_linear_fp_equation, solve_linear_fp_system};
use super::witness_synth::eval_const_bool;
use super::LinearFpResult;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_syntax::*;
use std::collections::BTreeMap;

pub(super) fn looks_like_range_fn(cname: &str) -> bool {
    // Never trust arbitrary module-qualified callees (e.g. `M.range_check`) by suffix alone
    // (`DS:EXT-GW5-70`); user functions must be resolved and their bodies inspected.
    if cname.contains('.') {
        return false;
    }
    let lower = cname.to_ascii_lowercase();
    lower.contains("range")
        || lower.contains("in_range")
        || lower.contains("nonneg")
        || lower.contains("non_neg")
        || lower.contains("bit_decomp")
        || lower.contains("to_bits")
        || lower.contains("check_bound")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LoopTrips {
    Zero,
    AtLeastOne,
    Unknown,
}

pub(super) fn eval_loop_trips(
    stmt: &Stmt,
    local_exprs: &BTreeMap<String, Expr>,
    prime: &BigInt,
) -> LoopTrips {
    match stmt {
        Stmt::For { iter, .. } => {
            let inlined = substitute_expr_locals(&iter.node, local_exprs, 8);
            match inlined {
                Expr::Range {
                    start,
                    end,
                    inclusive,
                } => match (eval_const_bigint(&start.node), eval_const_bigint(&end.node)) {
                    (Some(s), Some(e)) => {
                        let non_empty = if inclusive { e >= s } else { e > s };
                        if non_empty {
                            LoopTrips::AtLeastOne
                        } else {
                            LoopTrips::Zero
                        }
                    }
                    _ => LoopTrips::Unknown,
                },
                Expr::List(es) | Expr::Tuple(es) | Expr::Set(es) => {
                    if es.is_empty() {
                        LoopTrips::Zero
                    } else {
                        LoopTrips::AtLeastOne
                    }
                }
                _ => LoopTrips::Unknown,
            }
        }
        Stmt::While { cond, .. } => {
            let inlined = substitute_expr_locals(&cond.node, local_exprs, 8);
            match eval_const_bool(&inlined, prime) {
                Some(false) => LoopTrips::Zero,
                Some(true) => LoopTrips::AtLeastOne,
                None => LoopTrips::Unknown,
            }
        }
        Stmt::Loop { .. } => LoopTrips::AtLeastOne,
        _ => LoopTrips::Unknown,
    }
}

/// Check whether `expr` reduces algebraic degrees of freedom for a private witness.
/// Disjunctions (`or`), disequalities (`!=`), implications (`=>`, `<=>`), negations (`!`),
/// and inequalities (`<`, `<=`, `>`, `>=`, `in`) MUST NOT count as 1 linear equality
/// (`Kimi:RT-1-13`).
pub(super) fn is_dof_reducing_equation(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(op, BinOp::Eq),
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => false,
        Expr::Call { .. } => !is_pure_range_constraint(expr),
        _ => false,
    }
}

pub(super) fn extract_direct_var_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => match &base.node {
            Expr::Ident(b) => Some(format!("{b}.{field}")),
            _ => None,
        },
        _ => None,
    }
}

/// Check whether an exclusive upper bound `x < excl_upper` is a valid non-vacuous range check.
/// Without an explicit prime declaration (default 65537), cap bounds at `2^64` and reject
/// `prime` / `prime + 1` so `x < 10^80` or `x < 2^128` never silences range warnings while
/// common implicit bounds like `amount < 1000000` continue to pass.
pub(super) fn is_valid_range_upper_bound(excl_upper: &BigInt, prime: &BigInt, explicit_prime: bool) -> bool {
    if *excl_upper <= BigInt::zero() {
        return false;
    }
    if explicit_prime {
        *excl_upper < *prime
    } else {
        let max_implicit = BigInt::one() << 64;
        *excl_upper != *prime
            && *excl_upper != prime + BigInt::one()
            && *excl_upper <= max_implicit
    }
}

/// Extract a direct variable receiving a non-vacuous constant upper bound (`var < C`,
/// `var <= C`, `C > var`, `C >= var`, or `var in lo..hi` with constant `hi`).
/// One-sided lower bounds (`var >= 1`, `0 <= var`), unconstrained variable bounds
/// (`var < limit`), and arithmetic LHS expressions (`var + 1 < 10`) return `None`.
pub(super) fn extract_upper_bound_expr(
    expr: &Expr,
    prime: &BigInt,
    explicit_prime: bool,
) -> Option<(String, Option<BigInt>)> {
    let Expr::Binary { op, lhs, rhs } = expr else {
        return None;
    };
    let (var_expr, bound_expr, inclusive) = match op {
        BinOp::Lt => (&lhs.node, &rhs.node, false),
        BinOp::Le => (&lhs.node, &rhs.node, true),
        BinOp::Gt => (&rhs.node, &lhs.node, false),
        BinOp::Ge => (&rhs.node, &lhs.node, true),
        BinOp::In => {
            let var = extract_direct_var_name(&lhs.node)?;
            if let Expr::Range {
                end,
                inclusive: inc,
                ..
            } = &rhs.node
            {
                if let Some(c) = eval_const_bigint(&end.node) {
                    let excl = if *inc { c + BigInt::one() } else { c };
                    return is_valid_range_upper_bound(&excl, prime, explicit_prime)
                        .then_some((var, Some(excl)));
                }
            }
            return None;
        }
        _ => return None,
    };

    let var = extract_direct_var_name(var_expr)?;
    let c = eval_const_bigint(bound_expr)?;
    let excl = if inclusive { c + BigInt::one() } else { c };
    is_valid_range_upper_bound(&excl, prime, explicit_prime).then_some((var, Some(excl)))
}

pub(super) fn intersect_bound_maps(
    a: &BTreeMap<usize, BigInt>,
    b: &BTreeMap<usize, BigInt>,
) -> BTreeMap<usize, BigInt> {
    let mut out = BTreeMap::new();
    for (idx, ua) in a {
        if let Some(ub) = b.get(idx) {
            // Sound join across mutually exclusive paths is the looser (larger) upper bound.
            out.insert(*idx, ua.max(ub).clone());
        }
    }
    out
}

pub(super) fn record_tighter_bound(map: &mut BTreeMap<usize, BigInt>, idx: usize, excl_upper: BigInt) {
    map.entry(idx)
        .and_modify(|prev| {
            if excl_upper < *prev {
                *prev = excl_upper.clone();
            }
        })
        .or_insert(excl_upper);
}


/// Partially substitute known variable values into an expression for public-output
/// determinism checking (`Opus:RT-3-3`).
fn eval_partial_linear_eqs(
    equations: &[Expr],
    fixed_vars: &BTreeMap<String, BigInt>,
    unknown_vars: &[String],
    prime: &BigInt,
) -> Option<Vec<(Vec<(usize, BigInt)>, BigInt)>> {
    let idx_map: BTreeMap<&str, usize> = unknown_vars
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let const_map: BTreeMap<String, Expr> = fixed_vars
        .iter()
        .map(|(k, v)| (k.clone(), Expr::BigInt(fp_norm(v, prime).to_string())))
        .collect();
    let mut rows = Vec::new();
    for eq in equations {
        let subst = substitute_expr_locals(eq, &const_map, 16);
        let Some(lf) = parse_linear_fp_equation(&subst, prime) else {
            return None;
        };
        if lf.coeffs.is_empty() {
            if !lf.constant.is_zero() {
                return None;
            }
            continue;
        }
        let mut row = Vec::new();
        for (var, coeff) in &lf.coeffs {
            let &col = idx_map.get(var.as_str())?;
            row.push((col, coeff.clone()));
        }
        rows.push((row, fp_neg(&lf.constant, prime)));
    }
    Some(rows)
}

/// Check whether non-uniqueness of an auxiliary private witness `aux_var` at a degenerate
/// public input (`trigger_pub`) preserves uniqueness of EVERY remaining public output for
/// both the degenerate and generic input cases (`Opus:RT-3-3`, e.g., circomlib `IsZero`).
///
/// Purely algebraic (zero identifier-name heuristics). Returns `false` if there are fewer
/// than 2 public parameters (no distinct input/output public interface) or if any public
/// output admits two distinct values.
pub(super) fn is_auxiliary_freedom_sound(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    aux_var: &str,
    trigger_pub: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> bool {
    if public_params.len() < 2 || trigger_pub.is_empty() {
        return false;
    }
    let remaining_pubs: Vec<String> = public_params
        .iter()
        .filter(|p| !trigger_pub.contains_key(*p))
        .cloned()
        .collect();
    if remaining_pubs.is_empty() {
        return false;
    }
    let other_privs: Vec<String> = private_params
        .iter()
        .filter(|w| *w != aux_var)
        .cloned()
        .collect();
    let degen_unknowns: Vec<String> = remaining_pubs
        .iter()
        .chain(other_privs.iter())
        .cloned()
        .collect();
    let degen_rows = match eval_partial_linear_eqs(equations, trigger_pub, &degen_unknowns, prime) {
        Some(rows) if !rows.is_empty() => rows,
        _ => return false,
    };
    let pub_count = remaining_pubs.len();
    match solve_linear_fp_system(degen_unknowns.len(), &degen_rows, prime) {
        LinearFpResult::Unique { .. } => {}
        LinearFpResult::UnderDetermined {
            nullspace_basis, ..
        } => {
            // Every remaining public output must be invariant along every nullspace direction.
            if nullspace_basis
                .iter()
                .any(|bv| (0..pub_count).any(|idx| !bv[idx].is_zero()))
            {
                return false;
            }
        }
        LinearFpResult::Inconsistent { .. } => return false,
    }

    // Check two distinct generic non-degenerate values for every trigger public input.
    let gen_unknowns: Vec<String> = remaining_pubs
        .iter()
        .chain(private_params.iter())
        .cloned()
        .collect();
    for delta in [BigInt::from(1u32), BigInt::from(2u32)] {
        if delta >= *prime {
            continue;
        }
        let mut generic_pub = BTreeMap::new();
        for (k, v) in trigger_pub {
            generic_pub.insert(k.clone(), fp_add(v, &delta, prime));
        }
        let Some(gen_rows) = eval_partial_linear_eqs(equations, &generic_pub, &gen_unknowns, prime)
        else {
            return false;
        };
        if gen_rows.is_empty() {
            return false;
        }
        match solve_linear_fp_system(gen_unknowns.len(), &gen_rows, prime) {
            LinearFpResult::Unique { .. } => {}
            LinearFpResult::UnderDetermined {
                nullspace_basis, ..
            } => {
                if nullspace_basis
                    .iter()
                    .any(|bv| (0..pub_count).any(|idx| !bv[idx].is_zero()))
                {
                    return false;
                }
            }
            LinearFpResult::Inconsistent { .. } => return false,
        }
    }

    true
}
