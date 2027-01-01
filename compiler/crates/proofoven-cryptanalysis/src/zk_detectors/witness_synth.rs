//! Concrete F_p dual-witness synthesis, constant boolean folding, and tautology detection.

use super::ast_utils::{canonical_expr_key, collect_expr_refs};
use super::field_fp::{eval_const_bigint, fp_add, fp_mul, fp_neg, fp_norm, parse_bigint_literal};
use super::fp_eval::{eval_fp_expr, verify_dual_witnesses};
use super::linear_fp::{parse_linear_fp_equation, solve_linear_fp_system, LinearForm};
use super::LinearFpResult;
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};
use proofoven_solver::qf_ff::FpPoly;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn synthesize_concrete_pub_and_witness(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    base_pub: Option<&BTreeMap<String, BigInt>>,
    base_priv: Option<&BTreeMap<String, BigInt>>,
    vary_witness: &str,
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> Option<(
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
)> {
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let mut pub_env: BTreeMap<String, BigInt> = BTreeMap::new();
    for p in public_params {
        let v = base_pub
            .and_then(|m| m.get(p))
            .cloned()
            .unwrap_or_else(BigInt::one);
        pub_env.insert(p.clone(), fp_norm(&v, prime));
    }

    let mut w1: BTreeMap<String, BigInt> = BTreeMap::new();
    let mut w2: BTreeMap<String, BigInt> = BTreeMap::new();
    for w in private_params {
        if w == vary_witness {
            w1.insert(w.clone(), BigInt::zero());
            w2.insert(w.clone(), BigInt::one());
        } else {
            let v = base_priv
                .and_then(|m| m.get(w))
                .cloned()
                .unwrap_or_else(BigInt::one);
            let vn = fp_norm(&v, prime);
            w1.insert(w.clone(), vn.clone());
            w2.insert(w.clone(), vn);
        }
    }

    // Solve public output equalities of the form `pub_var == expr(priv, other_pub)`
    for _ in 0..4 {
        let mut combined = pub_env.clone();
        for (k, v) in &w1 {
            combined.insert(k.clone(), v.clone());
        }
        let mut changed = false;
        for eq in equations {
            if let Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } = eq
            {
                if let Expr::Ident(pvar) = &lhs.node {
                    if pub_set.contains(pvar.as_str()) {
                        let mut rhs_refs = BTreeSet::new();
                        collect_expr_refs(&rhs.node, &mut rhs_refs);
                        if !rhs_refs.contains(pvar) {
                            if let Some(val) = eval_fp_expr(&rhs.node, &combined, prime) {
                                if pub_env.get(pvar) != Some(&val) {
                                    pub_env.insert(pvar.clone(), val);
                                    changed = true;
                                }
                            }
                        }
                    }
                } else if let Expr::Ident(pvar) = &rhs.node {
                    if pub_set.contains(pvar.as_str()) {
                        let mut lhs_refs = BTreeSet::new();
                        collect_expr_refs(&lhs.node, &mut lhs_refs);
                        if !lhs_refs.contains(pvar) {
                            if let Some(val) = eval_fp_expr(&lhs.node, &combined, prime) {
                                if pub_env.get(pvar) != Some(&val) {
                                    pub_env.insert(pvar.clone(), val);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    if verify_dual_witnesses(equations, private_params, &pub_env, &w1, &w2, prime, user_fns) {
        Some((pub_env, w1, w2))
    } else {
        None
    }
}

/// Solve linear equations for remaining private witnesses given fixed `pub_env` and fixed private assignments.
pub(super) fn fill_other_private_witnesses(
    private_params: &[String],
    linear_forms: &[LinearForm],
    pub_env: &BTreeMap<String, BigInt>,
    fixed_priv: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> BTreeMap<String, BigInt> {
    let mut out = fixed_priv.clone();
    let free_priv: Vec<String> = private_params
        .iter()
        .filter(|w| !fixed_priv.contains_key(w.as_str()))
        .cloned()
        .collect();
    if free_priv.is_empty() {
        return out;
    }

    let free_idx: BTreeMap<&str, usize> = free_priv
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
    for form in linear_forms {
        let mut row = Vec::new();
        let mut known_sum = form.constant.clone();
        for (v, c) in &form.coeffs {
            if let Some(&idx) = free_idx.get(v.as_str()) {
                row.push((idx, c.clone()));
            } else if let Some(val) = fixed_priv.get(v).or_else(|| pub_env.get(v)) {
                known_sum = fp_add(&known_sum, &fp_mul(c, val, prime), prime);
            }
        }
        if !row.is_empty() {
            rows.push((row, fp_neg(&known_sum, prime)));
        }
    }

    match solve_linear_fp_system(free_priv.len(), &rows, prime) {
        LinearFpResult::Unique { solution, .. } => {
            for (w, val) in free_priv.iter().zip(solution) {
                out.insert(w.clone(), val);
            }
        }
        LinearFpResult::UnderDetermined { particular, .. } => {
            for (w, val) in free_priv.iter().zip(particular) {
                out.insert(w.clone(), val);
            }
        }
        LinearFpResult::Inconsistent { .. } => {
            for w in &free_priv {
                out.insert(w.clone(), BigInt::zero());
            }
        }
    }

    out
}

/// Convert a polynomial expression over F_p into canonical multivariate `FpPoly` form.
/// Guards against exponential expansion on huge degrees/term counts.
fn expr_to_fp_poly(expr: &Expr, prime: &BigInt) -> Option<FpPoly> {
    if *prime < BigInt::from(2u32) {
        return None;
    }
    match expr {
        Expr::Int(n) => Some(FpPoly::constant(BigInt::from(*n), prime.clone())),
        Expr::BigInt(s) => Some(FpPoly::constant(parse_bigint_literal(s)?, prime.clone())),
        Expr::Ident(name) => Some(FpPoly::var(name.clone(), prime.clone())),
        Expr::Field { base, field } => match &base.node {
            Expr::Ident(b) => Some(FpPoly::var(format!("{b}.{field}"), prime.clone())),
            _ => None,
        },
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(expr_to_fp_poly(&inner.node, prime)?.neg()),
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_fp_poly(&lhs.node, prime)?;
            let r = expr_to_fp_poly(&rhs.node, prime)?;
            match op {
                BinOp::Add => Some(l.add(&r)),
                BinOp::Sub => Some(l.sub(&r)),
                BinOp::Mul => {
                    if l.terms.len().saturating_mul(r.terms.len()) > 4096 {
                        return None;
                    }
                    Some(l.mul(&r))
                }
                BinOp::Pow => {
                    let e = eval_const_bigint(&rhs.node)?.to_u32()?;
                    if e > 64 || (l.terms.len() > 1 && e > 16) {
                        return None;
                    }
                    Some(l.pow(e))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Evaluate a boolean condition to a constant truth value when identically true/false
/// over F_p (e.g. `true`, `false`, `1 == 1`, `x == x`, `x*(x+1) == x*x+x`).
pub(super) fn eval_const_bool(expr: &Expr, prime: &BigInt) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(!eval_const_bool(&inner.node, prime)?),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => match (
            eval_const_bool(&lhs.node, prime),
            eval_const_bool(&rhs.node, prime),
        ) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => match (
            eval_const_bool(&lhs.node, prime),
            eval_const_bool(&rhs.node, prime),
        ) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node) {
                return Some(true);
            }
            if let (Some(lb), Some(rb)) = (
                eval_const_bool(&lhs.node, prime),
                eval_const_bool(&rhs.node, prime),
            ) {
                return Some(lb == rb);
            }
            if let (Some(lp), Some(rp)) = (
                expr_to_fp_poly(&lhs.node, prime),
                expr_to_fp_poly(&rhs.node, prime),
            ) {
                let diff = lp.sub(&rp);
                if diff.is_zero() {
                    return Some(true);
                }
                if diff.is_nonzero_constant() {
                    return Some(false);
                }
            }
            if let (Some(l), Some(r)) = (
                eval_const_bigint(&lhs.node),
                eval_const_bigint(&rhs.node),
            ) {
                return Some(fp_norm(&l, prime) == fp_norm(&r, prime));
            }
            None
        }
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } => {
            let eq = Expr::Binary {
                op: BinOp::Eq,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            };
            Some(!eval_const_bool(&eq, prime)?)
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
        {
            match (eval_const_bigint(&lhs.node), eval_const_bigint(&rhs.node)) {
                (Some(l), Some(r)) => Some(match op {
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => unreachable!(),
                }),
                _ => {
                    if matches!(op, BinOp::Le | BinOp::Ge)
                        && canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node)
                    {
                        return Some(true);
                    }
                    if matches!(op, BinOp::Lt | BinOp::Gt)
                        && canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node)
                    {
                        return Some(false);
                    }
                    None
                }
            }
        }
        _ => None,
    }
}

/// Return true if `expr` is an identically satisfied tautology or vacuous F_p bound
/// (e.g. `salt == salt`, `0 == 0`, `x + 1 == 1 + x`, `x*(x+1) == x*x+x`, `true`, `w >= 0`, `w < p`).
pub(super) fn is_tautology_constraint(expr: &Expr, prime: &BigInt) -> bool {
    match expr {
        Expr::Bool(true) => true,
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => is_tautology_constraint(&lhs.node, prime) && is_tautology_constraint(&rhs.node, prime),
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => is_tautology_constraint(&lhs.node, prime) || is_tautology_constraint(&rhs.node, prime),
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node) {
                return true;
            }
            if let Some(lf) = parse_linear_fp_equation(expr, prime) {
                if lf.coeffs.is_empty() && lf.constant.is_zero() {
                    return true;
                }
            }
            if let (Some(lp), Some(rp)) = (
                expr_to_fp_poly(&lhs.node, prime),
                expr_to_fp_poly(&rhs.node, prime),
            ) {
                return lp.sub(&rp).is_zero();
            }
            false
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
        {
            if matches!(op, BinOp::Le | BinOp::Ge)
                && canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node)
            {
                return true;
            }
            // Vacuous F_p lower/upper bounds (`w >= 0`, `0 <= w`, `w < p`, `w <= p - 1`).
            match (op, eval_const_bigint(&lhs.node), eval_const_bigint(&rhs.node)) {
                (BinOp::Ge, None, Some(c)) if c <= BigInt::zero() => true,
                (BinOp::Le, Some(c), None) if c <= BigInt::zero() => true,
                (BinOp::Lt, None, Some(c)) if c >= *prime => true,
                (BinOp::Gt, Some(c), None) if c >= *prime => true,
                (BinOp::Le, None, Some(c)) if c >= prime - BigInt::one() => true,
                (BinOp::Ge, Some(c), None) if c >= prime - BigInt::one() => true,
                (BinOp::Lt, Some(l), Some(r)) => l < r,
                (BinOp::Le, Some(l), Some(r)) => l <= r,
                (BinOp::Gt, Some(l), Some(r)) => l > r,
                (BinOp::Ge, Some(l), Some(r)) => l >= r,
                _ => false,
            }
        }
        _ => false,
    }
}
