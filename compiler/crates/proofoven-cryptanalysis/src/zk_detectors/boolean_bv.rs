//! Tier 3 bit-vector translation helpers for boolean and bit-decomposition gadgets.

use super::field_fp::{eval_const_bigint, fp_norm, parse_bigint_literal};
use super::tier2_helpers::{extract_squared_var, is_zero_literal};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_solver::bv::{BvConstraint, BvExpr};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

/// Detect boolean constraint `b * (b - 1) == 0`, `(b - 1) * b == 0`, `b * (1 - b) == 0`,
/// `b * b == b`, `b^2 == b`, `b^2 - b == 0`, etc., returning the boolean variable name `b`.
pub(super) fn extract_boolean_constraint_var(eq: &Expr) -> Option<String> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    // Case 1: `b * b == b`, `b == b * b`, `b^2 == b`, `b == b^2`
    if let (Some(w), Expr::Ident(v)) = (extract_squared_var(&lhs.node), &rhs.node) {
        if w == *v {
            return Some(w);
        }
    }
    if let (Expr::Ident(v), Some(w)) = (&lhs.node, extract_squared_var(&rhs.node)) {
        if w == *v {
            return Some(w);
        }
    }

    // Case 2: `expr == 0` or `0 == expr`
    let zero_side = if is_zero_literal(&rhs.node) {
        Some(&lhs.node)
    } else if is_zero_literal(&lhs.node) {
        Some(&rhs.node)
    } else {
        None
    }?;

    match zero_side {
        // `b * (b - 1)`, `(b - 1) * b`, `b * (1 - b)`, `(1 - b) * b`
        Expr::Binary {
            op: BinOp::Mul,
            lhs: a,
            rhs: b,
        } => {
            if let Some(v) = match_var_times_var_minus_one(&a.node, &b.node)
                .or_else(|| match_var_times_var_minus_one(&b.node, &a.node))
            {
                return Some(v);
            }
            None
        }
        // `b*b - b`, `b^2 - b`, `b - b*b`, `b - b^2`
        Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } => {
            if let (Some(w), Expr::Ident(v)) = (extract_squared_var(&a.node), &b.node) {
                if w == *v {
                    return Some(w);
                }
            }
            if let (Expr::Ident(v), Some(w)) = (&a.node, extract_squared_var(&b.node)) {
                if w == *v {
                    return Some(w);
                }
            }
            None
        }
        _ => None,
    }
}

fn match_var_times_var_minus_one(var_expr: &Expr, factor_expr: &Expr) -> Option<String> {
    let Expr::Ident(v) = var_expr else {
        return None;
    };
    let Expr::Binary {
        op: BinOp::Sub,
        lhs,
        rhs,
    } = factor_expr
    else {
        return None;
    };
    match (&lhs.node, &rhs.node) {
        (Expr::Ident(a), Expr::Int(1)) if a == v => Some(v.clone()),
        (Expr::Int(1), Expr::Ident(a)) if a == v => Some(v.clone()),
        _ => None,
    }
}

pub(super) fn bv_var_name(name: &str, priv_set: &BTreeSet<&str>, copy_suffix: &str) -> String {
    if priv_set.contains(name) {
        format!("{name}__{copy_suffix}")
    } else {
        name.to_string()
    }
}

/// Translate a 1-bit boolean expression into `BvExpr` (width 1).
fn translate_expr_to_bv1(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
) -> Option<BvExpr> {
    match expr {
        Expr::Int(0) | Expr::Bool(false) => Some(BvExpr::Const(0, 1)),
        Expr::Int(1) | Expr::Bool(true) => Some(BvExpr::Const(1, 1)),
        Expr::Ident(name) => Some(BvExpr::Var(bv_var_name(name, priv_set, copy_suffix), 1)),
        Expr::Unary {
            op: UnaryOp::Not | UnaryOp::BitNot,
            expr,
        } => Some(BvExpr::Not(Box::new(translate_expr_to_bv1(
            &expr.node,
            priv_set,
            copy_suffix,
        )?))),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Xor => Some(BvExpr::Xor(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            BinOp::BitAnd | BinOp::Mul => Some(BvExpr::And(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            BinOp::BitOr => Some(BvExpr::Or(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            // `1 - b` on a boolean is `!b`
            BinOp::Sub if matches!(lhs.node, Expr::Int(1)) => Some(BvExpr::Not(Box::new(
                translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?,
            ))),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn translate_eq_to_bv1(
    eq: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
) -> Option<BvConstraint> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };
    let l = translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?;
    let r = translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?;
    Some(BvConstraint::Eq(l, r))
}

fn bv_zext_1_to_w(bit: BvExpr, width: u8) -> BvExpr {
    if width <= 1 {
        bit
    } else {
        BvExpr::Concat(Box::new(BvExpr::Const(0, width - 1)), Box::new(bit))
    }
}

fn bv_scale_const_u64(expr: BvExpr, coeff: u64, width: u8) -> BvExpr {
    if coeff == 0 {
        return BvExpr::Const(0, width);
    }
    if coeff == 1 {
        return expr;
    }
    let mut acc: Option<BvExpr> = None;
    for bit_idx in 0..width {
        if bit_idx < 64 && ((coeff >> bit_idx) & 1) == 1 {
            let term = if bit_idx == 0 {
                expr.clone()
            } else {
                BvExpr::ShlConst(Box::new(expr.clone()), bit_idx)
            };
            acc = Some(match acc {
                None => term,
                Some(prev) => BvExpr::Add(Box::new(prev), Box::new(term)),
            });
        }
    }
    acc.unwrap_or_else(|| BvExpr::Const(0, width))
}

/// Compute exact signed interval `[lo, hi]` and peak intermediate range for a boolean-witness
/// expression without any bit-vector truncation (`DEEP-SLV-04`).
/// Rejects public variables inside arithmetic so `pub` cannot wrap mod `p` invisibly.
fn compute_bool_expr_interval(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
) -> Option<(BigInt, BigInt, BigInt, BigInt)> {
    match expr {
        Expr::Int(n) => {
            let v = BigInt::from(*n);
            Some((v.clone(), v.clone(), v.clone(), v))
        }
        Expr::BigInt(s) => {
            let v = parse_bigint_literal(s)?;
            Some((v.clone(), v.clone(), v.clone(), v))
        }
        Expr::Bool(b) => {
            let v = BigInt::from(if *b { 1u32 } else { 0u32 });
            Some((v.clone(), v.clone(), v.clone(), v))
        }
        Expr::Ident(name) if priv_set.contains(name.as_str()) => {
            Some((BigInt::zero(), BigInt::one(), BigInt::zero(), BigInt::one()))
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let (lo, hi, plo, phi) = compute_bool_expr_interval(&inner.node, priv_set)?;
            let nlo = -hi;
            let nhi = -lo;
            Some((
                nlo.clone(),
                nhi.clone(),
                plo.clone().min(-phi.clone()).min(nlo),
                phi.max(-plo).max(nhi),
            ))
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => {
                let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
                let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
                let lo = &l0 + &r0;
                let hi = &l1 + &r1;
                Some((lo.clone(), hi.clone(), lp0.min(rp0).min(lo), lp1.max(rp1).max(hi)))
            }
            BinOp::Sub => {
                let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
                let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
                let lo = &l0 - &r1;
                let hi = &l1 - &r0;
                Some((lo.clone(), hi.clone(), lp0.min(rp0).min(lo), lp1.max(rp1).max(hi)))
            }
            BinOp::Mul => {
                if let Some(c) = eval_const_bigint(&lhs.node) {
                    if c.is_negative() {
                        return None;
                    }
                    let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
                    let lo = &c * &r0;
                    let hi = &c * &r1;
                    return Some((lo.clone(), hi.clone(), rp0.min(lo), rp1.max(hi)));
                }
                if let Some(c) = eval_const_bigint(&rhs.node) {
                    if c.is_negative() {
                        return None;
                    }
                    let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
                    let lo = &l0 * &c;
                    let hi = &l1 * &c;
                    return Some((lo.clone(), hi.clone(), lp0.min(lo), lp1.max(hi)));
                }
                // Product of two 1-bit boolean expressions stays in [0, 1].
                if translate_expr_to_bv1(&lhs.node, priv_set, "w1").is_some()
                    && translate_expr_to_bv1(&rhs.node, priv_set, "w1").is_some()
                {
                    return Some((BigInt::zero(), BigInt::one(), BigInt::zero(), BigInt::one()));
                }
                None
            }
            BinOp::Xor | BinOp::BitAnd | BinOp::BitOr => {
                if translate_expr_to_bv1(expr, priv_set, "w1").is_some() {
                    Some((BigInt::zero(), BigInt::one(), BigInt::zero(), BigInt::one()))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Minimum two's-complement bit-width `W` in `2..=64` strictly covering `[lo, hi]`.
fn signed_min_width(lo: &BigInt, hi: &BigInt) -> Option<u8> {
    for w in 2..=64u8 {
        let half = BigInt::one() << ((w - 1) as usize);
        if *lo >= -&half && *hi < half {
            return Some(w);
        }
    }
    None
}

/// Translate a multi-bit linear/bit-decomposition expression over 1-bit boolean private vars
/// into exact non-wrapping two's-complement `BvExpr` of width `width`.
fn translate_expr_to_bv_wide(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
    width: u8,
) -> Option<BvExpr> {
    let modulus = BigInt::one() << (width as usize);
    match expr {
        Expr::Int(n) => {
            let v = fp_norm(&BigInt::from(*n), &modulus).to_u64()?;
            Some(BvExpr::Const(v, width))
        }
        Expr::BigInt(s) => {
            let v = fp_norm(&parse_bigint_literal(s)?, &modulus).to_u64()?;
            Some(BvExpr::Const(v, width))
        }
        Expr::Bool(b) => Some(BvExpr::Const(if *b { 1 } else { 0 }, width)),
        Expr::Ident(name) if priv_set.contains(name.as_str()) => Some(bv_zext_1_to_w(
            BvExpr::Var(bv_var_name(name, priv_set, copy_suffix), 1),
            width,
        )),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(BvExpr::Sub(
            Box::new(BvExpr::Const(0, width)),
            Box::new(translate_expr_to_bv_wide(
                &inner.node,
                priv_set,
                copy_suffix,
                width,
            )?),
        )),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => Some(BvExpr::Add(
                Box::new(translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?),
                Box::new(translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?),
            )),
            BinOp::Sub => Some(BvExpr::Sub(
                Box::new(translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?),
                Box::new(translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?),
            )),
            BinOp::Mul => {
                if let Some(c) = eval_const_bigint(&lhs.node) {
                    let cu = c.to_u64()?;
                    let r = translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?;
                    return Some(bv_scale_const_u64(r, cu, width));
                }
                if let Some(c) = eval_const_bigint(&rhs.node) {
                    let cu = c.to_u64()?;
                    let l = translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?;
                    return Some(bv_scale_const_u64(l, cu, width));
                }
                let l1 = translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?;
                let r1 = translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?;
                Some(bv_zext_1_to_w(BvExpr::And(Box::new(l1), Box::new(r1)), width))
            }
            BinOp::Xor | BinOp::BitAnd | BinOp::BitOr => {
                let b1 = translate_expr_to_bv1(expr, priv_set, copy_suffix)?;
                Some(bv_zext_1_to_w(b1, width))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Evaluate a pure boolean-witness expression with exact signed `BigInt` arithmetic.
pub(super) fn eval_bool_expr_exact(expr: &Expr, env: &BTreeMap<String, u64>) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(BigInt::from(*n)),
        Expr::BigInt(s) => parse_bigint_literal(s),
        Expr::Bool(b) => Some(BigInt::from(if *b { 1u32 } else { 0u32 })),
        Expr::Ident(name) => env.get(name).map(|&v| BigInt::from(v)),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(-eval_bool_expr_exact(&inner.node, env)?),
        Expr::Unary {
            op: UnaryOp::Not | UnaryOp::BitNot,
            expr: inner,
        } => {
            let v = eval_bool_expr_exact(&inner.node, env)?;
            Some(if v.is_zero() { BigInt::one() } else { BigInt::zero() })
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_bool_expr_exact(&lhs.node, env)?;
            let r = eval_bool_expr_exact(&rhs.node, env)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Xor => Some(l ^ r),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Translate an equality constraint into non-wrapping two's-complement `BvConstraint`
/// pairs `(c1, c2)` only if the expression span is strictly `< prime` (`DEEP-SLV-04`).
pub(super) fn translate_eq_to_bv_wide_pair(
    eq: &Expr,
    priv_set: &BTreeSet<&str>,
    pub_set: &BTreeSet<&str>,
    prime: &BigInt,
) -> Option<(BvConstraint, BvConstraint, Option<(String, Expr)>)> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    // Case A: `pub_var == expr(priv_bools)` or `expr(priv_bools) == pub_var`.
    // In F_p, `expr(w1) == pub == expr(w2)` iff `expr(w1) == expr(w2)` in Z whenever
    // `max(expr) - min(expr) < prime`.
    let pub_side = match (&lhs.node, &rhs.node) {
        (Expr::Ident(p), expr) if pub_set.contains(p.as_str()) => Some((p.clone(), expr)),
        (expr, Expr::Ident(p)) if pub_set.contains(p.as_str()) => Some((p.clone(), expr)),
        _ => None,
    };
    if let Some((pub_name, bool_expr)) = pub_side {
        let (lo, hi, plo, phi) = compute_bool_expr_interval(bool_expr, priv_set)?;
        if &hi - &lo >= *prime {
            return None;
        }
        let width = signed_min_width(&plo, &phi)?;
        let e1 = translate_expr_to_bv_wide(bool_expr, priv_set, "w1", width)?;
        let e2 = translate_expr_to_bv_wide(bool_expr, priv_set, "w2", width)?;
        let pv = BvExpr::Var(pub_name.clone(), width);
        return Some((
            BvConstraint::Eq(e1, pv.clone()),
            BvConstraint::Eq(e2, pv),
            Some((pub_name, bool_expr.clone())),
        ));
    }

    // Case B: `expr1(priv_bools) == expr2(priv_bools)`.
    let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
    let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
    let diff_lo = &l0 - &r1;
    let diff_hi = &l1 - &r0;
    if &diff_hi - &diff_lo >= *prime {
        return None;
    }
    let width = signed_min_width(&lp0.min(rp0), &lp1.max(rp1))?;
    let l1e = translate_expr_to_bv_wide(&lhs.node, priv_set, "w1", width)?;
    let r1e = translate_expr_to_bv_wide(&rhs.node, priv_set, "w1", width)?;
    let l2e = translate_expr_to_bv_wide(&lhs.node, priv_set, "w2", width)?;
    let r2e = translate_expr_to_bv_wide(&rhs.node, priv_set, "w2", width)?;
    Some((BvConstraint::Eq(l1e, r1e), BvConstraint::Eq(l2e, r2e), None))
}
