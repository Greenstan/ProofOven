//! Tier 2 helpers for input-dependent rank drops and quadratic multi-root synthesis.

use super::ast_utils::collect_expr_refs;
use super::field_fp::{fp_inv, fp_mul, fp_neg, fp_norm, fp_sqrt, parse_bigint_literal};
use super::fp_eval::{eval_fp_expr, verify_dual_witnesses};
use super::linear_fp::{parse_linear_fp_expr, LinearForm};
use super::witness_synth::fill_other_private_witnesses;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn is_zero_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0) => true,
        Expr::BigInt(s) => parse_bigint_literal(s).is_some_and(|v| v.is_zero()),
        _ => false,
    }
}

pub(super) fn flatten_mul_factors<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::Mul,
        lhs,
        rhs,
    } = expr
    {
        flatten_mul_factors(&lhs.node, out);
        flatten_mul_factors(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

/// Solve a non-constant linear form `sum c_i * v_i + const == 0 (mod p)` over `vars`
/// to obtain a concrete assignment making the form evaluate to `0 (mod p)`.
pub(super) fn solve_single_linear_form_zero(
    form: &LinearForm,
    p: &BigInt,
) -> Option<BTreeMap<String, BigInt>> {
    if form.coeffs.is_empty() {
        return None;
    }
    let mut env = BTreeMap::new();
    let mut iter = form.coeffs.iter();
    let (first_var, first_coeff) = iter.next()?;
    let inv = fp_inv(first_coeff, p)?;
    // Set remaining variables in this factor to 0, solve `first_coeff * first_var + constant == 0`
    for (other_var, _) in iter {
        env.insert(other_var.clone(), BigInt::zero());
    }
    let val = fp_mul(&fp_neg(&form.constant, p), &inv, p);
    env.insert(first_var.clone(), val);
    Some(env)
}

/// Recognize `w * w` or `w^2` (or `(-w) * (-w)`), returning `w`.
pub(super) fn extract_squared_var(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => match (&lhs.node, &rhs.node) {
            (Expr::Ident(a), Expr::Ident(b)) if a == b => Some(a.clone()),
            (
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: a,
                },
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: b,
                },
            ) => match (&a.node, &b.node) {
                (Expr::Ident(na), Expr::Ident(nb)) if na == nb => Some(na.clone()),
                _ => None,
            },
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let exp_is_two = matches!(rhs.node, Expr::Int(2))
                || matches!(&rhs.node, Expr::BigInt(s) if parse_bigint_literal(s) == Some(BigInt::from(2u32)));
            if exp_is_two {
                if let Expr::Ident(w) = &lhs.node {
                    return Some(w.clone());
                }
            }
            None
        }
        _ => None,
    }
}

/// Extract `(w, rhs_expr)` from `w^2 == rhs`, `w*w == rhs`, `w^2 - rhs == 0`, etc.,
/// ensuring `w` is a private witness and `rhs_expr` does not reference `w`.
pub(super) fn extract_quadratic_witness_eq<'a>(
    eq: &'a Expr,
    priv_set: &BTreeSet<&str>,
) -> Option<(String, &'a Expr)> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    let check = |w: String, other: &'a Expr| -> Option<(String, &'a Expr)> {
        if !priv_set.contains(w.as_str()) {
            return None;
        }
        let mut refs = BTreeSet::new();
        collect_expr_refs(other, &mut refs);
        if refs.contains(&w) {
            return None;
        }
        Some((w, other))
    };

    if let Some(w) = extract_squared_var(&lhs.node) {
        return check(w, &rhs.node);
    }
    if let Some(w) = extract_squared_var(&rhs.node) {
        return check(w, &lhs.node);
    }
    if is_zero_literal(&rhs.node) {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } = &lhs.node
        {
            if let Some(w) = extract_squared_var(&a.node) {
                return check(w, &b.node);
            }
            if let Some(w) = extract_squared_var(&b.node) {
                return check(w, &a.node);
            }
        }
    }
    if is_zero_literal(&lhs.node) {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } = &rhs.node
        {
            if let Some(w) = extract_squared_var(&a.node) {
                return check(w, &b.node);
            }
            if let Some(w) = extract_squared_var(&b.node) {
                return check(w, &a.node);
            }
        }
    }

    None
}


pub(super) fn synthesize_quadratic_dual_witness(
    w: &str,
    rhs_expr: &Expr,
    public_params: &[String],
    private_params: &[String],
    linear_forms: &[LinearForm],
    equations: &[Expr],
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> Option<(
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BigInt,
)> {
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let half_lo: BigInt = (prime - BigInt::one()) / BigInt::from(2u32);
    let mut trial_roots = vec![BigInt::from(2u32)];
    if half_lo > BigInt::from(2u32) {
        trial_roots.push(half_lo);
    }

    let rhs_lf_opt = parse_linear_fp_expr(rhs_expr, prime);
    let can_pick_root = rhs_lf_opt.as_ref().is_some_and(|lf| !lf.is_constant());
    if !can_pick_root {
        trial_roots.truncate(1);
    }

    for seed in trial_roots {
        let mut pub_env: BTreeMap<String, BigInt> = public_params
            .iter()
            .map(|p| (p.clone(), BigInt::one()))
            .collect();

        let mut w1_val = seed;
        let mut w2_val = fp_neg(&w1_val, prime);
        let mut sq_val = fp_mul(&w1_val, &w1_val, prime);
        let mut extra_fixed_priv: BTreeMap<String, BigInt> = BTreeMap::new();

        if let Some(rhs_lf) = &rhs_lf_opt {
            if rhs_lf.is_constant() {
                // rhs is a constant `c`; compute exact sqrt mod p via Tonelli-Shanks
                let root = fp_sqrt(&rhs_lf.constant, prime)?;
                let neg_root = fp_neg(&root, prime);
                if root == neg_root {
                    return None;
                }
                w1_val = root;
                w2_val = neg_root;
                sq_val = fp_norm(&rhs_lf.constant, prime);
            } else if rhs_lf.coeffs.keys().all(|k| pub_set.contains(k.as_str())) {
                // Solve `rhs_lf - sq_val == 0 (mod p)` for public input(s)
                let shifted = rhs_lf.sub(&LinearForm::constant(sq_val.clone(), prime), prime);
                let Some(solved_pub) = solve_single_linear_form_zero(&shifted, prime) else {
                    continue;
                };
                for (k, v) in solved_pub {
                    pub_env.insert(k, v);
                }
            } else {
                // Solve `rhs_lf - sq_val == 0 (mod p)` over other vars
                let shifted = rhs_lf.sub(&LinearForm::constant(sq_val.clone(), prime), prime);
                let Some(solved) = solve_single_linear_form_zero(&shifted, prime) else {
                    continue;
                };
                for (k, v) in solved {
                    if pub_set.contains(k.as_str()) {
                        pub_env.insert(k, v);
                    } else if k != w {
                        extra_fixed_priv.insert(k, v);
                    }
                }
            }
        } else {
            // General RHS expression: evaluate at default public/other-priv point and take sqrt mod p
            let mut trial_env = pub_env.clone();
            for p in private_params {
                if p != w {
                    trial_env.insert(p.clone(), BigInt::one());
                }
            }
            let val = eval_fp_expr(rhs_expr, &trial_env, prime)?;
            let root = fp_sqrt(&val, prime)?;
            let neg_root = fp_neg(&root, prime);
            if root == neg_root {
                return None;
            }
            w1_val = root;
            w2_val = neg_root;
            sq_val = val;
        }

        if w1_val == w2_val || fp_mul(&w1_val, &w1_val, prime) != fp_mul(&w2_val, &w2_val, prime) {
            continue;
        }

        let mut fixed1 = extra_fixed_priv.clone();
        fixed1.insert(w.to_string(), w1_val);
        let w1 =
            fill_other_private_witnesses(private_params, linear_forms, &pub_env, &fixed1, prime);

        let mut fixed2 = extra_fixed_priv;
        fixed2.insert(w.to_string(), w2_val);
        let w2 =
            fill_other_private_witnesses(private_params, linear_forms, &pub_env, &fixed2, prime);

        if verify_dual_witnesses(equations, private_params, &pub_env, &w1, &w2, prime, user_fns) {
            return Some((pub_env, w1, w2, sq_val));
        }
    }
    None
}
