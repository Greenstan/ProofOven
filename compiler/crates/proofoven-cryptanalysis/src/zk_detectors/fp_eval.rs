//! Concrete F_p AST evaluator, dual-witness verifier, and local assignment inlining.

use super::ast_utils::callee_name;
use super::circuit_exprs::is_constraint_expr;
use super::field_fp::{
    eval_const_bigint, fp_add, fp_inv, fp_mul, fp_neg, fp_norm, fp_pow, fp_sub,
    parse_bigint_literal,
};
use super::range_helpers::{eval_loop_trips, LoopTrips};
use num_bigint::{BigInt, Sign};
use num_traits::{One, Zero};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn is_opaque_predicate_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "merkle_verify"
            | "range_check"
            | "in_range"
            | "check_bound"
            | "verify_sig"
            | "verify_proof"
            | "nonneg"
            | "non_neg"
            | "assert"
            | "require"
            | "verify"
    ) || lower.contains("verify")
        || lower.contains("range")
        || lower.contains("check_bound")
}

/// Concretely evaluate an arithmetic/cryptographic expression over $\mathbb{F}_p$.
pub(super) fn eval_fp_expr(expr: &Expr, env: &BTreeMap<String, BigInt>, p: &BigInt) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(fp_norm(&BigInt::from(*n), p)),
        Expr::BigInt(s) => Some(fp_norm(&parse_bigint_literal(s)?, p)),
        Expr::Bool(b) => Some(BigInt::from(if *b { 1u32 } else { 0u32 })),
        Expr::Ident(v) => env.get(v).map(|val| fp_norm(val, p)),
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                env.get(&format!("{b}.{field}")).map(|val| fp_norm(val, p))
            } else {
                None
            }
        }
        Expr::Unary { op, expr } => {
            let v = eval_fp_expr(&expr.node, env, p)?;
            match op {
                UnaryOp::Neg => Some(fp_neg(&v, p)),
                UnaryOp::BitNot => {
                    if v <= BigInt::one() {
                        Some(fp_sub(&BigInt::one(), &v, p))
                    } else {
                        Some(fp_sub(&(p - BigInt::one()), &v, p))
                    }
                }
                UnaryOp::Not => Some(if v.is_zero() {
                    BigInt::one()
                } else {
                    BigInt::zero()
                }),
                UnaryOp::Inv => fp_inv(&v, p),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_fp_expr(&lhs.node, env, p)?;
            let r = eval_fp_expr(&rhs.node, env, p)?;
            match op {
                BinOp::Add => Some(fp_add(&l, &r, p)),
                BinOp::Sub => Some(fp_sub(&l, &r, p)),
                BinOp::Mul => Some(fp_mul(&l, &r, p)),
                BinOp::Div => Some(fp_mul(&l, &fp_inv(&r, p)?, p)),
                BinOp::Mod => {
                    if r.is_zero() {
                        None
                    } else {
                        Some(fp_norm(&(l % r), p))
                    }
                }
                BinOp::Pow => fp_pow(&l, &r, p),
                BinOp::Xor => Some(fp_norm(&(l ^ r), p)),
                BinOp::BitAnd => Some(fp_norm(&(l & r), p)),
                BinOp::BitOr => Some(fp_norm(&(l | r), p)),
                _ => None,
            }
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            if cname.is_empty() || is_opaque_predicate_name(&cname) {
                return None;
            }
            // Deterministic finite-field instantiation of pure hash/commitment functions
            let mut hasher = blake3::Hasher::new();
            hasher.update(b"ProofOven-ZK-Fp-Model:");
            hasher.update(cname.as_bytes());
            hasher.update(b":");
            for a in args {
                let v = eval_fp_expr(&a.value.node, env, p)?;
                let (_, bytes) = v.to_bytes_be();
                hasher.update(&(bytes.len() as u64).to_be_bytes());
                hasher.update(&bytes);
            }
            let digest = hasher.finalize();
            let val = BigInt::from_bytes_be(Sign::Plus, &digest.as_bytes()[..16]);
            Some(fp_norm(&val, p))
        }
        _ => None,
    }
}

/// Concretely evaluate a pure user-defined helper function body as a boolean constraint
/// over $\mathbb{F}_p$. Returns `Some(true)` if all asserts pass and return is truthy,
/// `Some(false)` if any assert fails or return evaluates to false, or `None` if unsupported.
fn eval_user_fn_constraint(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, BigInt>,
    p: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    depth: usize,
) -> Option<bool> {
    if depth == 0 {
        return None;
    }
    for s in stmts {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                let v = eval_fp_expr(&value.node, env, p)?;
                env.insert(var.clone(), v);
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                match eval_fp_constraint_with_fns(&cond.node, env, p, user_fns, depth - 1)? {
                    true => {}
                    false => return Some(false),
                }
            }
            Stmt::Return(Some(e)) => {
                return eval_fp_constraint_with_fns(&e.node, env, p, user_fns, depth - 1);
            }
            Stmt::Return(None) => return Some(true),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let taken = eval_fp_constraint_with_fns(&cond.node, env, p, user_fns, depth - 1)?;
                if taken {
                    if let Some(false) = eval_user_fn_constraint(then_branch, env, p, user_fns, depth - 1) {
                        return Some(false);
                    }
                } else if let Some(eb) = else_branch {
                    if let Some(false) = eval_user_fn_constraint(eb, env, p, user_fns, depth - 1) {
                        return Some(false);
                    }
                }
            }
            Stmt::For { iter, body, .. } => {
                let trips = eval_loop_trips(&s.node, &BTreeMap::new(), p);
                match trips {
                    LoopTrips::Zero => continue,
                    LoopTrips::AtLeastOne => {
                        // Execute body once when it's a constant non-empty range/list not depending on loop var
                        if let Expr::Range { start, end, inclusive } = &iter.node {
                            let s_val = eval_const_bigint(&start.node)?;
                            let e_val = eval_const_bigint(&end.node)?;
                            let count = if *inclusive { e_val - s_val + BigInt::one() } else { e_val - s_val };
                            if count == BigInt::one() {
                                if let Some(false) = eval_user_fn_constraint(body, env, p, user_fns, depth - 1) {
                                    return Some(false);
                                }
                                continue;
                            }
                        }
                        return None;
                    }
                    LoopTrips::Unknown => return None,
                }
            }
            Stmt::Expr(e) if is_constraint_expr(&e.node) => {
                if !eval_fp_constraint_with_fns(&e.node, env, p, user_fns, depth - 1)? {
                    return Some(false);
                }
            }
            _ => return None,
        }
    }
    Some(true)
}

/// Concretely evaluate a constraint expression over $\mathbb{F}_p$, optionally resolving
/// pure user-defined helper calls (`DS:EXT-GW5-160`).
pub(super) fn eval_fp_constraint_with_fns(
    expr: &Expr,
    env: &BTreeMap<String, BigInt>,
    p: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    depth: usize,
) -> Option<bool> {
    match expr {
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Eq => Some(eval_fp_expr(&lhs.node, env, p)? == eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Ne => Some(eval_fp_expr(&lhs.node, env, p)? != eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Lt => Some(eval_fp_expr(&lhs.node, env, p)? < eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Le => Some(eval_fp_expr(&lhs.node, env, p)? <= eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Gt => Some(eval_fp_expr(&lhs.node, env, p)? > eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Ge => Some(eval_fp_expr(&lhs.node, env, p)? >= eval_fp_expr(&rhs.node, env, p)?),
            BinOp::And => Some(
                eval_fp_constraint_with_fns(&lhs.node, env, p, user_fns, depth)?
                    && eval_fp_constraint_with_fns(&rhs.node, env, p, user_fns, depth)?,
            ),
            BinOp::Or => Some(
                eval_fp_constraint_with_fns(&lhs.node, env, p, user_fns, depth)?
                    || eval_fp_constraint_with_fns(&rhs.node, env, p, user_fns, depth)?,
            ),
            _ => None,
        },
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => Some(!eval_fp_constraint_with_fns(&expr.node, env, p, user_fns, depth)?),
        Expr::Bool(b) => Some(*b),
        Expr::Call { callee, args, .. } => {
            if depth == 0 {
                return None;
            }
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            let (params, body) = user_fns.get(&cname)?;
            if args.len() != params.len() {
                return None;
            }
            let mut fn_env = BTreeMap::new();
            for (param, arg) in params.iter().zip(args.iter()) {
                let val = eval_fp_expr(&arg.value.node, env, p)?;
                fn_env.insert(param.clone(), val);
            }
            eval_user_fn_constraint(body, &mut fn_env, p, user_fns, depth - 1)
        }
        _ => None,
    }
}

/// Concretely verify that `w1 != w2 (mod p)` and that BOTH `(pub_env, w1)` and `(pub_env, w2)`
/// satisfy EVERY constraint in `equations` over $\mathbb{F}_p$.
///
/// Fails closed (`false`) on any unevaluated / opaque `Expr::Call` constraint — never treats
/// an unverified predicate call as automatically satisfied (`DS:EXT-GW5-160`).
pub(super) fn verify_dual_witnesses(
    equations: &[Expr],
    private_params: &[String],
    pub_env: &BTreeMap<String, BigInt>,
    w1: &BTreeMap<String, BigInt>,
    w2: &BTreeMap<String, BigInt>,
    p: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> bool {
    let mut differing_vars = BTreeSet::new();
    for v in private_params {
        let v1 = w1.get(v).map(|x| fp_norm(x, p));
        let v2 = w2.get(v).map(|x| fp_norm(x, p));
        match (v1, v2) {
            (Some(a), Some(b)) => {
                if a != b {
                    differing_vars.insert(v.clone());
                }
            }
            _ => return false,
        }
    }
    if differing_vars.is_empty() {
        return false;
    }

    let mut env1 = pub_env.clone();
    for (k, v) in w1 {
        env1.insert(k.clone(), fp_norm(v, p));
    }
    let mut env2 = pub_env.clone();
    for (k, v) in w2 {
        env2.insert(k.clone(), fp_norm(v, p));
    }

    for eq in equations {
        match (
            eval_fp_constraint_with_fns(eq, &env1, p, user_fns, 8),
            eval_fp_constraint_with_fns(eq, &env2, p, user_fns, 8),
        ) {
            (Some(true), Some(true)) => {}
            _ => return false,
        }
    }

    true
}

pub(super) fn format_assignment(map: &BTreeMap<String, BigInt>, p: &BigInt) -> String {
    map.iter()
        .map(|(k, v)| format!("{k} = {}", fp_norm(v, p)))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn format_u64_assignment(map: &BTreeMap<String, u64>) -> String {
    map.iter()
        .map(|(k, v)| format!("{k} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}


pub(super) fn substitute_expr_locals(
    expr: &Expr,
    locals: &BTreeMap<String, Expr>,
    depth: usize,
) -> Expr {
    if depth == 0 || locals.is_empty() {
        return expr.clone();
    }
    match expr {
        Expr::Ident(name) => {
            if let Some(rep) = locals.get(name) {
                substitute_expr_locals(rep, locals, depth - 1)
            } else {
                expr.clone()
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(Spanned::new(
                substitute_expr_locals(&inner.node, locals, depth - 1),
                inner.span,
            )),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned::new(
                substitute_expr_locals(&lhs.node, locals, depth - 1),
                lhs.span,
            )),
            rhs: Box::new(Spanned::new(
                substitute_expr_locals(&rhs.node, locals, depth - 1),
                rhs.span,
            )),
        },
        Expr::Range {
            start,
            end,
            inclusive,
        } => Expr::Range {
            start: Box::new(Spanned::new(
                substitute_expr_locals(&start.node, locals, depth - 1),
                start.span,
            )),
            end: Box::new(Spanned::new(
                substitute_expr_locals(&end.node, locals, depth - 1),
                end.span,
            )),
            inclusive: *inclusive,
        },
        Expr::Call {
            callee,
            using,
            args,
        } => Expr::Call {
            callee: callee.clone(),
            using: using.clone(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: Spanned::new(
                        substitute_expr_locals(&a.value.node, locals, depth - 1),
                        a.value.span,
                    ),
                })
                .collect(),
        },
        _ => expr.clone(),
    }
}
