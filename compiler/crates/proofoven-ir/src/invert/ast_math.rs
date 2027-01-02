//! AST inspection/rewriting, BigInt modular arithmetic, and GF(2^m) helpers.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use super::types::{Deriver, Shape};

pub(super) fn display_from_internal(name: &str) -> String {
    crate::names::display_from_any_internal(name)
}

pub(super) fn callee_ident(callee: &Spanned<Expr>) -> Option<String> {
    match &callee.node {
        Expr::Ident(n) => Some(n.clone()),
        _ => None,
    }
}

pub(super) fn is_probabilistic_builtin(name: &str) -> bool {
    matches!(
        name,
        "uniform"
            | "bernoulli"
            | "cbd"
            | "discrete_gauss"
            | "laplace"
            | "sample"
            | "choose"
            | "random_bytes"
            | "rand_int"
            | "rand_bits"
    )
}

pub(super) fn extract_output(body: &[Spanned<Stmt>]) -> Option<(Vec<Spanned<Stmt>>, Spanned<Expr>, Span)> {
    let (last, rest) = body.split_last()?;
    match &last.node {
        Stmt::Return(Some(e)) => Some((rest.to_vec(), e.clone(), last.span)),
        Stmt::Expr(e) => Some((rest.to_vec(), e.clone(), last.span)),
        _ => None,
    }
}

pub(super) fn sp<T>(node: T) -> Spanned<T> {
    Spanned::new(node, Span::default())
}

pub(super) fn sp_stmt(node: Stmt) -> Spanned<Stmt> {
    Spanned::new(node, Span::default())
}

pub(super) fn set_of(s: &str) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    set.insert(s.to_string());
    set
}

pub(super) fn collect_pattern_names(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(n) => {
            if n != "_" {
                out.insert(n.clone());
            }
        }
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_stmt_ident_refs(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_ident_refs(&value.node, out),
        Stmt::Sample { dist, .. } => collect_ident_refs(&dist.node, out),
        Stmt::For { iter, body, .. } => {
            collect_ident_refs(&iter.node, out);
            for s in body {
                collect_stmt_ident_refs(&s.node, out);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_ident_refs(&cond.node, out);
            for s in then_branch {
                collect_stmt_ident_refs(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_ident_refs(&s.node, out);
                }
            }
        }
        Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
            collect_ident_refs(&cond.node, out);
        }
        Stmt::Return(Some(e)) | Stmt::Expr(e) => collect_ident_refs(&e.node, out),
        _ => {}
    }
}

pub(super) fn collect_ident_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            out.insert(n.clone());
        }
        Expr::Unary { expr: e, .. } => collect_ident_refs(&e.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_ident_refs(&lhs.node, out);
            collect_ident_refs(&rhs.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_ident_refs(&callee.node, out);
            for a in args {
                collect_ident_refs(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_ident_refs(&base.node, out),
        Expr::Index { base, index } => {
            collect_ident_refs(&base.node, out);
            collect_ident_refs(&index.node, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_ident_refs(&base.node, out);
            if let Some(s) = start {
                collect_ident_refs(&s.node, out);
            }
            if let Some(e) = end {
                collect_ident_refs(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_ident_refs(&start.node, out);
            collect_ident_refs(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_ident_refs(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_ident_refs(&k.node, out);
                collect_ident_refs(&v.node, out);
            }
        }
        Expr::ListComp { elem, var, iter, filter } => {
            let mut bound = BTreeSet::new();
            collect_pattern_names(var, &mut bound);
            let mut inner = BTreeSet::new();
            collect_ident_refs(&elem.node, &mut inner);
            for n in inner {
                if !bound.contains(&n) {
                    out.insert(n);
                }
            }
            collect_ident_refs(&iter.node, out);
            if let Some(f) = filter {
                let mut fin = BTreeSet::new();
                collect_ident_refs(&f.node, &mut fin);
                for n in fin {
                    if !bound.contains(&n) {
                        out.insert(n);
                    }
                }
            }
        }
        Expr::SetComp { elem, var, iter, filter } => {
            let mut bound = BTreeSet::new();
            collect_pattern_names(var, &mut bound);
            let mut inner = BTreeSet::new();
            collect_ident_refs(&elem.node, &mut inner);
            for n in inner {
                if !bound.contains(&n) {
                    out.insert(n);
                }
            }
            collect_ident_refs(&iter.node, out);
            if let Some(f) = filter {
                let mut fin = BTreeSet::new();
                collect_ident_refs(&f.node, &mut fin);
                for n in fin {
                    if !bound.contains(&n) {
                        out.insert(n);
                    }
                }
            }
        }
        Expr::Card(e) => collect_ident_refs(&e.node, out),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_ident_refs(&cond.node, out);
            collect_ident_refs(&then_expr.node, out);
            collect_ident_refs(&else_expr.node, out);
        }
        _ => {}
    }
}

pub(super) fn map_expr(
    expr: &Spanned<Expr>,
    f: &mut dyn FnMut(&Spanned<Expr>) -> Spanned<Expr>,
) -> Spanned<Expr> {
    let mapped_node = match &expr.node {
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(map_expr(inner, f)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(map_expr(lhs, f)),
            rhs: Box::new(map_expr(rhs, f)),
        },
        Expr::Call { callee, using, args } => Expr::Call {
            callee: Box::new(map_expr(callee, f)),
            using: using
                .iter()
                .map(|(k, v)| (k.clone(), map_expr(v, f)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: map_expr(&a.value, f),
                })
                .collect(),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(map_expr(base, f)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(map_expr(base, f)),
            index: Box::new(map_expr(index, f)),
        },
        Expr::Slice { base, start, end, inclusive } => Expr::Slice {
            base: Box::new(map_expr(base, f)),
            start: start.as_ref().map(|e| Box::new(map_expr(e, f))),
            end: end.as_ref().map(|e| Box::new(map_expr(e, f))),
            inclusive: *inclusive,
        },
        Expr::Range { start, end, inclusive } => Expr::Range {
            start: Box::new(map_expr(start, f)),
            end: Box::new(map_expr(end, f)),
            inclusive: *inclusive,
        },
        Expr::Tuple(xs) => Expr::Tuple(xs.iter().map(|e| map_expr(e, f)).collect()),
        Expr::List(xs) => Expr::List(xs.iter().map(|e| map_expr(e, f)).collect()),
        Expr::Set(xs) => Expr::Set(xs.iter().map(|e| map_expr(e, f)).collect()),
        Expr::Card(e) => Expr::Card(Box::new(map_expr(e, f))),
        other => other.clone(),
    };
    let res = Spanned::new(mapped_node, expr.span);
    f(&res)
}

pub(super) fn iter_is_range(iter: &Spanned<Expr>) -> bool {
    matches!(iter.node, Expr::Range { .. })
}

pub(super) fn const_range(iter: &Spanned<Expr>, d: &Deriver<'_>) -> Option<(i128, i128, bool)> {
    if let Expr::Range { start, end, inclusive } = &iter.node {
        let s = d.eval_const_i128(start)?;
        let e = d.eval_const_i128(end)?;
        Some((s, e, *inclusive))
    } else {
        None
    }
}

pub(super) fn eval_coord_expr(expr: &Spanned<Expr>, env: &BTreeMap<String, i128>) -> Option<i128> {
    match &expr.node {
        Expr::Int(n) => Some(*n),
        Expr::Ident(n) => env.get(n).copied(),
        Expr::Unary { op: UnaryOp::Neg, expr: e } => eval_coord_expr(e, env).map(|v| -v),
        Expr::Binary { op, lhs, rhs } => {
            let a = eval_coord_expr(lhs, env)?;
            let b = eval_coord_expr(rhs, env)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Div if b != 0 => Some(a.div_euclid(b)),
                BinOp::Mod if b != 0 => Some(a.rem_euclid(b)),
                BinOp::Pow if (0..=12).contains(&b) => a.checked_pow(b as u32),
                BinOp::Xor => Some(a ^ b),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn expr_has_index_leaf(expr: &Spanned<Expr>, base: &str, index: &str) -> bool {
    match &expr.node {
        Expr::Index { base: b, index: i } => {
            if matches!(&b.node, Expr::Ident(n) if n == base)
                && matches!(&i.node, Expr::Ident(n) if n == index)
            {
                return true;
            }
            expr_has_index_leaf(b, base, index) || expr_has_index_leaf(i, base, index)
        }
        Expr::Unary { expr: e, .. } => expr_has_index_leaf(e, base, index),
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_index_leaf(lhs, base, index) || expr_has_index_leaf(rhs, base, index)
        }
        Expr::Call { callee, args, .. } => {
            expr_has_index_leaf(callee, base, index)
                || args
                    .iter()
                    .any(|a| expr_has_index_leaf(&a.value, base, index))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_has_index_leaf(x, base, index))
        }
        _ => false,
    }
}

pub(super) fn expr_has_bare_var(expr: &Spanned<Expr>, var: &str) -> bool {
    match &expr.node {
        Expr::Ident(n) => n == var,
        Expr::Index { base, index } => {
            if matches!(&base.node, Expr::Ident(n) if n == var) {
                expr_has_bare_var(index, var)
            } else {
                expr_has_bare_var(base, var) || expr_has_bare_var(index, var)
            }
        }
        Expr::Unary { expr: e, .. } => expr_has_bare_var(e, var),
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_bare_var(lhs, var) || expr_has_bare_var(rhs, var)
        }
        Expr::Call { callee, args, .. } => {
            expr_has_bare_var(callee, var)
                || args.iter().any(|a| expr_has_bare_var(&a.value, var))
        }
        Expr::Card(e) => expr_has_bare_var(e, var),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_has_bare_var(x, var))
        }
        _ => false,
    }
}

pub(super) fn shape_dims(shape: &Shape) -> Option<Vec<usize>> {
    match shape {
        Shape::List(inner, Some(n)) => {
            let mut out = vec![*n];
            let mut cur = inner.as_ref();
            while let Shape::List(inner2, Some(n2)) = cur {
                out.push(*n2);
                cur = inner2.as_ref();
            }
            out.reverse();
            Some(out)
        }
        _ => None,
    }
}

// --------------------------- bigint / GF helpers ---------------------------

pub(super) fn mod_inv_big(a: &BigInt, m: &BigInt) -> BigInt {
    let (g, x, _) = egcd_big(&a.mod_floor(m), m);
    debug_assert!(g.is_one());
    x.mod_floor(m)
}

fn egcd_big(a: &BigInt, b: &BigInt) -> (BigInt, BigInt, BigInt) {
    let (mut old_r, mut r) = (a.clone(), b.clone());
    let (mut old_s, mut s) = (BigInt::one(), BigInt::zero());
    let (mut old_t, mut t) = (BigInt::zero(), BigInt::one());
    while !r.is_zero() {
        let q = &old_r / &r;
        let nr = &old_r - &q * &r;
        old_r = std::mem::replace(&mut r, nr);
        let ns = &old_s - &q * &s;
        old_s = std::mem::replace(&mut s, ns);
        let nt = &old_t - &q * &t;
        old_t = std::mem::replace(&mut t, nt);
    }
    (old_r, old_s, old_t)
}

pub(super) fn euler_phi_and_squarefree(n: &BigInt) -> Option<(BigInt, bool)> {
    if *n <= BigInt::zero() {
        return None;
    }
    let n_u64: u64 = n.to_u64()?;
    if n_u64 > 1_000_000_000 {
        return None;
    }
    let mut result = BigInt::from(n_u64);
    let mut squarefree = true;
    let mut temp = n_u64;
    let mut p = 2u64;
    while p * p <= temp {
        if temp % p == 0 {
            let mut mult = 0u32;
            while temp % p == 0 {
                temp /= p;
                mult += 1;
            }
            if mult >= 2 {
                squarefree = false;
            }
            result = result / BigInt::from(p) * BigInt::from(p - 1);
        }
        p += 1;
        if p > 100_000 {
            return None;
        }
    }
    if temp > 1 {
        result = result / BigInt::from(temp) * BigInt::from(temp - 1);
    }
    Some((result, squarefree))
}

#[allow(dead_code)]
pub(super) fn euler_phi(n: &BigInt) -> Option<BigInt> {
    euler_phi_and_squarefree(n).map(|(phi, _)| phi)
}

fn gf_poly_mul_mod_u128(mut a: u128, mut b: u128, m: u128) -> u128 {
    let n = if m == 0 { 0 } else { 127 - m.leading_zeros() };
    let top = 1u128 << n;
    let mut res = 0u128;
    while b != 0 {
        if b & 1 != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a & top != 0 {
            a ^= m;
        }
    }
    res
}

pub(super) fn gf_inv_const(a: u128, deg: u32, low: u64) -> u128 {
    if a == 0 || deg == 0 || deg > 64 {
        return 0;
    }
    let mask: u128 = if deg >= 64 {
        u64::MAX as u128
    } else {
        (1u128 << deg) - 1
    };
    let m = (1u128 << deg) | ((low as u128) & mask);
    if deg == 1 {
        return 1;
    }
    let mut exp = (1u128 << deg) - 2;
    let mut base = a & mask;
    let mut res = 1u128;
    while exp > 0 {
        if exp & 1 == 1 {
            res = gf_poly_mul_mod_u128(res, base, m);
        }
        base = gf_poly_mul_mod_u128(base, base, m);
        exp >>= 1;
    }
    res & mask
}

