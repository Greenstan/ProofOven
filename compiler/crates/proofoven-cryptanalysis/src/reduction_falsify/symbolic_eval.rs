use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use super::rat::{BigRat, parse_bigint_literal, parse_decimal_rat};
use super::symbolic::{SymEval, SymPoly, SymRat, sym_one};
use crate::proto_falsify::format_expr_compact;

const MAX_SYM_DEPTH: usize = 32;

pub(super) struct SymEnv<'a> {
    pub(super) consts: &'a BTreeMap<String, &'a Expr>,
    pub(super) prefix: &'a [String],
}

impl<'a> SymEnv<'a> {
    fn lookup_const(&self, name: &str) -> Option<(String, &'a Expr)> {
        for depth in (1..=self.prefix.len()).rev() {
            let qual = format!("{}.{name}", self.prefix[..depth].join("."));
            if let Some(expr) = self.consts.get(&qual) {
                return Some((qual, *expr));
            }
        }
        self.consts.get(name).map(|expr| (name.to_string(), *expr))
    }
}

fn eval_sym_bool_env(
    expr: &Expr,
    env: &SymEnv<'_>,
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> Option<bool> {
    if depth > MAX_SYM_DEPTH {
        return None;
    }
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(!eval_sym_bool_env(&inner.node, env, visiting, depth + 1)?),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let l = eval_sym_bool_env(&lhs.node, env, visiting, depth + 1);
            if l == Some(false) {
                return Some(false);
            }
            let r = eval_sym_bool_env(&rhs.node, env, visiting, depth + 1);
            match (l, r) {
                (Some(true), Some(true)) => Some(true),
                (_, Some(false)) => Some(false),
                _ => None,
            }
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            let l = eval_sym_bool_env(&lhs.node, env, visiting, depth + 1);
            if l == Some(true) {
                return Some(true);
            }
            let r = eval_sym_bool_env(&rhs.node, env, visiting, depth + 1);
            match (l, r) {
                (Some(false), Some(false)) => Some(false),
                (_, Some(true)) => Some(true),
                _ => None,
            }
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) =>
        {
            let SymEval::Val(l) = eval_sym_env(&lhs.node, env, visiting, depth + 1) else {
                return None;
            };
            let SymEval::Val(r) = eval_sym_env(&rhs.node, env, visiting, depth + 1) else {
                return None;
            };
            match (l.as_const(), r.as_const()) {
                (Some(lc), Some(rc)) => {
                    let ord = lc.cmp_rat(&rc);
                    Some(match op {
                        BinOp::Eq => ord.is_eq(),
                        BinOp::Ne => ord.is_ne(),
                        BinOp::Lt => ord.is_lt(),
                        BinOp::Le => ord.is_le(),
                        BinOp::Gt => ord.is_gt(),
                        BinOp::Ge => ord.is_ge(),
                        _ => unreachable!(),
                    })
                }
                _ if matches!(op, BinOp::Eq) && l == r => Some(true),
                _ => None,
            }
        }
        Expr::Ident(s) => {
            let (qual, val_expr) = env.lookup_const(s)?;
            if !visiting.insert(qual.clone()) {
                return None;
            }
            let res = eval_sym_bool_env(val_expr, env, visiting, depth + 1);
            visiting.remove(&qual);
            res
        }
        _ => None,
    }
}

fn sym_pow_expand(base: &SymRat, exp: &SymRat) -> SymEval {
    // Handle exact non-negative integer exponents first.
    if let Some(rc) = exp.as_const() {
        if rc.den.is_one() && !rc.num.is_negative() {
            if let Some(e) = rc.num.to_u32() {
                if let Some(lc) = base.as_const() {
                    return match lc.pow_u32(e) {
                        Some(p) => SymEval::Val(SymRat::from_const(p)),
                        None => SymEval::Unknown,
                    };
                }
                if e == 0 {
                    return SymEval::Val(SymRat::from_const(BigRat::one()));
                }
                if e <= 16 && base.num.len() <= 8 && base.den.len() <= 8 {
                    let mut acc = SymRat::from_const(BigRat::one());
                    for _ in 0..e {
                        match acc.mul(base) {
                            Some(next) => acc = next,
                            None => return SymEval::Unknown,
                        }
                    }
                    return SymEval::Val(acc);
                }
            }
        }
    }
    // Zero base: 0^c = 0 for positive constant c; fail closed for symbolic/non-positive exponents.
    if base.as_const().is_some_and(|c| c.is_zero()) {
        return match exp.as_const() {
            Some(rc) if rc.is_pos() => SymEval::Val(SymRat::zero()),
            _ => SymEval::Unknown,
        };
    }
    // Apply exponent-addition law: b^(e1 + e2 + ...) == prod_i b^(e_i) for polynomial exponents.
    if exp.den == sym_one() && !exp.num.is_empty() && exp.num.len() <= 16 {
        let base_str = format_sym_rat_compact(base);
        let mut acc = SymRat::from_const(BigRat::one());
        for (fk, coeff) in &exp.num {
            let factor = if fk.is_empty() && coeff.den.is_one() && !coeff.num.is_negative() {
                let Some(e) = coeff.num.to_u32() else {
                    return SymEval::Unknown;
                };
                if e > 16 || base.num.len() > 8 || base.den.len() > 8 {
                    return SymEval::Unknown;
                }
                let mut p = SymRat::from_const(BigRat::one());
                for _ in 0..e {
                    match p.mul(base) {
                        Some(next) => p = next,
                        None => return SymEval::Unknown,
                    }
                }
                p
            } else {
                let mut single = BTreeMap::new();
                single.insert(fk.clone(), coeff.clone());
                SymRat::from_atom(format!("pow({base_str},{})", format_sym_compact(&single)))
            };
            match acc.mul(&factor) {
                Some(next) => acc = next,
                None => return SymEval::Unknown,
            }
        }
        return SymEval::Val(acc);
    }
    SymEval::Val(SymRat::from_atom(format!(
        "pow({},{})",
        format_sym_rat_compact(base),
        format_sym_rat_compact(exp)
    )))
}

pub(super) fn eval_sym_env(
    expr: &Expr,
    env: &SymEnv<'_>,
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> SymEval {
    if depth > MAX_SYM_DEPTH {
        return SymEval::Unknown;
    }
    match expr {
        Expr::Int(n) => SymEval::Val(SymRat::from_const(BigRat::from_bigint(BigInt::from(*n)))),
        Expr::BigInt(raw) => match parse_bigint_literal(raw) {
            Some(n) => SymEval::Val(SymRat::from_const(BigRat::from_bigint(n))),
            None => SymEval::Unknown,
        },
        Expr::Float(f) => match parse_decimal_rat(*f) {
            Some(r) => SymEval::Val(SymRat::from_const(r)),
            None => SymEval::Unknown,
        },
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => match eval_sym_env(&inner.node, env, visiting, depth + 1) {
            SymEval::Val(sr) => SymEval::Val(sr.neg()),
            err => err,
        },
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.add(&r).map_or(SymEval::Unknown, SymEval::Val)
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.add(&r.neg()).map_or(SymEval::Unknown, SymEval::Val)
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.mul(&r).map_or(SymEval::Unknown, SymEval::Val)
        }
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.div(&r)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            sym_pow_expand(&l, &r)
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => match eval_sym_bool_env(&cond.node, env, visiting, depth + 1) {
            Some(true) => eval_sym_env(&then_expr.node, env, visiting, depth + 1),
            Some(false) => eval_sym_env(&else_expr.node, env, visiting, depth + 1),
            None => {
                let SymEval::Val(t) = eval_sym_env(&then_expr.node, env, visiting, depth + 1)
                else {
                    return SymEval::Unknown;
                };
                let SymEval::Val(e) = eval_sym_env(&else_expr.node, env, visiting, depth + 1)
                else {
                    return SymEval::Unknown;
                };
                if t == e {
                    SymEval::Val(t)
                } else {
                    SymEval::Unknown
                }
            }
        },
        Expr::Ident(s) => {
            if let Some((qual, val_expr)) = env.lookup_const(s) {
                if visiting.insert(qual.clone()) {
                    let res = eval_sym_env(val_expr, env, visiting, depth + 1);
                    visiting.remove(&qual);
                    return res;
                }
            }
            SymEval::Val(SymRat::from_atom(s.clone()))
        }
        other @ Expr::Call { .. } => SymEval::Val(SymRat::from_atom(format_expr_compact(other))),
        // Fail closed on unmodeled expressions so we never emit a false verified BURNT.
        _ => SymEval::Unknown,
    }
}

fn format_sym_rat_compact(sr: &SymRat) -> String {
    if sr.den == sym_one() {
        format_sym_compact(&sr.num)
    } else {
        format!(
            "({})/({})",
            format_sym_compact(&sr.num),
            format_sym_compact(&sr.den)
        )
    }
}

fn format_sym_compact(e: &SymPoly) -> String {
    let mut parts = Vec::with_capacity(e.len());
    for (fk, coeff) in e {
        if fk.is_empty() {
            parts.push(coeff.fmt_exact());
        } else {
            let factors: Vec<String> = fk
                .iter()
                .map(|(a, exp)| {
                    if *exp == 1 {
                        a.clone()
                    } else {
                        format!("{a}^{exp}")
                    }
                })
                .collect();
            let fstr = factors.join("*");
            if *coeff == BigRat::one() {
                parts.push(fstr);
            } else {
                parts.push(format!("({})*{fstr}", coeff.fmt_exact()));
            }
        }
    }
    parts.join("+")
}

pub(super) fn eval_exact_rat_env(expr: &Expr, env: &SymEnv<'_>) -> Option<BigRat> {
    let mut visiting = BTreeSet::new();
    match eval_sym_env(expr, env, &mut visiting, 0) {
        SymEval::Val(sr) => sr.as_const(),
        SymEval::DivByZero | SymEval::Unknown => None,
    }
}

