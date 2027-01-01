//! Algebraic rewrite rules, uniform group-mask replacement, and swap admissibility for `CoreV3`.

use super::types::{AlgRule, CoreExpr, CoreStmt};

/// Apply `AlgRule` once at root if it matches, returning `Some(rewritten)`.
fn apply_alg_rule_root(rule: AlgRule, expr: &CoreExpr) -> Option<CoreExpr> {
    match (rule, expr) {
        (AlgRule::GenPowToExp, CoreExpr::GPow(base, exp)) if matches!(**base, CoreExpr::GGen) => {
            Some(CoreExpr::GExp(exp.clone()))
        }
        (AlgRule::PowExp, CoreExpr::GPow(base, y)) => match base.as_ref() {
            CoreExpr::GExp(x) => Some(CoreExpr::GExp(Box::new(CoreExpr::NatMul(
                x.clone(),
                y.clone(),
            )))),
            _ => None,
        },
        (AlgRule::MulExp, CoreExpr::GMul(lhs, rhs)) => match (lhs.as_ref(), rhs.as_ref()) {
            (CoreExpr::GExp(x), CoreExpr::GExp(y)) => Some(CoreExpr::GExp(Box::new(
                CoreExpr::NatAdd(x.clone(), y.clone()),
            ))),
            _ => None,
        },
        (AlgRule::FstPair, CoreExpr::Fst(inner)) => match inner.as_ref() {
            CoreExpr::Pair(a, _) => Some((**a).clone()),
            _ => None,
        },
        (AlgRule::SndPair, CoreExpr::Snd(inner)) => match inner.as_ref() {
            CoreExpr::Pair(_, b) => Some((**b).clone()),
            _ => None,
        },
        (AlgRule::GMulComm, CoreExpr::GMul(a, b)) => Some(CoreExpr::GMul(b.clone(), a.clone())),
        (AlgRule::NatMulComm, CoreExpr::NatMul(a, b)) => {
            Some(CoreExpr::NatMul(b.clone(), a.clone()))
        }
        (AlgRule::EqBoolComm, CoreExpr::EqBool(a, b)) => {
            Some(CoreExpr::EqBool(b.clone(), a.clone()))
        }
        _ => None,
    }
}

/// Single-pass bottom-up application of `rule` across `expr`.
pub(super) fn rewrite_expr_with_rule(rule: AlgRule, expr: &CoreExpr) -> (CoreExpr, bool) {
    let (rebuilt, mut changed) = match expr {
        CoreExpr::Var(_)
        | CoreExpr::BoolLit(_)
        | CoreExpr::NatLit(_)
        | CoreExpr::AdvInit
        | CoreExpr::GGen => (expr.clone(), false),
        CoreExpr::GExp(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::GExp(Box::new(a2)), ca)
        }
        CoreExpr::GMul(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::GMul(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::GPow(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::GPow(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::GInv(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::GInv(Box::new(a2)), ca)
        }
        CoreExpr::NatAdd(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::NatAdd(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::NatMul(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::NatMul(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::Pair(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::Pair(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::Fst(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::Fst(Box::new(a2)), ca)
        }
        CoreExpr::Snd(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::Snd(Box::new(a2)), ca)
        }
        CoreExpr::Ite(c, t, f) => {
            let (c2, cc) = rewrite_expr_with_rule(rule, c);
            let (t2, ct) = rewrite_expr_with_rule(rule, t);
            let (f2, cf) = rewrite_expr_with_rule(rule, f);
            (
                CoreExpr::Ite(Box::new(c2), Box::new(t2), Box::new(f2)),
                cc || ct || cf,
            )
        }
        CoreExpr::EqBool(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::EqBool(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::EqGroup(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::EqGroup(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::WrongOp { tag, args } => {
            let mut any = false;
            let new_args = args
                .iter()
                .map(|a| {
                    let (a2, ca) = rewrite_expr_with_rule(rule, a);
                    any |= ca;
                    a2
                })
                .collect();
            (
                CoreExpr::WrongOp {
                    tag: tag.clone(),
                    args: new_args,
                },
                any,
            )
        }
    };
    if let Some(applied) = apply_alg_rule_root(rule, &rebuilt) {
        changed = true;
        (applied, changed)
    } else {
        (rebuilt, changed)
    }
}

/// Replace every `GMul(mask_expr, GExp(Var(c)))` with `GExp(Var(c))`, failing if `c`
/// appears anywhere outside that exact masked form.
fn replace_group_mask_expr(
    c: &str,
    mask_expr: &CoreExpr,
    expr: &CoreExpr,
    replaced_any: &mut bool,
) -> Result<CoreExpr, String> {
    if let CoreExpr::GMul(lhs, rhs) = expr {
        if lhs.as_ref() == mask_expr {
            if let CoreExpr::GExp(inner) = rhs.as_ref() {
                if matches!(inner.as_ref(), CoreExpr::Var(v) if v == c) {
                    *replaced_any = true;
                    return Ok(CoreExpr::GExp(Box::new(CoreExpr::Var(c.to_string()))));
                }
            }
        }
    }
    match expr {
        CoreExpr::Var(v) => {
            if v == c {
                Err(format!(
                    "UniformGroupMask: unmasked occurrence of `{}` outside GMul(mask_expr, GExp(Var({})))",
                    c, c
                ))
            } else {
                Ok(CoreExpr::Var(v.clone()))
            }
        }
        CoreExpr::BoolLit(b) => Ok(CoreExpr::BoolLit(*b)),
        CoreExpr::NatLit(n) => Ok(CoreExpr::NatLit(*n)),
        CoreExpr::AdvInit => Ok(CoreExpr::AdvInit),
        CoreExpr::GGen => Ok(CoreExpr::GGen),
        CoreExpr::GExp(a) => Ok(CoreExpr::GExp(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::GMul(a, b) => Ok(CoreExpr::GMul(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::GPow(a, b) => Ok(CoreExpr::GPow(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::GInv(a) => Ok(CoreExpr::GInv(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::NatAdd(a, b) => Ok(CoreExpr::NatAdd(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::NatMul(a, b) => Ok(CoreExpr::NatMul(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::Pair(a, b) => Ok(CoreExpr::Pair(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::Fst(a) => Ok(CoreExpr::Fst(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::Snd(a) => Ok(CoreExpr::Snd(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::Ite(cond, t, f) => Ok(CoreExpr::Ite(
            Box::new(replace_group_mask_expr(c, mask_expr, cond, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, t, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, f, replaced_any)?),
        )),
        CoreExpr::EqBool(a, b) => Ok(CoreExpr::EqBool(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::EqGroup(a, b) => Ok(CoreExpr::EqGroup(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::WrongOp { tag, args } => {
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(replace_group_mask_expr(c, mask_expr, a, replaced_any)?);
            }
            Ok(CoreExpr::WrongOp {
                tag: tag.clone(),
                args: new_args,
            })
        }
    }
}

pub(super) fn replace_group_mask_stmt(
    c: &str,
    mask_expr: &CoreExpr,
    stmt: &CoreStmt,
    replaced_any: &mut bool,
) -> Result<CoreStmt, String> {
    match stmt {
        CoreStmt::SampleScalar { var } => Ok(CoreStmt::SampleScalar { var: var.clone() }),
        CoreStmt::SampleBool { var } => Ok(CoreStmt::SampleBool { var: var.clone() }),
        CoreStmt::LetBind { var, expr } => Ok(CoreStmt::LetBind {
            var: var.clone(),
            expr: replace_group_mask_expr(c, mask_expr, expr, replaced_any)?,
        }),
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => Ok(CoreStmt::AdvChoose {
            m0: m0.clone(),
            m1: m1.clone(),
            st_out: st_out.clone(),
            st_in: replace_group_mask_expr(c, mask_expr, st_in, replaced_any)?,
            arg: replace_group_mask_expr(c, mask_expr, arg, replaced_any)?,
        }),
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => Ok(CoreStmt::AdvGuess {
            out: out.clone(),
            st_out: st_out.clone(),
            st_in: replace_group_mask_expr(c, mask_expr, st_in, replaced_any)?,
            c1: replace_group_mask_expr(c, mask_expr, c1, replaced_any)?,
            c2: replace_group_mask_expr(c, mask_expr, c2, replaced_any)?,
        }),
        CoreStmt::ReturnBool { expr } => Ok(CoreStmt::ReturnBool {
            expr: replace_group_mask_expr(c, mask_expr, expr, replaced_any)?,
        }),
    }
}

fn is_adv_stmt(stmt: &CoreStmt) -> bool {
    matches!(stmt, CoreStmt::AdvChoose { .. } | CoreStmt::AdvGuess { .. })
}

pub(super) fn can_swap_adjacent_kinds(s1: &CoreStmt, s2: &CoreStmt) -> bool {
    if matches!(s1, CoreStmt::ReturnBool { .. }) || matches!(s2, CoreStmt::ReturnBool { .. }) {
        return false;
    }
    if is_adv_stmt(s1) && is_adv_stmt(s2) {
        return false;
    }
    true
}
