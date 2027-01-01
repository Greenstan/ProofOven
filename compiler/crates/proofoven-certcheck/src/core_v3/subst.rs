//! Variable footprint analysis and capture-avoiding substitution for `CoreV3`.

use super::types::{CoreExpr, CoreProg, CoreStmt};
use std::collections::BTreeSet;

fn collect_expr_fvs(expr: &CoreExpr, out: &mut BTreeSet<String>) {
    match expr {
        CoreExpr::Var(v) => {
            out.insert(v.clone());
        }
        CoreExpr::BoolLit(_) | CoreExpr::NatLit(_) | CoreExpr::AdvInit | CoreExpr::GGen => {}
        CoreExpr::GExp(a) | CoreExpr::GInv(a) | CoreExpr::Fst(a) | CoreExpr::Snd(a) => {
            collect_expr_fvs(a, out);
        }
        CoreExpr::GMul(a, b)
        | CoreExpr::GPow(a, b)
        | CoreExpr::NatAdd(a, b)
        | CoreExpr::NatMul(a, b)
        | CoreExpr::Pair(a, b)
        | CoreExpr::EqBool(a, b)
        | CoreExpr::EqGroup(a, b) => {
            collect_expr_fvs(a, out);
            collect_expr_fvs(b, out);
        }
        CoreExpr::Ite(c, t, f) => {
            collect_expr_fvs(c, out);
            collect_expr_fvs(t, out);
            collect_expr_fvs(f, out);
        }
        CoreExpr::WrongOp { args, .. } => {
            for a in args {
                collect_expr_fvs(a, out);
            }
        }
    }
}

pub fn expr_free_vars(expr: &CoreExpr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    collect_expr_fvs(expr, &mut out);
    out
}

pub fn expr_has_var(var: &str, expr: &CoreExpr) -> bool {
    match expr {
        CoreExpr::Var(v) => v == var,
        CoreExpr::BoolLit(_) | CoreExpr::NatLit(_) | CoreExpr::AdvInit | CoreExpr::GGen => false,
        CoreExpr::GExp(a) | CoreExpr::GInv(a) | CoreExpr::Fst(a) | CoreExpr::Snd(a) => {
            expr_has_var(var, a)
        }
        CoreExpr::GMul(a, b)
        | CoreExpr::GPow(a, b)
        | CoreExpr::NatAdd(a, b)
        | CoreExpr::NatMul(a, b)
        | CoreExpr::Pair(a, b)
        | CoreExpr::EqBool(a, b)
        | CoreExpr::EqGroup(a, b) => expr_has_var(var, a) || expr_has_var(var, b),
        CoreExpr::Ite(c, t, f) => {
            expr_has_var(var, c) || expr_has_var(var, t) || expr_has_var(var, f)
        }
        CoreExpr::WrongOp { args, .. } => args.iter().any(|a| expr_has_var(var, a)),
    }
}

pub(super) fn stmt_bound_vars(stmt: &CoreStmt) -> Vec<&str> {
    match stmt {
        CoreStmt::SampleScalar { var }
        | CoreStmt::SampleBool { var }
        | CoreStmt::LetBind { var, .. } => vec![var.as_str()],
        CoreStmt::AdvChoose { m0, m1, st_out, .. } => {
            vec![m0.as_str(), m1.as_str(), st_out.as_str()]
        }
        CoreStmt::AdvGuess { out, st_out, .. } => vec![out.as_str(), st_out.as_str()],
        CoreStmt::ReturnBool { .. } => vec![],
    }
}

fn stmt_binds_var(var: &str, stmt: &CoreStmt) -> bool {
    stmt_bound_vars(stmt).contains(&var)
}

pub(super) fn stmt_read_free_vars(stmt: &CoreStmt) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match stmt {
        CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => {}
        CoreStmt::LetBind { expr, .. } | CoreStmt::ReturnBool { expr } => {
            collect_expr_fvs(expr, &mut out);
        }
        CoreStmt::AdvChoose { st_in, arg, .. } => {
            collect_expr_fvs(st_in, &mut out);
            collect_expr_fvs(arg, &mut out);
        }
        CoreStmt::AdvGuess { st_in, c1, c2, .. } => {
            collect_expr_fvs(st_in, &mut out);
            collect_expr_fvs(c1, &mut out);
            collect_expr_fvs(c2, &mut out);
        }
    }
    out
}

pub(super) fn stmt_reads_var(var: &str, stmt: &CoreStmt) -> bool {
    match stmt {
        CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => false,
        CoreStmt::LetBind { expr, .. } | CoreStmt::ReturnBool { expr } => expr_has_var(var, expr),
        CoreStmt::AdvChoose { st_in, arg, .. } => {
            expr_has_var(var, st_in) || expr_has_var(var, arg)
        }
        CoreStmt::AdvGuess { st_in, c1, c2, .. } => {
            expr_has_var(var, st_in) || expr_has_var(var, c1) || expr_has_var(var, c2)
        }
    }
}

pub(super) fn prog_has_free_var(var: &str, prog: &[CoreStmt]) -> bool {
    for stmt in prog {
        if stmt_reads_var(var, stmt) {
            return true;
        }
        if stmt_binds_var(var, stmt) {
            return false;
        }
    }
    false
}

pub(super) fn prog_has_bound_var(var: &str, prog: &[CoreStmt]) -> bool {
    prog.iter().any(|s| stmt_binds_var(var, s))
}

fn subst_expr(var: &str, rep: &CoreExpr, expr: &CoreExpr) -> CoreExpr {
    match expr {
        CoreExpr::Var(v) => {
            if v == var {
                rep.clone()
            } else {
                CoreExpr::Var(v.clone())
            }
        }
        CoreExpr::BoolLit(b) => CoreExpr::BoolLit(*b),
        CoreExpr::NatLit(n) => CoreExpr::NatLit(*n),
        CoreExpr::AdvInit => CoreExpr::AdvInit,
        CoreExpr::GGen => CoreExpr::GGen,
        CoreExpr::GExp(a) => CoreExpr::GExp(Box::new(subst_expr(var, rep, a))),
        CoreExpr::GMul(a, b) => CoreExpr::GMul(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::GPow(a, b) => CoreExpr::GPow(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::GInv(a) => CoreExpr::GInv(Box::new(subst_expr(var, rep, a))),
        CoreExpr::NatAdd(a, b) => CoreExpr::NatAdd(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::NatMul(a, b) => CoreExpr::NatMul(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::Pair(a, b) => CoreExpr::Pair(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::Fst(a) => CoreExpr::Fst(Box::new(subst_expr(var, rep, a))),
        CoreExpr::Snd(a) => CoreExpr::Snd(Box::new(subst_expr(var, rep, a))),
        CoreExpr::Ite(c, t, f) => CoreExpr::Ite(
            Box::new(subst_expr(var, rep, c)),
            Box::new(subst_expr(var, rep, t)),
            Box::new(subst_expr(var, rep, f)),
        ),
        CoreExpr::EqBool(a, b) => CoreExpr::EqBool(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::EqGroup(a, b) => CoreExpr::EqGroup(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::WrongOp { tag, args } => CoreExpr::WrongOp {
            tag: tag.clone(),
            args: args.iter().map(|a| subst_expr(var, rep, a)).collect(),
        },
    }
}

fn subst_stmt_reads(var: &str, rep: &CoreExpr, stmt: &CoreStmt) -> CoreStmt {
    match stmt {
        CoreStmt::SampleScalar { var: v } => CoreStmt::SampleScalar { var: v.clone() },
        CoreStmt::SampleBool { var: v } => CoreStmt::SampleBool { var: v.clone() },
        CoreStmt::LetBind { var: v, expr } => CoreStmt::LetBind {
            var: v.clone(),
            expr: subst_expr(var, rep, expr),
        },
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => CoreStmt::AdvChoose {
            m0: m0.clone(),
            m1: m1.clone(),
            st_out: st_out.clone(),
            st_in: subst_expr(var, rep, st_in),
            arg: subst_expr(var, rep, arg),
        },
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => CoreStmt::AdvGuess {
            out: out.clone(),
            st_out: st_out.clone(),
            st_in: subst_expr(var, rep, st_in),
            c1: subst_expr(var, rep, c1),
            c2: subst_expr(var, rep, c2),
        },
        CoreStmt::ReturnBool { expr } => CoreStmt::ReturnBool {
            expr: subst_expr(var, rep, expr),
        },
    }
}

/// Capture-avoiding substitution of `var -> rep` for free occurrences in `tail`.
/// Returns `Err` if any free variable of `rep` is shadowed before a free use of `var`.
pub(super) fn subst_prog_free(
    var: &str,
    rep: &CoreExpr,
    tail: &[CoreStmt],
) -> Result<CoreProg, String> {
    let rep_fvs = expr_free_vars(rep);
    let mut shadowed: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::with_capacity(tail.len());
    for (idx, stmt) in tail.iter().enumerate() {
        let new_stmt = if stmt_reads_var(var, stmt) {
            if let Some(captured) = rep_fvs.iter().find(|fv| shadowed.contains(*fv)) {
                return Err(format!(
                    "variable capture: `{}` is shadowed before free use of `{}`",
                    captured, var
                ));
            }
            subst_stmt_reads(var, rep, stmt)
        } else {
            stmt.clone()
        };
        out.push(new_stmt);
        if stmt_binds_var(var, stmt) {
            out.extend_from_slice(&tail[idx + 1..]);
            break;
        }
        for b in stmt_bound_vars(stmt) {
            shadowed.insert(b.to_string());
        }
    }
    Ok(out)
}
