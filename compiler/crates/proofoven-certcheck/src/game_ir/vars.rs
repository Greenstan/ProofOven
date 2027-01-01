use super::types::{loop_bound_var, Domain, GameIr, GameStmt};
use crate::crypto_expr::{CryptoConst, CryptoExpr};
use std::collections::BTreeSet;

/// Collect free variables of a `CryptoExpr`, respecting `LetBind` and `Sample` binders.
pub fn expr_free_vars(expr: &CryptoExpr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    expr_free_vars_rec(expr, &mut BTreeSet::new(), &mut out);
    out
}

fn expr_free_vars_rec<'a>(
    expr: &'a CryptoExpr,
    bound: &mut BTreeSet<&'a str>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        CryptoExpr::Var(v) => {
            if !bound.contains(v.as_str()) {
                out.insert(v.clone());
            }
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => expr_free_vars_rec(e, bound, out),
        CryptoExpr::BinOp(_, l, r) => {
            expr_free_vars_rec(l, bound, out);
            expr_free_vars_rec(r, bound, out);
        }
        CryptoExpr::LetBind(x, val, body) => {
            expr_free_vars_rec(val, bound, out);
            let inserted = bound.insert(x.as_str());
            expr_free_vars_rec(body, bound, out);
            if inserted {
                bound.remove(x.as_str());
            }
        }
        CryptoExpr::Sample(x, _, body) => {
            let inserted = bound.insert(x.as_str());
            expr_free_vars_rec(body, bound, out);
            if inserted {
                bound.remove(x.as_str());
            }
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                expr_free_vars_rec(a, bound, out);
            }
        }
    }
}

fn collect_expr_all_vars(expr: &CryptoExpr, out: &mut BTreeSet<String>) {
    match expr {
        CryptoExpr::Var(v) => {
            out.insert(v.clone());
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_expr_all_vars(e, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_expr_all_vars(l, out);
            collect_expr_all_vars(r, out);
        }
        CryptoExpr::LetBind(x, val, body) => {
            out.insert(x.clone());
            collect_expr_all_vars(val, out);
            collect_expr_all_vars(body, out);
        }
        CryptoExpr::Sample(x, _, body) => {
            out.insert(x.clone());
            collect_expr_all_vars(body, out);
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_expr_all_vars(a, out);
            }
        }
    }
}

/// Set of variables read by a single `GameStmt`.
pub fn stmt_reads(stmt: &GameStmt) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match stmt {
        GameStmt::Assign { expr, .. } => {
            out.extend(expr_free_vars(expr));
        }
        GameStmt::Sample { .. } | GameStmt::SetFlag { .. } => {}
        GameStmt::If {
            cond,
            then_stmts,
            else_stmts,
        } => {
            out.extend(expr_free_vars(cond));
            out.extend(stmts_reads(then_stmts));
            out.extend(stmts_reads(else_stmts));
        }
        GameStmt::Loop {
            bound_expr,
            idx_var,
            body,
            ..
        } => {
            if let Some(bv) = loop_bound_var(bound_expr) {
                out.insert(bv.to_string());
            }
            let mut body_reads = stmts_reads(body);
            body_reads.remove(idx_var.as_str());
            out.extend(body_reads);
        }
        GameStmt::OracleCall { args, .. } => {
            for a in args {
                out.extend(expr_free_vars(a));
            }
        }
        GameStmt::AdvCall {
            args, read_state, ..
        } => {
            for a in args {
                out.extend(expr_free_vars(a));
            }
            for r in read_state {
                out.insert(r.clone());
            }
        }
        GameStmt::Return { expr } => {
            out.extend(expr_free_vars(expr));
        }
    }
    out
}

/// Set of variables written by a single `GameStmt`.
pub fn stmt_writes(stmt: &GameStmt) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match stmt {
        GameStmt::Assign { var, .. } | GameStmt::Sample { var, .. } => {
            out.insert(var.clone());
        }
        GameStmt::If {
            then_stmts,
            else_stmts,
            ..
        } => {
            out.extend(stmts_writes(then_stmts));
            out.extend(stmts_writes(else_stmts));
        }
        GameStmt::Loop { idx_var, body, .. } => {
            out.insert(idx_var.clone());
            out.extend(stmts_writes(body));
        }
        GameStmt::OracleCall { dst, .. } => {
            out.insert(dst.clone());
        }
        GameStmt::AdvCall {
            dst, write_state, ..
        } => {
            out.insert(dst.clone());
            for w in write_state {
                out.insert(w.clone());
            }
        }
        GameStmt::SetFlag { bad_flag } => {
            out.insert(bad_flag.clone());
        }
        GameStmt::Return { .. } => {}
    }
    out
}

/// Union of variables read across a slice of `GameStmt`s.
pub fn stmts_reads(stmts: &[GameStmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        out.extend(stmt_reads(s));
    }
    out
}

/// Union of variables written across a slice of `GameStmt`s.
pub fn stmts_writes(stmts: &[GameStmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        out.extend(stmt_writes(s));
    }
    out
}

pub(super) fn collect_stmts_all_vars(stmts: &[GameStmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            GameStmt::Assign { var, expr } => {
                out.insert(var.clone());
                collect_expr_all_vars(expr, out);
            }
            GameStmt::Sample { var, .. } => {
                out.insert(var.clone());
            }
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                collect_expr_all_vars(cond, out);
                collect_stmts_all_vars(then_stmts, out);
                collect_stmts_all_vars(else_stmts, out);
            }
            GameStmt::Loop {
                bound_expr,
                idx_var,
                body,
                ..
            } => {
                if let Some(bv) = loop_bound_var(bound_expr) {
                    out.insert(bv.to_string());
                }
                out.insert(idx_var.clone());
                collect_stmts_all_vars(body, out);
            }
            GameStmt::OracleCall { dst, args, .. } => {
                out.insert(dst.clone());
                for a in args {
                    collect_expr_all_vars(a, out);
                }
            }
            GameStmt::AdvCall {
                dst,
                args,
                read_state,
                write_state,
                ..
            } => {
                out.insert(dst.clone());
                for a in args {
                    collect_expr_all_vars(a, out);
                }
                for r in read_state {
                    out.insert(r.clone());
                }
                for w in write_state {
                    out.insert(w.clone());
                }
            }
            GameStmt::SetFlag { bad_flag } => {
                out.insert(bad_flag.clone());
            }
            GameStmt::Return { expr } => {
                collect_expr_all_vars(expr, out);
            }
        }
    }
}

/// Collect EVERY identifier (parameters, private state, local reads/writes, expression vars,
/// flags, adversary read/write state) occurring anywhere in `g`.
pub fn game_all_vars(g: &GameIr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in &g.params {
        out.insert(p.clone());
    }
    for s in &g.private_state {
        out.insert(s.clone());
    }
    collect_stmts_all_vars(&g.stmts, &mut out);
    out
}

pub(super) fn var_is_locally_bound_in_stmts(stmts: &[GameStmt], var: &str) -> bool {
    fn check(stmts: &[GameStmt], var: &str, mut bound: bool) -> (bool, bool) {
        for stmt in stmts {
            match stmt {
                GameStmt::Assign { var: w, expr } => {
                    if !bound && expr_free_vars(expr).contains(var) {
                        return (false, bound);
                    }
                    if w == var {
                        bound = true;
                    }
                }
                GameStmt::Sample { var: w, .. } => {
                    if w == var {
                        bound = true;
                    }
                }
                GameStmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                } => {
                    if !bound && expr_free_vars(cond).contains(var) {
                        return (false, bound);
                    }
                    let (ok_t, bound_t) = check(then_stmts, var, bound);
                    let (ok_e, bound_e) = check(else_stmts, var, bound);
                    if !ok_t || !ok_e {
                        return (false, bound);
                    }
                    if bound_t && bound_e {
                        bound = true;
                    }
                }
                GameStmt::Loop {
                    bound_expr,
                    idx_var,
                    body,
                    ..
                } => {
                    if !bound && loop_bound_var(bound_expr) == Some(var) {
                        return (false, bound);
                    }
                    if idx_var == var {
                        // Loop binds `idx_var` locally inside its body.
                        continue;
                    }
                    let (ok_b, _) = check(body, var, bound);
                    if !ok_b {
                        return (false, bound);
                    }
                }
                GameStmt::OracleCall { dst, args, .. } => {
                    if !bound && args.iter().any(|a| expr_free_vars(a).contains(var)) {
                        return (false, bound);
                    }
                    if dst == var {
                        bound = true;
                    }
                }
                GameStmt::AdvCall {
                    dst,
                    args,
                    read_state,
                    write_state,
                    ..
                } => {
                    if !bound
                        && (args.iter().any(|a| expr_free_vars(a).contains(var))
                            || read_state.iter().any(|r| r == var))
                    {
                        return (false, bound);
                    }
                    if dst == var || write_state.iter().any(|w| w == var) {
                        bound = true;
                    }
                }
                GameStmt::SetFlag { bad_flag } => {
                    if bad_flag == var {
                        bound = true;
                    }
                }
                GameStmt::Return { expr } => {
                    if !bound && expr_free_vars(expr).contains(var) {
                        return (false, bound);
                    }
                    return (true, bound);
                }
            }
        }
        (true, bound)
    }

    if !stmts_writes(stmts).contains(var) {
        return false;
    }
    let (ok, _) = check(stmts, var, false);
    ok
}

pub(super) fn stmts_has_opaque_env_effect(stmts: &[GameStmt]) -> bool {
    stmts.iter().any(|s| match s {
        GameStmt::OracleCall { .. } | GameStmt::AdvCall { .. } => true,
        GameStmt::If {
            then_stmts,
            else_stmts,
            ..
        } => {
            stmts_has_opaque_env_effect(then_stmts)
                || stmts_has_opaque_env_effect(else_stmts)
        }
        GameStmt::Loop { body, .. } => stmts_has_opaque_env_effect(body),
        _ => false,
    })
}

/// Infer the proven bit-width of variable `var` from `prefix_stmts` (`RT-W1-9`, `Opus R2-3`),
/// mirroring `GameIr.inferVarBitsRev` 1-to-1 (strictly fail-closed: stops immediately at any
/// opaque `OracleCall`/`AdvCall` and returns `None` for any untracked or non-`Bits` variable).
fn infer_var_bits(var: &str, prefix_stmts: &[GameStmt]) -> Option<u64> {
    let mut cur = var;
    for stmt in prefix_stmts.iter().rev() {
        if stmts_has_opaque_env_effect(std::slice::from_ref(stmt)) {
            return None;
        }
        match stmt {
            GameStmt::Sample { var: x, domain } if x == cur => {
                return match domain {
                    Domain::Bits { n } => Some(*n),
                    _ => None,
                };
            }
            GameStmt::Assign { var: x, expr } if x == cur => match expr {
                CryptoExpr::Var(u) => cur = u.as_str(),
                CryptoExpr::Const(CryptoConst::Zero) => return Some(0),
                CryptoExpr::Const(CryptoConst::One) => return Some(1),
                _ => return None,
            },
            other => {
                if stmt_writes(other).contains(cur) {
                    return None;
                }
            }
        }
    }
    None
}

/// Mirrors `GameIr.natFitsInBits` 1-to-1 (`RT-5-14`).
fn nat_fits_in_bits(c: u64, n: u64) -> bool {
    if n == 0 {
        c == 0
    } else if n >= 64 {
        true
    } else {
        c < (1u64 << n)
    }
}

/// Domain-preservation check mirroring `GameIr.exprPreservesDomain` (`R2-LEAN-05`, `RT-W1-9`, `RT-5-14`).
/// Strictly fail-closed: unknown/untyped variables are rejected (`None => false`).
pub(super) fn expr_preserves_domain(
    prefix_stmts: &[GameStmt],
    dom: &Domain,
    param_var: &str,
    fwd_expr: &CryptoExpr,
) -> bool {
    if matches!(fwd_expr, CryptoExpr::Var(x) if x == param_var) {
        return true;
    }
    match (dom, fwd_expr) {
        (Domain::Bits { n }, CryptoExpr::BinOp(crate::CryptoBinOp::Xor, l, r)) => {
            let other = if matches!(l.as_ref(), CryptoExpr::Var(x) if x == param_var) {
                Some(r.as_ref())
            } else if matches!(r.as_ref(), CryptoExpr::Var(x) if x == param_var) {
                Some(l.as_ref())
            } else {
                None
            };
            match other {
                Some(CryptoExpr::Const(CryptoConst::Zero)) => true,
                Some(CryptoExpr::Const(CryptoConst::One)) => *n >= 1,
                Some(CryptoExpr::Const(CryptoConst::Nat(c))) => nat_fits_in_bits(*c, *n),
                Some(CryptoExpr::Var(u)) => match infer_var_bits(u, prefix_stmts) {
                    Some(n_other) => n_other <= *n,
                    None => false,
                },
                _ => false,
            }
        }
        _ => false,
    }
}
