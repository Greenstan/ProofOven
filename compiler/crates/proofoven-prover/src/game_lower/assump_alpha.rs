use proofoven_syntax::{CallArg, Expr, LambdaBody, Pattern, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::assumptions::ident_expr;
use super::syntax_subst::{fresh_ch_name, rename_syntax_pattern_mode, subst_syntax_expr};

/// Collect identifiers bound directly by `Assign`/`Sample`/`Recv` patterns (ignoring
/// `Index`/`Field` mutations and excluding loop/arm-local binders).
fn collect_pattern_bound_ident_set(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s) => {
            out.insert(s.clone());
        }
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_bound_ident_set(p, out);
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                collect_pattern_bound_ident_set(p, out);
            }
        }
        Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Literal(_) | Pattern::Wildcard => {}
    }
}

fn collect_assigned_idents_stmts(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. }
            | Stmt::Sample { pattern, .. }
            | Stmt::Recv { pattern, .. } => {
                collect_pattern_bound_ident_set(pattern, out);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_assigned_idents_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_assigned_idents_stmts(eb, out);
                }
            }
            Stmt::For { var, body, .. } => {
                let mut local_binders = BTreeSet::new();
                collect_pattern_bound_ident_set(var, &mut local_binders);
                let mut inner = BTreeSet::new();
                collect_assigned_idents_stmts(body, &mut inner);
                for v in inner {
                    if !local_binders.contains(&v) {
                        out.insert(v);
                    }
                }
            }
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_assigned_idents_stmts(body, out);
            }
            Stmt::Match { arms, .. } => {
                for (pat, ab) in arms {
                    let mut local_binders = BTreeSet::new();
                    collect_pattern_bound_ident_set(pat, &mut local_binders);
                    let mut inner = BTreeSet::new();
                    collect_assigned_idents_stmts(ab, &mut inner);
                    for v in inner {
                        if !local_binders.contains(&v) {
                            out.insert(v);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn pre_allocate_branch_assigned(
    assigned: BTreeSet<String>,
    env: &mut BTreeMap<String, String>,
    forbidden: &mut BTreeSet<String>,
) {
    for v in assigned {
        if !env.contains_key(&v) {
            let fresh = fresh_ch_name(&v, forbidden);
            env.insert(v, fresh);
        }
    }
}

/// Exhaustive alpha-renaming over `Stmt` (`DS:EXT-GW5-196`).
pub(super) fn alpha_rename_assump_stmts(
    stmts: &[Spanned<Stmt>],
    forbidden: &mut BTreeSet<String>,
) -> Vec<Spanned<Stmt>> {
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    alpha_rename_assump_stmts_env(stmts, &mut env, forbidden)
}

fn alpha_rename_assump_stmts_env(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, String>,
    forbidden: &mut BTreeSet<String>,
) -> Vec<Spanned<Stmt>> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let subst_map: BTreeMap<String, Spanned<Expr>> = env
            .iter()
            .map(|(k, v)| (k.clone(), ident_expr(v)))
            .collect();
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                let nv = subst_syntax_expr(value, &subst_map);
                let np = rename_syntax_pattern_mode(pattern, env, forbidden, true);
                Stmt::Assign {
                    pattern: np,
                    ty: ty.clone(),
                    value: nv,
                }
            }
            Stmt::Sample { pattern, dist } => {
                let nd = subst_syntax_expr(dist, &subst_map);
                let np = rename_syntax_pattern_mode(pattern, env, forbidden, true);
                Stmt::Sample {
                    pattern: np,
                    dist: nd,
                }
            }
            Stmt::Recv {
                pattern,
                source,
                from_recv,
            } => {
                let ns = subst_syntax_expr(source, &subst_map);
                let np = rename_syntax_pattern_mode(pattern, env, forbidden, true);
                Stmt::Recv {
                    pattern: np,
                    source: ns,
                    from_recv: *from_recv,
                }
            }
            Stmt::Return(e) => Stmt::Return(e.as_ref().map(|ex| subst_syntax_expr(ex, &subst_map))),
            Stmt::Output(e) => Stmt::Output(subst_syntax_expr(e, &subst_map)),
            Stmt::Yield(e) => Stmt::Yield(subst_syntax_expr(e, &subst_map)),
            Stmt::Expr(e) => Stmt::Expr(subst_syntax_expr(e, &subst_map)),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: subst_syntax_expr(cond, &subst_map),
                abort_msg: abort_msg.clone(),
            },
            Stmt::Assert { cond, msg } => Stmt::Assert {
                cond: subst_syntax_expr(cond, &subst_map),
                msg: msg.clone(),
            },
            Stmt::Send { msg, to } => Stmt::Send {
                msg: subst_syntax_expr(msg, &subst_map),
                to: to.clone(),
            },
            Stmt::Deliver { party, msg } => Stmt::Deliver {
                party: party.clone(),
                msg: subst_syntax_expr(msg, &subst_map),
            },
            Stmt::Leak(args) => Stmt::Leak(
                args.iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: subst_syntax_expr(&a.value, &subst_map),
                    })
                    .collect(),
            ),
            Stmt::Abort(msg) => Stmt::Abort(msg.clone()),
            Stmt::Break(val) => {
                Stmt::Break(val.as_ref().map(|e| subst_syntax_expr(e, &subst_map)))
            }
            Stmt::Continue => Stmt::Continue,
            Stmt::Print(es) => {
                Stmt::Print(es.iter().map(|e| subst_syntax_expr(e, &subst_map)).collect())
            }
            Stmt::Log(es) => {
                Stmt::Log(es.iter().map(|e| subst_syntax_expr(e, &subst_map)).collect())
            }
            Stmt::StepRound { round } => Stmt::StepRound {
                round: subst_syntax_expr(round, &subst_map),
            },
            Stmt::Time {
                expr,
                iters,
                device,
            } => Stmt::Time {
                expr: subst_syntax_expr(expr, &subst_map),
                iters: iters.as_ref().map(|i| subst_syntax_expr(i, &subst_map)),
                device: device.clone(),
            },
            Stmt::BigO { target, vary } => Stmt::BigO {
                target: subst_syntax_expr(target, &subst_map),
                vary: vary
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_syntax_expr(v, &subst_map)))
                    .collect(),
            },
            Stmt::Plot { args } => Stmt::Plot {
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: subst_syntax_expr(&a.value, &subst_map),
                    })
                    .collect(),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let nc = subst_syntax_expr(cond, &subst_map);
                // Pre-allocate consistent fresh names in outer `env` for variables assigned inside
                // branches so reads after the `If` match writes inside both branches.
                let mut assigned = BTreeSet::new();
                collect_assigned_idents_stmts(then_branch, &mut assigned);
                if let Some(eb) = else_branch {
                    collect_assigned_idents_stmts(eb, &mut assigned);
                }
                pre_allocate_branch_assigned(assigned, env, forbidden);
                let mut t_env = env.clone();
                let tb = alpha_rename_assump_stmts_env(then_branch, &mut t_env, forbidden);
                let eb = else_branch.as_ref().map(|b| {
                    let mut e_env = env.clone();
                    alpha_rename_assump_stmts_env(b, &mut e_env, forbidden)
                });
                Stmt::If {
                    cond: nc,
                    then_branch: tb,
                    else_branch: eb,
                }
            }
            Stmt::For { var, iter, body } => {
                let ni = subst_syntax_expr(iter, &subst_map);
                let mut loop_binders = BTreeSet::new();
                collect_pattern_bound_ident_set(var, &mut loop_binders);
                let mut assigned = BTreeSet::new();
                collect_assigned_idents_stmts(body, &mut assigned);
                assigned.retain(|v| !loop_binders.contains(v));
                pre_allocate_branch_assigned(assigned, env, forbidden);
                let mut l_env = env.clone();
                let nv = rename_syntax_pattern_mode(var, &mut l_env, forbidden, false);
                let nb = alpha_rename_assump_stmts_env(body, &mut l_env, forbidden);
                Stmt::For {
                    var: nv,
                    iter: ni,
                    body: nb,
                }
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let nc = subst_syntax_expr(cond, &subst_map);
                let nei = expected_iters
                    .as_ref()
                    .map(|e| subst_syntax_expr(e, &subst_map));
                let mut assigned = BTreeSet::new();
                collect_assigned_idents_stmts(body, &mut assigned);
                pre_allocate_branch_assigned(assigned, env, forbidden);
                let mut l_env = env.clone();
                let nb = alpha_rename_assump_stmts_env(body, &mut l_env, forbidden);
                Stmt::While {
                    cond: nc,
                    expected_iters: nei,
                    body: nb,
                }
            }
            Stmt::Loop { body } => {
                let mut assigned = BTreeSet::new();
                collect_assigned_idents_stmts(body, &mut assigned);
                pre_allocate_branch_assigned(assigned, env, forbidden);
                let mut l_env = env.clone();
                Stmt::Loop {
                    body: alpha_rename_assump_stmts_env(body, &mut l_env, forbidden),
                }
            }
            Stmt::Match { scrutinee, arms } => {
                let ns = subst_syntax_expr(scrutinee, &subst_map);
                let mut assigned = BTreeSet::new();
                for (pat, ab) in arms {
                    let mut arm_binders = BTreeSet::new();
                    collect_pattern_bound_ident_set(pat, &mut arm_binders);
                    let mut inner = BTreeSet::new();
                    collect_assigned_idents_stmts(ab, &mut inner);
                    for v in inner {
                        if !arm_binders.contains(&v) {
                            assigned.insert(v);
                        }
                    }
                }
                pre_allocate_branch_assigned(assigned, env, forbidden);
                let new_arms = arms
                    .iter()
                    .map(|(pat, ab)| {
                        let mut a_env = env.clone();
                        let np = rename_syntax_pattern_mode(pat, &mut a_env, forbidden, false);
                        (np, alpha_rename_assump_stmts_env(ab, &mut a_env, forbidden))
                    })
                    .collect();
                Stmt::Match {
                    scrutinee: ns,
                    arms: new_arms,
                }
            }
        };
        out.push(Spanned::new(new_node, s.span));
    }
    out
}

/// Exhaustive check over `Stmt` (`DS:EXT-GW5-196`).
pub(super) fn is_param_called_in_stmts(stmts: &[Spanned<Stmt>], param: &str) -> bool {
    stmts.iter().any(|s| match &s.node {
        Stmt::Assign { value, .. }
        | Stmt::Sample { dist: value, .. }
        | Stmt::Recv { source: value, .. }
        | Stmt::Return(Some(value))
        | Stmt::Output(value)
        | Stmt::Yield(value)
        | Stmt::Expr(value)
        | Stmt::Verify { cond: value, .. }
        | Stmt::Assert { cond: value, .. }
        | Stmt::Send { msg: value, .. }
        | Stmt::Deliver { msg: value, .. }
        | Stmt::Break(Some(value))
        | Stmt::StepRound { round: value } => is_param_called_in_expr(&value.node, param),
        Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => false,
        Stmt::Leak(args) | Stmt::Plot { args } => args
            .iter()
            .any(|a| is_param_called_in_expr(&a.value.node, param)),
        Stmt::Print(es) | Stmt::Log(es) => es.iter().any(|e| is_param_called_in_expr(&e.node, param)),
        Stmt::Time { expr, iters, .. } => {
            is_param_called_in_expr(&expr.node, param)
                || iters
                    .as_ref()
                    .is_some_and(|i| is_param_called_in_expr(&i.node, param))
        }
        Stmt::BigO { target, vary } => {
            is_param_called_in_expr(&target.node, param)
                || vary
                    .iter()
                    .any(|(_, e)| is_param_called_in_expr(&e.node, param))
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            is_param_called_in_expr(&cond.node, param)
                || is_param_called_in_stmts(then_branch, param)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| is_param_called_in_stmts(eb, param))
        }
        Stmt::For { iter, body, .. } => {
            is_param_called_in_expr(&iter.node, param) || is_param_called_in_stmts(body, param)
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            is_param_called_in_expr(&cond.node, param)
                || expected_iters
                    .as_ref()
                    .is_some_and(|e| is_param_called_in_expr(&e.node, param))
                || is_param_called_in_stmts(body, param)
        }
        Stmt::Loop { body } => is_param_called_in_stmts(body, param),
        Stmt::Match { scrutinee, arms } => {
            is_param_called_in_expr(&scrutinee.node, param)
                || arms
                    .iter()
                    .any(|(_, ab)| is_param_called_in_stmts(ab, param))
        }
    })
}

/// Exhaustive check over `Expr` (`DS:EXT-GW5-196`).
fn is_param_called_in_expr(expr: &Expr, param: &str) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => false,
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if matches!(&callee.node, Expr::Ident(c) if c == param) {
                return true;
            }
            is_param_called_in_expr(&callee.node, param)
                || using
                    .iter()
                    .any(|(_, v)| is_param_called_in_expr(&v.node, param))
                || args
                    .iter()
                    .any(|a| is_param_called_in_expr(&a.value.node, param))
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => is_param_called_in_expr(&expr.node, param),
        Expr::Binary { lhs, rhs, .. } => {
            is_param_called_in_expr(&lhs.node, param) || is_param_called_in_expr(&rhs.node, param)
        }
        Expr::Field { base, .. } => is_param_called_in_expr(&base.node, param),
        Expr::Index { base, index } => {
            is_param_called_in_expr(&base.node, param)
                || is_param_called_in_expr(&index.node, param)
        }
        Expr::Slice { base, start, end } => {
            is_param_called_in_expr(&base.node, param)
                || start
                    .as_ref()
                    .is_some_and(|s| is_param_called_in_expr(&s.node, param))
                || end
                    .as_ref()
                    .is_some_and(|e| is_param_called_in_expr(&e.node, param))
        }
        Expr::Range { start, end, .. } => {
            is_param_called_in_expr(&start.node, param)
                || is_param_called_in_expr(&end.node, param)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| is_param_called_in_expr(&x.node, param))
        }
        Expr::Map(entries) => entries.iter().any(|(k, v)| {
            is_param_called_in_expr(&k.node, param) || is_param_called_in_expr(&v.node, param)
        }),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            is_param_called_in_expr(&elem.node, param)
                || is_param_called_in_expr(&iter.node, param)
                || filter
                    .as_ref()
                    .is_some_and(|f| is_param_called_in_expr(&f.node, param))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_param_called_in_expr(&cond.node, param)
                || is_param_called_in_expr(&then_expr.node, param)
                || is_param_called_in_expr(&else_expr.node, param)
        }
        Expr::Lambda { params, body } => {
            if params.iter().any(|p| p.name == param) {
                return false;
            }
            match body {
                LambdaBody::Expr(e) => is_param_called_in_expr(&e.node, param),
                LambdaBody::Block(bs) => is_param_called_in_stmts(bs, param),
            }
        }
        Expr::Realizes { proto, func } => {
            is_param_called_in_expr(&proto.node, param)
                || is_param_called_in_expr(&func.node, param)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            is_param_called_in_expr(&construction.node, param)
                || is_param_called_in_expr(&ideal.node, param)
                || simulator
                    .as_ref()
                    .is_some_and(|s| is_param_called_in_expr(&s.node, param))
        }
    }
}

