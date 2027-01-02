use proofoven_syntax::{CallArg, Expr, LambdaBody, Pattern, PlaceStep, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::assumptions::ident_expr;
use super::lower_expr::collect_pattern_bound_idents;

pub(super) fn rename_syntax_pattern_mode(
    pat: &Pattern,
    env: &mut BTreeMap<String, String>,
    forbidden: &mut BTreeSet<String>,
    preserve_existing: bool,
) -> Pattern {
    match pat {
        Pattern::Ident(s) => {
            if preserve_existing {
                if let Some(existing) = env.get(s) {
                    return Pattern::Ident(existing.clone());
                }
            }
            let fresh = fresh_ch_name(s, forbidden);
            env.insert(s.clone(), fresh.clone());
            Pattern::Ident(fresh)
        }
        Pattern::Tuple(ps) => Pattern::Tuple(
            ps.iter()
                .map(|p| rename_syntax_pattern_mode(p, env, forbidden, preserve_existing))
                .collect(),
        ),
        Pattern::Constructor { name, args } => Pattern::Constructor {
            name: name.clone(),
            args: args
                .iter()
                .map(|p| rename_syntax_pattern_mode(p, env, forbidden, preserve_existing))
                .collect(),
        },
        Pattern::Index { base, index } => {
            let subst_map: BTreeMap<String, Spanned<Expr>> = env
                .iter()
                .map(|(k, v)| (k.clone(), ident_expr(v)))
                .collect();
            let nb = env.get(base).cloned().unwrap_or_else(|| base.clone());
            Pattern::Index {
                base: nb,
                index: Box::new(subst_syntax_expr(index, &subst_map)),
            }
        }
        Pattern::Field { base, field } => Pattern::Field {
            base: env.get(base).cloned().unwrap_or_else(|| base.clone()),
            field: field.clone(),
        },
        Pattern::Place { root, steps } => {
            let subst_map = env.iter().map(|(k, v)| (k.clone(), ident_expr(v))).collect();
            let steps = steps.iter().map(|s| match s {
                PlaceStep::Index(i) => PlaceStep::Index(Box::new(subst_syntax_expr(i, &subst_map))),
                PlaceStep::Field(f) => PlaceStep::Field(f.clone()),
            }).collect();
            Pattern::Place { root: env.get(root).cloned().unwrap_or_else(|| root.clone()), steps }
        }
        Pattern::Literal(e) => {
            let subst_map: BTreeMap<String, Spanned<Expr>> = env
                .iter()
                .map(|(k, v)| (k.clone(), ident_expr(v)))
                .collect();
            Pattern::Literal(Box::new(subst_syntax_expr(e, &subst_map)))
        }
        Pattern::Wildcard => Pattern::Wildcard,
    }
}

pub(super) fn fresh_ch_name(orig: &str, forbidden: &mut BTreeSet<String>) -> String {
    let base = format!("__ch_{orig}");
    if !forbidden.contains(&base) {
        forbidden.insert(base.clone());
        return base;
    }
    let mut idx = 1usize;
    loop {
        let cand = format!("__ch_{orig}_{idx}");
        if !forbidden.contains(&cand) {
            forbidden.insert(cand.clone());
            return cand;
        }
        idx += 1;
    }
}

fn subst_syntax_pattern(pat: &Pattern, subst: &BTreeMap<String, Spanned<Expr>>) -> Pattern {
    match pat {
        Pattern::Index { base, index } => Pattern::Index {
            base: base.clone(),
            index: Box::new(subst_syntax_expr(index, subst)),
        },
        Pattern::Literal(e) => Pattern::Literal(Box::new(subst_syntax_expr(e, subst))),
        Pattern::Tuple(ps) => Pattern::Tuple(ps.iter().map(|p| subst_syntax_pattern(p, subst)).collect()),
        Pattern::Constructor { name, args } => Pattern::Constructor {
            name: name.clone(),
            args: args.iter().map(|p| subst_syntax_pattern(p, subst)).collect(),
        },
        Pattern::Ident(s) => Pattern::Ident(s.clone()),
        Pattern::Field { base, field } => Pattern::Field { base: base.clone(), field: field.clone() },
        Pattern::Place { root, steps } => Pattern::Place {
            root: root.clone(),
            steps: steps.iter().map(|s| match s {
                PlaceStep::Index(i) => PlaceStep::Index(Box::new(subst_syntax_expr(i, subst))),
                PlaceStep::Field(f) => PlaceStep::Field(f.clone()),
            }).collect(),
        },
        Pattern::Wildcard => Pattern::Wildcard,
    }
}

/// Exhaustive over `Expr` (`DS:EXT-GW5-196`).
pub(super) fn subst_syntax_expr(expr: &Spanned<Expr>, subst: &BTreeMap<String, Spanned<Expr>>) -> Spanned<Expr> {
    if subst.is_empty() {
        return expr.clone();
    }
    let node = match &expr.node {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => expr.node.clone(),
        Expr::Ident(name) => {
            if let Some(repl) = subst.get(name) {
                return repl.clone();
            }
            Expr::Ident(name.clone())
        }
        Expr::Field { base, field } => {
            // Support tuple projection `ch.0`, `ch.1`, `ch.2` when `ch` is substituted with a tuple.
            if let Expr::Ident(bname) = &base.node {
                if let Some(Spanned {
                    node: Expr::Tuple(elems),
                    ..
                }) = subst.get(bname)
                {
                    if let Ok(idx) = field.parse::<usize>() {
                        if let Some(el) = elems.get(idx) {
                            return el.clone();
                        }
                    }
                }
            }
            Expr::Field {
                base: Box::new(subst_syntax_expr(base, subst)),
                field: field.clone(),
            }
        }
        Expr::Index { base, index } => {
            if let (Expr::Ident(bname), Expr::Int(idx)) = (&base.node, &index.node) {
                if *idx >= 0 {
                    if let Some(Spanned {
                        node: Expr::Tuple(elems),
                        ..
                    }) = subst.get(bname)
                    {
                        if let Some(el) = elems.get(*idx as usize) {
                            return el.clone();
                        }
                    }
                }
            }
            Expr::Index {
                base: Box::new(subst_syntax_expr(base, subst)),
                index: Box::new(subst_syntax_expr(index, subst)),
            }
        }
        Expr::Slice { base, start, end, inclusive } => Expr::Slice {
            base: Box::new(subst_syntax_expr(base, subst)),
            start: start.as_ref().map(|s| Box::new(subst_syntax_expr(s, subst))),
            end: end.as_ref().map(|e| Box::new(subst_syntax_expr(e, subst))),
            inclusive: *inclusive,
        },
        Expr::Range {
            start,
            end,
            inclusive,
        } => Expr::Range {
            start: Box::new(subst_syntax_expr(start, subst)),
            end: Box::new(subst_syntax_expr(end, subst)),
            inclusive: *inclusive,
        },
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(subst_syntax_expr(inner, subst)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(subst_syntax_expr(lhs, subst)),
            rhs: Box::new(subst_syntax_expr(rhs, subst)),
        },
        Expr::Call {
            callee,
            using,
            args,
        } => Expr::Call {
            callee: Box::new(subst_syntax_expr(callee, subst)),
            using: using
                .iter()
                .map(|(k, v)| (k.clone(), subst_syntax_expr(v, subst)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_syntax_expr(&a.value, subst),
                })
                .collect(),
        },
        Expr::Tuple(xs) => Expr::Tuple(xs.iter().map(|x| subst_syntax_expr(x, subst)).collect()),
        Expr::List(xs) => Expr::List(xs.iter().map(|x| subst_syntax_expr(x, subst)).collect()),
        Expr::Set(xs) => Expr::Set(xs.iter().map(|x| subst_syntax_expr(x, subst)).collect()),
        Expr::Map(entries) => Expr::Map(
            entries
                .iter()
                .map(|(k, v)| (subst_syntax_expr(k, subst), subst_syntax_expr(v, subst)))
                .collect(),
        ),
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let ni = subst_syntax_expr(iter, subst);
            let mut inner = subst.clone();
            remove_pattern_from_subst(var, &mut inner);
            Expr::ListComp {
                elem: Box::new(subst_syntax_expr(elem, &inner)),
                var: subst_syntax_pattern(var, subst),
                iter: Box::new(ni),
                filter: filter
                    .as_ref()
                    .map(|f| Box::new(subst_syntax_expr(f, &inner))),
            }
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let ni = subst_syntax_expr(iter, subst);
            let mut inner = subst.clone();
            remove_pattern_from_subst(var, &mut inner);
            Expr::SetComp {
                elem: Box::new(subst_syntax_expr(elem, &inner)),
                var: subst_syntax_pattern(var, subst),
                iter: Box::new(ni),
                filter: filter
                    .as_ref()
                    .map(|f| Box::new(subst_syntax_expr(f, &inner))),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(subst_syntax_expr(cond, subst)),
            then_expr: Box::new(subst_syntax_expr(then_expr, subst)),
            else_expr: Box::new(subst_syntax_expr(else_expr, subst)),
        },
        Expr::InlineSample(inner) => Expr::InlineSample(Box::new(subst_syntax_expr(inner, subst))),
        Expr::Card(inner) => Expr::Card(Box::new(subst_syntax_expr(inner, subst))),
        Expr::Prob(inner) => Expr::Prob(Box::new(subst_syntax_expr(inner, subst))),
        Expr::Realizes { proto, func } => Expr::Realizes {
            proto: Box::new(subst_syntax_expr(proto, subst)),
            func: Box::new(subst_syntax_expr(func, subst)),
        },
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => Expr::Indiff {
            construction: Box::new(subst_syntax_expr(construction, subst)),
            ideal: Box::new(subst_syntax_expr(ideal, subst)),
            simulator: simulator
                .as_ref()
                .map(|s| Box::new(subst_syntax_expr(s, subst))),
        },
        Expr::Lambda { params, body } => {
            let mut inner_subst = subst.clone();
            for p in params {
                inner_subst.remove(&p.name);
            }
            let new_body = match body {
                LambdaBody::Expr(e) => LambdaBody::Expr(Box::new(subst_syntax_expr(e, &inner_subst))),
                LambdaBody::Block(bs) => {
                    let mut s = inner_subst;
                    LambdaBody::Block(subst_syntax_stmts(bs, &mut s))
                }
            };
            Expr::Lambda {
                params: params.clone(),
                body: new_body,
            }
        }
    };
    Spanned::new(node, expr.span)
}

fn remove_pattern_from_subst(pat: &Pattern, subst: &mut BTreeMap<String, Spanned<Expr>>) {
    let mut idents = Vec::new();
    collect_pattern_bound_idents(pat, &mut idents);
    for id in idents {
        subst.remove(&id);
    }
}

/// Exhaustive over `Stmt` (`DS:EXT-GW5-196`).
pub(super) fn subst_syntax_stmts(
    stmts: &[Spanned<Stmt>],
    subst: &mut BTreeMap<String, Spanned<Expr>>,
) -> Vec<Spanned<Stmt>> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                let new_pat = subst_syntax_pattern(pattern, subst);
                let new_val = subst_syntax_expr(value, subst);
                remove_pattern_from_subst(pattern, subst);
                Stmt::Assign {
                    pattern: new_pat,
                    ty: ty.clone(),
                    value: new_val,
                }
            }
            Stmt::Sample { pattern, ty, dist } => {
                let new_pat = subst_syntax_pattern(pattern, subst);
                let new_dist = subst_syntax_expr(dist, subst);
                remove_pattern_from_subst(pattern, subst);
                Stmt::Sample { pattern: new_pat, ty: ty.clone(), dist: new_dist }
            }
            Stmt::Recv { pattern, ty, source, from_recv } => {
                let new_pat = subst_syntax_pattern(pattern, subst);
                let new_src = subst_syntax_expr(source, subst);
                remove_pattern_from_subst(pattern, subst);
                Stmt::Recv { pattern: new_pat, ty: ty.clone(), source: new_src, from_recv: *from_recv }
            }
            Stmt::Return(e) => Stmt::Return(e.as_ref().map(|ex| subst_syntax_expr(ex, subst))),
            Stmt::Output(e) => Stmt::Output(subst_syntax_expr(e, subst)),
            Stmt::Yield(e) => Stmt::Yield(subst_syntax_expr(e, subst)),
            Stmt::Expr(e) => Stmt::Expr(subst_syntax_expr(e, subst)),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: subst_syntax_expr(cond, subst),
                abort_msg: abort_msg.clone(),
            },
            Stmt::Assert { cond, msg } => Stmt::Assert {
                cond: subst_syntax_expr(cond, subst),
                msg: msg.clone(),
            },
            Stmt::Send { msg, to } => Stmt::Send {
                msg: subst_syntax_expr(msg, subst),
                to: to.clone(),
            },
            Stmt::Deliver { party, msg } => Stmt::Deliver {
                party: party.clone(),
                msg: subst_syntax_expr(msg, subst),
            },
            Stmt::Leak(args) => Stmt::Leak(
                args.iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: subst_syntax_expr(&a.value, subst),
                    })
                    .collect(),
            ),
            Stmt::Abort(msg) => Stmt::Abort(msg.clone()),
            Stmt::Break(val) => Stmt::Break(val.as_ref().map(|e| subst_syntax_expr(e, subst))),
            Stmt::Continue => Stmt::Continue,
            Stmt::Print(es) => Stmt::Print(es.iter().map(|e| subst_syntax_expr(e, subst)).collect()),
            Stmt::Log(es) => Stmt::Log(es.iter().map(|e| subst_syntax_expr(e, subst)).collect()),
            Stmt::StepRound { round } => Stmt::StepRound {
                round: subst_syntax_expr(round, subst),
            },
            Stmt::Time {
                expr,
                iters,
                device,
            } => Stmt::Time {
                expr: subst_syntax_expr(expr, subst),
                iters: iters.as_ref().map(|i| subst_syntax_expr(i, subst)),
                device: device.clone(),
            },
            Stmt::BigO { target, vary } => Stmt::BigO {
                target: subst_syntax_expr(target, subst),
                vary: vary
                    .iter()
                    .map(|(k, v)| (k.clone(), subst_syntax_expr(v, subst)))
                    .collect(),
            },
            Stmt::Plot { args } => Stmt::Plot {
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: subst_syntax_expr(&a.value, subst),
                    })
                    .collect(),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let nc = subst_syntax_expr(cond, subst);
                let mut t_sub = subst.clone();
                let tb = subst_syntax_stmts(then_branch, &mut t_sub);
                let eb = else_branch.as_ref().map(|b| {
                    let mut e_sub = subst.clone();
                    subst_syntax_stmts(b, &mut e_sub)
                });
                Stmt::If {
                    cond: nc,
                    then_branch: tb,
                    else_branch: eb,
                }
            }
            Stmt::For { var, iter, body } => {
                let ni = subst_syntax_expr(iter, subst);
                let nv = subst_syntax_pattern(var, subst);
                let mut l_sub = subst.clone();
                remove_pattern_from_subst(var, &mut l_sub);
                let nb = subst_syntax_stmts(body, &mut l_sub);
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
                let nc = subst_syntax_expr(cond, subst);
                let nei = expected_iters.as_ref().map(|e| subst_syntax_expr(e, subst));
                let mut l_sub = subst.clone();
                let nb = subst_syntax_stmts(body, &mut l_sub);
                Stmt::While {
                    cond: nc,
                    expected_iters: nei,
                    body: nb,
                }
            }
            Stmt::Loop { body } => {
                let mut l_sub = subst.clone();
                Stmt::Loop {
                    body: subst_syntax_stmts(body, &mut l_sub),
                }
            }
            Stmt::Match { scrutinee, arms } => {
                let ns = subst_syntax_expr(scrutinee, subst);
                let new_arms = arms
                    .iter()
                    .map(|(pat, ab)| {
                        let np = subst_syntax_pattern(pat, subst);
                        let mut a_sub = subst.clone();
                        remove_pattern_from_subst(pat, &mut a_sub);
                        (np, subst_syntax_stmts(ab, &mut a_sub))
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

