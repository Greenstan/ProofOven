use proofoven_syntax::{CallArg, Expr, Pattern, Spanned, Stmt};
use std::collections::BTreeSet;

use super::assumptions::sp_expr;
use super::lower_expr::collect_pattern_bound_idents;
use super::rewrite_oracle_expr::rewrite_oracle_calls_in_expr;

pub(super) fn split_assump_prefix_and_return(stmts: &[Spanned<Stmt>]) -> (Vec<Spanned<Stmt>>, Spanned<Expr>) {
    let mut prefix = Vec::new();
    let mut ret_expr = sp_expr(Expr::Int(0));
    for (idx, s) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match &s.node {
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) if is_last => {
                ret_expr = e.clone();
            }
            Stmt::Expr(e) if is_last => {
                ret_expr = e.clone();
            }
            _ => prefix.push(s.clone()),
        }
    }
    (prefix, ret_expr)
}

#[derive(Clone)]
pub(super) enum OracleReplacement {
    /// Replace `f(arg)` with `template[query_var := arg]`.
    Template {
        query_var: String,
        template: Spanned<Expr>,
    },
    /// Replace each `f(arg)` with a fresh local sample `__ch_o_i <-$ dist` lifted before the stmt.
    FreshSample { dist: Spanned<Expr> },
    /// Replace `f(arg)` with `R(arg)`.
    RandomFn(String),
}

pub(super) fn rewrite_oracle_calls_in_pattern(
    pat: &Pattern,
    oracle_param: &str,
    repl: &OracleReplacement,
    lifted_samples: &mut Vec<Spanned<Stmt>>,
    forbidden: &mut BTreeSet<String>,
    in_lazy: bool,
    has_residual: &mut bool,
) -> Pattern {
    match pat {
        Pattern::Index { base, index } => {
            if base == oracle_param {
                *has_residual = true;
            }
            Pattern::Index {
                base: base.clone(),
                index: Box::new(rewrite_oracle_calls_in_expr(
                    index,
                    oracle_param,
                    repl,
                    lifted_samples,
                    forbidden,
                    in_lazy,
                    has_residual,
                )),
            }
        }
        Pattern::Field { base, field } => {
            if base == oracle_param {
                *has_residual = true;
            }
            Pattern::Field {
                base: base.clone(),
                field: field.clone(),
            }
        }
        Pattern::Place { root, steps } => {
            if root == oracle_param {
                *has_residual = true;
            }
            Pattern::Place {
                root: root.clone(),
                steps: steps
                    .iter()
                    .map(|step| match step {
                        proofoven_syntax::PlaceStep::Index(index) => {
                            proofoven_syntax::PlaceStep::Index(Box::new(
                                rewrite_oracle_calls_in_expr(
                                    index,
                                    oracle_param,
                                    repl,
                                    lifted_samples,
                                    forbidden,
                                    in_lazy,
                                    has_residual,
                                ),
                            ))
                        }
                        proofoven_syntax::PlaceStep::Field(f) => {
                            proofoven_syntax::PlaceStep::Field(f.clone())
                        }
                    })
                    .collect(),
            }
        }
        Pattern::Literal(e) => Pattern::Literal(Box::new(rewrite_oracle_calls_in_expr(
            e,
            oracle_param,
            repl,
            lifted_samples,
            forbidden,
            in_lazy,
            has_residual,
        ))),
        Pattern::Tuple(ps) => Pattern::Tuple(
            ps.iter()
                .map(|p| {
                    rewrite_oracle_calls_in_pattern(
                        p,
                        oracle_param,
                        repl,
                        lifted_samples,
                        forbidden,
                        in_lazy,
                        has_residual,
                    )
                })
                .collect(),
        ),
        Pattern::Constructor { name, args } => Pattern::Constructor {
            name: name.clone(),
            args: args
                .iter()
                .map(|p| {
                    rewrite_oracle_calls_in_pattern(
                        p,
                        oracle_param,
                        repl,
                        lifted_samples,
                        forbidden,
                        in_lazy,
                        has_residual,
                    )
                })
                .collect(),
        },
        Pattern::Ident(s) => Pattern::Ident(s.clone()),
        Pattern::Wildcard => Pattern::Wildcard,
    }
}

/// Exhaustive oracle-call substitution over `Stmt` (`DS:EXT-GW5-196`).
pub(super) fn rewrite_oracle_calls_in_stmts(
    stmts: &[Spanned<Stmt>],
    oracle_param: &str,
    repl: &OracleReplacement,
    forbidden: &mut BTreeSet<String>,
    in_lazy: bool,
    has_residual: &mut bool,
) -> Vec<Spanned<Stmt>> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let mut lifted = Vec::new();
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => Stmt::Assign {
                pattern: rewrite_oracle_calls_in_pattern(
                    pattern,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                ty: ty.clone(),
                value: rewrite_oracle_calls_in_expr(
                    value,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
            },
            Stmt::Sample { pattern, ty, dist } => Stmt::Sample {
                pattern: rewrite_oracle_calls_in_pattern(
                    pattern,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                ty: ty.clone(),
                dist: rewrite_oracle_calls_in_expr(
                    dist,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
            },
            Stmt::Recv {
                pattern,
                ty,
                source,
                from_recv,
            } => Stmt::Recv {
                pattern: rewrite_oracle_calls_in_pattern(
                    pattern,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                ty: ty.clone(),
                source: rewrite_oracle_calls_in_expr(
                    source,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                from_recv: *from_recv,
            },
            Stmt::Return(e) => Stmt::Return(e.as_ref().map(|ex| {
                rewrite_oracle_calls_in_expr(
                    ex,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                )
            })),
            Stmt::Output(e) => Stmt::Output(rewrite_oracle_calls_in_expr(
                e,
                oracle_param,
                repl,
                &mut lifted,
                forbidden,
                in_lazy,
                has_residual,
            )),
            Stmt::Yield(e) => Stmt::Yield(rewrite_oracle_calls_in_expr(
                e,
                oracle_param,
                repl,
                &mut lifted,
                forbidden,
                in_lazy,
                has_residual,
            )),
            Stmt::Expr(e) => Stmt::Expr(rewrite_oracle_calls_in_expr(
                e,
                oracle_param,
                repl,
                &mut lifted,
                forbidden,
                in_lazy,
                has_residual,
            )),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: rewrite_oracle_calls_in_expr(
                    cond,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                abort_msg: abort_msg.clone(),
            },
            Stmt::Assert { cond, msg } => Stmt::Assert {
                cond: rewrite_oracle_calls_in_expr(
                    cond,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                msg: msg.clone(),
            },
            Stmt::Send { msg, to } => Stmt::Send {
                msg: rewrite_oracle_calls_in_expr(
                    msg,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                to: to.clone(),
            },
            Stmt::Deliver { party, msg } => Stmt::Deliver {
                party: party.clone(),
                msg: rewrite_oracle_calls_in_expr(
                    msg,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
            },
            Stmt::Leak(args) => Stmt::Leak(
                args.iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: rewrite_oracle_calls_in_expr(
                            &a.value,
                            oracle_param,
                            repl,
                            &mut lifted,
                            forbidden,
                            in_lazy,
                            has_residual,
                        ),
                    })
                    .collect(),
            ),
            Stmt::Abort(msg) => Stmt::Abort(msg.clone()),
            Stmt::Break(val) => Stmt::Break(val.as_ref().map(|e| {
                rewrite_oracle_calls_in_expr(
                    e,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                )
            })),
            Stmt::Continue => Stmt::Continue,
            Stmt::Print(es) => Stmt::Print(
                es.iter()
                    .map(|e| {
                        rewrite_oracle_calls_in_expr(
                            e,
                            oracle_param,
                            repl,
                            &mut lifted,
                            forbidden,
                            in_lazy,
                            has_residual,
                        )
                    })
                    .collect(),
            ),
            Stmt::Log(es) => Stmt::Log(
                es.iter()
                    .map(|e| {
                        rewrite_oracle_calls_in_expr(
                            e,
                            oracle_param,
                            repl,
                            &mut lifted,
                            forbidden,
                            in_lazy,
                            has_residual,
                        )
                    })
                    .collect(),
            ),
            Stmt::StepRound { round } => Stmt::StepRound {
                round: rewrite_oracle_calls_in_expr(
                    round,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
            },
            Stmt::Time {
                expr,
                iters,
                device,
            } => Stmt::Time {
                expr: rewrite_oracle_calls_in_expr(
                    expr,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                iters: iters.as_ref().map(|i| {
                    rewrite_oracle_calls_in_expr(
                        i,
                        oracle_param,
                        repl,
                        &mut lifted,
                        forbidden,
                        in_lazy,
                        has_residual,
                    )
                }),
                device: device.clone(),
            },
            Stmt::BigO { target, vary } => Stmt::BigO {
                target: rewrite_oracle_calls_in_expr(
                    target,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                vary: vary
                    .iter()
                    .map(|(k, v)| {
                        (
                            k.clone(),
                            rewrite_oracle_calls_in_expr(
                                v,
                                oracle_param,
                                repl,
                                &mut lifted,
                                forbidden,
                                in_lazy,
                                has_residual,
                            ),
                        )
                    })
                    .collect(),
            },
            Stmt::Plot { args } => Stmt::Plot {
                args: args
                    .iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: rewrite_oracle_calls_in_expr(
                            &a.value,
                            oracle_param,
                            repl,
                            &mut lifted,
                            forbidden,
                            in_lazy,
                            has_residual,
                        ),
                    })
                    .collect(),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => Stmt::If {
                cond: rewrite_oracle_calls_in_expr(
                    cond,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                ),
                then_branch: rewrite_oracle_calls_in_stmts(
                    then_branch,
                    oracle_param,
                    repl,
                    forbidden,
                    true,
                    has_residual,
                ),
                else_branch: else_branch.as_ref().map(|eb| {
                    rewrite_oracle_calls_in_stmts(
                        eb,
                        oracle_param,
                        repl,
                        forbidden,
                        true,
                        has_residual,
                    )
                }),
            },
            Stmt::For { var, iter, body } => {
                let ni = rewrite_oracle_calls_in_expr(
                    iter,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                );
                let nv = rewrite_oracle_calls_in_pattern(
                    var,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                );
                let mut bound = Vec::new();
                collect_pattern_bound_idents(var, &mut bound);
                let nb = if bound.iter().any(|b| b == oracle_param) {
                    body.clone()
                } else {
                    rewrite_oracle_calls_in_stmts(
                        body,
                        oracle_param,
                        repl,
                        forbidden,
                        true,
                        has_residual,
                    )
                };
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
            } => Stmt::While {
                cond: rewrite_oracle_calls_in_expr(
                    cond,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    true,
                    has_residual,
                ),
                expected_iters: expected_iters.as_ref().map(|e| {
                    rewrite_oracle_calls_in_expr(
                        e,
                        oracle_param,
                        repl,
                        &mut lifted,
                        forbidden,
                        in_lazy,
                        has_residual,
                    )
                }),
                body: rewrite_oracle_calls_in_stmts(
                    body,
                    oracle_param,
                    repl,
                    forbidden,
                    true,
                    has_residual,
                ),
            },
            Stmt::Loop { body } => Stmt::Loop {
                body: rewrite_oracle_calls_in_stmts(
                    body,
                    oracle_param,
                    repl,
                    forbidden,
                    true,
                    has_residual,
                ),
            },
            Stmt::Match { scrutinee, arms } => {
                let ns = rewrite_oracle_calls_in_expr(
                    scrutinee,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                    in_lazy,
                    has_residual,
                );
                let new_arms = arms
                    .iter()
                    .map(|(pat, ab)| {
                        let np = rewrite_oracle_calls_in_pattern(
                            pat,
                            oracle_param,
                            repl,
                            &mut lifted,
                            forbidden,
                            in_lazy,
                            has_residual,
                        );
                        let mut bound = Vec::new();
                        collect_pattern_bound_idents(pat, &mut bound);
                        let nab = if bound.iter().any(|b| b == oracle_param) {
                            ab.clone()
                        } else {
                            rewrite_oracle_calls_in_stmts(
                                ab,
                                oracle_param,
                                repl,
                                forbidden,
                                true,
                                has_residual,
                            )
                        };
                        (np, nab)
                    })
                    .collect();
                Stmt::Match {
                    scrutinee: ns,
                    arms: new_arms,
                }
            }
        };
        out.extend(lifted);
        out.push(Spanned::new(new_node, s.span));
    }
    out
}

