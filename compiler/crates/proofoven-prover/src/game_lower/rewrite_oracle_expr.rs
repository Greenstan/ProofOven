use proofoven_syntax::{CallArg, Expr, LambdaBody, Pattern, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::assumptions::{call_expr, ident_expr, sp_stmt};
use super::lower_expr::collect_pattern_bound_idents;
use super::rewrite_oracle_stmts::{OracleReplacement, rewrite_oracle_calls_in_pattern, rewrite_oracle_calls_in_stmts};
use super::syntax_subst::{fresh_ch_name, subst_syntax_expr};

/// Exhaustive oracle-call substitution over `Expr` (`DS:EXT-GW5-196`).
/// Flags `has_residual = true` if `oracle_param` escapes as a first-class value, appears inside
/// `using` bindings, or triggers `FreshSample` hoisting inside a lazy/conditional/loop context.
pub(super) fn rewrite_oracle_calls_in_expr(
    expr: &Spanned<Expr>,
    oracle_param: &str,
    repl: &OracleReplacement,
    lifted_samples: &mut Vec<Spanned<Stmt>>,
    forbidden: &mut BTreeSet<String>,
    in_lazy: bool,
    has_residual: &mut bool,
) -> Spanned<Expr> {
    let node = match &expr.node {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => expr.node.clone(),
        Expr::Ident(id) => {
            if id == oracle_param {
                // Escaping / non-call reference to oracle parameter (`g = f`, `return f`, etc.)!
                *has_residual = true;
            }
            Expr::Ident(id.clone())
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let new_using: Vec<(String, Spanned<Expr>)> = using
                .iter()
                .map(|(k, v)| {
                    if k == oracle_param {
                        *has_residual = true;
                    }
                    (
                        k.clone(),
                        rewrite_oracle_calls_in_expr(
                            v,
                            oracle_param,
                            repl,
                            lifted_samples,
                            forbidden,
                            true,
                            has_residual,
                        ),
                    )
                })
                .collect();
            let new_args: Vec<CallArg> = args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: rewrite_oracle_calls_in_expr(
                        &a.value,
                        oracle_param,
                        repl,
                        lifted_samples,
                        forbidden,
                        in_lazy,
                        has_residual,
                    ),
                })
                .collect();
            if matches!(&callee.node, Expr::Ident(c) if c == oracle_param) {
                if !new_using.is_empty() {
                    *has_residual = true;
                }
                let first_arg = new_args
                    .first()
                    .map(|a| a.value.clone())
                    .unwrap_or_else(|| ident_expr("x"));
                return match repl {
                    OracleReplacement::Template {
                        query_var,
                        template,
                    } => {
                        let mut m = BTreeMap::new();
                        m.insert(query_var.clone(), first_arg);
                        subst_syntax_expr(template, &m)
                    }
                    OracleReplacement::FreshSample { dist } => {
                        if in_lazy {
                            *has_residual = true;
                            return expr.clone();
                        }
                        let fresh = fresh_ch_name("o", forbidden);
                        lifted_samples.push(sp_stmt(Stmt::Sample {
                            pattern: Pattern::Ident(fresh.clone()),
                            ty: None,
                            dist: dist.clone(),
                        }));
                        ident_expr(&fresh)
                    }
                    OracleReplacement::RandomFn(rname) => {
                        let arg_exprs = new_args.into_iter().map(|a| a.value).collect();
                        call_expr(rname, arg_exprs)
                    }
                };
            }
            Expr::Call {
                callee: Box::new(rewrite_oracle_calls_in_expr(
                    callee,
                    oracle_param,
                    repl,
                    lifted_samples,
                    forbidden,
                    in_lazy,
                    has_residual,
                )),
                using: new_using,
                args: new_args,
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_oracle_calls_in_expr(
                inner,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_oracle_calls_in_expr(
                lhs,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
            rhs: Box::new(rewrite_oracle_calls_in_expr(
                rhs,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(rewrite_oracle_calls_in_expr(
                base,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(rewrite_oracle_calls_in_expr(
                base,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
            index: Box::new(rewrite_oracle_calls_in_expr(
                index,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
        },
        Expr::Slice {
            base,
            start,
            end,
            inclusive,
        } => Expr::Slice {
            base: Box::new(rewrite_oracle_calls_in_expr(
                base,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
            start: start.as_ref().map(|s| {
                Box::new(rewrite_oracle_calls_in_expr(
                    s,
                    oracle_param,
                    repl,
                    lifted_samples,
                    forbidden,
                    in_lazy,
                    has_residual,
                ))
            }),
            end: end.as_ref().map(|e| {
                Box::new(rewrite_oracle_calls_in_expr(
                    e,
                    oracle_param,
                    repl,
                    lifted_samples,
                    forbidden,
                    in_lazy,
                    has_residual,
                ))
            }),
            inclusive: *inclusive,
        },
        Expr::Range {
            start,
            end,
            inclusive,
        } => Expr::Range {
            start: Box::new(rewrite_oracle_calls_in_expr(
                start,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
            end: Box::new(rewrite_oracle_calls_in_expr(
                end,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
            inclusive: *inclusive,
        },
        Expr::Tuple(xs) => Expr::Tuple(
            xs.iter()
                .map(|x| {
                    rewrite_oracle_calls_in_expr(
                        x,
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
        Expr::List(xs) => Expr::List(
            xs.iter()
                .map(|x| {
                    rewrite_oracle_calls_in_expr(
                        x,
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
        Expr::Set(xs) => Expr::Set(
            xs.iter()
                .map(|x| {
                    rewrite_oracle_calls_in_expr(
                        x,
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
        Expr::Map(entries) => Expr::Map(
            entries
                .iter()
                .map(|(k, v)| {
                    (
                        rewrite_oracle_calls_in_expr(
                            k,
                            oracle_param,
                            repl,
                            lifted_samples,
                            forbidden,
                            in_lazy,
                            has_residual,
                        ),
                        rewrite_oracle_calls_in_expr(
                            v,
                            oracle_param,
                            repl,
                            lifted_samples,
                            forbidden,
                            in_lazy,
                            has_residual,
                        ),
                    )
                })
                .collect(),
        ),
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let ni = rewrite_oracle_calls_in_expr(
                iter,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            );
            let nv = rewrite_oracle_calls_in_pattern(
                var,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            );
            let mut bound = Vec::new();
            collect_pattern_bound_idents(var, &mut bound);
            if bound.iter().any(|b| b == oracle_param) {
                Expr::ListComp {
                    elem: elem.clone(),
                    var: nv,
                    iter: Box::new(ni),
                    filter: filter.clone(),
                }
            } else {
                Expr::ListComp {
                    elem: Box::new(rewrite_oracle_calls_in_expr(
                        elem,
                        oracle_param,
                        repl,
                        lifted_samples,
                        forbidden,
                        true,
                        has_residual,
                    )),
                    var: nv,
                    iter: Box::new(ni),
                    filter: filter.as_ref().map(|f| {
                        Box::new(rewrite_oracle_calls_in_expr(
                            f,
                            oracle_param,
                            repl,
                            lifted_samples,
                            forbidden,
                            true,
                            has_residual,
                        ))
                    }),
                }
            }
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let ni = rewrite_oracle_calls_in_expr(
                iter,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            );
            let nv = rewrite_oracle_calls_in_pattern(
                var,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            );
            let mut bound = Vec::new();
            collect_pattern_bound_idents(var, &mut bound);
            if bound.iter().any(|b| b == oracle_param) {
                Expr::SetComp {
                    elem: elem.clone(),
                    var: nv,
                    iter: Box::new(ni),
                    filter: filter.clone(),
                }
            } else {
                Expr::SetComp {
                    elem: Box::new(rewrite_oracle_calls_in_expr(
                        elem,
                        oracle_param,
                        repl,
                        lifted_samples,
                        forbidden,
                        true,
                        has_residual,
                    )),
                    var: nv,
                    iter: Box::new(ni),
                    filter: filter.as_ref().map(|f| {
                        Box::new(rewrite_oracle_calls_in_expr(
                            f,
                            oracle_param,
                            repl,
                            lifted_samples,
                            forbidden,
                            true,
                            has_residual,
                        ))
                    }),
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(rewrite_oracle_calls_in_expr(
                cond,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                in_lazy,
                has_residual,
            )),
            then_expr: Box::new(rewrite_oracle_calls_in_expr(
                then_expr,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                true,
                has_residual,
            )),
            else_expr: Box::new(rewrite_oracle_calls_in_expr(
                else_expr,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                true,
                has_residual,
            )),
        },
        Expr::InlineSample(inner) => Expr::InlineSample(Box::new(rewrite_oracle_calls_in_expr(
            inner,
            oracle_param,
            repl,
            lifted_samples,
            forbidden,
            in_lazy,
            has_residual,
        ))),
        Expr::Card(inner) => Expr::Card(Box::new(rewrite_oracle_calls_in_expr(
            inner,
            oracle_param,
            repl,
            lifted_samples,
            forbidden,
            in_lazy,
            has_residual,
        ))),
        Expr::Prob(inner) => Expr::Prob(Box::new(rewrite_oracle_calls_in_expr(
            inner,
            oracle_param,
            repl,
            lifted_samples,
            forbidden,
            true,
            has_residual,
        ))),
        Expr::Realizes { proto, func } => Expr::Realizes {
            proto: Box::new(rewrite_oracle_calls_in_expr(
                proto,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                true,
                has_residual,
            )),
            func: Box::new(rewrite_oracle_calls_in_expr(
                func,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                true,
                has_residual,
            )),
        },
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => Expr::Indiff {
            construction: Box::new(rewrite_oracle_calls_in_expr(
                construction,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                true,
                has_residual,
            )),
            ideal: Box::new(rewrite_oracle_calls_in_expr(
                ideal,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
                true,
                has_residual,
            )),
            simulator: simulator.as_ref().map(|s| {
                Box::new(rewrite_oracle_calls_in_expr(
                    s,
                    oracle_param,
                    repl,
                    lifted_samples,
                    forbidden,
                    true,
                    has_residual,
                ))
            }),
        },
        Expr::Lambda { params, body } => {
            if params.iter().any(|p| p.name == oracle_param) {
                Expr::Lambda {
                    params: params.clone(),
                    body: body.clone(),
                }
            } else {
                let new_body = match body {
                    LambdaBody::Expr(e) => LambdaBody::Expr(Box::new(rewrite_oracle_calls_in_expr(
                        e,
                        oracle_param,
                        repl,
                        lifted_samples,
                        forbidden,
                        true,
                        has_residual,
                    ))),
                    LambdaBody::Block(bs) => LambdaBody::Block(rewrite_oracle_calls_in_stmts(
                        bs,
                        oracle_param,
                        repl,
                        forbidden,
                        true,
                        has_residual,
                    )),
                };
                Expr::Lambda {
                    params: params.clone(),
                    body: new_body,
                }
            }
        }
    };
    Spanned::new(node, expr.span)
}

