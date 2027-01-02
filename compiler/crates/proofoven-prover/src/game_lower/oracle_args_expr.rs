use proofoven_syntax::{Expr, LambdaBody, Param, Spanned, Stmt};

use super::canon_ir::CanonExpr;
use super::inline_reduction::inline_assumption_into_reduction_variants;
use super::lower_expr::{collect_pattern_bound_idents, lower_syntax_expr};
use super::oracle_args_stmts::collect_oracle_call_args_stmts;

/// Capture-avoiding alpha-renaming and inlining of an assumption game (`assump_stmts`)
/// into a `reduction` body (`red_params`, `red_body`).
///
/// Supports both:
/// - Challenge-value parameter passing (`reduction Red(ch) for DDH(G): (pk, c1, z) = ch; ...`)
/// - Functional-oracle parameter passing (`reduction Red(f) for PRF: y = f(r); ...`)
pub fn inline_assumption_into_reduction(
    assump_stmts: &[Spanned<Stmt>],
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
) -> Vec<Spanned<Stmt>> {
    inline_assumption_into_reduction_variants(assump_stmts, red_params, red_body)
        .into_iter()
        .next()
        .unwrap_or_else(|| red_body.to_vec())
}

/// Check whether `expr` is a concrete constant literal (no variables/calls).
fn is_concrete_const_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => true,
        Expr::Unary { expr: inner, .. } => is_concrete_const_expr(&inner.node),
        Expr::Tuple(xs) | Expr::List(xs) => xs.iter().all(|x| is_concrete_const_expr(&x.node)),
        _ => false,
    }
}

/// Collect all call-argument lists to `oracle_param` inside `stmts`, tracking whether
/// any call occurs inside a loop (`For`/`While`/`Loop`).
/// Exhaustive collector over `Expr` (`DS:EXT-GW5-196`).
pub(super) fn collect_oracle_call_args_expr(
    expr: &Expr,
    oracle_param: &str,
    in_loop: bool,
    saw_loop_call: &mut bool,
    out: &mut Vec<Vec<CanonExpr>>,
    all_const: &mut bool,
) {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => {}
        Expr::Call {
            callee,
            using,
            args,
        } => {
            for (_, v) in using {
                collect_oracle_call_args_expr(
                    &v.node,
                    oracle_param,
                    true,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            for a in args {
                collect_oracle_call_args_expr(
                    &a.value.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            if matches!(&callee.node, Expr::Ident(id) if id == oracle_param) {
                if in_loop {
                    *saw_loop_call = true;
                }
                if !args.iter().all(|a| is_concrete_const_expr(&a.value.node)) {
                    *all_const = false;
                }
                out.push(args.iter().map(|a| lower_syntax_expr(&a.value.node)).collect());
            } else {
                collect_oracle_call_args_expr(
                    &callee.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_oracle_call_args_expr(
                &inner.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_oracle_call_args_expr(
                &lhs.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            collect_oracle_call_args_expr(
                &rhs.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_oracle_call_args_expr(
                    &x.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_oracle_call_args_expr(
                    &k.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
                collect_oracle_call_args_expr(
                    &v.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            collect_oracle_call_args_expr(
                &iter.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            let mut bound = Vec::new();
            collect_pattern_bound_idents(var, &mut bound);
            if !bound.iter().any(|b| b == oracle_param) {
                collect_oracle_call_args_expr(
                    &elem.node,
                    oracle_param,
                    true,
                    saw_loop_call,
                    out,
                    all_const,
                );
                if let Some(f) = filter {
                    collect_oracle_call_args_expr(
                        &f.node,
                        oracle_param,
                        true,
                        saw_loop_call,
                        out,
                        all_const,
                    );
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_oracle_call_args_expr(
                &cond.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            collect_oracle_call_args_expr(
                &then_expr.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            collect_oracle_call_args_expr(
                &else_expr.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
        }
        Expr::Field { base, .. } => {
            collect_oracle_call_args_expr(
                &base.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
        }
        Expr::Index { base, index } => {
            collect_oracle_call_args_expr(
                &base.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            collect_oracle_call_args_expr(
                &index.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_oracle_call_args_expr(
                &base.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            if let Some(s) = start {
                collect_oracle_call_args_expr(
                    &s.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            if let Some(e) = end {
                collect_oracle_call_args_expr(
                    &e.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
        }
        Expr::Range { start, end, .. } => {
            collect_oracle_call_args_expr(
                &start.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            collect_oracle_call_args_expr(
                &end.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
        }
        Expr::Lambda { params, body } => {
            if !params.iter().any(|p| p.name == oracle_param) {
                match body {
                    LambdaBody::Expr(e) => collect_oracle_call_args_expr(
                        &e.node,
                        oracle_param,
                        true,
                        saw_loop_call,
                        out,
                        all_const,
                    ),
                    LambdaBody::Block(bs) => collect_oracle_call_args_stmts(
                        bs,
                        oracle_param,
                        true,
                        saw_loop_call,
                        out,
                        all_const,
                    ),
                }
            }
        }
        Expr::Realizes { proto, func } => {
            collect_oracle_call_args_expr(
                &proto.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            collect_oracle_call_args_expr(
                &func.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_oracle_call_args_expr(
                &construction.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            collect_oracle_call_args_expr(
                &ideal.node,
                oracle_param,
                in_loop,
                saw_loop_call,
                out,
                all_const,
            );
            if let Some(sim) = simulator {
                collect_oracle_call_args_expr(
                    &sim.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
        }
    }
}

