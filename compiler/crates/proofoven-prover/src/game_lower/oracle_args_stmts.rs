use proofoven_syntax::{Spanned, Stmt};

use super::canon_ir::CanonExpr;
use super::oracle_args_expr::collect_oracle_call_args_expr;

/// Exhaustive collector over `Stmt` (`DS:EXT-GW5-196`).
pub(super) fn collect_oracle_call_args_stmts(
    stmts: &[Spanned<Stmt>],
    oracle_param: &str,
    in_loop: bool,
    saw_loop_call: &mut bool,
    out: &mut Vec<Vec<CanonExpr>>,
    all_const: &mut bool,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. }
            | Stmt::Output(value)
            | Stmt::Yield(value)
            | Stmt::Expr(value)
            | Stmt::Send { msg: value, .. }
            | Stmt::Deliver { msg: value, .. }
            | Stmt::Break(Some(value))
            | Stmt::StepRound { round: value } => {
                collect_oracle_call_args_expr(
                    &value.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::Sample { dist, .. } => {
                collect_oracle_call_args_expr(
                    &dist.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::Recv { source, .. } => {
                collect_oracle_call_args_expr(
                    &source.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::Return(Some(e)) => {
                collect_oracle_call_args_expr(
                    &e.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
            Stmt::Leak(args) | Stmt::Plot { args } => {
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
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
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
            Stmt::Time { expr, iters, .. } => {
                collect_oracle_call_args_expr(
                    &expr.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
                if let Some(i) = iters {
                    collect_oracle_call_args_expr(
                        &i.node,
                        oracle_param,
                        in_loop,
                        saw_loop_call,
                        out,
                        all_const,
                    );
                }
            }
            Stmt::BigO { target, vary } => {
                collect_oracle_call_args_expr(
                    &target.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
                for (_, e) in vary {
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
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_oracle_call_args_expr(
                    &cond.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_oracle_call_args_expr(
                    &cond.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
                collect_oracle_call_args_stmts(
                    then_branch,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
                if let Some(eb) = else_branch {
                    collect_oracle_call_args_stmts(
                        eb,
                        oracle_param,
                        in_loop,
                        saw_loop_call,
                        out,
                        all_const,
                    );
                }
            }
            Stmt::For { iter, body, .. } => {
                collect_oracle_call_args_expr(
                    &iter.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
                collect_oracle_call_args_stmts(
                    body,
                    oracle_param,
                    true,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                collect_oracle_call_args_expr(
                    &cond.node,
                    oracle_param,
                    true,
                    saw_loop_call,
                    out,
                    all_const,
                );
                if let Some(ei) = expected_iters {
                    collect_oracle_call_args_expr(
                        &ei.node,
                        oracle_param,
                        in_loop,
                        saw_loop_call,
                        out,
                        all_const,
                    );
                }
                collect_oracle_call_args_stmts(
                    body,
                    oracle_param,
                    true,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::Loop { body } => {
                collect_oracle_call_args_stmts(
                    body,
                    oracle_param,
                    true,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            Stmt::Match { scrutinee, arms } => {
                collect_oracle_call_args_expr(
                    &scrutinee.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
                for (_, body) in arms {
                    collect_oracle_call_args_stmts(
                        body,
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
}

