use proofoven_syntax::{Pattern, Spanned, Stmt};

use super::canon_ir::{CanonExpr, CanonStmt};
use super::lower_expr::{lower_syntax_expr_with_counter, pattern_primary_name};
use super::lower_patterns::{emit_pattern_assign, lower_match_arm_stmts, lower_pattern_tag};

pub fn lower_syntax_stmts(stmts: &[Spanned<Stmt>]) -> Vec<CanonStmt> {
    let mut tmp_counter = 0usize;
    lower_syntax_stmts_with_counter(stmts, &mut tmp_counter)
}

pub(super) fn lower_syntax_stmts_with_counter(
    stmts: &[Spanned<Stmt>],
    tmp_counter: &mut usize,
) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                let rhs = lower_syntax_expr_with_counter(&value.node, tmp_counter);
                emit_pattern_assign(pattern, rhs, &mut out, tmp_counter);
            }
            Stmt::Sample { pattern, dist, .. } => {
                let d = lower_syntax_expr_with_counter(&dist.node, tmp_counter);
                if matches!(
                    pattern,
                    Pattern::Index { .. }
                        | Pattern::Field { .. }
                        | Pattern::Place { .. }
                        | Pattern::Tuple(_)
                ) {
                    let tmp = format!("$samp_tmp${}", *tmp_counter);
                    *tmp_counter += 1;
                    out.push(CanonStmt::Sample {
                        var: tmp.clone(),
                        dist: d,
                    });
                    emit_pattern_assign(pattern, CanonExpr::Var(tmp), &mut out, tmp_counter);
                } else {
                    out.push(CanonStmt::Sample {
                        var: pattern_primary_name(pattern),
                        dist: d,
                    });
                }
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let src = lower_syntax_expr_with_counter(&source.node, tmp_counter);
                if matches!(
                    pattern,
                    Pattern::Index { .. }
                        | Pattern::Field { .. }
                        | Pattern::Place { .. }
                        | Pattern::Tuple(_)
                ) {
                    let tmp = format!("$recv_tmp${}", *tmp_counter);
                    *tmp_counter += 1;
                    out.push(CanonStmt::Recv {
                        var: tmp.clone(),
                        source: src,
                    });
                    emit_pattern_assign(pattern, CanonExpr::Var(tmp), &mut out, tmp_counter);
                } else {
                    out.push(CanonStmt::Recv {
                        var: pattern_primary_name(pattern),
                        source: src,
                    });
                }
            }
            Stmt::Return(e) => {
                out.push(CanonStmt::Return(
                    e.as_ref()
                        .map(|x| lower_syntax_expr_with_counter(&x.node, tmp_counter)),
                ));
            }
            Stmt::Output(e) | Stmt::Yield(e) => {
                out.push(CanonStmt::Return(Some(lower_syntax_expr_with_counter(
                    &e.node,
                    tmp_counter,
                ))));
            }
            Stmt::Verify { cond, abort_msg } => {
                out.push(CanonStmt::Verify {
                    cond: lower_syntax_expr_with_counter(&cond.node, tmp_counter),
                    abort_msg: abort_msg.clone(),
                });
            }
            Stmt::Assert { cond, msg } => {
                out.push(CanonStmt::Verify {
                    cond: lower_syntax_expr_with_counter(&cond.node, tmp_counter),
                    abort_msg: msg.clone(),
                });
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                out.push(CanonStmt::If {
                    cond: lower_syntax_expr_with_counter(&cond.node, tmp_counter),
                    then_branch: lower_syntax_stmts_with_counter(then_branch, tmp_counter),
                    else_branch: else_branch
                        .as_deref()
                        .map(|eb| lower_syntax_stmts_with_counter(eb, tmp_counter))
                        .unwrap_or_default(),
                });
            }
            Stmt::For { var, iter, body } => {
                out.push(CanonStmt::For {
                    var: pattern_primary_name(var),
                    iter: lower_syntax_expr_with_counter(&iter.node, tmp_counter),
                    body: lower_syntax_stmts_with_counter(body, tmp_counter),
                });
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                out.push(CanonStmt::While {
                    cond: lower_syntax_expr_with_counter(&cond.node, tmp_counter),
                    expected_iters: expected_iters
                        .as_ref()
                        .map(|e| lower_syntax_expr_with_counter(&e.node, tmp_counter)),
                    body: lower_syntax_stmts_with_counter(body, tmp_counter),
                });
            }
            Stmt::Send { msg, to } => {
                out.push(CanonStmt::Send {
                    to: to.clone(),
                    msg: lower_syntax_expr_with_counter(&msg.node, tmp_counter),
                });
            }
            Stmt::Expr(e) => {
                out.push(CanonStmt::EffectExpr(lower_syntax_expr_with_counter(
                    &e.node,
                    tmp_counter,
                )));
            }
            // R3-PRV-03 + DS:EXT-GW5-131: Never silently drop control-flow / leakage / abort
            // statements and never Debug-stringify match-arm statements!
            Stmt::Match { scrutinee, arms } => {
                let mut match_arms = Vec::with_capacity(arms.len());
                for (pat, body) in arms {
                    let body_stmts = lower_syntax_stmts_with_counter(body, tmp_counter);
                    match_arms.push(CanonExpr::Call {
                        callee: "$match_arm".to_string(),
                        args: vec![lower_pattern_tag(pat), lower_match_arm_stmts(&body_stmts)],
                    });
                }
                out.push(CanonStmt::EffectExpr(CanonExpr::StmtMatch {
                    scrutinee: Box::new(lower_syntax_expr_with_counter(
                        &scrutinee.node,
                        tmp_counter,
                    )),
                    arms: match_arms,
                }));
            }
            Stmt::Abort(msg) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_abort".to_string(),
                    args: vec![CanonExpr::Str(
                        msg.clone().unwrap_or_else(|| "abort".to_string()),
                    )],
                }));
            }
            Stmt::Leak(args) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_leak".to_string(),
                    args: args
                        .iter()
                        .map(|a| lower_syntax_expr_with_counter(&a.value.node, tmp_counter))
                        .collect(),
                }));
            }
            Stmt::Deliver { party, msg } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_deliver".to_string(),
                    args: vec![
                        CanonExpr::Str(format!("$party${party}")),
                        lower_syntax_expr_with_counter(&msg.node, tmp_counter),
                    ],
                }));
            }
            Stmt::Loop { body } => {
                let body_stmts = lower_syntax_stmts_with_counter(body, tmp_counter);
                out.push(CanonStmt::While {
                    cond: CanonExpr::Bool(true),
                    expected_iters: None,
                    body: body_stmts,
                });
            }
            Stmt::Break(val) => {
                let args = val
                    .as_ref()
                    .map(|e| vec![lower_syntax_expr_with_counter(&e.node, tmp_counter)])
                    .unwrap_or_default();
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_break".to_string(),
                    args,
                }));
            }
            Stmt::Continue => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_continue".to_string(),
                    args: Vec::new(),
                }));
            }
            Stmt::Print(args) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_print".to_string(),
                    args: args
                        .iter()
                        .map(|e| lower_syntax_expr_with_counter(&e.node, tmp_counter))
                        .collect(),
                }));
            }
            Stmt::Log(args) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_log".to_string(),
                    args: args
                        .iter()
                        .map(|e| lower_syntax_expr_with_counter(&e.node, tmp_counter))
                        .collect(),
                }));
            }
            Stmt::StepRound { round } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_step_round".to_string(),
                    args: vec![lower_syntax_expr_with_counter(&round.node, tmp_counter)],
                }));
            }
            Stmt::Time { expr, .. } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_time".to_string(),
                    args: vec![lower_syntax_expr_with_counter(&expr.node, tmp_counter)],
                }));
            }
            Stmt::BigO { target, .. } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_bigo".to_string(),
                    args: vec![lower_syntax_expr_with_counter(&target.node, tmp_counter)],
                }));
            }
            Stmt::Plot { args } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_plot".to_string(),
                    args: args
                        .iter()
                        .map(|a| lower_syntax_expr_with_counter(&a.value.node, tmp_counter))
                        .collect(),
                }));
            }
        }
    }
    out
}

