use std::collections::BTreeSet;

use proofoven_syntax::{Spanned, Stmt};

use super::context::ProofContext;
use super::helpers_ast::collect_pattern_idents;

impl<'a> ProofContext<'a> {
    pub(super) fn scan_stmts_for_secret_escapes(
        &self,
        stmts: &[Spanned<Stmt>],
        corrupted_parties: &BTreeSet<String>,
        honest_secrets: &BTreeSet<String>,
        honest_parties: &BTreeSet<String>,
        target_func: Option<&str>,
        local_bound: &mut BTreeSet<String>,
        out: &mut Vec<(String, &'static str)>,
    ) {
        for s in stmts {
            match &s.node {
                Stmt::Assign { pattern, value, .. } => {
                    self.scan_expr_for_secret_escapes(
                        &value.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_bound.extend(bound);
                }
                Stmt::Sample { pattern, dist, .. } => {
                    self.scan_expr_for_secret_escapes(
                        &dist.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_bound.extend(bound);
                }
                Stmt::Recv { pattern, source, .. } => {
                    self.scan_expr_for_secret_escapes(
                        &source.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_bound.extend(bound);
                }
                Stmt::Output(e)
                | Stmt::Yield(e)
                | Stmt::Expr(e)
                | Stmt::Send { msg: e, .. }
                | Stmt::Deliver { msg: e, .. }
                | Stmt::Verify { cond: e, .. }
                | Stmt::Assert { cond: e, .. }
                | Stmt::StepRound { round: e } => {
                    self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
                Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                    self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
                Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
                Stmt::Print(exprs) | Stmt::Log(exprs) => {
                    for e in exprs {
                        self.scan_expr_for_secret_escapes(
                            &e.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::Leak(args) | Stmt::Plot { args } => {
                    for a in args {
                        self.scan_expr_for_secret_escapes(
                            &a.value.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::Time { expr, iters, .. } => {
                    self.scan_expr_for_secret_escapes(
                        &expr.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    if let Some(it) = iters {
                        self.scan_expr_for_secret_escapes(
                            &it.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::BigO { target, vary } => {
                    self.scan_expr_for_secret_escapes(
                        &target.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    for (_, v) in vary {
                        self.scan_expr_for_secret_escapes(
                            &v.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                }
                Stmt::For { var, iter, body } => {
                    self.scan_expr_for_secret_escapes(
                        &iter.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut loop_bound = local_bound.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(var, &mut bound);
                    loop_bound.extend(bound);
                    self.scan_stmts_for_secret_escapes(
                        body,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut loop_bound,
                        out,
                    );
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
                } => {
                    self.scan_expr_for_secret_escapes(
                        &cond.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    if let Some(ei) = expected_iters {
                        self.scan_expr_for_secret_escapes(
                            &ei.node,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            local_bound,
                            out,
                        );
                    }
                    let mut loop_bound = local_bound.clone();
                    self.scan_stmts_for_secret_escapes(
                        body,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut loop_bound,
                        out,
                    );
                }
                Stmt::Loop { body } => {
                    let mut loop_bound = local_bound.clone();
                    self.scan_stmts_for_secret_escapes(
                        body,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut loop_bound,
                        out,
                    );
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    self.scan_expr_for_secret_escapes(
                        &cond.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    let mut tb = local_bound.clone();
                    self.scan_stmts_for_secret_escapes(
                        then_branch,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &mut tb,
                        out,
                    );
                    if let Some(eb) = else_branch {
                        let mut elb = local_bound.clone();
                        self.scan_stmts_for_secret_escapes(
                            eb,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            &mut elb,
                            out,
                        );
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    self.scan_expr_for_secret_escapes(
                        &scrutinee.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    for (pat, arm_body) in arms {
                        let mut ab = local_bound.clone();
                        let mut bound = Vec::new();
                        collect_pattern_idents(pat, &mut bound);
                        ab.extend(bound);
                        self.scan_stmts_for_secret_escapes(
                            arm_body,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            &mut ab,
                            out,
                        );
                    }
                }
            }
        }
    }

}
