use std::collections::BTreeSet;

use proofoven_ir::DiagnosticEnvelope;
use proofoven_syntax::{GamePatch, Span, Spanned, Stmt};

use super::context::ProofContext;
use super::helpers_ast::{collect_pattern_idents, collect_expr_idents};

impl<'a> ProofContext<'a> {
    pub(super) fn check_game_patch_secret_escape(
        &self,
        patch: &Spanned<GamePatch>,
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        target_func: Option<&str>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match &patch.node {
            GamePatch::Replace { replacement, .. } => {
                // Only inspect `replacement` (simulator / hybrid substitution); `target` is the real-world expr being replaced.
                let mut lb = local_bound.clone();
                self.check_expr_secret_escape(
                    &replacement.node,
                    replacement.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    &mut lb,
                    has_failure,
                    diags,
                );
            }
            GamePatch::OnHandler { args, guard, body, .. } => {
                let mut handler_bound = local_bound.clone();
                for a in args {
                    collect_expr_idents(&a.node, &mut handler_bound);
                }
                if let Some(g) = guard {
                    self.check_expr_secret_escape(
                        &g.node,
                        g.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        &mut handler_bound,
                        has_failure,
                        diags,
                    );
                }
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    target_func,
                    &mut handler_bound,
                    has_failure,
                    diags,
                );
            }
            GamePatch::Stmt(stmt) => {
                self.check_stmt_secret_escape(
                    stmt,
                    patch.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
        }
    }

    pub(super) fn check_stmts_secret_escape(
        &self,
        stmts: &[Spanned<Stmt>],
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        target_func: Option<&str>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for s in stmts {
            self.check_stmt_secret_escape(
                &s.node,
                s.span,
                case_name,
                corrupted_parties,
                target_func,
                local_bound,
                has_failure,
                diags,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_stmt_secret_escape(
        &self,
        stmt: &Stmt,
        span: Span,
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        target_func: Option<&str>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                self.check_expr_secret_escape(
                    &value.node,
                    value.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_bound.extend(bound);
            }
            Stmt::Sample { pattern, dist, .. } => {
                self.check_expr_secret_escape(
                    &dist.node,
                    dist.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_bound.extend(bound);
            }
            Stmt::Recv { pattern, source, .. } => {
                self.check_expr_secret_escape(
                    &source.node,
                    source.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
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
            | Stmt::Assert { cond: e, .. } => {
                self.check_expr_secret_escape(
                    &e.node,
                    e.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Return(Some(e)) => {
                self.check_expr_secret_escape(
                    &e.node,
                    e.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Print(exprs) | Stmt::Log(exprs) => {
                for e in exprs {
                    self.check_expr_secret_escape(
                        &e.node,
                        e.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.check_expr_secret_escape(
                        &a.value.node,
                        a.value.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::Break(Some(e)) => {
                self.check_expr_secret_escape(
                    &e.node,
                    e.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {
                let _ = span;
            }
            Stmt::StepRound { round } => {
                self.check_expr_secret_escape(
                    &round.node,
                    round.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Time { expr, iters, .. } => {
                self.check_expr_secret_escape(
                    &expr.node,
                    expr.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                if let Some(it) = iters {
                    self.check_expr_secret_escape(
                        &it.node,
                        it.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::BigO { target, vary } => {
                self.check_expr_secret_escape(
                    &target.node,
                    target.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                for (_, v) in vary {
                    self.check_expr_secret_escape(
                        &v.node,
                        v.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::For { var, iter, body } => {
                self.check_expr_secret_escape(
                    &iter.node,
                    iter.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut loop_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_bound.extend(bound);
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    target_func,
                    &mut loop_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.check_expr_secret_escape(
                    &cond.node,
                    cond.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                if let Some(ei) = expected_iters {
                    self.check_expr_secret_escape(
                        &ei.node,
                        ei.span,
                        case_name,
                        corrupted_parties,
                        target_func,
                        local_bound,
                        has_failure,
                        diags,
                    );
                }
                let mut loop_bound = local_bound.clone();
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    target_func,
                    &mut loop_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::Loop { body } => {
                let mut loop_bound = local_bound.clone();
                self.check_stmts_secret_escape(
                    body,
                    case_name,
                    corrupted_parties,
                    target_func,
                    &mut loop_bound,
                    has_failure,
                    diags,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.check_expr_secret_escape(
                    &cond.node,
                    cond.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                let mut tb = local_bound.clone();
                self.check_stmts_secret_escape(
                    then_branch,
                    case_name,
                    corrupted_parties,
                    target_func,
                    &mut tb,
                    has_failure,
                    diags,
                );
                if let Some(eb) = else_branch {
                    let mut elb = local_bound.clone();
                    self.check_stmts_secret_escape(
                        eb,
                        case_name,
                        corrupted_parties,
                        target_func,
                        &mut elb,
                        has_failure,
                        diags,
                    );
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.check_expr_secret_escape(
                    &scrutinee.node,
                    scrutinee.span,
                    case_name,
                    corrupted_parties,
                    target_func,
                    local_bound,
                    has_failure,
                    diags,
                );
                for (pat, arm_body) in arms {
                    let mut ab = local_bound.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    ab.extend(bound);
                    self.check_stmts_secret_escape(
                        arm_body,
                        case_name,
                        corrupted_parties,
                        target_func,
                        &mut ab,
                        has_failure,
                        diags,
                    );
                }
            }
        }
    }

}
