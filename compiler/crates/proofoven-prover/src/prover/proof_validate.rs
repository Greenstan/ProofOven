use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{BinOp, Expr, LambdaBody, Span, Spanned, Stmt};

use super::context::ProofContext;
use super::helpers_ast::collect_pattern_idents;
use super::helpers_decls::is_const_zero;
use super::helpers_builtins::is_known_proof_builtin;

impl<'a> ProofContext<'a> {
    /// Spec 14 PRF-05: Validate a statement inside a `proof:` block for constant
    /// division/remainder by zero (`E_TYPE_MISMATCH`) and calls to undefined functions
    /// (`E_NAME_UNDEFINED`).
    pub(super) fn validate_proof_stmt(
        &self,
        stmt: &Stmt,
        span: Span,
        local_bound: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match stmt {
            Stmt::Assign { value, .. } => {
                self.validate_proof_expr(&value.node, value.span, local_bound, diags);
            }
            Stmt::Sample { dist, .. } => {
                self.validate_proof_expr(&dist.node, dist.span, local_bound, diags);
            }
            Stmt::Recv { source, .. } => {
                self.validate_proof_expr(&source.node, source.span, local_bound, diags);
            }
            Stmt::Verify { cond, .. }
            | Stmt::Assert { cond, .. }
            | Stmt::Output(cond)
            | Stmt::Yield(cond)
            | Stmt::Expr(cond)
            | Stmt::Send { msg: cond, .. }
            | Stmt::Deliver { msg: cond, .. }
            | Stmt::StepRound { round: cond } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.validate_proof_expr(&e.node, e.span, local_bound, diags);
            }
            Stmt::Print(exprs) | Stmt::Log(exprs) => {
                for e in exprs {
                    self.validate_proof_expr(&e.node, e.span, local_bound, diags);
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.validate_proof_expr(&a.value.node, a.value.span, local_bound, diags);
                }
            }
            Stmt::For { var, iter, body } => {
                self.validate_proof_expr(&iter.node, iter.span, local_bound, diags);
                let mut loop_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_bound.extend(bound);
                self.validate_proof_stmts(body, &mut loop_bound, diags);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
                if let Some(ei) = expected_iters {
                    self.validate_proof_expr(&ei.node, ei.span, local_bound, diags);
                }
                let mut loop_bound = local_bound.clone();
                self.validate_proof_stmts(body, &mut loop_bound, diags);
            }
            Stmt::Loop { body } => {
                let mut loop_bound = local_bound.clone();
                self.validate_proof_stmts(body, &mut loop_bound, diags);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
                let mut tb = local_bound.clone();
                self.validate_proof_stmts(then_branch, &mut tb, diags);
                if let Some(eb) = else_branch {
                    let mut elb = local_bound.clone();
                    self.validate_proof_stmts(eb, &mut elb, diags);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.validate_proof_expr(&scrutinee.node, scrutinee.span, local_bound, diags);
                for (pat, arm_body) in arms {
                    let mut ab = local_bound.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    ab.extend(bound);
                    self.validate_proof_stmts(arm_body, &mut ab, diags);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                self.validate_proof_expr(&expr.node, expr.span, local_bound, diags);
                if let Some(it) = iters {
                    self.validate_proof_expr(&it.node, it.span, local_bound, diags);
                }
            }
            Stmt::BigO { target, vary } => {
                self.validate_proof_expr(&target.node, target.span, local_bound, diags);
                for (_, v) in vary {
                    self.validate_proof_expr(&v.node, v.span, local_bound, diags);
                }
            }
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Abort(_) | Stmt::Continue => {
                let _ = span;
            }
        }
    }

    pub(super) fn validate_proof_stmts(
        &self,
        stmts: &[Spanned<Stmt>],
        local_bound: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for s in stmts {
            self.validate_proof_stmt(&s.node, s.span, local_bound, diags);
            match &s.node {
                Stmt::Assign { pattern, .. }
                | Stmt::Sample { pattern, .. }
                | Stmt::Recv { pattern, .. } => {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_bound.extend(bound);
                }
                _ => {}
            }
        }
    }

    pub(super) fn validate_proof_expr(
        &self,
        expr: &Expr,
        span: Span,
        local_bound: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match expr {
            Expr::Binary { op, lhs, rhs } => {
                self.validate_proof_expr(&lhs.node, lhs.span, local_bound, diags);
                self.validate_proof_expr(&rhs.node, rhs.span, local_bound, diags);
                if matches!(op, BinOp::Div | BinOp::Mod) && is_const_zero(&rhs.node) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            "division or remainder by zero inside proof statement",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Ensure the divisor inside a proof statement is non-zero."),
                    );
                }
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if let Expr::Ident(fn_name) = &callee.node {
                    let resolved = local_bound.contains(fn_name)
                        || self.known_decls.contains(fn_name)
                        || self.declared_callables.contains(fn_name)
                        || is_known_proof_builtin(fn_name);
                    if !resolved {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_NAME_UNDEFINED",
                                OvenVerdict::Raw,
                                callee.span,
                                format!(
                                    "undefined function '{fn_name}' called inside proof statement"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Declare '{fn_name}', bind it in scope, or import it from `std.*`."
                            )),
                        );
                    }
                } else {
                    self.validate_proof_expr(&callee.node, callee.span, local_bound, diags);
                }
                for (_, u) in using {
                    self.validate_proof_expr(&u.node, u.span, local_bound, diags);
                }
                for a in args {
                    self.validate_proof_expr(&a.value.node, a.value.span, local_bound, diags);
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::InlineSample(inner)
            | Expr::Card(inner)
            | Expr::Prob(inner) => {
                self.validate_proof_expr(&inner.node, inner.span, local_bound, diags);
            }
            Expr::Field { base, .. } => {
                self.validate_proof_expr(&base.node, base.span, local_bound, diags);
            }
            Expr::Index { base, index } => {
                self.validate_proof_expr(&base.node, base.span, local_bound, diags);
                self.validate_proof_expr(&index.node, index.span, local_bound, diags);
            }
            Expr::Slice {
                base, start, end, ..
            } => {
                self.validate_proof_expr(&base.node, base.span, local_bound, diags);
                if let Some(s) = start {
                    self.validate_proof_expr(&s.node, s.span, local_bound, diags);
                }
                if let Some(e) = end {
                    self.validate_proof_expr(&e.node, e.span, local_bound, diags);
                }
            }
            Expr::Range { start, end, .. } => {
                self.validate_proof_expr(&start.node, start.span, local_bound, diags);
                self.validate_proof_expr(&end.node, end.span, local_bound, diags);
            }
            Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
                for it in items {
                    self.validate_proof_expr(&it.node, it.span, local_bound, diags);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.validate_proof_expr(&k.node, k.span, local_bound, diags);
                    self.validate_proof_expr(&v.node, v.span, local_bound, diags);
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
                self.validate_proof_expr(&iter.node, iter.span, local_bound, diags);
                let mut inner_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                inner_bound.extend(bound);
                self.validate_proof_expr(&elem.node, elem.span, &inner_bound, diags);
                if let Some(f) = filter {
                    self.validate_proof_expr(&f.node, f.span, &inner_bound, diags);
                }
            }
            Expr::Lambda { params, body } => {
                let mut inner_bound = local_bound.clone();
                for p in params {
                    inner_bound.insert(p.name.clone());
                }
                match body {
                    LambdaBody::Expr(e) => {
                        self.validate_proof_expr(&e.node, e.span, &inner_bound, diags);
                    }
                    LambdaBody::Block(stmts) => {
                        self.validate_proof_stmts(stmts, &mut inner_bound, diags);
                    }
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.validate_proof_expr(&cond.node, cond.span, local_bound, diags);
                self.validate_proof_expr(&then_expr.node, then_expr.span, local_bound, diags);
                self.validate_proof_expr(&else_expr.node, else_expr.span, local_bound, diags);
            }
            Expr::Realizes { proto, func } => {
                self.validate_proof_expr(&proto.node, proto.span, local_bound, diags);
                self.validate_proof_expr(&func.node, func.span, local_bound, diags);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.validate_proof_expr(&construction.node, construction.span, local_bound, diags);
                self.validate_proof_expr(&ideal.node, ideal.span, local_bound, diags);
                if let Some(sim) = simulator {
                    self.validate_proof_expr(&sim.node, sim.span, local_bound, diags);
                }
            }
            _ => {}
        }
    }
}
