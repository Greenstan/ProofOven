//! Forbidden-construct scanning for Tier C inverse derivation.

use proofoven_syntax::*;

use super::types::{Deriver, NotInvertible};
use super::ast_math::{callee_ident, is_probabilistic_builtin};

impl<'a> Deriver<'a> {
    // ------------------------------------------------------------------
    // Rejected constructs
    // ------------------------------------------------------------------
    pub(super) fn scan_forbidden(&self, stmt: &Stmt, span: Span) -> Result<(), NotInvertible> {
        match stmt {
            Stmt::Sample { .. } => Err(NotInvertible::new(
                "randomness (`<-$`) cannot be inverted",
                span,
            )),
            Stmt::While { .. } => Err(NotInvertible::new(
                "`while` loops are outside the Tier C reversible subset",
                span,
            )),
            Stmt::Loop { .. } => Err(NotInvertible::new(
                "`loop` statements are outside the Tier C reversible subset",
                span,
            )),
            Stmt::Assign { value, .. } => self.scan_expr_forbidden(&value.node, span),
            Stmt::Return(Some(e)) | Stmt::Expr(e) => self.scan_expr_forbidden(&e.node, span),
            Stmt::For { body, .. } => {
                for s in body {
                    self.scan_forbidden(&s.node, s.span)?;
                }
                Ok(())
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    self.scan_forbidden(&s.node, s.span)?;
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        self.scan_forbidden(&s.node, s.span)?;
                    }
                }
                Ok(())
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        self.scan_forbidden(&s.node, s.span)?;
                    }
                }
                Ok(())
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                self.scan_expr_forbidden(&cond.node, span)
            }
            _ => Ok(()),
        }
    }

    fn scan_expr_forbidden(&self, expr: &Expr, span: Span) -> Result<(), NotInvertible> {
        match expr {
            Expr::InlineSample(_) => Err(NotInvertible::new(
                "randomness (`<-$`/sample) cannot be inverted",
                span,
            )),
            Expr::Call { callee, args, .. } => {
                if let Some(name) = callee_ident(callee) {
                    if is_probabilistic_builtin(&name) {
                        return Err(NotInvertible::new(
                            format!("call to randomized builtin `{name}` cannot be inverted"),
                            span,
                        ));
                    }
                }
                self.scan_expr_forbidden(&callee.node, span)?;
                for a in args {
                    self.scan_expr_forbidden(&a.value.node, span)?;
                }
                Ok(())
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr_forbidden(&lhs.node, span)?;
                self.scan_expr_forbidden(&rhs.node, span)
            }
            Expr::Unary { expr, .. } => self.scan_expr_forbidden(&expr.node, span),
            Expr::Field { base, .. } => self.scan_expr_forbidden(&base.node, span),
            Expr::Index { base, index } => {
                self.scan_expr_forbidden(&base.node, span)?;
                self.scan_expr_forbidden(&index.node, span)
            }
            Expr::Slice { base, start, end, .. } => {
                self.scan_expr_forbidden(&base.node, span)?;
                if let Some(s) = start {
                    self.scan_expr_forbidden(&s.node, span)?;
                }
                if let Some(e) = end {
                    self.scan_expr_forbidden(&e.node, span)?;
                }
                Ok(())
            }
            Expr::Range { start, end, .. } => {
                self.scan_expr_forbidden(&start.node, span)?;
                self.scan_expr_forbidden(&end.node, span)
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr_forbidden(&x.node, span)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

}
