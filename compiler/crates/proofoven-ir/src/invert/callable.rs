//! Callable tracing, expression inversion, and small-domain bijection checks.

use proofoven_syntax::*;

use super::types::{Deriver, FnDecl, NotInvertible, TraceRule};
use super::ast_math::sp;
use super::derive::derive_inverse_inner;

impl<'a> Deriver<'a> {
    pub(super) fn trace_callable_rule(&self, expr: &Spanned<Expr>) -> TraceRule {
        match &expr.node {
            Expr::Ident(name) if self.ctx.sboxes.contains(name) => {
                if let Some(tbl) = self.ctx.sbox_tables.get(name) {
                    TraceRule::Sbox { table: tbl.clone() }
                } else {
                    TraceRule::Unsupported(format!("sbox `{name}` has no table for kernel inverse"))
                }
            }
            Expr::Ident(name) => {
                if let Some(fd) = self.ctx.functions.get(name) {
                    if let Some(wrt) = fd.params.first().map(|p| p.name.as_str()) {
                        if let Some(Ok(table)) =
                            self.verify_small_domain_bijection(fd, wrt, expr.span)
                        {
                            return TraceRule::Sbox { table };
                        }
                    }
                }
                TraceRule::Unsupported("callable map inverse not supported by derived kernel".to_string())
            }
            _ => TraceRule::Unsupported("callable map inverse not supported by derived kernel".to_string()),
        }
    }


    pub(super) fn invert_callable_expr(
        &mut self,
        expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        match &expr.node {
            Expr::Unary {
                op: UnaryOp::Inv,
                expr: inner,
            } => Ok((**inner).clone()),
            Expr::Ident(name) => {
                if self.ctx.sboxes.contains(name) {
                    return Ok(sp(Expr::Unary {
                        op: UnaryOp::Inv,
                        expr: Box::new(expr.clone()),
                    }));
                }
                if let Some(fd) = self.ctx.functions.get(name).cloned() {
                    if fd.params.is_empty() {
                        return Err(NotInvertible::new(
                            format!("function `{name}` has no parameter to invert"),
                            span,
                        ));
                    }
                    let wrt = fd.params[0].name.clone();
                    if let Some(res) = self.verify_small_domain_bijection(&fd, &wrt, span) {
                        res?;
                    } else {
                        self.ensure_fn_invertible(&fd, &wrt, span)?;
                    }
                    return Ok(sp(Expr::Unary {
                        op: UnaryOp::Inv,
                        expr: Box::new(expr.clone()),
                    }));
                }
                Err(NotInvertible::new(
                    format!("callable `{name}` used in map/comprehension has no known inverse"),
                    span,
                ))
            }
            _ => Err(NotInvertible::new(
                "callable expression in map/comprehension has no known Tier C inverse",
                span,
            )),
        }
    }

    pub(super) fn ensure_fn_invertible(
        &mut self,
        fd: &FnDecl,
        wrt: &str,
        span: Span,
    ) -> Result<(), NotInvertible> {
        if self.stack.contains(&fd.name) {
            return Err(NotInvertible::new(
                format!("recursive inversion dependency on `{}`", fd.name),
                span,
            ));
        }
        derive_inverse_inner(fd, wrt, self.ctx, self.stack)?;
        Ok(())
    }

}
