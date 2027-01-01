//! Callable tracing, expression inversion, and tabulation checks.

use num_bigint::BigInt;
use num_traits::Zero;
use proofoven_syntax::*;

use super::types::{Deriver, FnDecl, NotInvertible, TraceRule, TyKind};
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
                    if !self.param_has_small_tab_domain(&fd.params[0]) {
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

    pub(super) fn param_has_small_tab_domain(&self, p: &Param) -> bool {
        match self.resolve_ty(p.ty.as_ref(), 0) {
            TyKind::Byte => true,
            TyKind::Bits(w) => (1..=16).contains(&w),
            TyKind::Ring(n) => n > BigInt::zero() && n <= BigInt::from(65_536u32),
            _ => false,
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
