//! Algebraic, multiplier, exponent, and concat/slice inversion helpers.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use proofoven_syntax::*;

use super::types::{Deriver, NotInvertible, Target, TyKind};
use super::ast_math::{callee_ident, euler_phi_and_squarefree, gf_inv_const, mod_inv_big, sp};

impl<'a> Deriver<'a> {
    pub(super) fn require_ring_arith(
        &self,
        target: &Target,
        op: &str,
        span: Span,
    ) -> Result<(), NotInvertible> {
        let ty = self.target_type(target);
        match ty {
            // Plain Int addition/subtraction is bijective over arbitrary-precision
            // integers; typed rings/words/fields are required only when modulo
            // reduction is involved (rejected with a hint in the `%` rule).
            TyKind::Ring(_)
            | TyKind::GF { .. }
            | TyKind::Word(_)
            | TyKind::Byte
            | TyKind::Int
            | TyKind::Unknown => Ok(()),
            _ => Err(NotInvertible::new(
                format!("`{op}` inverse requires a ring/word/field/integer operand"),
                span,
            )),
        }
    }

    pub(super) fn is_matrix_expr(&self, expr: &Spanned<Expr>) -> bool {
        match &expr.node {
            Expr::Ident(n) => {
                if matches!(self.var_types.get(n), Some(TyKind::Matrix)) {
                    return true;
                }
                self.expr_is_matrix_const(n, 0)
            }
            Expr::Call { callee, .. } => callee_ident(callee).as_deref() == Some("Matrix"),
            _ => false,
        }
    }

    fn expr_is_matrix_const(&self, name: &str, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        let Some(e) = self.ctx.consts.get(name) else {
            return false;
        };
        match &e.node {
            Expr::Call { callee, .. } => callee_ident(callee).as_deref() == Some("Matrix"),
            Expr::Ident(n) => self.expr_is_matrix_const(n, depth + 1),
            _ => false,
        }
    }

    pub(super) fn invert_multiplier(
        &mut self,
        other: &Spanned<Expr>,
        target: &Target,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        let tty = self.target_type(target);
        let oty = self.expr_ty(other);
        let modulus = tty.ring_modulus().or_else(|| oty.ring_modulus());
        if let Some(c) = self.eval_const_bigint(other) {
            let gf_info = match &tty {
                TyKind::GF { deg, poly } => Some((*deg, *poly)),
                _ => match &oty {
                    TyKind::GF { deg, poly } => Some((*deg, *poly)),
                    _ => None,
                },
            };
            if let Some((deg, poly)) = gf_info {
                let mask: u128 = if deg >= 64 {
                    u64::MAX as u128
                } else {
                    (1u128 << deg) - 1
                };
                let a = c.mod_floor(&BigInt::from(mask + 1)).to_u64().unwrap_or(0) as u128;
                if a == 0 {
                    return Err(NotInvertible::new(
                        "field multiplier is not a unit (zero is not invertible)",
                        span,
                    ));
                }
                let inv = gf_inv_const(a, deg, poly);
                if inv == 0 {
                    return Err(NotInvertible::new(
                        "field multiplier has no inverse",
                        span,
                    ));
                }
                return Ok(sp(Expr::Int(inv as i128)));
            }
            if let Some(m) = modulus {
                if m <= BigInt::zero() {
                    return Err(NotInvertible::new(
                        "invalid ring modulus for multiplication",
                        span,
                    ));
                }
                let cm = c.mod_floor(&m);
                let g = cm.gcd(&m);
                if !g.is_one() {
                    return Err(NotInvertible::new(
                        format!(
                            "multiplier {c} is not a unit modulo {m} (gcd = {g}); multiplication is not a bijection"
                        ),
                        span,
                    ));
                }
                let inv = mod_inv_big(&cm, &m);
                return Ok(sp(Expr::Int(inv.to_i128().unwrap_or(0))));
            }
            return Err(NotInvertible::new(
                "multiplication on plain Int/unknown type is not guaranteed invertible; use a typed Z(n)/Word(w)/field",
                span,
            ));
        }
        match tty {
            TyKind::Ring(_) | TyKind::GF { .. } | TyKind::Word(_) | TyKind::Byte => {
                Ok(sp(Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: Box::new(other.clone()),
                }))
            }
            _ => Err(NotInvertible::new(
                "multiplication by a context value requires a typed ring/word/field operand",
                span,
            )),
        }
    }

    pub(super) fn invert_power_exponent(
        &mut self,
        other: &Spanned<Expr>,
        target: &Target,
        span: Span,
    ) -> Result<i128, NotInvertible> {
        let e = self.eval_const_i128(other).ok_or_else(|| {
            NotInvertible::new(
                "power-map inversion requires a constant exponent `e` (e.g. `x^7`)",
                span,
            )
        })?;
        if e <= 0 {
            return Err(NotInvertible::new(
                "power-map inversion requires a positive exponent",
                span,
            ));
        }
        if e == 1 {
            return Ok(1);
        }
        let tty = self.target_type(target);
        let order: BigInt = match tty {
            TyKind::GF { deg, .. } => (BigInt::one() << deg as usize) - BigInt::one(),
            TyKind::Ring(n) => {
                let (phi, squarefree) = euler_phi_and_squarefree(&n).ok_or_else(|| {
                    NotInvertible::new(
                        format!("cannot determine multiplicative group order for modulus {n}"),
                        span,
                    )
                })?;
                if !squarefree {
                    return Err(NotInvertible::new(
                        format!(
                            "power map `x^{e}` is not bijective modulo non-squarefree {n}"
                        ),
                        span,
                    ));
                }
                phi
            }
            TyKind::Word(w) => {
                if w >= 2 {
                    return Err(NotInvertible::new(
                        format!(
                            "power map `x^{e}` is not bijective on Word({w}) (modulus 2^{w} is not squarefree)"
                        ),
                        span,
                    ));
                }
                BigInt::one()
            }
            TyKind::Byte => {
                return Err(NotInvertible::new(
                    format!(
                        "power map `x^{e}` is not bijective on Byte (modulus 256 is not squarefree)"
                    ),
                    span,
                ));
            }
            _ => {
                return Err(NotInvertible::new(
                    "power-map inversion requires a field or ring with a known group order",
                    span,
                ));
            }
        };
        let eb = BigInt::from(e).mod_floor(&order);
        if order.is_one() {
            return Ok(1);
        }
        let g = eb.gcd(&order);
        if !g.is_one() {
            return Err(NotInvertible::new(
                format!(
                    "exponent {e} is not coprime to group order {order}; power map is not bijective"
                ),
                span,
            ));
        }
        let d = mod_inv_big(&eb, &order);
        d.to_i128()
            .ok_or_else(|| NotInvertible::new("inverse exponent out of range", span))
    }

    pub(super) fn invert_concat_slice(
        &mut self,
        other: &Spanned<Expr>,
        target_is_lhs: bool,
        target: &Target,
        value_expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        let ty = self.target_type(target);
        let other_ty = self.expr_ty(other);
        let bits = |t: &TyKind| -> Option<u32> {
            match t {
                TyKind::Bits(w) | TyKind::Word(w) => Some(*w),
                TyKind::Byte => Some(8),
                _ => None,
            }
        };
        if let (Some(w), Some(wo)) = (bits(&ty), bits(&other_ty)) {
            let start = if target_is_lhs { 0 } else { wo };
            return Ok(sp(Expr::Call {
                callee: Box::new(sp(Expr::Ident("__bit_slice".to_string()))),
                using: Vec::new(),
                args: vec![
                    CallArg {
                        name: None,
                        value: value_expr.clone(),
                    },
                    CallArg {
                        name: None,
                        value: sp(Expr::Int(start as i128)),
                    },
                    CallArg {
                        name: None,
                        value: sp(Expr::Int(w as i128)),
                    },
                ],
            }));
        }
        let bytes_len = |t: &TyKind| -> Option<usize> {
            match t {
                TyKind::Array(inner, Some(len)) if matches!(**inner, TyKind::Byte) => Some(*len),
                _ => None,
            }
        };
        if let (Some(w), Some(wo)) = (bytes_len(&ty), bytes_len(&other_ty)) {
            let start = if target_is_lhs { 0 } else { wo };
            return Ok(sp(Expr::Slice {
                base: Box::new(value_expr.clone()),
                start: Some(Box::new(sp(Expr::Int(start as i128)))),
                end: Some(Box::new(sp(Expr::Int((start + w) as i128)))),
                inclusive: false,
            }));
        }
        Err(NotInvertible::new(
            "concatenation inverse requires statically known bit/byte widths of both operands",
            span,
        ))
    }

}
