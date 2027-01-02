//! Expression-level inverse transformation (`invert_transform`).

use proofoven_syntax::*;

use super::types::{Deriver, NotInvertible, Target, TraceRule, TyKind};
use super::ast_math::sp;

impl<'a> Deriver<'a> {
    // ------------------------------------------------------------------
    // Expression inversion
    // ------------------------------------------------------------------
    pub(super) fn invert_transform(
        &mut self,
        expr: &Spanned<Expr>,
        target: &Target,
        value_expr: Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        if self.is_target_leaf(expr, target) {
            return Ok(value_expr);
        }
        if !self.target_depends(expr, target) {
            return Err(NotInvertible::new(
                format!(
                    "expression does not depend on data variable `{}`",
                    target.var()
                ),
                span,
            ));
        }
        match &expr.node {
            Expr::Binary { op, lhs, rhs } => {
                let ld = self.target_depends(lhs, target);
                let rd = self.target_depends(rhs, target);
                if ld && rd {
                    return Err(NotInvertible::new(
                        "non-linear data dependency (both operands depend on the data path)",
                        span,
                    ));
                }
                if !ld && !rd {
                    return Err(NotInvertible::new("no data dependency", span));
                }
                let (inner, other) = if ld {
                    (lhs.as_ref(), rhs.as_ref())
                } else {
                    (rhs.as_ref(), lhs.as_ref())
                };
                let mut rule: Option<TraceRule> = None;
                let next_val = match op {
                    BinOp::Xor => {
                        if self.target_is_list(target) {
                            rule = Some(TraceRule::XorList { other: other.clone() });
                        } else {
                            rule = Some(TraceRule::XorScalar { other: other.clone() });
                        }
                        sp(Expr::Binary {
                            op: BinOp::Xor,
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(other.clone()),
                        })
                    }
                    BinOp::Add => {
                        self.require_ring_arith(target, "+", span)?;
                        if let Some(q) = self.target_modulus(target) {
                            rule = Some(TraceRule::AddMod {
                                q,
                                other: other.clone(),
                                lhs_data: ld,
                            });
                        } else {
                            self.trace_unsupported("add without typed modular ring");
                        }
                        sp(Expr::Binary {
                            op: BinOp::Sub,
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(other.clone()),
                        })
                    }
                    BinOp::Sub => {
                        self.require_ring_arith(target, "-", span)?;
                        if let Some(q) = self.target_modulus(target) {
                            rule = Some(TraceRule::SubMod {
                                q,
                                other: other.clone(),
                                lhs_data: ld,
                            });
                        } else {
                            self.trace_unsupported("sub without typed modular ring");
                        }
                        if ld {
                            sp(Expr::Binary {
                                op: BinOp::Add,
                                lhs: Box::new(value_expr.clone()),
                                rhs: Box::new(other.clone()),
                            })
                        } else {
                            sp(Expr::Binary {
                                op: BinOp::Sub,
                                lhs: Box::new(other.clone()),
                                rhs: Box::new(value_expr.clone()),
                            })
                        }
                    }
                    BinOp::Mul => {
                        self.trace_unsupported("multiplication inverse rule not in derived kernel lemma set");
                        if self.is_matrix_expr(other) {
                            let inv_mat = sp(Expr::Unary {
                                op: UnaryOp::Inv,
                                expr: Box::new(other.clone()),
                            });
                            if ld {
                                sp(Expr::Binary {
                                    op: BinOp::Mul,
                                    lhs: Box::new(value_expr.clone()),
                                    rhs: Box::new(inv_mat),
                                })
                            } else {
                                sp(Expr::Binary {
                                    op: BinOp::Mul,
                                    lhs: Box::new(inv_mat),
                                    rhs: Box::new(value_expr.clone()),
                                })
                            }
                        } else {
                            let inv_mult = self.invert_multiplier(other, target, span)?;
                            sp(Expr::Binary {
                                op: BinOp::Mul,
                                lhs: Box::new(value_expr.clone()),
                                rhs: Box::new(inv_mult),
                            })
                        }
                    }
                    BinOp::Mod => {
                        if !ld {
                            return Err(NotInvertible::new(
                                "modulus depends on the data path; cannot invert",
                                span,
                            ));
                        }
                        let ty = self.expr_ty(lhs);
                        let lhs_mod = match ty {
                            TyKind::Int | TyKind::Unknown => {
                                return Err(NotInvertible::new(
                                    "`%` on plain Int is not invertible (it is only a bijection on a typed ring)",
                                    span,
                                )
                                .with_hint("annotate the parameter as Z(n) (e.g. `Z_26`) instead of plain `Int`"));
                            }
                            TyKind::Ring(ref n) => n.clone(),
                            TyKind::Word(w) => num_bigint::BigInt::from(1u8) << (w as usize),
                            TyKind::Byte => num_bigint::BigInt::from(256u32),
                            TyKind::GF { .. } => {
                                return Err(NotInvertible::new(
                                    "integer modulo on a finite field element is not invertible",
                                    span,
                                ));
                            }
                            _ => {
                                return Err(NotInvertible::new(
                                    "modulo on an untyped/unsupported value is not invertible",
                                    span,
                                ));
                            }
                        };
                        let Some(rhs_mod) = self.eval_const_bigint(rhs) else {
                            return Err(NotInvertible::new(
                                "modulo with non-constant modulus is not guaranteed bijective",
                                span,
                            ));
                        };
                        if rhs_mod != lhs_mod {
                            return Err(NotInvertible::new(
                                format!(
                                    "modulo by {rhs_mod} truncates domain of modulus {lhs_mod} (not bijective)"
                                ),
                                span,
                            ));
                        }
                        value_expr.clone()
                    }
                    BinOp::RotL | BinOp::RotR => {
                        if self.target_is_list(target) {
                            rule = Some(TraceRule::RotList {
                                left: matches!(op, BinOp::RotL),
                                amount: other.clone(),
                            });
                        } else if let Some(width) = self.target_bit_width(target) {
                            rule = Some(TraceRule::RotBits {
                                width,
                                left: matches!(op, BinOp::RotL),
                                amount: other.clone(),
                            });
                        } else {
                            self.trace_unsupported("rotate without known width/list shape");
                        }
                        sp(Expr::Binary {
                            op: if matches!(op, BinOp::RotL) { BinOp::RotR } else { BinOp::RotL },
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(other.clone()),
                        })
                    }
                    BinOp::Pow => {
                        if !ld {
                            return Err(NotInvertible::new(
                                "exponentiation base does not depend on data path",
                                span,
                            ));
                        }
                        self.trace_unsupported("power-map inverse rule not in derived kernel lemma set");
                        let inv_exp = self.invert_power_exponent(other, target, span)?;
                        sp(Expr::Binary {
                            op: BinOp::Pow,
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(sp(Expr::Int(inv_exp))),
                        })
                    }
                    BinOp::Concat => {
                        self.trace_unsupported("concatenation inverse rule not in derived kernel lemma set");
                        self.invert_concat_slice(other, ld, target, &value_expr, span)?
                    }
                    BinOp::Shl | BinOp::Shr => {
                        return Err(NotInvertible::new(
                            "bit shifts are truncating and not bijective (use a rotation `<<<`/`>>>`)",
                            span,
                        ));
                    }
                    _ => {
                        return Err(NotInvertible::new(
                            format!("operator `{op:?}` is outside the Tier C reversible subset"),
                            span,
                        ));
                    }
                };
                if let Some(r) = rule {
                    self.trace.push(r);
                }
                self.invert_transform(inner, target, next_val, span)
            }
            Expr::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    self.trace_unsupported("unary negate inverse rule not in derived kernel lemma set");
                    let next = sp(Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(value_expr.clone()),
                    });
                    self.invert_transform(inner, target, next, span)
                }
                UnaryOp::BitNot => {
                    self.trace_unsupported("bitnot inverse rule not in derived kernel lemma set");
                    let next = sp(Expr::Unary {
                        op: UnaryOp::BitNot,
                        expr: Box::new(value_expr.clone()),
                    });
                    self.invert_transform(inner, target, next, span)
                }
                _ => Err(NotInvertible::new(
                    "unsupported unary operation in data path",
                    span,
                )),
            },
            Expr::Call { callee, args, .. } => {
                self.invert_call(callee, args, target, value_expr, span)
            }
            Expr::ListComp { elem, var, iter, filter } => self.invert_comprehension(
                elem,
                var,
                iter,
                filter.as_deref(),
                target,
                value_expr,
                span,
            ),
            Expr::SetComp { .. } => {
                self.trace_unsupported("set comprehension");
                Err(NotInvertible::new(
                    "set comprehensions are not invertible (set semantics deduplicate/drop order)",
                    span,
                ))
            }
            Expr::IfExpr { .. } => {
                self.trace_unsupported("data-dependent conditional");
                Err(NotInvertible::new(
                    "data-dependent conditional expressions are not invertible",
                    span,
                ))
            }
            Expr::Field { .. } => {
                self.trace_unsupported("field projection");
                Err(NotInvertible::new(
                    "field projection in data path is not invertible",
                    span,
                ))
            }
            Expr::Index { .. } => {
                self.trace_unsupported("bare index in data path");
                Err(NotInvertible::new(
                    "indexing in data path is not invertible without a known index-permutation comprehension",
                    span,
                ))
            }
            Expr::Slice { .. } => {
                self.trace_unsupported("slice in data path");
                Err(NotInvertible::new(
                    "truncating slice in data path is not invertible",
                    span,
                ))
            }
            Expr::Ident(_) => Ok(value_expr),
            _ => {
                self.trace_unsupported("unknown expression construct");
                Err(NotInvertible::new(
                    "expression construct is outside the Tier C reversible subset",
                    span,
                ))
            }
        }
    }

}
