//! Data-dependency and target inspection helpers for `Deriver`.

use num_traits::ToPrimitive;
use proofoven_syntax::*;
use std::collections::BTreeSet;

use super::types::{Deriver, Shape, Target, TraceRule, TyKind};
use super::ast_math::{collect_ident_refs, collect_pattern_names};

impl<'a> Deriver<'a> {
    // ------------------------------------------------------------------
    // Dependency analysis
    // ------------------------------------------------------------------
    pub(super) fn expr_uses_vars(&self, expr: &Expr, vars: &BTreeSet<String>) -> bool {
        match expr {
            Expr::Ident(n) => vars.contains(n),
            Expr::Unary { expr: e, .. } => self.expr_uses_vars(&e.node, vars),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_uses_vars(&lhs.node, vars) || self.expr_uses_vars(&rhs.node, vars)
            }
            Expr::Call { callee, args, .. } => {
                self.expr_uses_vars(&callee.node, vars)
                    || args.iter().any(|a| self.expr_uses_vars(&a.value.node, vars))
            }
            Expr::Field { base, .. } => self.expr_uses_vars(&base.node, vars),
            Expr::Index { base, index } => {
                self.expr_uses_vars(&base.node, vars) || self.expr_uses_vars(&index.node, vars)
            }
            Expr::Slice { base, start, end, .. } => {
                self.expr_uses_vars(&base.node, vars)
                    || start
                        .as_ref()
                        .is_some_and(|s| self.expr_uses_vars(&s.node, vars))
                    || end
                        .as_ref()
                        .is_some_and(|e| self.expr_uses_vars(&e.node, vars))
            }
            Expr::Range { start, end, .. } => {
                self.expr_uses_vars(&start.node, vars) || self.expr_uses_vars(&end.node, vars)
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                xs.iter().any(|x| self.expr_uses_vars(&x.node, vars))
            }
            Expr::Map(pairs) => pairs.iter().any(|(k, v)| {
                self.expr_uses_vars(&k.node, vars) || self.expr_uses_vars(&v.node, vars)
            }),
            Expr::ListComp { elem, iter, filter, var, .. } => {
                let mut vs = vars.clone();
                collect_pattern_names(var, &mut vs);
                self.expr_uses_vars(&elem.node, &vs)
                    || self.expr_uses_vars(&iter.node, vars)
                    || filter
                        .as_ref()
                        .is_some_and(|f| self.expr_uses_vars(&f.node, &vs))
            }
            Expr::SetComp { elem, iter, filter, var, .. } => {
                let mut vs = vars.clone();
                collect_pattern_names(var, &mut vs);
                self.expr_uses_vars(&elem.node, &vs)
                    || self.expr_uses_vars(&iter.node, vars)
                    || filter
                        .as_ref()
                        .is_some_and(|f| self.expr_uses_vars(&f.node, &vs))
            }
            Expr::Lambda { .. } => false,
            Expr::Card(e) => self.expr_uses_vars(&e.node, vars),
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.expr_uses_vars(&cond.node, vars)
                    || self.expr_uses_vars(&then_expr.node, vars)
                    || self.expr_uses_vars(&else_expr.node, vars)
            }
            _ => false,
        }
    }

    pub(super) fn stmt_affects_data(&self, stmt: &Stmt, data_vars: &BTreeSet<String>) -> bool {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                let mut targets = BTreeSet::new();
                collect_pattern_names(pattern, &mut targets);
                targets.iter().any(|t| data_vars.contains(t))
                    || self.expr_uses_vars(&value.node, data_vars)
            }
            Stmt::For { iter, body, .. } => {
                if self.expr_uses_vars(&iter.node, data_vars) {
                    return true;
                }
                body.iter()
                    .any(|s| self.stmt_affects_data(&s.node, data_vars))
            }
            Stmt::If { cond, then_branch, else_branch } => {
                if self.expr_uses_vars(&cond.node, data_vars) {
                    return true;
                }
                then_branch
                    .iter()
                    .any(|s| self.stmt_affects_data(&s.node, data_vars))
                    || else_branch.as_ref().is_some_and(|eb| {
                        eb.iter()
                            .any(|s| self.stmt_affects_data(&s.node, data_vars))
                    })
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => self.expr_uses_vars(&e.node, data_vars),
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                self.expr_uses_vars(&cond.node, data_vars)
            }
            _ => false,
        }
    }

    pub(super) fn add_data_assigned_vars(
        &self,
        stmt: &Stmt,
        data_vars: &BTreeSet<String>,
        out: &mut BTreeSet<String>,
    ) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                if self.expr_uses_vars(&value.node, data_vars) {
                    collect_pattern_names(pattern, out);
                }
            }
            Stmt::For { body, .. } => {
                for s in body {
                    if self.stmt_affects_data(&s.node, data_vars) {
                        self.add_data_assigned_vars(&s.node, data_vars, out);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn expr_data_refs(&self, expr: &Expr, data_vars: &BTreeSet<String>) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        collect_ident_refs(expr, &mut out);
        out.retain(|v| data_vars.contains(v));
        out
    }

    pub(super) fn is_target_leaf(&self, expr: &Spanned<Expr>, target: &Target) -> bool {
        match target {
            Target::Var(v) => matches!(&expr.node, Expr::Ident(n) if n == v),
            Target::Index { base, index } => match &expr.node {
                Expr::Index { base: b, index: i } => {
                    matches!(&b.node, Expr::Ident(n) if n == base)
                        && matches!(&i.node, Expr::Ident(n) if n == index)
                }
                _ => false,
            },
        }
    }

    pub(super) fn target_depends(&self, expr: &Spanned<Expr>, target: &Target) -> bool {
        if self.is_target_leaf(expr, target) {
            return true;
        }
        match &expr.node {
            Expr::Ident(n) => n == target.var(),
            Expr::Unary { expr: e, .. } => self.target_depends(e, target),
            Expr::Binary { lhs, rhs, .. } => {
                self.target_depends(lhs, target) || self.target_depends(rhs, target)
            }
            Expr::Call { callee, args, .. } => {
                self.target_depends(callee, target)
                    || args.iter().any(|a| self.target_depends(&a.value, target))
            }
            Expr::Field { base, .. } => self.target_depends(base, target),
            Expr::Index { base, index } => {
                self.target_depends(base, target) || self.target_depends(index, target)
            }
            Expr::Slice { base, start, end, .. } => {
                self.target_depends(base, target)
                    || start
                        .as_ref()
                        .is_some_and(|s| self.target_depends(s, target))
                    || end.as_ref().is_some_and(|e| self.target_depends(e, target))
            }
            Expr::Card(e) => self.target_depends(e, target),
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                xs.iter().any(|x| self.target_depends(x, target))
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.target_depends(cond, target)
                    || self.target_depends(then_expr, target)
                    || self.target_depends(else_expr, target)
            }
            Expr::ListComp { elem, iter, filter, .. } => {
                self.target_depends(elem, target)
                    || self.target_depends(iter, target)
                    || filter.as_ref().is_some_and(|f| self.target_depends(f, target))
            }
            Expr::SetComp { elem, iter, filter, .. } => {
                self.target_depends(elem, target)
                    || self.target_depends(iter, target)
                    || filter.as_ref().is_some_and(|f| self.target_depends(f, target))
            }
            _ => false,
        }
    }

    pub(super) fn target_is_list(&self, target: &Target) -> bool {
        match target {
            Target::Var(v) => matches!(
                self.var_shapes.get(v),
                Some(Shape::List(_, _) | Shape::Bytes(_))
            ),
            Target::Index { base, .. } => match self.var_shapes.get(base) {
                Some(Shape::List(inner, _)) => matches!(
                    inner.as_ref(),
                    Shape::List(_, _) | Shape::Bytes(_)
                ),
                _ => false,
            },
        }
    }

    pub(super) fn target_modulus(&self, target: &Target) -> Option<u64> {
        match self.target_type(target) {
            TyKind::Ring(n) => n.to_u64(),
            TyKind::Word(w) if w < 64 => Some(1u64 << w),
            TyKind::Byte => Some(256),
            TyKind::Bits(w) if w == 8 => Some(256),
            TyKind::Bits(w) if w < 64 => Some(1u64 << w),
            _ => None,
        }
    }

    pub(super) fn target_bit_width(&self, target: &Target) -> Option<u32> {
        match self.target_type(target) {
            TyKind::Byte => Some(8),
            TyKind::Bits(w) | TyKind::Word(w) if w > 0 => Some(w),
            _ => None,
        }
    }

    pub(super) fn trace_unsupported(&mut self, reason: impl Into<String>) {
        self.trace.push(TraceRule::Unsupported(reason.into()));
    }

}
