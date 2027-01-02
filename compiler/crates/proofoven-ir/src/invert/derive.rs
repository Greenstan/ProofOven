//! Public derivation entry points and top-level `Deriver::derive` orchestration.

use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use super::types::{DeriveContext, DerivedInverse, Deriver, FnDecl, NotInvertible, Target};
use super::ast_math::{collect_stmt_ident_refs, extract_output, sp, sp_stmt};

/// Derive the Tier C inverse of `f` with respect to parameter `wrt`.
pub fn derive_inverse(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
) -> Result<FnDecl, NotInvertible> {
    derive_inverse_with_trace(f, wrt, ctx).map(|d| d.decl)
}

/// Additive Step 7 entry point: derive the inverse and return the per-rule
/// trace recorded by the deriver (never synthesized independently).
pub fn derive_inverse_with_trace(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
) -> Result<DerivedInverse, NotInvertible> {
    let mut stack = BTreeSet::new();
    derive_inverse_traced_inner(f, wrt, ctx, &mut stack)
}

pub(super) fn derive_inverse_inner(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
    stack: &mut BTreeSet<String>,
) -> Result<FnDecl, NotInvertible> {
    derive_inverse_traced_inner(f, wrt, ctx, stack).map(|d| d.decl)
}

fn derive_inverse_traced_inner(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
    stack: &mut BTreeSet<String>,
) -> Result<DerivedInverse, NotInvertible> {
    if !stack.insert(f.name.clone()) {
        return Err(NotInvertible::new(
            format!("recursive inversion cycle involving `{}`", f.name),
            span_of_fn(f),
        ));
    }
    let res = Deriver::new(ctx, stack).and_then(|mut d| {
        let decl = d.derive(f, wrt)?;
        Ok(DerivedInverse {
            decl,
            steps: d.trace.clone(),
            context_stmts: d.context_stmts.clone(),
        })
    });
    stack.remove(&f.name);
    res
}

fn span_of_fn(f: &FnDecl) -> Span {
    f.body.first().map(|s| s.span).unwrap_or_default()
}

impl<'a> Deriver<'a> {
    pub(super) fn new(ctx: &'a DeriveContext, stack: &'a mut BTreeSet<String>) -> Result<Self, NotInvertible> {
        Ok(Self {
            ctx,
            stack,
            local_consts: BTreeMap::new(),
            var_types: BTreeMap::new(),
            var_shapes: BTreeMap::new(),
            trace: Vec::new(),
            context_stmts: Vec::new(),
        })
    }

    fn derive(&mut self, f: &FnDecl, wrt: &str) -> Result<FnDecl, NotInvertible> {
        let wrt_idx = f.params.iter().position(|p| p.name == wrt).ok_or_else(|| {
            NotInvertible::new(
                format!(
                    "function `{}` has no parameter named `{wrt}` (parameters: [{}])",
                    f.name,
                    f.params
                        .iter()
                        .map(|p| p.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                span_of_fn(f),
            )
        })?;
        let old_ret = f.ret.clone();
        let old_wrt_ty = f.params[wrt_idx].ty.clone();

        for p in &f.params {
            let ty = self.resolve_ty(p.ty.as_ref(), 0);
            let shape = self.shape_from_type(p.ty.as_ref(), 0);
            self.var_types.insert(p.name.clone(), ty);
            self.var_shapes.insert(p.name.clone(), shape);
        }

        let (stmts, output_expr, output_span) = extract_output(&f.body).ok_or_else(|| {
            NotInvertible::new("function body has no return/output expression", span_of_fn(f))
        })?;

        for st in &f.body {
            self.scan_forbidden(&st.node, st.span)?;
        }

        let mut data_vars: BTreeSet<String> = BTreeSet::new();
        data_vars.insert(wrt.to_string());
        let mut is_data: Vec<bool> = Vec::with_capacity(stmts.len());
        for st in &stmts {
            let data = self.stmt_affects_data(&st.node, &data_vars);
            if data {
                let prev = data_vars.clone();
                self.add_data_assigned_vars(&st.node, &prev, &mut data_vars);
            }
            self.infer_stmt_shape(&st.node);
            is_data.push(data);
        }
        let output_depends = self.expr_uses_vars(&output_expr.node, &data_vars);
        if !output_depends {
            return Err(NotInvertible::new(
                format!("invertible function output does not depend on `{wrt}` (not injective)"),
                output_span,
            ));
        }

        let mut context_stmts: Vec<Spanned<Stmt>> = Vec::new();
        let mut data_indices: Vec<usize> = Vec::new();
        let mut data_read_ctx: BTreeSet<String> = BTreeSet::new();
        let mut reassigned_ctx: BTreeSet<String> = BTreeSet::new();
        let mut seen_ctx_assign: BTreeSet<String> = BTreeSet::new();
        for (i, st) in stmts.iter().enumerate() {
            if is_data[i] {
                data_indices.push(i);
                let mut refs = BTreeSet::new();
                collect_stmt_ident_refs(&st.node, &mut refs);
                for r in refs {
                    if !data_vars.contains(&r) {
                        data_read_ctx.insert(r);
                    }
                }
            } else {
                if let Stmt::Assign { pattern, value, .. } = &st.node {
                    let mut lhs_names = BTreeSet::new();
                    super::ast_math::collect_pattern_names(pattern, &mut lhs_names);
                    if let Some(reassigned) = lhs_names.iter().find(|n| data_read_ctx.contains(*n)) {
                        return Err(NotInvertible::new(
                            format!(
                                "context variable `{reassigned}` is reassigned after being read in the data path"
                            ),
                            st.span,
                        ));
                    }
                    if let Pattern::Ident(name) = pattern {
                        if !seen_ctx_assign.insert(name.clone()) {
                            reassigned_ctx.insert(name.clone());
                            self.local_consts.remove(name);
                        } else if !reassigned_ctx.contains(name) {
                            self.local_consts.insert(name.clone(), value.clone());
                        }
                    }
                }
                context_stmts.push(st.clone());
            }
        }

        let mut out_stmts: Vec<Spanned<Stmt>> = Vec::new();
        let mut active: Vec<String>;
        let mut destructured_from_wrt: Option<Vec<String>> = None;

        match &output_expr.node {
            Expr::Ident(v) if data_vars.contains(v) => {
                if v != wrt {
                    out_stmts.push(sp_stmt(Stmt::Assign {
                        pattern: Pattern::Ident(v.clone()),
                        ty: None,
                        value: sp(Expr::Ident(wrt.to_string())),
                    }));
                }
                active = vec![v.clone()];
            }
            Expr::Tuple(elems)
                if !elems.is_empty()
                    && elems.iter().all(|e| match &e.node {
                        Expr::Ident(v) => data_vars.contains(v),
                        _ => false,
                    }) =>
            {
                let names: Vec<String> = elems
                    .iter()
                    .filter_map(|e| match &e.node {
                        Expr::Ident(v) => Some(v.clone()),
                        _ => None,
                    })
                    .collect();
                let mut seen_names = BTreeSet::new();
                if let Some(dup) = names.iter().find(|n| !seen_names.insert(n.as_str())) {
                    return Err(NotInvertible::new(
                        format!(
                            "tuple output duplicates data variable `{dup}` (not injective)"
                        ),
                        output_span,
                    ));
                }
                out_stmts.push(sp_stmt(Stmt::Assign {
                    pattern: Pattern::Tuple(
                        names.iter().map(|n| Pattern::Ident(n.clone())).collect(),
                    ),
                    ty: None,
                    value: sp(Expr::Ident(wrt.to_string())),
                }));
                active = names;
            }
            _ => {
                let refs = self.expr_data_refs(&output_expr.node, &data_vars);
                let mut refs_iter = refs.into_iter();
                let (Some(state_var), None) = (refs_iter.next(), refs_iter.next()) else {
                    return Err(NotInvertible::new(
                        "output expression must depend on exactly one data-path variable (or be a tuple of data variables)",
                        output_span,
                    ));
                };
                let inv_expr = self.invert_transform(
                    &output_expr,
                    &Target::Var(state_var.clone()),
                    sp(Expr::Ident(wrt.to_string())),
                    output_span,
                )?;
                out_stmts.push(sp_stmt(Stmt::Assign {
                    pattern: Pattern::Ident(state_var.clone()),
                    ty: None,
                    value: inv_expr,
                }));
                active = vec![state_var];
            }
        }

        let mut skip_indices: BTreeSet<usize> = BTreeSet::new();
        for &idx in data_indices.iter().rev() {
            if skip_indices.contains(&idx) {
                continue;
            }
            let st = &stmts[idx];
            self.invert_stmt_reverse(
                &st.node,
                st.span,
                &mut active,
                &data_vars,
                &mut context_stmts,
                &mut out_stmts,
                &mut destructured_from_wrt,
                &stmts,
                &data_indices,
                idx,
                &mut skip_indices,
            )?;
        }

        self.context_stmts = context_stmts.clone();
        let mut body: Vec<Spanned<Stmt>> = Vec::new();
        for st in context_stmts {
            body.push(st);
        }
        body.extend(out_stmts);
        let ret_expr = if active.len() == 1 {
            sp(Expr::Ident(active[0].clone()))
        } else {
            sp(Expr::Tuple(
                active.iter().map(|v| sp(Expr::Ident(v.clone()))).collect(),
            ))
        };
        let _ = &destructured_from_wrt;
        body.push(sp_stmt(Stmt::Return(Some(ret_expr))));

        let mut params = f.params.clone();
        params[wrt_idx].ty = old_ret;
        params[wrt_idx].default = None;
        let mut attrs = Vec::new();
        for a in &f.attrs {
            if a.name != "inverse" && a.name != "one_way" {
                attrs.push(a.clone());
            }
        }

        Ok(FnDecl {
            name: format!("{}_inv", f.name),
            attrs,
            params,
            ret: old_wrt_ty,
            body,
            cost: None,
            decreases: None,
        })
    }

}
