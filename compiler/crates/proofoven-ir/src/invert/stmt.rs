//! Reverse statement, loop-body, and Feistel inversion helpers.

use proofoven_syntax::*;
use std::collections::BTreeSet;

use super::types::{Deriver, NotInvertible, Target, TraceRule};
use super::ast_math::{collect_ident_refs, collect_stmt_ident_refs, const_range, map_expr, sp, sp_stmt};

impl<'a> Deriver<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn invert_stmt_reverse(
        &mut self,
        stmt: &Stmt,
        span: Span,
        active: &mut Vec<String>,
        data_vars: &BTreeSet<String>,
        context_stmts: &mut Vec<Spanned<Stmt>>,
        out: &mut Vec<Spanned<Stmt>>,
        destructured_from_wrt: &mut Option<Vec<String>>,
        all_stmts: &[Spanned<Stmt>],
        data_indices: &[usize],
        idx: usize,
        skip_indices: &mut BTreeSet<usize>,
    ) -> Result<(), NotInvertible> {
        let _ = context_stmts;
        match stmt {
            Stmt::Assign { pattern, value, .. } => match pattern {
                Pattern::Ident(v) => {
                    if !active.contains(v) {
                        return Ok(());
                    }
                    let refs = self.expr_data_refs(&value.node, data_vars);
                    if active.len() == 2 && active.contains(v) {
                        return Err(NotInvertible::new(
                            "partial tuple updates are outside the Tier C reversible subset; update both tuple components together",
                            span,
                        ));
                    }
                    if active.contains(v) && !self.expr_uses_vars(&value.node, data_vars) {
                        return Err(NotInvertible::new(
                            format!("assignment overwrites data variable `{v}` with a context-only value"),
                            span,
                        ));
                    }
                    let target_var = if refs.contains(v) {
                        v.clone()
                    } else {
                        let mut refs_iter = refs.iter();
                        match (refs_iter.next(), refs_iter.next()) {
                            (Some(only), None) => only.clone(),
                            _ => {
                                return Err(NotInvertible::new(
                                    format!("assignment to `{v}` is not a single-variable reversible transformation"),
                                    span,
                                ));
                            }
                        }
                    };
                    let Some(cur) = active.first().cloned() else {
                        return Err(NotInvertible::new("no active data state to invert", span));
                    };
                    let inv_expr = self.invert_transform(
                        value,
                        &Target::Var(target_var.clone()),
                        sp(Expr::Ident(cur.clone())),
                        span,
                    )?;
                    out.push(sp_stmt(Stmt::Assign {
                        pattern: Pattern::Ident(target_var.clone()),
                        ty: None,
                        value: inv_expr,
                    }));
                    *active = vec![target_var];
                    Ok(())
                }
                Pattern::Tuple(pat_elems) => {
                    let names: Vec<String> = pat_elems
                        .iter()
                        .map(|p| match p {
                            Pattern::Ident(n) => n.clone(),
                            _ => String::new(),
                        })
                        .collect();
                    if names.iter().any(|n| n.is_empty()) {
                        return Err(NotInvertible::new(
                            "nested tuple patterns are outside the Tier C reversible subset",
                            span,
                        ));
                    }
                    if let Expr::Ident(src) = &value.node {
                        if data_vars.contains(src) && !active.contains(src) {
                            if names.iter().all(|n| data_vars.contains(n)) {
                                *active = names.clone();
                                *destructured_from_wrt = Some(names);
                                return Ok(());
                            }
                        }
                        if active.contains(src) && names.len() == active.len() {
                            return Ok(());
                        }
                        return Err(NotInvertible::new(
                            "unsupported tuple destructuring in data path",
                            span,
                        ));
                    }
                    if let Expr::Tuple(rhs_elems) = &value.node {
                        if names.len() == 2 && rhs_elems.len() == 2 {
                            if let Some((p_expr, q_expr, skipped)) = self.try_fold_feistel_temps(
                                all_stmts,
                                data_indices,
                                idx,
                                &rhs_elems[0],
                                &rhs_elems[1],
                            ) {
                                let (inv_expr, rule) = self.feistel_inverse_tuple(
                                    &names, &p_expr, &q_expr, span,
                                )?;
                                self.trace.push(rule);
                                out.push(sp_stmt(Stmt::Assign {
                                    pattern: Pattern::Tuple(
                                        names
                                            .iter()
                                            .map(|n| Pattern::Ident(n.clone()))
                                            .collect(),
                                    ),
                                    ty: None,
                                    value: inv_expr,
                                }));
                                for s in skipped {
                                    skip_indices.insert(s);
                                }
                                *active = names;
                                return Ok(());
                            }
                            let (inv_expr, rule) = self.feistel_inverse_tuple(
                                &names,
                                &rhs_elems[0],
                                &rhs_elems[1],
                                span,
                            )?;
                            self.trace.push(rule);
                            out.push(sp_stmt(Stmt::Assign {
                                pattern: Pattern::Tuple(
                                    names.iter().map(|n| Pattern::Ident(n.clone())).collect(),
                                ),
                                ty: None,
                                value: inv_expr,
                            }));
                            *active = names;
                            return Ok(());
                        }
                    }
                    Err(NotInvertible::new(
                        "unsupported tuple assignment in data path",
                        span,
                    ))
                }
                _ => Err(NotInvertible::new(
                    "unsupported assignment pattern in data path",
                    span,
                )),
            },
            Stmt::For { var, iter, body } => {
                let mut bounds_refs = BTreeSet::new();
                collect_ident_refs(&iter.node, &mut bounds_refs);
                if bounds_refs.iter().any(|v| data_vars.contains(v)) {
                    return Err(NotInvertible::new(
                        "loop bounds depend on the data path (data-dependent loop count is not invertible)",
                        span,
                    ));
                }
                let loop_var = match var {
                    Pattern::Ident(n) => n.clone(),
                    _ => {
                        return Err(NotInvertible::new(
                            "only identifier loop variables are supported",
                            span,
                        ))
                    }
                };
                let values = const_range(iter, self).and_then(|(start, end, inclusive)| {
                    if start < 0 || end < 0 {
                        return None;
                    }
                    let stop = if inclusive { end + 1 } else { end };
                    if stop < start || stop - start > 4096 {
                        return None;
                    }
                    Some((start as u64..stop as u64).collect::<Vec<u64>>())
                });
                let mark = self.trace.len();
                let mut body_vars = data_vars.clone();
                for a in active.iter() {
                    body_vars.insert(a.clone());
                }
                let (ctx_body, inv_body) =
                    self.invert_loop_body(body, active, &body_vars, &loop_var)?;
                let body_rules = self.trace.split_off(mark);
                if let Some(values) = values {
                    if ctx_body.is_empty() {
                        self.trace.push(TraceRule::Loop {
                            values,
                            var: loop_var.clone(),
                            body: body_rules,
                        });
                    } else {
                        self.trace_unsupported("loop-body context statements not in derived kernel lemma set");
                    }
                } else {
                    self.trace_unsupported("non-constant or oversized loop range");
                }
                if inv_body.is_empty() && ctx_body.is_empty() {
                    return Ok(());
                }
                let rev_iter = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("reversed".to_string()))),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: iter.clone(),
                    }],
                });
                let mut new_body = Vec::new();
                new_body.extend(ctx_body);
                new_body.extend(inv_body);
                out.push(sp_stmt(Stmt::For {
                    var: Pattern::Ident(loop_var),
                    iter: rev_iter,
                    body: new_body,
                }));
                Ok(())
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if self.expr_uses_vars(&cond.node, data_vars) {
                    return Err(NotInvertible::new(
                        "branch condition depends on the data path (data-dependent branches are not invertible)",
                        span,
                    ));
                }
                let entry_active = active.clone();
                let mut then_active = entry_active.clone();
                let (then_ctx, then_inv) =
                    self.invert_loop_body(then_branch, &mut then_active, data_vars, "")?;
                let mut else_active = entry_active;
                let (else_ctx, else_inv) = if let Some(eb) = else_branch {
                    self.invert_loop_body(eb, &mut else_active, data_vars, "")?
                } else {
                    (Vec::new(), Vec::new())
                };
                if then_active != else_active {
                    return Err(NotInvertible::new(
                        "branch arms produce divergent active data variables",
                        span,
                    ));
                }
                self.trace_unsupported("branch inverse rule not in derived kernel lemma set");
                let mut full_then = then_ctx;
                full_then.extend(then_inv);
                let mut full_else = else_ctx;
                full_else.extend(else_inv);
                out.push(sp_stmt(Stmt::If {
                    cond: cond.clone(),
                    then_branch: full_then,
                    else_branch: if full_else.is_empty() {
                        None
                    } else {
                        Some(full_else)
                    },
                }));
                *active = then_active;
                Ok(())
            }
            Stmt::Assert { .. } | Stmt::Verify { .. } => Ok(()),
            _ => Err(NotInvertible::new(
                "statement type is outside the Tier C reversible subset",
                span,
            )),
        }
    }

    fn invert_loop_body(
        &mut self,
        body: &[Spanned<Stmt>],
        active: &mut Vec<String>,
        data_vars: &BTreeSet<String>,
        _loop_var: &str,
    ) -> Result<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>), NotInvertible> {
        let mut is_data = Vec::with_capacity(body.len());
        let mut data_indices = Vec::new();
        let mut ctx_out = Vec::new();
        let mut ctx_assigned: BTreeSet<String> = BTreeSet::new();
        let mut data_read_ctx: BTreeSet<String> = BTreeSet::new();
        for (i, st) in body.iter().enumerate() {
            let d = self.stmt_affects_data(&st.node, data_vars);
            if d {
                is_data.push(true);
                data_indices.push(i);
                let mut refs = BTreeSet::new();
                collect_stmt_ident_refs(&st.node, &mut refs);
                for r in refs {
                    if !data_vars.contains(&r) {
                        data_read_ctx.insert(r);
                    }
                }
            } else {
                is_data.push(false);
                if let Stmt::Assign { pattern, .. } = &st.node {
                    super::ast_math::collect_pattern_names(pattern, &mut ctx_assigned);
                }
                ctx_out.push(st.clone());
            }
        }
        if !_loop_var.is_empty() {
            if let Some(mutated) = ctx_assigned.iter().find(|v| data_read_ctx.contains(*v)) {
                return Err(NotInvertible::new(
                    format!(
                        "context variable `{mutated}` is mutated inside reversible loop body (cannot replay forward in reversed loop)"
                    ),
                    body.first().map(|s| s.span).unwrap_or_default(),
                ));
            }
        }
        let mut inv = Vec::new();
        let mut destructured: Option<Vec<String>> = None;
        let mut skip_indices: BTreeSet<usize> = BTreeSet::new();
        for &idx in data_indices.iter().rev() {
            if skip_indices.contains(&idx) {
                continue;
            }
            let st = &body[idx];
            let mut tmp_ctx = Vec::new();
            let mut tmp_out = Vec::new();
            self.invert_stmt_reverse(
                &st.node,
                st.span,
                active,
                data_vars,
                &mut tmp_ctx,
                &mut tmp_out,
                &mut destructured,
                body,
                &data_indices,
                idx,
                &mut skip_indices,
            )?;
            ctx_out.extend(tmp_ctx);
            inv.extend(tmp_out);
        }
        // Return (context/prologue statements, inverse data statements) combined as the
        // caller merges both into the reversed loop body.
        let _ = is_data;
        Ok((ctx_out, inv))
    }

    fn try_fold_feistel_temps(
        &self,
        all_stmts: &[Spanned<Stmt>],
        data_indices: &[usize],
        idx: usize,
        tmp1_expr: &Spanned<Expr>,
        tmp2_expr: &Spanned<Expr>,
    ) -> Option<(Spanned<Expr>, Spanned<Expr>, Vec<usize>)> {
        let Expr::Ident(tmp1) = &tmp1_expr.node else {
            return None;
        };
        let Expr::Ident(tmp2) = &tmp2_expr.node else {
            return None;
        };
        let pos = data_indices.iter().position(|&i| i == idx)?;
        if pos < 2 {
            return None;
        }
        let i1 = data_indices[pos - 2];
        let i2 = data_indices[pos - 1];
        let Stmt::Assign { pattern: Pattern::Ident(n1), value: v1, .. } = &all_stmts[i1].node else {
            return None;
        };
        let Stmt::Assign { pattern: Pattern::Ident(n2), value: v2, .. } = &all_stmts[i2].node else {
            return None;
        };
        let (name_a, val_a, name_b, val_b) = if n1 == tmp1 && n2 == tmp2 {
            (n1, v1, n2, v2)
        } else if n1 == tmp2 && n2 == tmp1 {
            (n2, v2, n1, v1)
        } else {
            return None;
        };
        let mut refs_a = BTreeSet::new();
        let mut refs_b = BTreeSet::new();
        collect_ident_refs(&val_a.node, &mut refs_a);
        collect_ident_refs(&val_b.node, &mut refs_b);
        let a_uses_b = refs_a.contains(name_b);
        let b_uses_a = refs_b.contains(name_a);
        if a_uses_b && b_uses_a {
            return None;
        }
        if refs_a.contains(name_a) || refs_b.contains(name_b) {
            return None;
        }
        let sub_a = if a_uses_b {
            map_expr(val_a, &mut |e| match &e.node {
                Expr::Ident(n) if n == name_b => val_b.clone(),
                _ => e.clone(),
            })
        } else {
            val_a.clone()
        };
        let sub_b = if b_uses_a {
            map_expr(val_b, &mut |e| match &e.node {
                Expr::Ident(n) if n == name_a => val_a.clone(),
                _ => e.clone(),
            })
        } else {
            val_b.clone()
        };
        Some((sub_a, sub_b, vec![i1, i2]))
    }

    fn feistel_inverse_tuple(
        &mut self,
        names: &[String],
        p_expr: &Spanned<Expr>,
        q_expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<(Spanned<Expr>, TraceRule), NotInvertible> {
        let (a, b) = (names[0].clone(), names[1].clone());
        if matches!(&p_expr.node, Expr::Ident(x) if x == &b)
            && matches!(&q_expr.node, Expr::Ident(x) if x == &a)
        {
            return Ok((
                sp(Expr::Tuple(vec![
                    sp(Expr::Ident(b)),
                    sp(Expr::Ident(a)),
                ])),
                TraceRule::SwapPair,
            ));
        }
        if matches!(&p_expr.node, Expr::Ident(x) if x == &b) {
            let Expr::Binary { op: BinOp::Xor, lhs, rhs } = &q_expr.node else {
                return Err(NotInvertible::new(
                    "tuple assignment is not a recognized Feistel swap or Feistel-XOR round",
                    span,
                ));
            };
            let f_expr = if matches!(&lhs.node, Expr::Ident(x) if x == &a) {
                (**rhs).clone()
            } else if matches!(&rhs.node, Expr::Ident(x) if x == &a) {
                (**lhs).clone()
            } else {
                return Err(NotInvertible::new(
                    "Feistel round must XOR the left half with a round function of the right half",
                    span,
                ));
            };
            let mut refs = BTreeSet::new();
            collect_ident_refs(&f_expr.node, &mut refs);
            if refs.contains(&a) {
                return Err(NotInvertible::new(
                    "Feistel round function reads the left half `l`; only `F(r, ...)` is invertible by the Feistel rule",
                    span,
                ));
            }
            let swapped_f = self.swap_idents(&f_expr, &a, &b);
            let old_l = sp(Expr::Binary {
                op: BinOp::Xor,
                lhs: Box::new(sp(Expr::Ident(b.clone()))),
                rhs: Box::new(swapped_f),
            });
            let old_r = sp(Expr::Ident(a.clone()));
            return Ok((
                sp(Expr::Tuple(vec![old_l, old_r])),
                TraceRule::Feistel {
                    f: f_expr,
                    right_var: b,
                },
            ));
        }
        Err(NotInvertible::new(
            "tuple assignment is not a recognized Feistel round or coordinate permutation",
            span,
        ))
    }

    fn swap_idents(&self, expr: &Spanned<Expr>, a: &str, b: &str) -> Spanned<Expr> {
        map_expr(expr, &mut |e| match &e.node {
            Expr::Ident(n) if n == a => sp(Expr::Ident(b.to_string())),
            Expr::Ident(n) if n == b => sp(Expr::Ident(a.to_string())),
            _ => e.clone(),
        })
    }
}
