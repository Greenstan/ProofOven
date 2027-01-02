//! Comprehension and index-permutation inversion helpers.

use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use super::types::{Deriver, NotInvertible, Target, TraceRule, TyKind};
use super::ast_math::{const_range, eval_coord_expr, expr_has_bare_var, expr_has_index_leaf, iter_is_range, set_of, sp};

impl<'a> Deriver<'a> {
    pub(super) fn invert_comprehension(
        &mut self,
        elem: &Spanned<Expr>,
        var: &Pattern,
        iter: &Spanned<Expr>,
        filter: Option<&Spanned<Expr>>,
        target: &Target,
        value_expr: Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        if filter.is_some() {
            return Err(NotInvertible::new(
                "filtered comprehensions are not invertible",
                span,
            ));
        }
        if let Target::Var(base_var) = target {
            if let Some((inv, perm_info)) = self.try_invert_index_permutation(
                elem,
                var,
                iter,
                base_var,
                &value_expr,
                span,
            )? {
                if let Some((perm, inv_arr)) = perm_info {
                    self.trace.push(TraceRule::Permute {
                        perm,
                        inv: inv_arr,
                    });
                } else {
                    self.trace_unsupported("nested index permutation rule not in derived kernel lemma set");
                }
                return Ok(inv);
            }
        }

        let Pattern::Ident(loop_var) = var else {
            return Err(NotInvertible::new(
                "comprehension loop pattern must be a simple identifier",
                span,
            ));
        };

        // Bind the loop variable's static type from the iterable element type.
        let elem_ty = self.expr_ty(iter);
        let loop_ty = match &elem_ty {
            TyKind::Array(inner, _) => (**inner).clone(),
            _ => TyKind::Int,
        };
        self.var_types.insert(loop_var.clone(), loop_ty.clone());
        let target_var = target.var();
        if iter_is_range(iter)
            && expr_has_index_leaf(elem, target_var, loop_var)
            && !expr_has_bare_var(elem, target_var)
        {
            let idx_target = Target::Index {
                base: target_var.to_string(),
                index: loop_var.clone(),
            };
            let mark = self.trace.len();
            let leaf_value = sp(Expr::Index {
                base: Box::new(value_expr.clone()),
                index: Box::new(sp(Expr::Ident(loop_var.clone()))),
            });
            let pre_elem = self.invert_transform(elem, &idx_target, leaf_value, span)?;
            let inner = self.trace.split_off(mark);
            self.trace.push(TraceRule::MapIndex {
                var: loop_var.clone(),
                inner,
            });
            return Ok(sp(Expr::ListComp {
                elem: Box::new(pre_elem),
                var: var.clone(),
                iter: Box::new(iter.clone()),
                filter: None,
            }));
        }

        if !self.expr_uses_vars(&elem.node, &set_of(target_var)) {
            let mark = self.trace.len();
            let pre_elem = self.invert_transform(
                elem,
                &Target::Var(loop_var.clone()),
                sp(Expr::Ident(loop_var.clone())),
                span,
            )?;
            let inner = self.trace.split_off(mark);
            self.trace.push(TraceRule::MapList { inner });
            let new_comp = sp(Expr::ListComp {
                elem: Box::new(pre_elem),
                var: var.clone(),
                iter: Box::new(value_expr.clone()),
                filter: None,
            });
            return self.invert_transform(iter, target, new_comp, span);
        }

        Err(NotInvertible::new(
            "comprehension is not a recognized elementwise map or index permutation",
            span,
        ))
    }

    fn try_invert_index_permutation(
        &mut self,
        elem: &Spanned<Expr>,
        var: &Pattern,
        iter: &Spanned<Expr>,
        base_var: &str,
        value_expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<Option<(Spanned<Expr>, Option<(Vec<u64>, Vec<u64>)>)>, NotInvertible> {
        if let Pattern::Ident(i_var) = var {
            if let Some((start, end, inclusive)) = const_range(iter, self) {
                if start == 0 && !inclusive && end > 0 && end <= 4096 {
                    if let Expr::Index { base, index } = &elem.node {
                        if matches!(&base.node, Expr::Ident(b) if b == base_var) {
                            let n = end as usize;
                            let input_len = self.var_shapes.get(base_var).and_then(|s| match s {
                                super::types::Shape::List(_, Some(l))
                                | super::types::Shape::Bytes(Some(l)) => Some(*l),
                                _ => None,
                            }).or_else(|| self.var_types.get(base_var).and_then(|t| match t {
                                TyKind::Array(_, Some(l)) => Some(*l),
                                _ => None,
                            }));
                            if let Some(len) = input_len {
                                if len != n {
                                    return Err(NotInvertible::new(
                                        format!(
                                            "index permutation outputs {n} element(s) from input of length {len} (not bijective)"
                                        ),
                                        span,
                                    ));
                                }
                            }
                            let mut mapping: Vec<Option<usize>> = vec![None; n];
                            let mut perm_vec: Vec<u64> = vec![0; n];
                            let mut ok = true;
                            for i in 0..n {
                                let mut env = BTreeMap::new();
                                env.insert(i_var.clone(), i as i128);
                                let Some(j) = eval_coord_expr(index, &env) else {
                                    ok = false;
                                    break;
                                };
                                if j < 0 || j >= n as i128 || mapping[j as usize].is_some() {
                                    ok = false;
                                    break;
                                }
                                perm_vec[i] = j as u64;
                                mapping[j as usize] = Some(i);
                            }
                            if ok {
                                if let Some(inv_usize) =
                                    mapping.into_iter().collect::<Option<Vec<usize>>>()
                                {
                                    let inv_arr: Vec<u64> =
                                        inv_usize.iter().map(|&inv_i| inv_i as u64).collect();
                                    let mut out = Vec::with_capacity(n);
                                    for inv_i in inv_usize {
                                        out.push(sp(Expr::Index {
                                            base: Box::new(value_expr.clone()),
                                            index: Box::new(sp(Expr::Int(inv_i as i128))),
                                        }));
                                    }
                                    return Ok(Some((
                                        sp(Expr::List(out)),
                                        Some((perm_vec, inv_arr)),
                                    )));
                                }
                            }
                        }
                    }
                }
            }
        }
        let Expr::ListComp {
            elem: inner_elem,
            var: inner_var,
            iter: inner_iter,
            filter: None,
        } = &elem.node
        else {
            return Ok(None);
        };
        let Pattern::Ident(outer_var) = var else {
            return Ok(None);
        };
        let Pattern::Ident(inner_loop_var) = inner_var else {
            return Ok(None);
        };
        let Some((ostart, oend, oinc)) = const_range(iter, self) else {
            return Ok(None);
        };
        let Some((istart, iend, iinc)) = const_range(inner_iter, self) else {
            return Ok(None);
        };
        if ostart != 0 || istart != 0 || oinc || iinc || oend <= 0 || iend <= 0 {
            return Ok(None);
        }
        let n0 = oend as usize;
        let n1 = iend as usize;
        if n0 * n1 > 16_384 {
            return Ok(None);
        }
        let Expr::Index { base: outer_idx, index: expr2 } = &inner_elem.node else {
            return Ok(None);
        };
        let Expr::Index { base: base0, index: expr1 } = &outer_idx.node else {
            return Ok(None);
        };
        if !matches!(&base0.node, Expr::Ident(b) if b == base_var) {
            return Ok(None);
        }
        let mut inv_map: BTreeMap<(i128, i128), (i128, i128)> = BTreeMap::new();
        let mut seen_in: BTreeSet<(i128, i128)> = BTreeSet::new();
        for c in 0..n0 {
            for r in 0..n1 {
                let mut env = BTreeMap::new();
                env.insert(outer_var.clone(), c as i128);
                env.insert(inner_loop_var.clone(), r as i128);
                let Some(i1) = eval_coord_expr(expr1, &env) else {
                    return Ok(None);
                };
                let Some(i2) = eval_coord_expr(expr2, &env) else {
                    return Ok(None);
                };
                if i1 < 0 || i1 >= n0 as i128 || i2 < 0 || i2 >= n1 as i128 {
                    return Ok(None);
                }
                if !seen_in.insert((i1, i2)) {
                    return Ok(None);
                }
                inv_map.insert((i1, i2), (c as i128, r as i128));
            }
        }
        if seen_in.len() != n0 * n1 {
            return Ok(None);
        }
        let mut rows = Vec::with_capacity(n0);
        for x in 0..n0 {
            let mut row = Vec::with_capacity(n1);
            for y in 0..n1 {
                let (oc, or) = inv_map
                    .get(&(x as i128, y as i128))
                    .copied()
                    .ok_or_else(|| {
                        NotInvertible::new("index permutation is not a bijection", span)
                    })?;
                row.push(sp(Expr::Index {
                    base: Box::new(sp(Expr::Index {
                        base: Box::new(value_expr.clone()),
                        index: Box::new(sp(Expr::Int(oc))),
                    })),
                    index: Box::new(sp(Expr::Int(or))),
                }));
            }
            rows.push(sp(Expr::List(row)));
        }
        Ok(Some((sp(Expr::List(rows)), None)))
    }

}
