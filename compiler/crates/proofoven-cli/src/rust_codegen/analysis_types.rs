use super::analysis_collect::eval_const_i64;
use super::types::{FnSig, RustType};
use proofoven_syntax::{BinOp, Expr, Pattern, UnaryOp};
use std::collections::BTreeMap;

// --- Fixed-size stack array & byte-buffer inference ---

pub(super) fn eval_interval(
    expr: &Expr,
    intervals: &BTreeMap<String, (i64, i64)>,
    const_ints: &BTreeMap<String, i64>,
) -> Option<(i64, i64)> {
    match expr {
        Expr::Int(n) => {
            let v = i64::try_from(*n).ok()?;
            Some((v, v))
        }
        Expr::Ident(n) => {
            if let Some(&iv) = intervals.get(n) {
                Some(iv)
            } else {
                const_ints.get(n).map(|&c| (c, c))
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let (l0, l1) = eval_interval(&lhs.node, intervals, const_ints)?;
            let (r0, r1) = eval_interval(&rhs.node, intervals, const_ints)?;
            match op {
                BinOp::Add => Some((l0.checked_add(r0)?, l1.checked_add(r1)?)),
                BinOp::Sub => Some((l0.checked_sub(r1)?, l1.checked_sub(r0)?)),
                BinOp::Mul => {
                    let ps = [
                        l0.checked_mul(r0)?,
                        l0.checked_mul(r1)?,
                        l1.checked_mul(r0)?,
                        l1.checked_mul(r1)?,
                    ];
                    Some((*ps.iter().min()?, *ps.iter().max()?))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn expr_guaranteed_byte(expr: &Expr, var_types: &BTreeMap<String, RustType>, fn_sigs: &BTreeMap<String, FnSig>) -> bool {
    match expr {
        Expr::Int(n) => (0..=255).contains(n),
        Expr::Ident(n) => matches!(var_types.get(n), Some(RustType::U8)),
        Expr::Index { base, .. } => {
            if let Expr::Ident(b) = &base.node {
                matches!(var_types.get(b).and_then(RustType::seq_elem), Some(RustType::U8))
            } else {
                false
            }
        }
        Expr::Binary {
            op: BinOp::BitAnd,
            lhs,
            rhs,
        } => {
            matches!(rhs.node, Expr::Int(c) if (0..=255).contains(&c))
                || matches!(lhs.node, Expr::Int(c) if (0..=255).contains(&c))
        }
        Expr::Call { callee, .. } => {
            if let Expr::Ident(n) = &callee.node {
                matches!(fn_sigs.get(n).map(|s| &s.ret), Some(RustType::U8))
            } else {
                false
            }
        }
        _ => false,
    }
}

pub(super) fn infer_expr_type(
    expr: &Expr,
    var_types: &BTreeMap<String, RustType>,
    const_types: &BTreeMap<String, RustType>,
    const_ints: &BTreeMap<String, i64>,
    fn_sigs: &BTreeMap<String, FnSig>,
    has_hex_import: bool,
    hint: Option<&RustType>,
) -> Option<RustType> {
    let lookup = |name: &str| var_types.get(name).or_else(|| const_types.get(name));
    let eval_bound = |e: &Expr| -> Option<i64> {
        match e {
            Expr::Card(inner) => {
                if let Expr::Ident(n) = &inner.node {
                    lookup(n)?.fixed_len().map(|k| k as i64)
                } else {
                    None
                }
            }
            Expr::Call { callee, using, args } if using.is_empty() && args.len() == 1 => {
                if let Expr::Ident(c) = &callee.node {
                    if c == "len" {
                        if let Expr::Ident(n) = &args[0].value.node {
                            return lookup(n)?.fixed_len().map(|k| k as i64);
                        }
                    }
                }
                None
            }
            other => eval_const_i64(other, const_ints),
        }
    };

    match expr {
        Expr::Int(n) => {
            if matches!(hint, Some(RustType::U8)) && (0..=255).contains(n) {
                Some(RustType::U8)
            } else {
                Some(RustType::I64)
            }
        }
        Expr::Bool(_) => Some(RustType::Bool),
        Expr::Str(_) => Some(RustType::Str),
        Expr::HexBytes(bytes) => {
            if RustType::fits_stack_array(&RustType::U8, bytes.len(), false) {
                Some(RustType::Array(Box::new(RustType::U8), bytes.len()))
            } else {
                Some(RustType::Vec(Box::new(RustType::U8)))
            }
        }
        Expr::Ident(n) => lookup(n).map(RustType::to_owned_value_type),
        Expr::Unary { op, .. } => match op {
            UnaryOp::Not => Some(RustType::Bool),
            UnaryOp::Neg | UnaryOp::BitNot | UnaryOp::Inv => Some(RustType::I64),
        },
        Expr::Binary { op, lhs, .. } => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or => Some(RustType::Bool),
            BinOp::Concat => {
                let lt = infer_expr_type(
                    &lhs.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    None,
                )?;
                Some(RustType::Vec(Box::new(lt.seq_elem()?.clone())))
            }
            _ => Some(RustType::I64),
        },
        Expr::Index { base, .. } => {
            let bt = infer_expr_type(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                None,
            )?;
            bt.seq_elem().cloned()
        }
        Expr::Slice { base, .. } => {
            let bt = infer_expr_type(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                None,
            )?;
            Some(RustType::Vec(Box::new(bt.seq_elem()?.clone())))
        }
        Expr::Card(_) => Some(RustType::I64),
        Expr::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for (i, item) in items.iter().enumerate() {
                let h = match hint {
                    Some(RustType::Tuple(ts)) => ts.get(i),
                    _ => None,
                };
                out.push(infer_expr_type(
                    &item.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    h,
                )?);
            }
            Some(RustType::Tuple(out))
        }
        Expr::List(items) => {
            let elem_hint = hint.and_then(RustType::seq_elem);
            if items.is_empty() {
                return elem_hint.map(|e| RustType::Vec(Box::new(e.clone())));
            }
            let first_ty = infer_expr_type(
                &items[0].node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                elem_hint,
            )?;
            let elem_ty = elem_hint.cloned().unwrap_or(first_ty);
            if RustType::fits_stack_array(&elem_ty, items.len(), false) {
                Some(RustType::Array(Box::new(elem_ty), items.len()))
            } else {
                Some(RustType::Vec(Box::new(elem_ty)))
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let elem_hint = hint.and_then(RustType::seq_elem);
            let (iter_len, iter_elem_ty) = match &iter.node {
                Expr::Range {
                    start,
                    end,
                    inclusive,
                } => {
                    let len = match (eval_bound(&start.node), eval_bound(&end.node)) {
                        (Some(s), Some(e)) => {
                            let d = if *inclusive { e - s + 1 } else { e - s };
                            if d > 0 { Some(d as usize) } else { None }
                        }
                        _ => None,
                    };
                    (len, RustType::I64)
                }
                other => {
                    let it = infer_expr_type(
                        other,
                        var_types,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                        None,
                    )?;
                    (it.fixed_len(), it.seq_elem()?.clone())
                }
            };
            let mut inner_vars = var_types.clone();
            if let Pattern::Ident(n) = var {
                inner_vars.insert(n.clone(), iter_elem_ty);
            }
            let inferred_elem = infer_expr_type(
                &elem.node,
                &inner_vars,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                elem_hint,
            )?;
            let elem_ty = elem_hint.cloned().unwrap_or(inferred_elem);
            if filter.is_none() {
                if let Some(n) = iter_len {
                    if RustType::fits_stack_array(&elem_ty, n, false) {
                        return Some(RustType::Array(Box::new(elem_ty), n));
                    }
                }
            }
            Some(RustType::Vec(Box::new(elem_ty)))
        }
        Expr::Call { callee, .. } => {
            let Expr::Ident(name) = &callee.node else {
                return None;
            };
            if name == "Hex" && has_hex_import {
                return Some(RustType::Vec(Box::new(RustType::U8)));
            }
            if name == "len" {
                return Some(RustType::I64);
            }
            fn_sigs.get(name).map(|s| s.ret.clone())
        }
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            let t1 = infer_expr_type(
                &then_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                hint,
            )?;
            let t2 = infer_expr_type(
                &else_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                hint,
            )?;
            if t1 == t2 { Some(t1) } else { hint.cloned() }
        }
        _ => None,
    }
}
