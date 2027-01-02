use super::analysis_collect::eval_const_i64;
use super::analysis_types::infer_expr_type;
use super::types::{FnSig, RustType};
use proofoven_syntax::Expr;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct VarUseStats {
    pub(super) whole_assign_types: Vec<Option<RustType>>,
    pub(super) has_explicit_ty: bool,
    pub(super) has_index_assign: bool,
    pub(super) index_bounds_ok: bool,
    pub(super) max_index_hi: i64,
    pub(super) min_index_lo: i64,
    pub(super) all_writes_byte: bool,
    pub(super) ever_read: bool,
    pub(super) returned_directly: bool,
    pub(super) init_all_byte_zeros_len: Option<usize>,
}

pub(super) fn collect_reads_expr(expr: &Expr, reads: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            reads.insert(n.clone());
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => collect_reads_expr(&e.node, reads),
        Expr::Binary { lhs, rhs, .. } => {
            collect_reads_expr(&lhs.node, reads);
            collect_reads_expr(&rhs.node, reads);
        }
        Expr::Index { base, index } => {
            collect_reads_expr(&base.node, reads);
            collect_reads_expr(&index.node, reads);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_reads_expr(&base.node, reads);
            if let Some(s) = start {
                collect_reads_expr(&s.node, reads);
            }
            if let Some(e) = end {
                collect_reads_expr(&e.node, reads);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_reads_expr(&start.node, reads);
            collect_reads_expr(&end.node, reads);
        }
        Expr::List(xs) | Expr::Tuple(xs) => {
            for x in xs {
                collect_reads_expr(&x.node, reads);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            collect_reads_expr(&elem.node, reads);
            collect_reads_expr(&iter.node, reads);
            if let Some(f) = filter {
                collect_reads_expr(&f.node, reads);
            }
        }
        Expr::Call { callee, args, .. } => {
            collect_reads_expr(&callee.node, reads);
            for a in args {
                collect_reads_expr(&a.value.node, reads);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_reads_expr(&cond.node, reads);
            collect_reads_expr(&then_expr.node, reads);
            collect_reads_expr(&else_expr.node, reads);
        }
        _ => {}
    }
}

pub(super) fn is_const_byte_init_comp(expr: &Expr, const_ints: &BTreeMap<String, i64>) -> Option<usize> {
    if let Expr::ListComp {
        elem,
        iter,
        filter: None,
        ..
    } = expr
    {
        if matches!(elem.node, Expr::Int(c) if (0..=255).contains(&c)) {
            if let Expr::Range {
                start,
                end,
                inclusive,
            } = &iter.node
            {
                if let (Some(s), Some(e)) = (
                    eval_const_i64(&start.node, const_ints),
                    eval_const_i64(&end.node, const_ints),
                ) {
                    let len = if *inclusive { e - s + 1 } else { e - s };
                    if len > 0 {
                        return Some(len as usize);
                    }
                }
            }
        }
    }
    None
}

pub(super) fn collect_call_sites_expr(
    expr: &Expr,
    var_types: &BTreeMap<String, RustType>,
    const_types: &BTreeMap<String, RustType>,
    const_ints: &BTreeMap<String, i64>,
    fn_sigs: &BTreeMap<String, FnSig>,
    has_hex_import: bool,
    call_sites: &mut BTreeMap<String, Vec<Vec<Option<RustType>>>>,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            for a in args {
                collect_call_sites_expr(
                    &a.value.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
            if let Expr::Ident(cname) = &callee.node {
                if let Some(sig) = fn_sigs.get(cname) {
                    let arg_tys: Vec<Option<RustType>> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let h = sig.params.get(i).map(RustType::to_owned_value_type);
                            infer_expr_type(
                                &a.value.node,
                                var_types,
                                const_types,
                                const_ints,
                                fn_sigs,
                                has_hex_import,
                                h.as_ref(),
                            )
                        })
                        .collect();
                    call_sites.entry(cname.clone()).or_default().push(arg_tys);
                }
            }
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => {
            collect_call_sites_expr(
                &e.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_call_sites_expr(
                &lhs.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &rhs.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::Index { base, index } => {
            collect_call_sites_expr(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &index.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_call_sites_expr(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            if let Some(s) = start {
                collect_call_sites_expr(
                    &s.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
            if let Some(e) = end {
                collect_call_sites_expr(
                    &e.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
        }
        Expr::Range { start, end, .. } => {
            collect_call_sites_expr(
                &start.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &end.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::List(xs) | Expr::Tuple(xs) => {
            for x in xs {
                collect_call_sites_expr(
                    &x.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            collect_call_sites_expr(
                &elem.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &iter.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            if let Some(f) = filter {
                collect_call_sites_expr(
                    &f.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_call_sites_expr(
                &cond.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &then_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &else_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        _ => {}
    }
}
