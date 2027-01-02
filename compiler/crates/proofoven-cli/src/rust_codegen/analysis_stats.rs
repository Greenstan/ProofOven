use super::analysis_callsites::{
    VarUseStats, collect_call_sites_expr, collect_reads_expr, is_const_byte_init_comp,
};
use super::analysis_collect::{collect_mutated_vars_stmts, eval_const_i64};
use super::analysis_types::{eval_interval, expr_guaranteed_byte, infer_expr_type};
use super::types::{FnSig, RustType};
use proofoven_syntax::{Expr, Pattern, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

#[allow(clippy::too_many_arguments)]
pub(super) fn scan_body_stats(
    stmts: &[Spanned<Stmt>],
    is_fn_top: bool,
    fn_ret_hint: Option<&RustType>,
    var_types: &mut BTreeMap<String, RustType>,
    intervals: &mut BTreeMap<String, (i64, i64)>,
    stats: &mut BTreeMap<String, VarUseStats>,
    return_types: &mut Vec<Option<RustType>>,
    call_sites: &mut BTreeMap<String, Vec<Vec<Option<RustType>>>>,
    const_types: &BTreeMap<String, RustType>,
    const_ints: &BTreeMap<String, i64>,
    fn_sigs: &BTreeMap<String, FnSig>,
    has_hex_import: bool,
) {
    let record_calls = |expr: &Expr,
                        vt: &BTreeMap<String, RustType>,
                        cs: &mut BTreeMap<String, Vec<Vec<Option<RustType>>>>| {
        collect_call_sites_expr(expr, vt, const_types, const_ints, fn_sigs, has_hex_import, cs);
    };

    let len = stmts.len();
    for (idx_stmt, s) in stmts.iter().enumerate() {
        let is_last = is_fn_top && idx_stmt + 1 == len;
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                record_calls(&value.node, var_types, call_sites);
                let mut reads = BTreeSet::new();
                collect_reads_expr(&value.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                match pattern {
                    Pattern::Ident(name) => {
                        let existing_ty = var_types.get(name).cloned();
                        let rhs_ty = infer_expr_type(
                            &value.node,
                            var_types,
                            const_types,
                            const_ints,
                            fn_sigs,
                            has_hex_import,
                            existing_ty.as_ref(),
                        );
                        if let Some(iv) = eval_interval(&value.node, intervals, const_ints) {
                            intervals.insert(name.clone(), iv);
                        } else {
                            intervals.remove(name);
                        }
                        let st = stats.entry(name.clone()).or_insert_with(|| VarUseStats {
                            index_bounds_ok: true,
                            min_index_lo: i64::MAX,
                            max_index_hi: i64::MIN,
                            all_writes_byte: true,
                            ..Default::default()
                        });
                        if ty.is_some() {
                            st.has_explicit_ty = true;
                        }
                        if st.whole_assign_types.is_empty() {
                            st.init_all_byte_zeros_len =
                                is_const_byte_init_comp(&value.node, const_ints);
                        }
                        st.whole_assign_types.push(rhs_ty.clone());
                        if !var_types.contains_key(name) {
                            if let Some(rt) = rhs_ty {
                                var_types.insert(name.clone(), rt);
                            }
                        }
                    }
                    Pattern::Index { base, index } => {
                        record_calls(&index.node, var_types, call_sites);
                        let mut idx_reads = BTreeSet::new();
                        collect_reads_expr(&index.node, &mut idx_reads);
                        for r in idx_reads {
                            if let Some(st) = stats.get_mut(&r) {
                                st.ever_read = true;
                            }
                        }
                        let iv = eval_interval(&index.node, intervals, const_ints);
                        let val_is_byte = expr_guaranteed_byte(&value.node, var_types, fn_sigs);
                        let st = stats.entry(base.clone()).or_insert_with(|| VarUseStats {
                            index_bounds_ok: true,
                            min_index_lo: i64::MAX,
                            max_index_hi: i64::MIN,
                            all_writes_byte: true,
                            ..Default::default()
                        });
                        st.has_index_assign = true;
                        if !val_is_byte {
                            st.all_writes_byte = false;
                        }
                        if let Some((lo, hi)) = iv {
                            st.min_index_lo = st.min_index_lo.min(lo);
                            st.max_index_hi = st.max_index_hi.max(hi);
                        } else {
                            st.index_bounds_ok = false;
                        }
                    }
                    Pattern::Tuple(pats) => {
                        let rhs_ty = infer_expr_type(
                            &value.node,
                            var_types,
                            const_types,
                            const_ints,
                            fn_sigs,
                            has_hex_import,
                            None,
                        );
                        if let Some(RustType::Tuple(ts)) = rhs_ty {
                            for (p, t) in pats.iter().zip(ts.iter()) {
                                if let Pattern::Ident(n) = p {
                                    intervals.remove(n);
                                    var_types.entry(n.clone()).or_insert_with(|| t.clone());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Stmt::For { var, iter, body } => {
                record_calls(&iter.node, var_types, call_sites);
                let mut reads = BTreeSet::new();
                collect_reads_expr(&iter.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    intervals.remove(m);
                }
                let mut inner_intervals = intervals.clone();
                let mut inner_vars = var_types.clone();
                if let Pattern::Ident(n) = var {
                    if let Expr::Range {
                        start,
                        end,
                        inclusive,
                    } = &iter.node
                    {
                        inner_vars.insert(n.clone(), RustType::I64);
                        if let (Some(lo), Some(hi)) = (
                            eval_const_i64(&start.node, const_ints),
                            eval_const_i64(&end.node, const_ints),
                        ) {
                            let hi_inc = if *inclusive { hi } else { hi - 1 };
                            if lo <= hi_inc {
                                inner_intervals.insert(n.clone(), (lo, hi_inc));
                            }
                        }
                    } else if let Some(it) = infer_expr_type(
                        &iter.node,
                        var_types,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                        None,
                    ) {
                        if let Some(el) = it.seq_elem() {
                            inner_vars.insert(n.clone(), el.clone());
                        }
                    }
                }
                scan_body_stats(
                    body,
                    false,
                    fn_ret_hint,
                    &mut inner_vars,
                    &mut inner_intervals,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
            }
            Stmt::While { cond, body, .. } => {
                record_calls(&cond.node, var_types, call_sites);
                let mut reads = BTreeSet::new();
                collect_reads_expr(&cond.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    intervals.remove(m);
                }
                let mut inner_intervals = intervals.clone();
                let mut inner_vars = var_types.clone();
                scan_body_stats(
                    body,
                    false,
                    fn_ret_hint,
                    &mut inner_vars,
                    &mut inner_intervals,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
            }
            Stmt::Loop { body } => {
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    intervals.remove(m);
                }
                let mut inner_intervals = intervals.clone();
                let mut inner_vars = var_types.clone();
                scan_body_stats(
                    body,
                    false,
                    fn_ret_hint,
                    &mut inner_vars,
                    &mut inner_intervals,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                record_calls(&cond.node, var_types, call_sites);
                let mut reads = BTreeSet::new();
                collect_reads_expr(&cond.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                let mut t_iv = intervals.clone();
                let mut t_vt = var_types.clone();
                scan_body_stats(
                    then_branch,
                    false,
                    fn_ret_hint,
                    &mut t_vt,
                    &mut t_iv,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(then_branch, &mut mutated);
                if let Some(eb) = else_branch {
                    let mut e_iv = intervals.clone();
                    let mut e_vt = var_types.clone();
                    scan_body_stats(
                        eb,
                        false,
                        fn_ret_hint,
                        &mut e_vt,
                        &mut e_iv,
                        stats,
                        return_types,
                        call_sites,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                    );
                    collect_mutated_vars_stmts(eb, &mut mutated);
                }
                for m in &mutated {
                    intervals.remove(m);
                }
            }
            Stmt::Return(Some(e)) => {
                record_calls(&e.node, var_types, call_sites);
                if let Expr::Ident(n) = &e.node {
                    if let Some(st) = stats.get_mut(n) {
                        st.returned_directly = true;
                    }
                } else {
                    let mut reads = BTreeSet::new();
                    collect_reads_expr(&e.node, &mut reads);
                    for r in reads {
                        if let Some(st) = stats.get_mut(&r) {
                            st.ever_read = true;
                        }
                    }
                }
                let rt = infer_expr_type(
                    &e.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    fn_ret_hint,
                );
                return_types.push(rt);
            }
            Stmt::Expr(e) => {
                record_calls(&e.node, var_types, call_sites);
                if is_last && fn_ret_hint.is_some_and(|r| *r != RustType::Unit) {
                    if let Expr::Ident(n) = &e.node {
                        if let Some(st) = stats.get_mut(n) {
                            st.returned_directly = true;
                        }
                    } else {
                        let mut reads = BTreeSet::new();
                        collect_reads_expr(&e.node, &mut reads);
                        for r in reads {
                            if let Some(st) = stats.get_mut(&r) {
                                st.ever_read = true;
                            }
                        }
                    }
                    let rt = infer_expr_type(
                        &e.node,
                        var_types,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                        fn_ret_hint,
                    );
                    return_types.push(rt);
                } else {
                    let mut reads = BTreeSet::new();
                    collect_reads_expr(&e.node, &mut reads);
                    for r in reads {
                        if let Some(st) = stats.get_mut(&r) {
                            st.ever_read = true;
                        }
                    }
                }
            }
            Stmt::Assert { cond, .. } => {
                record_calls(&cond.node, var_types, call_sites);
                let mut reads = BTreeSet::new();
                collect_reads_expr(&cond.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
            }
            Stmt::Print(args) => {
                for a in args {
                    record_calls(&a.node, var_types, call_sites);
                    let mut reads = BTreeSet::new();
                    collect_reads_expr(&a.node, &mut reads);
                    for r in reads {
                        if let Some(st) = stats.get_mut(&r) {
                            st.ever_read = true;
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
