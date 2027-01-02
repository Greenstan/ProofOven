use super::analysis_callsites::VarUseStats;
use super::analysis_collect::{
    collect_mutated_vars_stmts, compute_byte_masked_params, find_recursive_fns,
};
use super::analysis_lut::{compute_lut_fns, compute_pure_total_fns};
use super::analysis_stats::scan_body_stats;
use super::types::{FnSig, PreparedFn, ProgramAnalysis, RustType};
use proofoven_syntax::{Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

/// Checks if `promoted` has the same nesting depth and base scalar type as `declared`.
fn is_shape_refinement_of(promoted: &RustType, declared: &RustType) -> bool {
    match (promoted, declared) {
        (RustType::U8, RustType::U8)
        | (RustType::I64, RustType::I64)
        | (RustType::Bool, RustType::Bool)
        | (RustType::Str, RustType::Str)
        | (RustType::Unit, RustType::Unit) => true,
        (RustType::Array(pe, _), RustType::Vec(de))
        | (RustType::Vec(pe), RustType::Vec(de))
        | (RustType::Slice(pe), RustType::Vec(de))
        | (RustType::RefArray(pe, _), RustType::Vec(de)) => is_shape_refinement_of(pe, de),
        (RustType::Tuple(ps), RustType::Tuple(ds)) if ps.len() == ds.len() => {
            ps.iter().zip(ds.iter()).all(|(p, d)| is_shape_refinement_of(p, d))
        }
        _ => false,
    }
}

fn decide_local_types_from_stats(
    stats: &BTreeMap<String, VarUseStats>,
    fn_ret_elem_is_u8: bool,
) -> BTreeMap<String, RustType> {
    let mut locals = BTreeMap::new();
    for (name, st) in stats {
        if st.has_explicit_ty || st.whole_assign_types.is_empty() {
            continue;
        }
        // Special case: `[ 0 | _ in 0..N ]` byte buffer returned as `Byte[*]`
        if fn_ret_elem_is_u8
            && st.returned_directly
            && st.whole_assign_types.len() == 1
            && (!st.ever_read || st.all_writes_byte)
        {
            if let Some(n) = st.init_all_byte_zeros_len {
                let bounds_safe = !st.has_index_assign
                    || (st.index_bounds_ok
                        && st.min_index_lo >= 0
                        && st.max_index_hi < n as i64);
                if bounds_safe && RustType::fits_stack_array(&RustType::U8, n, false) {
                    locals.insert(name.clone(), RustType::Array(Box::new(RustType::U8), n));
                    continue;
                } else {
                    locals.insert(name.clone(), RustType::Vec(Box::new(RustType::U8)));
                    continue;
                }
            }
        }

        // Check if all whole-variable assignments agree on an exact `Array(elem, n)`
        let Some(first) = &st.whole_assign_types[0] else {
            continue;
        };
        if let RustType::Array(elem, n) = first {
            let all_same = st
                .whole_assign_types
                .iter()
                .all(|t| t.as_ref() == Some(first));
            if all_same {
                let bounds_safe = !st.has_index_assign
                    || (st.index_bounds_ok
                        && st.min_index_lo >= 0
                        && st.max_index_hi < *n as i64);
                if bounds_safe && RustType::fits_stack_array(elem, *n, false) {
                    locals.insert(name.clone(), first.clone());
                } else if matches!(elem.as_ref(), RustType::Array(inner, m) if RustType::fits_stack_array(inner, *m, true)) {
                    // Growing outer Vec with fixed-size stack inner arrays (e.g. `Vec<[u8; 4]>`)
                    locals.insert(name.clone(), RustType::Vec(elem.clone()));
                }
            }
        }
    }
    locals
}

pub(super) fn analyze_program(
    fns: &[PreparedFn],
    main_stmts: &[Spanned<Stmt>],
    const_types: &BTreeMap<String, RustType>,
    const_ints: &BTreeMap<String, i64>,
    has_hex_import: bool,
) -> ProgramAnalysis {
    let recursive_fns = find_recursive_fns(fns);
    let byte_masked = compute_byte_masked_params(fns);
    let pure_total = compute_pure_total_fns(fns, &recursive_fns, const_ints);
    let lut_fns = compute_lut_fns(fns, &pure_total, &byte_masked);

    // Determine which array parameters are read-only (never mutated in function body).
    let mut readonly_params: BTreeMap<String, Vec<bool>> = BTreeMap::new();
    let mut fn_sigs: BTreeMap<String, FnSig> = BTreeMap::new();
    for f in fns {
        let mut mutated = BTreeSet::new();
        collect_mutated_vars_stmts(&f.body, &mut mutated);
        let ro: Vec<bool> = f
            .params
            .iter()
            .zip(f.declared_params.iter())
            .map(|(p, ty)| matches!(ty, RustType::Vec(_)) && !mutated.contains(&p.name))
            .collect();
        let init_params: Vec<RustType> = f
            .declared_params
            .iter()
            .zip(ro.iter())
            .map(|(ty, &is_ro)| {
                if is_ro {
                    if let RustType::Vec(inner) = ty {
                        return RustType::Slice(inner.clone());
                    }
                }
                ty.clone()
            })
            .collect();
        readonly_params.insert(f.name.clone(), ro);
        fn_sigs.insert(
            f.name.clone(),
            FnSig {
                params: init_params,
                ret: f.declared_ret.clone(),
            },
        );
    }

    let mut local_types: BTreeMap<String, BTreeMap<String, RustType>> = BTreeMap::new();

    // Fixed-point shape inference (converges in 2-4 iterations).
    for _iter in 0..8 {
        let mut changed = false;
        let mut all_call_sites: BTreeMap<String, Vec<Vec<Option<RustType>>>> = BTreeMap::new();
        let mut next_ret_types: BTreeMap<String, RustType> = BTreeMap::new();

        for f in fns {
            let sig = fn_sigs[&f.name].clone();
            let mut var_types: BTreeMap<String, RustType> = BTreeMap::new();
            for (p, ty) in f.params.iter().zip(sig.params.iter()) {
                var_types.insert(p.name.clone(), ty.clone());
            }
            if let Some(prev_locals) = local_types.get(&f.name) {
                for (k, v) in prev_locals {
                    var_types.insert(k.clone(), v.clone());
                }
            }
            let mut intervals = BTreeMap::new();
            let mut stats = BTreeMap::new();
            let mut ret_expr_types = Vec::new();
            let ret_hint = if f.declared_ret != RustType::Unit {
                Some(&f.declared_ret)
            } else {
                None
            };
            scan_body_stats(
                &f.body,
                true,
                ret_hint,
                &mut var_types,
                &mut intervals,
                &mut stats,
                &mut ret_expr_types,
                &mut all_call_sites,
                const_types,
                const_ints,
                &fn_sigs,
                has_hex_import,
            );

            let ret_elem_is_u8 = matches!(&f.declared_ret, RustType::Vec(e) if **e == RustType::U8);
            let new_locals = decide_local_types_from_stats(&stats, ret_elem_is_u8);
            if local_types.get(&f.name) != Some(&new_locals) {
                local_types.insert(f.name.clone(), new_locals);
                changed = true;
            }

            // Promote function return type to `Array` if every return expression agrees on the same `Array`
            if matches!(f.declared_ret, RustType::Vec(_)) && !ret_expr_types.is_empty() {
                if let Some(Some(first_rt @ RustType::Array(el, n))) = ret_expr_types.first() {
                    if ret_expr_types
                        .iter()
                        .all(|t| t.as_ref() == Some(first_rt))
                        && RustType::fits_stack_array(el, *n, false)
                        && is_shape_refinement_of(first_rt, &f.declared_ret)
                    {
                        next_ret_types.insert(f.name.clone(), first_rt.clone());
                    }
                }
            }
        }

        // Scan `main` statements
        {
            let mut var_types = local_types.get("__main__").cloned().unwrap_or_default();
            let mut intervals = BTreeMap::new();
            let mut stats = BTreeMap::new();
            let mut unused_rets = Vec::new();
            scan_body_stats(
                main_stmts,
                false,
                None,
                &mut var_types,
                &mut intervals,
                &mut stats,
                &mut unused_rets,
                &mut all_call_sites,
                const_types,
                const_ints,
                &fn_sigs,
                has_hex_import,
            );
            let new_main_locals = decide_local_types_from_stats(&stats, false);
            if local_types.get("__main__") != Some(&new_main_locals) {
                local_types.insert("__main__".to_string(), new_main_locals);
                changed = true;
            }
        }

        // Update return types
        for (fname, new_rt) in next_ret_types {
            if let Some(sig) = fn_sigs.get_mut(&fname) {
                if sig.ret != new_rt {
                    sig.ret = new_rt;
                    changed = true;
                }
            }
        }

        // Specialize read-only slice params to `&[Elem; N]` when ALL call sites agree on exact `Array(Elem, N)`
        for f in fns {
            let Some(sites) = all_call_sites.get(&f.name) else {
                continue;
            };
            if sites.is_empty() {
                continue;
            }
            let ro = &readonly_params[&f.name];
            let Some(sig) = fn_sigs.get_mut(&f.name) else {
                continue;
            };
            for (p_idx, &is_ro) in ro.iter().enumerate() {
                if !is_ro {
                    continue;
                }
                let first_arg = sites[0].get(p_idx).and_then(|o| o.as_ref());
                let candidate = match first_arg {
                    Some(RustType::Array(el, n)) | Some(RustType::RefArray(el, n)) => {
                        let expected_ref = RustType::RefArray(el.clone(), *n);
                        let all_match = sites.iter().all(|s| {
                            matches!(
                                s.get(p_idx).and_then(|o| o.as_ref()),
                                Some(RustType::Array(e2, n2)) | Some(RustType::RefArray(e2, n2))
                                    if e2 == el && n2 == n
                            )
                        });
                        if all_match
                            && RustType::fits_stack_array(el, *n, false)
                            && is_shape_refinement_of(&expected_ref, &f.declared_params[p_idx])
                        {
                            Some(expected_ref)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(new_pty) = candidate {
                    if sig.params[p_idx] != new_pty {
                        sig.params[p_idx] = new_pty;
                        changed = true;
                    }
                }
            }
        }

        if !changed {
            break;
        }
    }

    ProgramAnalysis {
        fn_sigs,
        local_types,
        lut_fns,
        recursive_fns,
        const_ints: const_ints.clone(),
    }
}
