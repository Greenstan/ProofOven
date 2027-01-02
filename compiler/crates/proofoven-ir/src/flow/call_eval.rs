use super::expr_eval::eval_expr;
use super::types::{
    merge_tuple_alias_sets, FlowVal, FunctionFlowSummary, ParamFlow, ParamPolicy,
};
use crate::primitives::{lookup_primitive_or_alias, CapTag, ViewTrait};
use crate::stdlib_api;
use proofoven_syntax::{CallArg, Expr};
use std::collections::{BTreeMap, BTreeSet};

const RANDOM_BUILTINS: &[&str] = &[
    "uniform",
    "bernoulli",
    "cbd",
    "discrete_gauss",
    "discrete_gaussian",
    "sample_gaussian",
    "laplace",
    "choose",
    "__l0_rand_bytes",
    "random_bytes",
    "rand_bytes",
    "rand_int",
    "rand_bits",
    "rand_scalar",
    "rand_range",
    "random",
    "sample",
    "coin",
    "flip",
];

const RANDOM_NAMESPACES: &[&str] = &["rand", "random", "prob", "dist"];

pub(super) fn expr_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut p = expr_path(&base.node)?;
            p.push(field.clone());
            Some(p)
        }
        _ => None,
    }
}

pub(super) fn resolve_callable(
    path: &[String],
    scope: &[String],
    sums: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) -> Option<String> {
    if path.is_empty() {
        return None;
    }
    if path.len() == 1 {
        let leaf = &path[0];
        // Search current scope and ancestors for sibling / nested functions.
        for depth in (0..=scope.len()).rev() {
            let cand = if depth == 0 {
                leaf.clone()
            } else {
                format!("{}.{leaf}", scope[..depth].join("."))
            };
            if sums.contains_key(&cand) {
                return Some(cand);
            }
        }
        // Unique bare-name fallback via precomputed suffix index.
        return suffix_index.get(leaf.as_str()).and_then(|v| v.clone());
    }
    let joined = path.join(".");
    if sums.contains_key(&joined) {
        return Some(joined);
    }
    for depth in (0..=scope.len()).rev() {
        let cand = if depth == 0 {
            joined.clone()
        } else {
            format!("{}.{joined}", scope[..depth].join("."))
        };
        if sums.contains_key(&cand) {
            return Some(cand);
        }
    }
    suffix_index.get(joined.as_str()).and_then(|v| v.clone())
}

pub(super) fn mark_params_with_sink(
    val: &FlowVal,
    param_flows: &mut [ParamFlow],
    mask: bool,
    nonce: bool,
    sink: Option<&str>,
) {
    mark_params_with_count(val, param_flows, mask, nonce, sink, 1);
}

pub(super) fn mark_params_with_count(
    val: &FlowVal,
    param_flows: &mut [ParamFlow],
    mask: bool,
    nonce: bool,
    sink: Option<&str>,
    count: u8,
) {
    let step = count.max(1).min(2);
    if mask {
        for &pidx in &val.mask_params {
            if let Some(pf) = param_flows.get_mut(pidx) {
                pf.used_in_mask = true;
                pf.mask_use_count = pf.mask_use_count.saturating_add(step).min(2);
                let key = match val.elem_access {
                    Some((ep, idx)) if ep == pidx => idx,
                    _ => None,
                };
                let entry = pf.mask_elem_uses.entry(key).or_insert(0);
                *entry = (*entry).saturating_add(step).min(2);
                if pf.mask_sink.is_none() {
                    pf.mask_sink = sink.map(str::to_string);
                }
            }
        }
    }
    if nonce {
        for &pidx in &val.params {
            if let Some(pf) = param_flows.get_mut(pidx) {
                pf.used_as_nonce = true;
                pf.nonce_use_count = pf.nonce_use_count.saturating_add(step).min(2);
                let key = match val.elem_access {
                    Some((ep, idx)) if ep == pidx => idx,
                    _ => None,
                };
                let entry = pf.nonce_elem_uses.entry(key).or_insert(0);
                *entry = (*entry).saturating_add(step).min(2);
                if pf.nonce_sink.is_none() {
                    pf.nonce_sink = sink.map(str::to_string);
                }
            }
        }
    }
}

fn bump_param_elem(
    pf: &mut ParamFlow,
    is_mask: bool,
    key: Option<i64>,
    step: u8,
    sink: &str,
) {
    let (flag, count, map, sink_slot) = if is_mask {
        (
            &mut pf.used_in_mask,
            &mut pf.mask_use_count,
            &mut pf.mask_elem_uses,
            &mut pf.mask_sink,
        )
    } else {
        (
            &mut pf.used_as_nonce,
            &mut pf.nonce_use_count,
            &mut pf.nonce_elem_uses,
            &mut pf.nonce_sink,
        )
    };
    *flag = true;
    *count = (*count).saturating_add(step).min(2);
    let entry = map.entry(key).or_insert(0);
    *entry = (*entry).saturating_add(step).min(2);
    if sink_slot.is_none() {
        *sink_slot = Some(sink.to_string());
    }
}

fn propagate_elem_policy(
    av: &FlowVal,
    elem_uses: &BTreeMap<Option<i64>, u8>,
    param_flows: &mut [ParamFlow],
    is_mask: bool,
    sink: &str,
    fallback_count: u8,
) {
    if elem_uses.is_empty() {
        mark_params_with_count(av, param_flows, is_mask, !is_mask, Some(sink), fallback_count.max(1));
        return;
    }
    for (&elem_key, &cnt) in elem_uses {
        let step = cnt.max(1).min(2);
        if let Some(i) = elem_key {
            if let Some(el_params) = (i >= 0).then(|| av.tuple_alias_params.get(i as usize)).flatten() {
                if !el_params.is_empty() {
                    for &pidx in el_params {
                        if let Some(pf) = param_flows.get_mut(pidx) {
                            bump_param_elem(pf, is_mask, None, step, sink);
                        }
                    }
                    continue;
                }
            }
            if av.elem_access.is_none() && av.alias_params.len() == 1 {
                if let Some(&pidx) = av.alias_params.iter().next() {
                    if let Some(pf) = param_flows.get_mut(pidx) {
                        bump_param_elem(pf, is_mask, Some(i), step, sink);
                        continue;
                    }
                }
            }
        }
        mark_params_with_count(av, param_flows, is_mask, !is_mask, Some(sink), step);
    }
}

fn is_nonce_slot_name(name: &str) -> bool {
    matches!(name, "nonce" | "iv" | "rand" | "randomness")
}

fn is_mask_builtin(path: &[String]) -> bool {
    path.last()
        .is_some_and(|s| matches!(s.as_str(), "xor_bytes" | "xor"))
}

fn is_random_builtin(path: &[String]) -> bool {
    if path.is_empty() {
        return false;
    }
    let leaf = path.last().map(String::as_str).unwrap_or("");
    if !RANDOM_BUILTINS.contains(&leaf) {
        return false;
    }
    if path.len() == 1 {
        return true;
    }
    let owner = path[path.len() - 2].as_str();
    RANDOM_NAMESPACES.contains(&owner)
}

fn flow_callee_path(callee: &Expr) -> Option<Vec<String>> {
    expr_path(callee)
}

/// Map call arguments to callable parameter indices, honoring named arguments and
/// Step-8b canonical stdlib parameter aliases (e.g. `data` -> `pt` for AES_CTR).
pub(crate) fn map_call_args_to_params(
    callee: &Expr,
    args: &[CallArg],
    params: &[String],
) -> Vec<(usize, usize)> {
    let spec = flow_callee_path(callee).and_then(|path| {
        if path.len() < 2 {
            return None;
        }
        let method = path.last()?;
        let owner = path[path.len() - 2].clone();
        let full = path.join(".");
        stdlib_api::lookup_arg_order(&full)
            .or_else(|| stdlib_api::lookup_arg_order(&format!("{owner}.{method}")))
    });
    let mut out = Vec::new();
    for (arg_idx, arg) in args.iter().enumerate() {
        let param_idx = if let Some(raw_name) = arg.name.as_deref() {
            if let Some(idx) = params.iter().position(|p| p == raw_name) {
                Some(idx)
            } else if let Some(sp) = spec {
                let canon = stdlib_api::canonical_named_param(sp, raw_name).unwrap_or(raw_name);
                sp.params
                    .iter()
                    .position(|p| *p == canon)
                    .filter(|pos| *pos < params.len())
                    .or_else(|| params.iter().position(|p| p == canon))
            } else {
                None
            }
        } else {
            (arg_idx < params.len()).then_some(arg_idx)
        };
        if let Some(pidx) = param_idx {
            out.push((arg_idx, pidx));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_call(
    callee_expr: &Expr,
    path: &[String],
    args: &[CallArg],
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) -> FlowVal {
    let arg_vals: Vec<FlowVal> = args
        .iter()
        .map(|a| eval_expr(&a.value.node, env, param_flows, scope, summaries, suffix_index))
        .collect();

    // Mark direct mask usage by runtime xor helpers.
    if is_mask_builtin(path) {
        let leaf = path.last().map(String::as_str).unwrap_or("mask");
        if arg_vals.len() == 2 {
            let l_is_ct_of_r = !arg_vals[0].ct_params.is_disjoint(&arg_vals[1].mask_params);
            let r_is_ct_of_l = !arg_vals[1].ct_params.is_disjoint(&arg_vals[0].mask_params);
            if !r_is_ct_of_l {
                mark_params_with_sink(&arg_vals[0], param_flows, true, false, Some(leaf));
            }
            if !l_is_ct_of_r {
                mark_params_with_sink(&arg_vals[1], param_flows, true, false, Some(leaf));
            }
            let mut out = arg_vals[0].union(&arg_vals[1]).without_aliases();
            out.ct_params.extend(arg_vals[0].mask_params.iter().copied());
            out.ct_params.extend(arg_vals[1].mask_params.iter().copied());
            return out;
        }
        for v in &arg_vals {
            mark_params_with_sink(v, param_flows, true, false, Some(leaf));
        }
    }

    // 1. User or self-hosted callable summary.
    if let Some(callee_name) = resolve_callable(path, scope, summaries, suffix_index) {
        if let Some(sum) = summaries.get(&callee_name) {
            let mut out = FlowVal::default();
            out.random = sum.output_is_random;
            let mapping = map_call_args_to_params(callee_expr, args, &sum.params);
            for (arg_idx, param_idx) in &mapping {
                let av = &arg_vals[*arg_idx];
                let pf = sum.param_flows.get(*param_idx).cloned().unwrap_or_default();
                match pf.policy() {
                    ParamPolicy::OneTimeMask => {
                        let sink = format!(
                            "{} -> {}",
                            callee_name,
                            pf.mask_sink.as_deref().unwrap_or("mask")
                        );
                        propagate_elem_policy(
                            av,
                            &pf.mask_elem_uses,
                            param_flows,
                            true,
                            &sink,
                            pf.mask_use_count,
                        );
                    }
                    ParamPolicy::UniqueNonce => {
                        let sink = format!(
                            "{} -> {}",
                            callee_name,
                            pf.nonce_sink.as_deref().unwrap_or("nonce")
                        );
                        propagate_elem_policy(
                            av,
                            &pf.nonce_elem_uses,
                            param_flows,
                            false,
                            &sink,
                            pf.nonce_use_count,
                        );
                    }
                    ParamPolicy::Reusable => {}
                }
                if pf.flows_to_output {
                    out.params.extend(av.params.iter().copied());
                }
                if av.random && pf.flows_to_output {
                    out.random = true;
                }
            }
            for &pidx in &sum.return_param_aliases {
                for (arg_idx, mapped_pidx) in &mapping {
                    if *mapped_pidx == pidx {
                        let av = &arg_vals[*arg_idx];
                        out.alias_params.extend(av.alias_params.iter().copied());
                        out.mask_params.extend(av.mask_params.iter().copied());
                        merge_tuple_alias_sets(&mut out.tuple_alias_params, &av.tuple_alias_params);
                    }
                }
            }
            if !sum.return_tuple_aliases.is_empty() {
                if out.tuple_alias_params.len() < sum.return_tuple_aliases.len() {
                    out.tuple_alias_params
                        .resize_with(sum.return_tuple_aliases.len(), BTreeSet::new);
                }
                for (ei, pset) in sum.return_tuple_aliases.iter().enumerate() {
                    for &pidx in pset {
                        for (arg_idx, mapped_pidx) in &mapping {
                            if *mapped_pidx == pidx {
                                out.tuple_alias_params[ei]
                                    .extend(arg_vals[*arg_idx].alias_params.iter().copied());
                            }
                        }
                    }
                }
            }
            // Call results are opaque for mask-position provenance; callee policy
            // propagation above already marked the relevant caller parameters.
            return out;
        }
    }

    // 2. Resolved stdlib primitive call (dotted method or bare primitive function).
    if !path.is_empty() {
        let (owner, method, bare) = if path.len() >= 2 {
            (
                Some(path[..path.len() - 1].join(".")),
                path.last().map(String::as_str).unwrap_or(""),
                false,
            )
        } else {
            (Some(path[0].clone()), "", true)
        };
        if let Some(owner_s) = owner {
            if let Some(info) = lookup_primitive_or_alias(&owner_s) {
                let randomized = info.views.contains(&ViewTrait::RandomizedApi);
                let spec = if bare {
                    None
                } else {
                    stdlib_api::lookup_arg_order(&format!("{}.{}", info.name, method))
                        .or_else(|| stdlib_api::lookup_arg_order(&format!("{}.{}", owner_s, method)))
                };
                let spec_params = spec.map(|s| s.params);
                let has_stream_otp = info.caps.contains(&CapTag::StreamOtp);
                let mut saw_key_arg = false;
                for (j, av) in arg_vals.iter().enumerate() {
                    let arg_name = args
                        .get(j)
                        .and_then(|a| a.name.as_deref())
                        .or_else(|| spec_params.and_then(|p| p.get(j).copied()));
                    if arg_name.is_some_and(is_nonce_slot_name) {
                        mark_params_with_sink(
                            av,
                            param_flows,
                            false,
                            true,
                            Some(&format!("{}.{}", info.name, method)),
                        );
                    }
                    if has_stream_otp && arg_name.is_some_and(|n| matches!(n, "key" | "k" | "pad")) {
                        saw_key_arg = true;
                        mark_params_with_sink(
                            av,
                            param_flows,
                            true,
                            false,
                            Some(&format!("{} (StreamOtp)", info.name)),
                        );
                    }
                }
                if has_stream_otp && !saw_key_arg {
                    if let Some(av) = arg_vals.first() {
                        mark_params_with_sink(
                            av,
                            param_flows,
                            true,
                            false,
                            Some(&format!("{} (StreamOtp)", info.name)),
                        );
                    }
                }
                let mut out = FlowVal::default();
                out.random = randomized;
                for av in &arg_vals {
                    out.params.extend(av.params.iter().copied());
                }
                return out;
            }
        }
    }

    // 3. Runtime sampling builtin (bare or distribution namespace only).
    if is_random_builtin(path) {
        let mut out = FlowVal::default();
        out.random = true;
        for av in &arg_vals {
            out.union_assign(av);
        }
        return out.without_aliases();
    }

    // 4. Unresolved builtin/unknown call: propagate argument flow (clearing ct_params
    //    so `len(c1)` never impersonates a ciphertext!) without inferring randomness.
    let mut out = FlowVal::default();
    for av in &arg_vals {
        out.random |= av.random;
        out.params.extend(av.params.iter().copied());
        out.mask_params.extend(av.mask_params.iter().copied());
    }
    out
}
