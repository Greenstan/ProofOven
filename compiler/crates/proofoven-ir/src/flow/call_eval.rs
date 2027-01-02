use super::expr_eval::eval_expr;
use super::types::{
    merge_tuple_alias_sets, DomainPadTracker, FlowVal, FunctionFlowSummary, ParamFlow, ParamPolicy,
};
use crate::freshness::{fold_pad_const_binary, CtOrigin};
use crate::primitives::{lookup_primitive_or_alias, CapTag, PrimitiveInfo, PrimitiveKind, ViewTrait};
use crate::stdlib_api;
use proofoven_syntax::{BinOp, CallArg, Expr};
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
    pads: &mut DomainPadTracker,
    mask: bool,
    nonce: bool,
    sink: Option<&str>,
) {
    mark_params_with_count(val, param_flows, pads, mask, nonce, sink, 1);
}

pub(super) fn mark_params_with_count(
    val: &FlowVal,
    param_flows: &mut [ParamFlow],
    pads: &mut DomainPadTracker,
    mask: bool,
    nonce: bool,
    sink: Option<&str>,
    count: u8,
) {
    let step = count.max(1).min(2);
    if mask {
        let sink_label = sink.unwrap_or("mask");
        for &key in &val.hof_sources {
            pads.record_hof_use(key, step, sink_label);
        }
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
    pads: &mut DomainPadTracker,
    is_mask: bool,
    sink: &str,
    fallback_count: u8,
) {
    if elem_uses.is_empty() {
        mark_params_with_count(
            av,
            param_flows,
            pads,
            is_mask,
            !is_mask,
            Some(sink),
            fallback_count.max(1),
        );
        return;
    }
    if is_mask {
        for &key in &av.hof_sources {
            pads.record_hof_use(key, fallback_count.max(1), sink);
        }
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
        mark_params_with_count(av, param_flows, pads, is_mask, !is_mask, Some(sink), step);
    }
}

fn is_nonce_slot_name(name: &str) -> bool {
    matches!(name, "nonce" | "iv" | "rand" | "randomness")
}

fn is_mask_builtin(path: &[String]) -> bool {
    path.last()
        .is_some_and(|s| matches!(s.as_str(), "xor_bytes" | "xor"))
}

fn is_mask_preserving_builtin(path: &[String]) -> bool {
    path.last().is_some_and(|name| {
        matches!(
            name.as_str(),
            "__l0_to_bytes"
                | "__l0_str_to_bytes"
                | "__l0_bytes_to_str"
                | "__l0_to_bytes_compact"
                | "__l0_to_bigint_le_bytes"
                | "bytes"
                | "Bytes"
                | "Byte"
                | "to_bytes_be"
                | "to_bytes_le"
                | "from_bytes_be"
                | "from_bytes_le"
                | "int"
                | "str"
                | "Hex"
                | "Utf8"
                | "pad_pkcs7"
                | "unpad_pkcs7"
                | "pad_10star"
                | "push"
        )
    })
}

fn is_domain_sep_crypto_primitive(info: &PrimitiveInfo) -> bool {
    matches!(
        info.kind,
        PrimitiveKind::Hash | PrimitiveKind::Mac | PrimitiveKind::Kdf
    ) || info.caps.iter().any(|c| {
        matches!(
            c,
            CapTag::RandomOracle | CapTag::CollisionResistant | CapTag::Prf
        )
    })
}

pub(super) fn eval_xor_pair(
    lhs: &FlowVal,
    rhs: &FlowVal,
    param_flows: &mut [ParamFlow],
    pads: &mut DomainPadTracker,
    sink: &str,
) -> FlowVal {
    let l_is_ct_of_r = rhs
        .mask_params
        .iter()
        .any(|p| lhs.ct_params.get(p).is_some_and(|os| os.contains(&CtOrigin::Xor)));
    let r_is_ct_of_l = lhs
        .mask_params
        .iter()
        .any(|p| rhs.ct_params.get(p).is_some_and(|os| os.contains(&CtOrigin::Xor)));
    let l_is_pure_const = lhs.const_key.is_some()
        && lhs.params.is_empty()
        && !lhs.random
        && lhs.deferred_pads.is_empty();
    let r_is_pure_const = rhs.const_key.is_some()
        && rhs.params.is_empty()
        && !rhs.random
        && rhs.deferred_pads.is_empty();

    if l_is_pure_const && r_is_pure_const {
        let mut out = lhs.union(rhs).without_aliases();
        out.ct_params.clear();
        out.const_key = match (lhs.const_key.as_deref(), rhs.const_key.as_deref()) {
            (Some(lk), Some(rk)) => fold_pad_const_binary(BinOp::Xor, lk, rk),
            _ => None,
        };
        return out;
    }

    if !l_is_ct_of_r
        && !r_is_ct_of_l
        && lhs.deferred_pads.is_empty()
        && rhs.deferred_pads.is_empty()
        && lhs.hof_sources.is_empty()
        && rhs.hof_sources.is_empty()
    {
        if r_is_pure_const && lhs.const_key.is_none() && !lhs.mask_params.is_empty() {
            if let Some(ck) = rhs.const_key.clone() {
                let id = pads.record(lhs.mask_params.clone(), ck, sink);
                let mut out = lhs.union(rhs).without_aliases();
                out.ct_params.clear();
                for &p in &lhs.mask_params {
                    out.ct_params.entry(p).or_default().insert(CtOrigin::Xor);
                }
                out.deferred_pads.insert(id);
                return out;
            }
        }
        if l_is_pure_const && rhs.const_key.is_none() && !rhs.mask_params.is_empty() {
            if let Some(ck) = lhs.const_key.clone() {
                let id = pads.record(rhs.mask_params.clone(), ck, sink);
                let mut out = lhs.union(rhs).without_aliases();
                out.ct_params.clear();
                for &p in &rhs.mask_params {
                    out.ct_params.entry(p).or_default().insert(CtOrigin::Xor);
                }
                out.deferred_pads.insert(id);
                return out;
            }
        }
    }

    pads.invalidate(&lhs.deferred_pads);
    pads.invalidate(&rhs.deferred_pads);
    if !l_is_ct_of_r && !r_is_ct_of_l {
        mark_params_with_sink(lhs, param_flows, pads, true, false, Some(sink));
        mark_params_with_sink(rhs, param_flows, pads, true, false, Some(sink));
    }
    let mut out = lhs.union(rhs).without_aliases();
    out.deferred_pads.clear();
    out.ct_params.clear();
    if !l_is_ct_of_r && !r_is_ct_of_l {
        for &p in lhs.mask_params.iter().chain(rhs.mask_params.iter()) {
            out.ct_params.entry(p).or_default().insert(CtOrigin::Xor);
        }
    }
    out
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
    pads: &mut DomainPadTracker,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    enum_variants: &BTreeSet<String>,
) -> FlowVal {
    let arg_vals: Vec<FlowVal> = args
        .iter()
        .map(|a| {
            eval_expr(
                &a.value.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            )
        })
        .collect();

    // Mark direct mask usage by runtime xor helpers (deferring pure domain-separated
    // constant XORs such as RFC 2104 ipad/opad until their consumers are checked).
    if is_mask_builtin(path) {
        let leaf = path.last().map(String::as_str).unwrap_or("mask");
        if arg_vals.len() == 2 {
            return eval_xor_pair(&arg_vals[0], &arg_vals[1], param_flows, pads, leaf);
        }
        for v in &arg_vals {
            pads.invalidate(&v.deferred_pads);
            mark_params_with_sink(v, param_flows, pads, true, false, Some(leaf));
        }
    }

    // 1. User or self-hosted callable summary.
    if let Some(callee_name) = resolve_callable(path, scope, summaries, suffix_index) {
        if let Some(sum) = summaries.get(&callee_name) {
            for av in &arg_vals {
                pads.invalidate(&av.deferred_pads);
            }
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
                            pads,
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
                            pads,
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
            for (pidx, ck, sink) in &sum.exempt_domain_pads {
                for (arg_idx, mapped_pidx) in &mapping {
                    if mapped_pidx == pidx {
                        let av = &arg_vals[*arg_idx];
                        if !av.mask_params.is_empty() {
                            let (id, is_new) = pads.record_with_origin(
                                av.mask_params.clone(),
                                ck.clone(),
                                &format!("{callee_name} -> {sink}"),
                                Some(callee_name.clone()),
                            );
                            if is_new {
                                let mut ids = BTreeSet::new();
                                ids.insert(id);
                                pads.mark_crypto_consumed(&ids);
                            }
                        }
                    }
                }
            }
            for &(fn_pidx, val_pidx, arg_i) in &sum.return_hof_sources {
                let Some(fn_ai) = mapping
                    .iter()
                    .find_map(|(ai, pi)| (*pi == fn_pidx).then_some(*ai))
                else {
                    continue;
                };
                let Some(val_ai) = mapping
                    .iter()
                    .find_map(|(ai, pi)| (*pi == val_pidx).then_some(*ai))
                else {
                    continue;
                };
                let fn_av = &arg_vals[fn_ai];
                let val_av = &arg_vals[val_ai];
                if !fn_av.alias_params.is_empty() {
                    for &caller_fn_pidx in &fn_av.alias_params {
                        for &caller_val_pidx in &val_av.mask_params {
                            out.hof_sources
                                .insert((caller_fn_pidx, caller_val_pidx, arg_i));
                        }
                    }
                } else {
                    let resolved_fn = expr_path(&args[fn_ai].value.node)
                        .and_then(|fp| resolve_callable(&fp, scope, summaries, suffix_index))
                        .and_then(|name| summaries.get(&name));
                    if let Some(fn_sum) = resolved_fn {
                        if fn_sum.return_param_aliases.contains(&arg_i) {
                            out.mask_params.extend(val_av.mask_params.iter().copied());
                            out.alias_params.extend(val_av.alias_params.iter().copied());
                        }
                    }
                }
            }
            for hc in &sum.hof_mask_calls {
                let Some(fn_ai) = mapping
                    .iter()
                    .find_map(|(ai, pi)| (*pi == hc.fn_param).then_some(*ai))
                else {
                    continue;
                };
                let Some(val_ai) = mapping
                    .iter()
                    .find_map(|(ai, pi)| (*pi == hc.val_param).then_some(*ai))
                else {
                    continue;
                };
                let sink = format!("{callee_name} -> {}", hc.sink);
                let resolved_fn = expr_path(&args[fn_ai].value.node)
                    .and_then(|fp| resolve_callable(&fp, scope, summaries, suffix_index))
                    .and_then(|name| summaries.get(&name));
                if let Some(fn_sum) = resolved_fn {
                    if fn_sum.return_param_aliases.contains(&hc.arg_index) {
                        mark_params_with_count(
                            &arg_vals[val_ai],
                            param_flows,
                            pads,
                            true,
                            false,
                            Some(&format!("{} -> {sink}", fn_sum.qualified)),
                            hc.use_count,
                        );
                    }
                } else if !arg_vals[fn_ai].alias_params.is_empty() {
                    for &outer_fn in &arg_vals[fn_ai].alias_params {
                        for &outer_val in &arg_vals[val_ai].mask_params {
                            pads.record_hof_use((outer_fn, outer_val, hc.arg_index), hc.use_count, &sink);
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
                let is_domain_sep_sink = is_domain_sep_crypto_primitive(info);
                for (j, av) in arg_vals.iter().enumerate() {
                    if is_domain_sep_sink {
                        pads.mark_crypto_consumed(&av.deferred_pads);
                    } else {
                        pads.invalidate(&av.deferred_pads);
                    }
                    let arg_name = args
                        .get(j)
                        .and_then(|a| a.name.as_deref())
                        .or_else(|| spec_params.and_then(|p| p.get(j).copied()));
                    if arg_name.is_some_and(is_nonce_slot_name) {
                        mark_params_with_sink(
                            av,
                            param_flows,
                            pads,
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
                            pads,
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
                            pads,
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
            pads.invalidate(&av.deferred_pads);
            out.union_assign(av);
        }
        out.deferred_pads.clear();
        return out.without_aliases();
    }

    // 4. Unresolved builtin/unknown call: only known representation-preserving builtins
    //    (e.g. `__l0_to_bytes`, `to_bytes_be`, `push`) propagate `mask_params` and
    //    `deferred_pads`. Higher-order function params (`F(r, rkeys[i])`), length queries
    //    (`len(k_raw)`), and opaque oracle/stub calls are treated as non-mask-preserving
    //    (matching `freshness/call_check.rs`).
    let preserve_mask = is_mask_preserving_builtin(path);
    let mut out = FlowVal::default();
    if preserve_mask {
        if let Expr::Field { base, .. } = callee_expr {
            let rv = eval_expr(
                &base.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            out.random |= rv.random;
            out.params.extend(rv.params.iter().copied());
            out.mask_params.extend(rv.mask_params.iter().copied());
            out.hof_sources.extend(rv.hof_sources.iter().copied());
            out.deferred_pads.extend(rv.deferred_pads.iter().copied());
        }
    }
    for av in &arg_vals {
        out.random |= av.random;
        out.params.extend(av.params.iter().copied());
        if preserve_mask {
            out.mask_params.extend(av.mask_params.iter().copied());
            out.hof_sources.extend(av.hof_sources.iter().copied());
            out.deferred_pads.extend(av.deferred_pads.iter().copied());
        } else {
            pads.invalidate(&av.deferred_pads);
        }
    }
    if preserve_mask
        && arg_vals.len() == 1
        && out.params.is_empty()
        && !out.random
        && out.deferred_pads.is_empty()
        && path.last().is_some_and(|n| {
            matches!(
                n.as_str(),
                "Hex" | "hex" | "HEX" | "Bytes" | "bytes" | "Bits" | "bits"
            )
        })
    {
        if arg_vals[0]
            .const_key
            .as_deref()
            .is_some_and(|k| k.starts_with("pad:"))
        {
            out.const_key = arg_vals[0].const_key.clone();
        }
    }
    if !preserve_mask && path.len() == 1 {
        if let Some(fv) = env.get(&path[0]) {
            if !fv.alias_params.is_empty() {
                for &fn_pidx in &fv.alias_params {
                    for (arg_i, av) in arg_vals.iter().enumerate() {
                        for &val_pidx in &av.mask_params {
                            out.hof_sources.insert((fn_pidx, val_pidx, arg_i));
                        }
                    }
                }
            }
        }
    }
    out
}
