use super::stdlib_cache::CallableDef;
use super::stmt_eval::eval_stmts;
use super::types::{
    build_suffix_index, CallableRole, FlowVal, FunctionFlowSummary, ParamFlow, ParamPolicy,
};
use std::collections::BTreeMap;

pub(super) fn solve_fixpoint(
    defs: &[CallableDef<'_>],
    base: &BTreeMap<String, FunctionFlowSummary>,
) -> BTreeMap<String, FunctionFlowSummary> {
    let mut summaries: BTreeMap<String, FunctionFlowSummary> = base.clone();
    for d in defs {
        summaries.insert(
            d.qualified.clone(),
            FunctionFlowSummary {
                qualified: d.qualified.clone(),
                params: d.params.clone(),
                param_flows: vec![ParamFlow::default(); d.params.len()],
                output_is_random: false,
                role: d.role,
                data_param: None,
            },
        );
    }

    // Monotone boolean dataflow over the call graph (recursion / mutual recursion converge).
    let suffix_index = build_suffix_index(summaries.keys().map(String::as_str));
    for _ in 0..64 {
        let mut next = summaries.clone();
        let mut changed = false;
        for def in defs {
            let mut computed = analyze_callable(def, &summaries, &suffix_index);
            // Keep the summary monotone across iterations.
            if let Some(prev) = next.get(&def.qualified) {
                computed.output_is_random |= prev.output_is_random;
                for (i, pf) in computed.param_flows.iter_mut().enumerate() {
                    if let Some(old) = prev.param_flows.get(i) {
                        pf.flows_to_output |= old.flows_to_output;
                        pf.used_in_mask |= old.used_in_mask;
                        pf.used_as_nonce |= old.used_as_nonce;
                        if pf.policy_override.is_none() {
                            pf.policy_override = old.policy_override;
                        }
                        if pf.mask_sink.is_none() {
                            pf.mask_sink = old.mask_sink.clone();
                        }
                        if pf.nonce_sink.is_none() {
                            pf.nonce_sink = old.nonce_sink.clone();
                        }
                    }
                }
                if computed.data_param.is_none() {
                    computed.data_param = prev.data_param;
                }
            }
            if next.get(&def.qualified) != Some(&computed) {
                next.insert(def.qualified.clone(), computed);
                changed = true;
            }
        }
        summaries = next;
        if !changed {
            break;
        }
    }
    summaries
}

fn analyze_callable(
    def: &CallableDef<'_>,
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) -> FunctionFlowSummary {
    let mut env: BTreeMap<String, FlowVal> = BTreeMap::new();
    for (i, p) in def.params.iter().enumerate() {
        env.insert(p.clone(), FlowVal::from_param(i));
    }
    let mut param_flows = vec![ParamFlow::default(); def.params.len()];
    let mut output = FlowVal::default();
    eval_stmts(
        def.body,
        &mut env,
        &mut param_flows,
        &mut output,
        &def.scope,
        summaries,
        suffix_index,
    );
    for (i, pf) in param_flows.iter_mut().enumerate() {
        pf.flows_to_output |= output.params.contains(&i);
    }
    // Stdlib primitive/scheme methods carry canonical API role metadata even when the
    // self-hosted body does not route the IV through a primitive nonce slot.
    let mut data_param = None;
    if let Some((owner, method)) = def.qualified.rsplit_once('.') {
        let owner_short = owner.rsplit('.').next().unwrap_or(owner);
        if let Some(spec) = crate::stdlib_api::lookup_arg_order(&format!("{owner_short}.{method}"))
        {
            for (idx, pname) in spec.params.iter().enumerate() {
                if let Some(pf) = param_flows.get_mut(idx) {
                    if matches!(*pname, "nonce" | "iv" | "rand" | "randomness") {
                        pf.used_as_nonce = true;
                        if pf.nonce_sink.is_none() {
                            pf.nonce_sink = Some(format!("{owner_short}.{method}"));
                        }
                    }
                    if matches!(*pname, "data" | "pt" | "ct" | "msg" | "m")
                        && matches!(def.role, CallableRole::Encrypt | CallableRole::Decrypt)
                    {
                        data_param.get_or_insert(idx);
                    }
                }
            }
        }
    }
    for (role, names) in &def.role_overrides {
        for name in names {
            let Some(idx) = def.params.iter().position(|p| p == name) else {
                continue;
            };
            match role.as_str() {
                "pad" => {
                    if let Some(pf) = param_flows.get_mut(idx) {
                        pf.policy_override = Some(ParamPolicy::OneTimeMask);
                        pf.used_in_mask = true;
                        if pf.mask_sink.is_none() {
                            pf.mask_sink = Some("@roles(pad)".to_string());
                        }
                    }
                }
                "key" => {
                    if let Some(pf) = param_flows.get_mut(idx) {
                        pf.policy_override = Some(ParamPolicy::Reusable);
                    }
                }
                "nonce" | "iv" => {
                    if let Some(pf) = param_flows.get_mut(idx) {
                        pf.policy_override = Some(ParamPolicy::UniqueNonce);
                        pf.used_as_nonce = true;
                        if pf.nonce_sink.is_none() {
                            pf.nonce_sink = Some(format!("@roles({role})"));
                        }
                    }
                }
                "msg" | "ct" => {
                    data_param.get_or_insert(idx);
                }
                _ => {}
            }
        }
    }
    FunctionFlowSummary {
        qualified: def.qualified.clone(),
        params: def.params.clone(),
        param_flows,
        output_is_random: output.random,
        role: def.role,
        data_param,
    }
}
