use super::probe_common::{sample_distinct_value, tamper_value};
use super::scheme_helpers::{
    bind_output_into_params, build_method_args, call_scheme_method, find_method_by_role,
    sample_missing_params,
};
use crate::eval::EvalSession;
use crate::stdlib;
use crate::value::Value;
use proofoven_ir::schemes::{InferredRoles, SchemeInfo};
use std::collections::BTreeMap;

pub(super) fn probe_hash_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(hash_fn) = find_method_by_role(scheme, "hash") else {
        return Ok(());
    };
    let req_params: Vec<&proofoven_ir::schemes::MethodParamInfo> = hash_fn
        .params
        .iter()
        .filter(|p| !p.has_default)
        .collect();
    if req_params.is_empty() {
        return Ok(());
    }

    session.reset_for_trial(base_seed);
    let mut distinct_inputs: Vec<Vec<Value>> = Vec::new();
    let mut digests: Vec<Value> = Vec::new();

    for attempt in 0..24 {
        if distinct_inputs.len() >= 4 {
            break;
        }
        let mut bindings = BTreeMap::new();
        let mut dummy_trace = Vec::new();
        if sample_missing_params(hash_fn, &mut bindings, &mut dummy_trace, session).is_err() {
            break;
        }
        // On later attempts, deterministically tamper the first parameter from previous input
        // so small domains (e.g. Int / Byte / Z_n) still yield distinct inputs cleanly.
        if attempt > 0 {
            if let Some(prev) = distinct_inputs.last() {
                if let Some(first_p) = req_params.first() {
                    if let Some(cur_v) = bindings.get(&first_p.name) {
                        if stdlib::values_strict_equal(cur_v, &prev[0]) {
                            if let Some(mutated) = tamper_value(&prev[0]) {
                                bindings.insert(first_p.name.clone(), mutated);
                            }
                        }
                    }
                }
            }
        }
        let Ok(args) = build_method_args(hash_fn, &bindings) else {
            continue;
        };
        let is_dup = distinct_inputs.iter().any(|prev| {
            prev.len() == args.len()
                && prev
                    .iter()
                    .zip(args.iter())
                    .all(|(a, b)| stdlib::values_strict_equal(a, b))
        });
        if is_dup {
            continue;
        }
        let Ok(digest) = call_scheme_method(session, scheme, hash_fn, &bindings) else {
            continue;
        };
        distinct_inputs.push(args);
        digests.push(digest);
    }

    if digests.len() >= 3 && digests.iter().skip(1).all(|d| stdlib::values_strict_equal(d, &digests[0])) {
        let mut tv = Vec::new();
        for (idx, (inp, dig)) in distinct_inputs.iter().zip(digests.iter()).enumerate() {
            if let Some(first_arg) = inp.first() {
                tv.push((format!("m{}", idx + 1), first_arg.clone()));
            }
            tv.push((format!("h{}", idx + 1), dig.clone()));
        }
        return Err((
            base_seed,
            format!(
                "Hash appears constant / trivially colliding: produced identical digest {} on {} distinct inputs",
                digests[0].to_display_string(),
                digests.len()
            ),
            tv,
        ));
    }
    Ok(())
}

pub(super) fn probe_commitment_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(commit) = find_method_by_role(scheme, "commit") else {
        return Ok(());
    };
    let Some(opener) = find_method_by_role(scheme, "open")
        .or_else(|| find_method_by_role(scheme, "verify"))
    else {
        return Ok(());
    };
    let Some(msg_name) = roles.msg.as_deref() else {
        return Ok(());
    };
    // Only run binding negative check if the message param is also accepted by open/verify.
    if !opener.params.iter().any(|p| p.name == msg_name) {
        return Ok(());
    }
    let msg_param = commit.params.iter().find(|p| p.name == msg_name);
    let setup = find_method_by_role(scheme, "setup")
        .or_else(|| find_method_by_role(scheme, "keygen"))
        .filter(|m| {
            !m.is_alias && session.has_callable(&format!("{}.{}", scheme.qualified_name, m.name))
        });

    const TRIALS: usize = 5;
    let mut checked = 0usize;
    let mut false_accepts = 0usize;
    let mut first_fail: Option<(u64, Vec<(String, Value)>)> = None;

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        if let (Some(setup_m), Some(k_name)) = (setup, roles.key.as_deref()) {
            let mut sb = BTreeMap::new();
            if sample_missing_params(setup_m, &mut sb, &mut trace, session).is_err() {
                continue;
            }
            let Ok(pp) = call_scheme_method(session, scheme, setup_m, &sb) else {
                continue;
            };
            bindings.insert(k_name.to_string(), pp.clone());
            trace.push((k_name.to_string(), pp));
        }
        if sample_missing_params(commit, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Some(m1) = bindings.get(msg_name).cloned() else {
            continue;
        };
        let Ok(comm) = call_scheme_method(session, scheme, commit, &bindings) else {
            continue;
        };
        let m2_opt = msg_param
            .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
            .or_else(|| tamper_value(&m1));
        let Some(m2) = m2_opt else {
            continue;
        };
        let mut ob = bindings.clone();
        ob.insert(msg_name.to_string(), m2.clone());
        if bind_output_into_params(&comm, &roles.ct, &mut ob).is_err() {
            continue;
        }
        checked += 1;
        if let Ok(ok) = call_scheme_method(session, scheme, opener, &ob) {
            if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                false_accepts += 1;
                if first_fail.is_none() {
                    let mut tv = trace.clone();
                    tv.push(("m_tampered".to_string(), m2));
                    tv.push(("comm".to_string(), comm));
                    first_fail = Some((trial_seed, tv));
                }
            }
        }
    }

    if checked >= 3 && false_accepts == checked {
        let (s, tv) = first_fail.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Commitment binding probe failed: open/verify accepted tampered message m2 != m in all {false_accepts}/{checked} trials"
            ),
            tv,
        ));
    }
    Ok(())
}
