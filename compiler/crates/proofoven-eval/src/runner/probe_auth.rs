use super::probe_common::{
    generate_distinct_keypair, generate_distinct_sym_key, is_large_auth_value,
    output_exposes_secret_key, record_key_exposure, sample_distinct_value, tamper_value,
};
use super::scheme_helpers::{
    bind_output_into_params, call_scheme_method, collect_verify_aux_params, destructure_pair,
    find_method_by_role, method_is_callable, sample_missing_params,
};
use crate::eval::EvalSession;
use crate::stdlib;
use crate::value::Value;
use proofoven_ir::schemes::{InferredRoles, SchemeInfo};
use std::collections::BTreeMap;

pub(super) fn probe_mac_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(tag_fn) = find_method_by_role(scheme, "tag") else {
        return Ok(());
    };
    let Some(verify) = find_method_by_role(scheme, "verify") else {
        return Ok(());
    };
    let kg = find_method_by_role(scheme, "keygen")
        .filter(|m| !m.is_alias && method_is_callable(session, scheme, m));
    let key_param = roles
        .key
        .as_deref()
        .and_then(|kn| tag_fn.params.iter().find(|p| p.name == kn));
    let msg_param = roles
        .msg
        .as_deref()
        .and_then(|mn| tag_fn.params.iter().find(|p| p.name == mn));

    let mut excluded: Vec<&str> = roles.shared.iter().map(String::as_str).collect();
    if let Some(k) = roles.key.as_deref() {
        excluded.push(k);
    }
    if let Some(m) = roles.msg.as_deref() {
        excluded.push(m);
    }
    let tag_params = collect_verify_aux_params(verify, &excluded, roles.tag.as_deref());
    if tag_params.is_empty() {
        return Ok(());
    }

    const TRIALS: usize = 8;
    let mut large_tag = false;
    let mut msg_accepts = 0usize;
    let mut msg_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut tag_accepts = 0usize;
    let mut tag_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut key_accepts = 0usize;
    let mut key_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut key_exposed_keys: Vec<Value> = Vec::new();
    let mut key_exposed_first: Option<(u64, Vec<(String, Value)>)> = None;

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        if let (Some(kg_m), Some(k_name)) = (kg, roles.key.as_deref()) {
            let mut kg_bindings = BTreeMap::new();
            if sample_missing_params(kg_m, &mut kg_bindings, &mut trace, session).is_err() {
                continue;
            }
            let Ok(k1) = call_scheme_method(session, scheme, kg_m, &kg_bindings) else {
                continue;
            };
            bindings.insert(k_name.to_string(), k1.clone());
            trace.push((k_name.to_string(), k1));
        }
        if sample_missing_params(tag_fn, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(tag_val) = call_scheme_method(session, scheme, tag_fn, &bindings) else {
            continue;
        };
        if let Some(k1) = roles.key.as_deref().and_then(|kn| bindings.get(kn)) {
            if output_exposes_secret_key(&tag_val, k1) {
                record_key_exposure(
                    &mut key_exposed_keys,
                    &mut key_exposed_first,
                    k1,
                    trial_seed,
                    &trace,
                    "tag",
                    &tag_val,
                );
            }
        }
        if is_large_auth_value(&tag_val) {
            large_tag = true;
        }

        // (a) Forgery with tampered message m2 != m1, same tag.
        if let (Some(m_name), Some(m1)) = (
            roles.msg.as_deref(),
            roles.msg.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            let m2_opt = msg_param
                .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
                .or_else(|| tamper_value(&m1));
            if let Some(m2) = m2_opt {
                let mut vb = bindings.clone();
                vb.insert(m_name.to_string(), m2.clone());
                if bind_output_into_params(&tag_val, &tag_params, &mut vb).is_ok() {
                    if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                        if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                            msg_accepts += 1;
                            if msg_first.is_none() {
                                let mut tv = trace.clone();
                                tv.push(("m_tampered".to_string(), m2));
                                tv.push(("tag".to_string(), tag_val.clone()));
                                msg_first = Some((trial_seed, tv));
                            }
                        }
                    }
                }
            }
        }

        // (b) Forgery with tampered tag t2 != t1, same message.
        if let Some(t2) = tamper_value(&tag_val) {
            let mut vb = bindings.clone();
            if bind_output_into_params(&t2, &tag_params, &mut vb).is_ok() {
                if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                    if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                        tag_accepts += 1;
                        if tag_first.is_none() {
                            let mut tv = trace.clone();
                            tv.push(("tag_orig".to_string(), tag_val.clone()));
                            tv.push(("tag_tampered".to_string(), t2));
                            tag_first = Some((trial_seed, tv));
                        }
                    }
                }
            }
        }

        // (c) Wrong key k2 != k1, same (m, tag).
        if let (Some(k_name), Some(k1)) = (
            roles.key.as_deref(),
            roles.key.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            if let Some(k2) = generate_distinct_sym_key(session, scheme, kg, key_param, &k1) {
                let mut vb = bindings.clone();
                vb.insert(k_name.to_string(), k2.clone());
                if bind_output_into_params(&tag_val, &tag_params, &mut vb).is_ok() {
                    if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                        if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                            key_accepts += 1;
                            if key_first.is_none() {
                                let mut tv = trace.clone();
                                tv.push(("k2".to_string(), k2));
                                tv.push(("tag".to_string(), tag_val.clone()));
                                key_first = Some((trial_seed, tv));
                            }
                        }
                    }
                }
            }
        }
    }

    if key_exposed_keys.len() >= 2 {
        let (s, tv) = key_exposed_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "secret key exposure in MAC tag / output: tag contained the secret key across {} distinct random keys",
                key_exposed_keys.len()
            ),
            tv,
        ));
    }

    let thresh = if large_tag { 1 } else { 2 };
    if tag_accepts >= thresh {
        let (s, tv) = tag_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "MAC forgery probe failed: verify(k, m, t_tampered) returned true for tampered tag t2 != t ({tag_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if msg_accepts >= thresh {
        let (s, tv) = msg_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "MAC forgery probe failed: verify(k, m2, t) returned true for tampered message m2 != m ({msg_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if key_accepts >= thresh {
        let (s, tv) = key_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "MAC forgery probe failed: verify(k2, m, t) returned true under wrong key k2 != k ({key_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    Ok(())
}

pub(super) fn probe_sig_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(kg) = find_method_by_role(scheme, "keygen") else {
        return Ok(());
    };
    let Some(sign) = find_method_by_role(scheme, "sign") else {
        return Ok(());
    };
    let Some(verify) = find_method_by_role(scheme, "verify") else {
        return Ok(());
    };
    let (Some(pk_name), Some(sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
        return Ok(());
    };
    let msg_param = roles
        .msg
        .as_deref()
        .and_then(|mn| sign.params.iter().find(|p| p.name == mn));

    let mut excluded: Vec<&str> = vec![pk_name];
    for s in &roles.shared {
        excluded.push(s.as_str());
    }
    if let Some(m) = roles.msg.as_deref() {
        excluded.push(m);
    }
    let sig_params = collect_verify_aux_params(verify, &excluded, roles.sig.as_deref());
    if sig_params.is_empty() {
        return Ok(());
    }

    const TRIALS: usize = 8;
    let mut large_sig = false;
    let mut msg_accepts = 0usize;
    let mut msg_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut sig_accepts = 0usize;
    let mut sig_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut pk_accepts = 0usize;
    let mut pk_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut sk_exposed_keys: Vec<Value> = Vec::new();
    let mut sk_exposed_first: Option<(u64, Vec<(String, Value)>)> = None;

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        let mut kg_bindings = BTreeMap::new();
        if sample_missing_params(kg, &mut kg_bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(kg_val) = call_scheme_method(session, scheme, kg, &kg_bindings) else {
            continue;
        };
        let Ok((pk1, sk1)) = destructure_pair(kg_val, "keygen()") else {
            continue;
        };
        bindings.insert(pk_name.to_string(), pk1.clone());
        bindings.insert(sk_name.to_string(), sk1.clone());
        trace.push((pk_name.to_string(), pk1.clone()));
        trace.push((sk_name.to_string(), sk1.clone()));

        if sample_missing_params(sign, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(sig_val) = call_scheme_method(session, scheme, sign, &bindings) else {
            continue;
        };
        if output_exposes_secret_key(&sig_val, &sk1) {
            record_key_exposure(
                &mut sk_exposed_keys,
                &mut sk_exposed_first,
                &sk1,
                trial_seed,
                &trace,
                "sig",
                &sig_val,
            );
        }
        if is_large_auth_value(&sig_val) {
            large_sig = true;
        }

        // (a) Tampered message m2 != m1.
        if let (Some(m_name), Some(m1)) = (
            roles.msg.as_deref(),
            roles.msg.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            let m2_opt = msg_param
                .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
                .or_else(|| tamper_value(&m1));
            if let Some(m2) = m2_opt {
                let mut vb = bindings.clone();
                vb.insert(m_name.to_string(), m2.clone());
                if bind_output_into_params(&sig_val, &sig_params, &mut vb).is_ok() {
                    if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                        if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                            msg_accepts += 1;
                            if msg_first.is_none() {
                                let mut tv = trace.clone();
                                tv.push(("m_tampered".to_string(), m2));
                                tv.push(("sig".to_string(), sig_val.clone()));
                                msg_first = Some((trial_seed, tv));
                            }
                        }
                    }
                }
            }
        }

        // (b) Tampered signature sig2 != sig.
        if let Some(sig2) = tamper_value(&sig_val) {
            let mut vb = bindings.clone();
            if bind_output_into_params(&sig2, &sig_params, &mut vb).is_ok() {
                if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                    if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                        sig_accepts += 1;
                        if sig_first.is_none() {
                            let mut tv = trace.clone();
                            tv.push(("sig_orig".to_string(), sig_val.clone()));
                            tv.push(("sig_tampered".to_string(), sig2));
                            sig_first = Some((trial_seed, tv));
                        }
                    }
                }
            }
        }

        // (c) Wrong public key pk2 != pk1.
        if let Some((pk2, _sk2)) = generate_distinct_keypair(session, scheme, kg, &pk1, &sk1, true) {
            let mut vb = bindings.clone();
            vb.insert(pk_name.to_string(), pk2.clone());
            if bind_output_into_params(&sig_val, &sig_params, &mut vb).is_ok() {
                if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                    if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                        pk_accepts += 1;
                        if pk_first.is_none() {
                            let mut tv = trace.clone();
                            tv.push(("pk2".to_string(), pk2));
                            tv.push(("sig".to_string(), sig_val.clone()));
                            pk_first = Some((trial_seed, tv));
                        }
                    }
                }
            }
        }
    }

    if sk_exposed_keys.len() >= 2 {
        let (s, tv) = sk_exposed_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "secret key exposure in signature output: sign output contained the signing key across {} distinct random keys",
                sk_exposed_keys.len()
            ),
            tv,
        ));
    }

    let thresh = if large_sig { 1 } else { 2 };
    if sig_accepts >= thresh {
        let (s, tv) = sig_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Signature forgery probe failed: verify(pk, m, sig_tampered) returned true for tampered signature ({sig_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if msg_accepts >= thresh {
        let (s, tv) = msg_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Signature forgery probe failed: verify(pk, m2, sig) returned true for tampered message m2 != m ({msg_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if pk_accepts >= thresh {
        let (s, tv) = pk_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Signature forgery probe failed: verify(pk2, m, sig) returned true under wrong public key pk2 != pk ({pk_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    Ok(())
}
