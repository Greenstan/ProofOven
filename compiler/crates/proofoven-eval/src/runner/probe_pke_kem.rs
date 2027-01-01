use super::probe_common::{generate_distinct_keypair, sample_distinct_value, tamper_value};
use super::scheme_helpers::{
    bind_output_into_params, call_scheme_method, destructure_pair, find_method_by_role,
    sample_missing_params,
};
use crate::eval::EvalSession;
use crate::stdlib;
use crate::value::Value;
use proofoven_ir::schemes::{InferredRoles, SchemeInfo};
use std::collections::BTreeMap;

pub(super) fn probe_pke_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    has_delta: bool,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(kg) = find_method_by_role(scheme, "keygen") else {
        return Ok(());
    };
    let Some(enc) = find_method_by_role(scheme, "encrypt") else {
        return Ok(());
    };
    let Some(dec) = find_method_by_role(scheme, "decrypt") else {
        return Ok(());
    };
    let (Some(pk_name), Some(sk_name), Some(msg_name)) = (
        roles.pk.as_deref(),
        roles.sk.as_deref(),
        roles.msg.as_deref(),
    ) else {
        return Ok(());
    };
    let msg_param = enc.params.iter().find(|p| p.name == msg_name);

    const TRIALS: usize = 5;
    let mut wrong_sk_checked = 0usize;
    let mut wrong_sk_recovered = 0usize;
    let mut last_sk_seed = base_seed;
    let mut last_sk_trace = Vec::new();

    let mut non_inj_checked = 0usize;
    let mut non_inj_collisions = 0usize;
    let mut last_inj_seed = base_seed;
    let mut last_inj_trace = Vec::new();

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

        if sample_missing_params(enc, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Some(m1) = bindings.get(msg_name).cloned() else {
            continue;
        };
        let Ok(ct1) = call_scheme_method(session, scheme, enc, &bindings) else {
            continue;
        };

        // (a) Wrong secret key sk2 != sk1.
        if let Some((_pk2, sk2)) = generate_distinct_keypair(session, scheme, kg, &pk1, &sk1, false)
        {
            wrong_sk_checked += 1;
            let mut db = bindings.clone();
            db.insert(sk_name.to_string(), sk2.clone());
            if bind_output_into_params(&ct1, &roles.ct, &mut db).is_ok() {
                if let Ok(out) = call_scheme_method(session, scheme, dec, &db) {
                    if stdlib::values_strict_equal(&out, &m1) {
                        wrong_sk_recovered += 1;
                        last_sk_seed = trial_seed;
                        last_sk_trace = trace.clone();
                        last_sk_trace.push(("sk2".to_string(), sk2));
                        last_sk_trace.push(("ct".to_string(), ct1.clone()));
                        last_sk_trace.push(("out".to_string(), out));
                    }
                }
            }
        }

        // (b) Distinct plaintexts m1 != m2 under same pk1.
        if t < 3 {
            let m2_opt = msg_param
                .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
                .or_else(|| tamper_value(&m1));
            if let Some(m2) = m2_opt {
                let mut b2 = bindings.clone();
                b2.insert(msg_name.to_string(), m2.clone());
                if let Ok(ct2) = call_scheme_method(session, scheme, enc, &b2) {
                    non_inj_checked += 1;
                    if stdlib::values_strict_equal(&ct1, &ct2) {
                        non_inj_collisions += 1;
                        last_inj_seed = trial_seed;
                        last_inj_trace = trace.clone();
                        last_inj_trace.push(("m2".to_string(), m2));
                        last_inj_trace.push(("ct1".to_string(), ct1));
                        last_inj_trace.push(("ct2".to_string(), ct2));
                    }
                }
            }
        }
    }

    if wrong_sk_checked >= 3 && wrong_sk_recovered == wrong_sk_checked {
        return Err((
            last_sk_seed,
            format!(
                "PKE appears key-independent (plaintext leakage): decrypt with wrong secret key sk2 != sk1 recovered plaintext m in all {wrong_sk_recovered}/{wrong_sk_checked} trials"
            ),
            last_sk_trace,
        ));
    }

    let non_inj_failed = if has_delta {
        non_inj_checked >= 3 && non_inj_collisions == non_inj_checked
    } else {
        non_inj_collisions > 0
    };
    if non_inj_failed {
        return Err((
            last_inj_seed,
            format!(
                "non-injective PKE encrypt: distinct plaintexts m1 != m2 encrypted to identical ciphertext under pk ({non_inj_collisions}/{non_inj_checked} trials)"
            ),
            last_inj_trace,
        ));
    }
    Ok(())
}

pub(super) fn probe_kem_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(kg) = find_method_by_role(scheme, "keygen") else {
        return Ok(());
    };
    let Some(encaps) = find_method_by_role(scheme, "encapsulate") else {
        return Ok(());
    };
    let Some(decaps) = find_method_by_role(scheme, "decapsulate") else {
        return Ok(());
    };
    let (Some(pk_name), Some(sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
        return Ok(());
    };

    const TRIALS: usize = 5;
    let mut wrong_sk_checked = 0usize;
    let mut wrong_sk_matched = 0usize;
    let mut last_sk_seed = base_seed;
    let mut last_sk_trace = Vec::new();

    let mut tamper_ct_checked = 0usize;
    let mut tamper_ct_matched = 0usize;
    let mut last_ct_seed = base_seed;
    let mut last_ct_trace = Vec::new();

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

        if sample_missing_params(encaps, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(enc_val) = call_scheme_method(session, scheme, encaps, &bindings) else {
            continue;
        };
        let Ok((ct1, ss1)) = destructure_pair(enc_val, "encapsulate(pk)") else {
            continue;
        };

        // (a) Wrong secret key sk2 != sk1.
        if let Some((_pk2, sk2)) = generate_distinct_keypair(session, scheme, kg, &pk1, &sk1, false)
        {
            wrong_sk_checked += 1;
            let mut db = bindings.clone();
            db.insert(sk_name.to_string(), sk2.clone());
            if bind_output_into_params(&ct1, &roles.ct, &mut db).is_ok() {
                if let Ok(ss2) = call_scheme_method(session, scheme, decaps, &db) {
                    if stdlib::values_strict_equal(&ss2, &ss1) {
                        wrong_sk_matched += 1;
                        last_sk_seed = trial_seed;
                        last_sk_trace = trace.clone();
                        last_sk_trace.push(("sk2".to_string(), sk2));
                        last_sk_trace.push(("ct".to_string(), ct1.clone()));
                        last_sk_trace.push(("ss".to_string(), ss1.clone()));
                        last_sk_trace.push(("ss2".to_string(), ss2));
                    }
                }
            }
        }

        // (b) Tampered ciphertext ct2 != ct1.
        if let Some(ct2) = tamper_value(&ct1) {
            tamper_ct_checked += 1;
            let mut db = bindings.clone();
            if bind_output_into_params(&ct2, &roles.ct, &mut db).is_ok() {
                if let Ok(ss2) = call_scheme_method(session, scheme, decaps, &db) {
                    if stdlib::values_strict_equal(&ss2, &ss1) {
                        tamper_ct_matched += 1;
                        last_ct_seed = trial_seed;
                        last_ct_trace = trace.clone();
                        last_ct_trace.push(("ct_orig".to_string(), ct1));
                        last_ct_trace.push(("ct_tampered".to_string(), ct2));
                        last_ct_trace.push(("ss".to_string(), ss1));
                        last_ct_trace.push(("ss2".to_string(), ss2));
                    }
                }
            }
        }
    }

    if wrong_sk_checked >= 3 && wrong_sk_matched == wrong_sk_checked {
        return Err((
            last_sk_seed,
            format!(
                "KEM decapsulate appears key-independent: wrong secret key sk2 != sk1 recovered identical shared secret in all {wrong_sk_matched}/{wrong_sk_checked} trials"
            ),
            last_sk_trace,
        ));
    }
    if tamper_ct_checked >= 3 && tamper_ct_matched == tamper_ct_checked {
        return Err((
            last_ct_seed,
            format!(
                "KEM decapsulate ignores ciphertext: tampered ct2 != ct recovered identical shared secret in all {tamper_ct_matched}/{tamper_ct_checked} trials"
            ),
            last_ct_trace,
        ));
    }
    Ok(())
}
