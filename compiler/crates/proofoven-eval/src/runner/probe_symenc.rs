use super::probe_common::{
    call_sym_decrypt, generate_distinct_sym_key, output_exposes_secret_key, record_key_exposure,
    sample_distinct_value, tamper_value, tamper_value_variants,
};
use super::scheme_helpers::{
    call_scheme_method, find_method_by_role, method_is_callable, sample_missing_params,
    sample_scheme_missing_params,
};
use crate::eval::EvalSession;
use crate::stdlib;
use crate::value::Value;
use proofoven_ir::schemes::{InferredRoles, SchemeInfo, SchemeKind};
use std::collections::BTreeMap;

pub(super) fn probe_symenc_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    roles: &InferredRoles,
    has_delta: bool,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(enc) = find_method_by_role(scheme, "encrypt") else {
        return Ok(());
    };
    let Some(dec) = find_method_by_role(scheme, "decrypt") else {
        return Ok(());
    };
    let Some(msg_name) = roles.msg.as_deref() else {
        return Ok(());
    };
    let kg = find_method_by_role(scheme, "keygen")
        .filter(|m| !m.is_alias && method_is_callable(session, scheme, m));
    let key_param = roles
        .key
        .as_deref()
        .and_then(|kn| enc.params.iter().find(|p| p.name == kn));
    let msg_param = enc.params.iter().find(|p| p.name == msg_name);
    let aad_param = roles
        .aad
        .as_deref()
        .and_then(|an| enc.params.iter().find(|p| p.name == an));
    let nonce_name = roles.nonce.as_deref().or(roles.iv.as_deref());
    let nonce_param = nonce_name.and_then(|nn| enc.params.iter().find(|p| p.name == nn));

    const TRIALS: usize = 5;
    let mut wrong_key_checked = 0usize;
    let mut wrong_key_recovered = 0usize;
    let mut last_wrong_key_trace: Vec<(String, Value)> = Vec::new();
    let mut last_wrong_key_seed = base_seed;

    let mut non_inj_checked = 0usize;
    let mut non_inj_collisions = 0usize;
    let mut last_non_inj_trace: Vec<(String, Value)> = Vec::new();
    let mut last_non_inj_seed = base_seed;

    let mut aead_ct_checked = 0usize;
    let mut aead_ct_accepted = 0usize;
    let mut aead_ct_first: Option<(u64, String, Vec<(String, Value)>)> = None;

    let mut aead_aad_checked = 0usize;
    let mut aead_aad_accepted = 0usize;
    let mut aead_aad_first: Option<(u64, Vec<(String, Value)>)> = None;

    let mut aead_nonce_checked = 0usize;
    let mut aead_nonce_accepted = 0usize;
    let mut aead_nonce_first: Option<(u64, Vec<(String, Value)>)> = None;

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
        if sample_scheme_missing_params(kind, roles, enc, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Some(m1) = bindings.get(msg_name).cloned() else {
            continue;
        };
        let Ok(ct1) = call_scheme_method(session, scheme, enc, &bindings) else {
            continue;
        };
        if let Some(k1) = roles.key.as_deref().and_then(|kn| bindings.get(kn)) {
            if output_exposes_secret_key(&ct1, k1) {
                record_key_exposure(
                    &mut key_exposed_keys,
                    &mut key_exposed_first,
                    k1,
                    trial_seed,
                    &trace,
                    "ct",
                    &ct1,
                );
            }
        }

        // 1. AEAD-specific tampering probes (ciphertext/tag, AAD, nonce/IV).
        if scheme.is_aead {
            // (a) Tamper ciphertext (and tag when tuple `(ct, tag)`).
            for (vlabel, ct_bad) in tamper_value_variants(&ct1) {
                aead_ct_checked += 1;
                if let Ok(out) = call_sym_decrypt(
                    session, scheme, enc, dec, roles, msg_name, &bindings, &ct_bad,
                ) {
                    if stdlib::values_strict_equal(&out, &m1) {
                        aead_ct_accepted += 1;
                        if aead_ct_first.is_none() {
                            let mut t_vars = trace.clone();
                            t_vars.push(("ct".to_string(), ct1.clone()));
                            t_vars.push((vlabel.clone(), ct_bad));
                            t_vars.push(("out".to_string(), out));
                            aead_ct_first = Some((trial_seed, vlabel, t_vars));
                        }
                    }
                }
            }

            // (b) Tamper AAD (flip byte / distinct non-empty AAD).
            if let (Some(aad_name), Some(aad_val)) =
                (roles.aad.as_deref(), roles.aad.as_deref().and_then(|n| bindings.get(n)).cloned())
            {
                let aad_bad = aad_param
                    .and_then(|p| sample_distinct_value(&p.canon_ty, &aad_val, session))
                    .or_else(|| tamper_value(&aad_val));
                if let Some(aad2) = aad_bad {
                    aead_aad_checked += 1;
                    let mut aad_bindings = bindings.clone();
                    aad_bindings.insert(aad_name.to_string(), aad2.clone());
                    if let Ok(out) = call_sym_decrypt(
                        session,
                        scheme,
                        enc,
                        dec,
                        roles,
                        msg_name,
                        &aad_bindings,
                        &ct1,
                    ) {
                        if stdlib::values_strict_equal(&out, &m1) {
                            aead_aad_accepted += 1;
                            if aead_aad_first.is_none() {
                                let mut t_vars = trace.clone();
                                t_vars.push(("aad_tampered".to_string(), aad2));
                                t_vars.push(("ct".to_string(), ct1.clone()));
                                t_vars.push(("out".to_string(), out));
                                aead_aad_first = Some((trial_seed, t_vars));
                            }
                        }
                    }
                }
            }

            // (c) Tamper nonce / IV when present.
            if let (Some(nn), Some(n_val)) =
                (nonce_name, nonce_name.and_then(|n| bindings.get(n)).cloned())
            {
                let n_bad = nonce_param
                    .and_then(|p| sample_distinct_value(&p.canon_ty, &n_val, session))
                    .or_else(|| tamper_value(&n_val));
                if let Some(n2) = n_bad {
                    aead_nonce_checked += 1;
                    let mut n_bindings = bindings.clone();
                    n_bindings.insert(nn.to_string(), n2.clone());
                    if let Ok(out) = call_sym_decrypt(
                        session,
                        scheme,
                        enc,
                        dec,
                        roles,
                        msg_name,
                        &n_bindings,
                        &ct1,
                    ) {
                        if stdlib::values_strict_equal(&out, &m1) {
                            aead_nonce_accepted += 1;
                            if aead_nonce_first.is_none() {
                                let mut t_vars = trace.clone();
                                t_vars.push(("nonce_tampered".to_string(), n2));
                                t_vars.push(("ct".to_string(), ct1.clone()));
                                t_vars.push(("out".to_string(), out));
                                aead_nonce_first = Some((trial_seed, t_vars));
                            }
                        }
                    }
                }
            }
        }

        // 2. Wrong-key independence probe (SymEnc, BlockCipher, AEAD).
        if let (Some(k_name), Some(k1)) = (
            roles.key.as_deref(),
            roles.key.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            if let Some(k2) = generate_distinct_sym_key(session, scheme, kg, key_param, &k1) {
                wrong_key_checked += 1;
                let mut wk_bindings = bindings.clone();
                wk_bindings.insert(k_name.to_string(), k2.clone());
                if let Ok(out) = call_sym_decrypt(
                    session,
                    scheme,
                    enc,
                    dec,
                    roles,
                    msg_name,
                    &wk_bindings,
                    &ct1,
                ) {
                    if stdlib::values_strict_equal(&out, &m1) {
                        wrong_key_recovered += 1;
                        last_wrong_key_seed = trial_seed;
                        last_wrong_key_trace = trace.clone();
                        last_wrong_key_trace.push(("k2".to_string(), k2));
                        last_wrong_key_trace.push(("ct".to_string(), ct1.clone()));
                        last_wrong_key_trace.push(("out".to_string(), out));
                    }
                }
            }
        }

        // 3. Distinct plaintexts under same key -> non-injectivity check.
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
                        last_non_inj_seed = trial_seed;
                        last_non_inj_trace = trace.clone();
                        last_non_inj_trace.push(("m2".to_string(), m2));
                        last_non_inj_trace.push(("ct1".to_string(), ct1.clone()));
                        last_non_inj_trace.push(("ct2".to_string(), ct2));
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
                "secret key exposure in ciphertext output: encrypt output contained the secret key across {} distinct random keys",
                key_exposed_keys.len()
            ),
            tv,
        ));
    }

    if scheme.is_aead {
        // @correctness(delta) covers only honest round-trip failures, NEVER forgery acceptance.
        if aead_ct_checked > 0 && aead_ct_accepted >= 1 {
            let (s, vlabel, t_vars) = aead_ct_first.unwrap_or((base_seed, "tampered".to_string(), Vec::new()));
            return Err((
                s,
                format!(
                    "AEAD ciphertext/tag tampering ({vlabel}) was NOT rejected: decrypt recovered original plaintext m ({aead_ct_accepted}/{aead_ct_checked} tampered probes accepted)"
                ),
                t_vars,
            ));
        }
        if aead_aad_checked > 0 && aead_aad_accepted >= 1 {
            let (s, t_vars) = aead_aad_first.unwrap_or((base_seed, Vec::new()));
            return Err((
                s,
                format!(
                    "AEAD AAD tampering was NOT rejected: decrypt accepted modified AAD and recovered original plaintext m ({aead_aad_accepted}/{aead_aad_checked} trials)"
                ),
                t_vars,
            ));
        }
        if aead_nonce_checked >= 3 && aead_nonce_accepted == aead_nonce_checked {
            let (s, t_vars) = aead_nonce_first.unwrap_or((base_seed, Vec::new()));
            return Err((
                s,
                format!(
                    "AEAD nonce/IV tampering was NOT rejected: decrypt ignored modified nonce/IV and recovered original plaintext m in all {aead_nonce_accepted}/{aead_nonce_checked} trials"
                ),
                t_vars,
            ));
        }
    }

    if wrong_key_checked >= 3 && wrong_key_recovered == wrong_key_checked {
        return Err((
            last_wrong_key_seed,
            format!(
                "cipher appears key-independent (plaintext identity): decrypt with distinct wrong key k2 != k1 recovered plaintext m in all {wrong_key_recovered}/{wrong_key_checked} trials"
            ),
            last_wrong_key_trace,
        ));
    }

    let non_inj_failed = if has_delta {
        non_inj_checked >= 3 && non_inj_collisions == non_inj_checked
    } else {
        non_inj_collisions > 0
    };
    if non_inj_failed {
        return Err((
            last_non_inj_seed,
            format!(
                "non-injective encrypt: distinct plaintexts m1 != m2 encrypted to identical ciphertext under the same key ({non_inj_collisions}/{non_inj_checked} trials)"
            ),
            last_non_inj_trace,
        ));
    }

    Ok(())
}
