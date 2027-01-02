use super::scheme_helpers::{
    bind_output_into_params, build_method_args, call_scheme_method, check_hash_fixed_width,
    collect_verify_aux_params, destructure_pair, find_method_by_role, method_is_callable,
    sample_missing_params, sample_scheme_missing_params,
};
use crate::eval::EvalSession;
use crate::stdlib;
use crate::value::Value;
use proofoven_ir::schemes::{InferredRoles, SchemeInfo, SchemeKind};
use std::collections::BTreeMap;

pub(super) fn run_scheme_trial(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    roles: &InferredRoles,
    trace_vars: &mut Vec<(String, Value)>,
) -> Result<(), String> {
    let mut bindings: BTreeMap<String, Value> = BTreeMap::new();

    match kind {
        SchemeKind::SymEnc | SchemeKind::BlockCipher => {
            let enc = find_method_by_role(scheme, "encrypt").ok_or("missing encrypt")?;
            let dec = find_method_by_role(scheme, "decrypt").ok_or("missing decrypt")?;
            let msg_name = roles.msg.as_deref().ok_or("missing msg role")?;

            if let (Some(kg), Some(k_name)) = (
                find_method_by_role(scheme, "keygen")
                    .filter(|m| !m.is_alias && method_is_callable(session, scheme, m)),
                roles.key.as_deref(),
            ) {
                let mut kg_bindings = BTreeMap::new();
                sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
                let k = call_scheme_method(session, scheme, kg, &kg_bindings)?;
                bindings.insert(k_name.to_string(), k.clone());
                trace_vars.push((k_name.to_string(), k));
            }

            sample_scheme_missing_params(kind, roles, enc, &mut bindings, trace_vars, session)?;
            let m = bindings
                .get(msg_name)
                .cloned()
                .ok_or_else(|| format!("missing sampled message `{msg_name}`"))?;

            let ct = call_scheme_method(session, scheme, enc, &bindings)?;
            trace_vars.push(("ct".to_string(), ct.clone()));

            let out = if dec.is_alias {
                let mut dec_bindings = bindings.clone();
                dec_bindings.insert(msg_name.to_string(), ct.clone());
                let args = build_method_args(enc, &dec_bindings)?;
                let qname = format!("{}.{}", scheme.qualified_name, dec.name);
                session.call_fn(&qname, args)?
            } else {
                let mut dec_bindings = bindings.clone();
                bind_output_into_params(&ct, &roles.ct, &mut dec_bindings)?;
                call_scheme_method(session, scheme, dec, &dec_bindings)?
            };
            trace_vars.push(("out".to_string(), out.clone()));

            if !stdlib::values_strict_equal(&out, &m) {
                return Err(format!(
                    "decrypt(encrypt(m)) != m: expected {} ({}), got {} ({})",
                    m.to_display_string(),
                    m.type_name(),
                    out.to_display_string(),
                    out.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::PKE => {
            let kg = find_method_by_role(scheme, "keygen").ok_or("missing keygen")?;
            let enc = find_method_by_role(scheme, "encrypt").ok_or("missing encrypt")?;
            let dec = find_method_by_role(scheme, "decrypt").ok_or("missing decrypt")?;
            let pk_name = roles.pk.as_deref().ok_or("missing pk role")?;
            let sk_name = roles.sk.as_deref().ok_or("missing sk role")?;
            let msg_name = roles.msg.as_deref().ok_or("missing msg role")?;

            let mut kg_bindings = BTreeMap::new();
            sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
            let kg_val = call_scheme_method(session, scheme, kg, &kg_bindings)?;
            let (pk, sk) = destructure_pair(kg_val, "keygen()")?;
            bindings.insert(pk_name.to_string(), pk.clone());
            bindings.insert(sk_name.to_string(), sk.clone());
            trace_vars.push((pk_name.to_string(), pk));
            trace_vars.push((sk_name.to_string(), sk));

            sample_scheme_missing_params(kind, roles, enc, &mut bindings, trace_vars, session)?;
            let m = bindings
                .get(msg_name)
                .cloned()
                .ok_or_else(|| format!("missing sampled message `{msg_name}`"))?;

            let ct = call_scheme_method(session, scheme, enc, &bindings)?;
            trace_vars.push(("ct".to_string(), ct.clone()));

            let mut dec_bindings = bindings.clone();
            bind_output_into_params(&ct, &roles.ct, &mut dec_bindings)?;
            let out = call_scheme_method(session, scheme, dec, &dec_bindings)?;
            trace_vars.push(("out".to_string(), out.clone()));

            if !stdlib::values_strict_equal(&out, &m) {
                return Err(format!(
                    "decrypt(sk, encrypt(pk, m)) != m: expected {} ({}), got {} ({})",
                    m.to_display_string(),
                    m.type_name(),
                    out.to_display_string(),
                    out.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::KEM => {
            let kg = find_method_by_role(scheme, "keygen").ok_or("missing keygen")?;
            let encaps = find_method_by_role(scheme, "encapsulate").ok_or("missing encapsulate")?;
            let decaps = find_method_by_role(scheme, "decapsulate").ok_or("missing decapsulate")?;
            let pk_name = roles.pk.as_deref().ok_or("missing pk role")?;
            let sk_name = roles.sk.as_deref().ok_or("missing sk role")?;

            let mut kg_bindings = BTreeMap::new();
            sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
            let kg_val = call_scheme_method(session, scheme, kg, &kg_bindings)?;
            let (pk, sk) = destructure_pair(kg_val, "keygen()")?;
            bindings.insert(pk_name.to_string(), pk.clone());
            bindings.insert(sk_name.to_string(), sk.clone());
            trace_vars.push((pk_name.to_string(), pk));
            trace_vars.push((sk_name.to_string(), sk));

            sample_missing_params(encaps, &mut bindings, trace_vars, session)?;
            let encaps_val = call_scheme_method(session, scheme, encaps, &bindings)?;
            let (ct, ss) = destructure_pair(encaps_val, "encapsulate(pk)")?;
            trace_vars.push(("ct".to_string(), ct.clone()));
            trace_vars.push(("ss".to_string(), ss.clone()));

            let mut decaps_bindings = bindings.clone();
            bind_output_into_params(&ct, &roles.ct, &mut decaps_bindings)?;
            let ss2 = call_scheme_method(session, scheme, decaps, &decaps_bindings)?;
            trace_vars.push(("ss2".to_string(), ss2.clone()));

            if !stdlib::values_strict_equal(&ss2, &ss) {
                return Err(format!(
                    "decapsulate(sk, ct) != ss: expected {} ({}), got {} ({})",
                    ss.to_display_string(),
                    ss.type_name(),
                    ss2.to_display_string(),
                    ss2.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::Sig => {
            let kg = find_method_by_role(scheme, "keygen").ok_or("missing keygen")?;
            let sign = find_method_by_role(scheme, "sign").ok_or("missing sign")?;
            let verify = find_method_by_role(scheme, "verify").ok_or("missing verify")?;
            let pk_name = roles.pk.as_deref().ok_or("missing pk role")?;
            let sk_name = roles.sk.as_deref().ok_or("missing sk role")?;

            let mut kg_bindings = BTreeMap::new();
            sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
            let kg_val = call_scheme_method(session, scheme, kg, &kg_bindings)?;
            let (pk, sk) = destructure_pair(kg_val, "keygen()")?;
            bindings.insert(pk_name.to_string(), pk.clone());
            bindings.insert(sk_name.to_string(), sk.clone());
            trace_vars.push((pk_name.to_string(), pk));
            trace_vars.push((sk_name.to_string(), sk));

            sample_missing_params(sign, &mut bindings, trace_vars, session)?;
            let sig = call_scheme_method(session, scheme, sign, &bindings)?;
            trace_vars.push(("sig".to_string(), sig.clone()));

            let mut excluded: Vec<&str> = vec![pk_name];
            for s in &roles.shared {
                excluded.push(s.as_str());
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let sig_params = collect_verify_aux_params(verify, &excluded, roles.sig.as_deref());
            let mut verify_bindings = bindings.clone();
            bind_output_into_params(&sig, &sig_params, &mut verify_bindings)?;

            let ok = call_scheme_method(session, scheme, verify, &verify_bindings)?;
            trace_vars.push(("ok".to_string(), ok.clone()));

            if !stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                return Err(format!(
                    "verify(pk, m, sign(sk, m)) != true: got {} ({})",
                    ok.to_display_string(),
                    ok.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::MAC => {
            let tag_fn = find_method_by_role(scheme, "tag").ok_or("missing tag")?;
            let verify = find_method_by_role(scheme, "verify").ok_or("missing verify")?;

            if let (Some(kg), Some(k_name)) = (
                find_method_by_role(scheme, "keygen")
                    .filter(|m| !m.is_alias && method_is_callable(session, scheme, m)),
                roles.key.as_deref(),
            ) {
                let mut kg_bindings = BTreeMap::new();
                sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
                let k = call_scheme_method(session, scheme, kg, &kg_bindings)?;
                bindings.insert(k_name.to_string(), k.clone());
                trace_vars.push((k_name.to_string(), k));
            }

            sample_missing_params(tag_fn, &mut bindings, trace_vars, session)?;
            let t = call_scheme_method(session, scheme, tag_fn, &bindings)?;
            trace_vars.push(("tag".to_string(), t.clone()));

            let mut excluded: Vec<&str> = roles.shared.iter().map(String::as_str).collect();
            if let Some(k) = roles.key.as_deref() {
                excluded.push(k);
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let tag_params = collect_verify_aux_params(verify, &excluded, roles.tag.as_deref());
            let mut verify_bindings = bindings.clone();
            bind_output_into_params(&t, &tag_params, &mut verify_bindings)?;

            let ok = call_scheme_method(session, scheme, verify, &verify_bindings)?;
            trace_vars.push(("ok".to_string(), ok.clone()));

            if !stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                return Err(format!(
                    "verify(k, m, tag(k, m)) != true: got {} ({})",
                    ok.to_display_string(),
                    ok.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::Hash => {
            let hash_fn = find_method_by_role(scheme, "hash").ok_or("missing hash")?;
            sample_missing_params(hash_fn, &mut bindings, trace_vars, session)?;
            let h1 = call_scheme_method(session, scheme, hash_fn, &bindings)?;
            let h2 = call_scheme_method(session, scheme, hash_fn, &bindings)?;
            trace_vars.push(("h1".to_string(), h1.clone()));
            trace_vars.push(("h2".to_string(), h2.clone()));

            if !stdlib::values_strict_equal(&h1, &h2) {
                return Err(format!(
                    "non-deterministic hash: h1 = {} ({}) != h2 = {} ({})",
                    h1.to_display_string(),
                    h1.type_name(),
                    h2.to_display_string(),
                    h2.type_name()
                ));
            }
            check_hash_fixed_width(&hash_fn.canon_ret, &h1)?;
            Ok(())
        }
        SchemeKind::Codec => {
            let enc = find_method_by_role(scheme, "encode").ok_or("missing encode")?;
            let dec = find_method_by_role(scheme, "decode").ok_or("missing decode")?;
            let msg_name = roles.msg.as_deref().ok_or("missing input role")?;

            sample_scheme_missing_params(kind, roles, enc, &mut bindings, trace_vars, session)?;
            let x = bindings
                .get(msg_name)
                .cloned()
                .ok_or_else(|| format!("missing sampled input `{msg_name}`"))?;

            let encoded = call_scheme_method(session, scheme, enc, &bindings)?;
            trace_vars.push(("encoded".to_string(), encoded.clone()));

            let out = if dec.is_alias {
                let mut dec_bindings = bindings.clone();
                dec_bindings.insert(msg_name.to_string(), encoded.clone());
                let args = build_method_args(enc, &dec_bindings)?;
                let qname = format!("{}.{}", scheme.qualified_name, dec.name);
                session.call_fn(&qname, args)?
            } else {
                let mut dec_bindings = bindings.clone();
                bind_output_into_params(&encoded, &roles.ct, &mut dec_bindings)?;
                call_scheme_method(session, scheme, dec, &dec_bindings)?
            };
            trace_vars.push(("out".to_string(), out.clone()));

            if !stdlib::values_strict_equal(&out, &x) {
                return Err(format!(
                    "decode(encode(x)) != x: expected {} ({}), got {} ({})",
                    x.to_display_string(),
                    x.type_name(),
                    out.to_display_string(),
                    out.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::Commitment => {
            let commit = find_method_by_role(scheme, "commit").ok_or("missing commit")?;
            let opener = find_method_by_role(scheme, "open")
                .or_else(|| find_method_by_role(scheme, "verify"))
                .ok_or("missing open/verify")?;

            if let (Some(setup), Some(k_name)) = (
                find_method_by_role(scheme, "setup")
                    .or_else(|| find_method_by_role(scheme, "keygen"))
                    .filter(|m| !m.is_alias && method_is_callable(session, scheme, m)),
                roles.key.as_deref(),
            ) {
                let mut setup_bindings = BTreeMap::new();
                sample_missing_params(setup, &mut setup_bindings, trace_vars, session)?;
                let pp = call_scheme_method(session, scheme, setup, &setup_bindings)?;
                bindings.insert(k_name.to_string(), pp.clone());
                trace_vars.push((k_name.to_string(), pp));
            }

            sample_missing_params(commit, &mut bindings, trace_vars, session)?;
            let comm = call_scheme_method(session, scheme, commit, &bindings)?;
            trace_vars.push(("comm".to_string(), comm.clone()));

            let mut open_bindings = bindings.clone();
            bind_output_into_params(&comm, &roles.ct, &mut open_bindings)?;
            let ok = call_scheme_method(session, scheme, opener, &open_bindings)?;
            trace_vars.push(("ok".to_string(), ok.clone()));

            if !stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                return Err(format!(
                    "open/verify(commit(m)) != true: got {} ({})",
                    ok.to_display_string(),
                    ok.type_name()
                ));
            }
            Ok(())
        }
    }
}
