use std::collections::{BTreeMap, BTreeSet};

use crate::type_canon::CanonType;

use super::contract_helpers::{
    check_ciphertext_shape, check_verify_returns_bool, contract_types_compatible, find_param,
    first_override, is_iv_param_name, is_key_param_name, is_nonce_param_name, is_option_like_type,
    merge_role_overrides, push_contract_diag, unique_param_by_exact_type, unique_param_by_type,
};
use super::single::MethodRecord;
use super::types::{InferredRoles, MethodParamInfo, SchemeDiag};

pub(super) fn check_mac_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let tag_fn = by_role.get("tag").map(|&i| &records[i])?;
    let verify = by_role.get("verify").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if tag_fn.info.is_alias || verify.info.is_alias {
        return None;
    }

    check_verify_returns_bool(scheme_name, "MAC", strict, verify, diags);

    let overrides = merge_role_overrides(&[tag_fn, verify]);
    let verify_names: BTreeSet<&str> = verify.info.params.iter().map(|p| p.name.as_str()).collect();

    // Shared params between `tag` and `verify` (typically key `k` and message `m`).
    let mut shared = Vec::new();
    for p in &tag_fn.info.params {
        if verify_names.contains(p.name.as_str()) {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();

    for s_name in &shared {
        if let (Some(tp), Some(vp)) = (
            find_param(&tag_fn.info, s_name),
            find_param(&verify.info, s_name),
        ) {
            if !contract_types_compatible(&tp.canon_ty, &vp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    verify.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        tp.canon_ty, tag_fn.info.name, vp.canon_ty, verify.info.name
                    ),
                    format!("Give `{s_name}` compatible canonical types in `{}` and `{}`.", tag_fn.info.name, verify.info.name),
                );
            }
        }
    }

    // Every non-default param of `tag` should also be passed to `verify`.
    for tp in &tag_fn.info.params {
        if !tp.has_default && !shared_set.contains(tp.name.as_str()) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_MISSING_PARAM",
                "W_SCHEME_CONTRACT_MISSING_PARAM",
                verify.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` is missing shared parameter `{}` present in `{}`",
                    verify.info.name, tp.name, tag_fn.info.name
                ),
                format!("Add `{}: {}` to `{}`.", tp.name, tp.canon_ty, verify.info.name),
            );
        }
    }

    // Identify key param: compare canonicalized parameter types against `keygen()`'s
    // return type (exact match first so `Bits(128)` does not conflate with `Bytes`) before
    // falling back to parameter names or compatible-type matching.
    let key_name = first_override(&overrides, "key")
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            unique_param_by_exact_type(&kg.info.canon_ret, tag_fn.info.params.iter())
                .map(|p| p.name.clone())
        })
        .or_else(|| {
            tag_fn
                .info
                .params
                .iter()
                .find(|p| is_key_param_name(&p.name))
                .map(|p| p.name.clone())
        })
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            unique_param_by_type(&kg.info.canon_ret, tag_fn.info.params.iter())
                .map(|p| p.name.clone())
        });

    if let (Some(kg), Some(k_name)) = (kg.filter(|k| !k.info.is_alias), &key_name) {
        if kg.info.canon_ret != CanonType::Any {
            if let Some(kp) = find_param(&tag_fn.info, k_name) {
                if !contract_types_compatible(&kg.info.canon_ret, &kp.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                        "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                        kg.info.span,
                        format!(
                            "scheme '{scheme_name}': `{}` returns `{}` which does not match MAC key parameter `{k_name}: {}`",
                            kg.info.name, kg.info.canon_ret, kp.canon_ty
                        ),
                        format!("Align `{}`'s return type with key parameter `{k_name}`.", kg.info.name),
                    );
                }
            }
        }
    }

    // Identify message param in `tag`
    let msg_param = if let Some(m_name) = first_override(&overrides, "msg") {
        find_param(&tag_fn.info, &m_name)
    } else {
        let non_key: Vec<&MethodParamInfo> = tag_fn
            .info
            .params
            .iter()
            .filter(|p| {
                !p.has_default
                    && key_name.as_deref() != Some(p.name.as_str())
                    && !is_nonce_param_name(&p.name, key_name.is_some())
                    && !is_iv_param_name(&p.name)
            })
            .collect();
        if non_key.len() == 1 {
            Some(non_key[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                tag_fn.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify key and message parameters of MAC method `{}`",
                    tag_fn.info.name
                ),
                "Name the key parameter `k`/`key` or annotate `@roles(key = \"...\", msg = \"...\")`.".to_string(),
            );
            None
        }
    };

    // Remaining non-default param(s) of `verify` -> tag param(s)
    let tag_params: Vec<&MethodParamInfo> = if let Some(tag_names) = overrides.get("tag") {
        tag_names
            .iter()
            .filter_map(|tn| find_param(&verify.info, tn))
            .collect()
    } else {
        verify
            .info
            .params
            .iter()
            .filter(|p| !p.has_default && !shared_set.contains(p.name.as_str()))
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &tag_fn.info.name,
        &tag_fn.info.canon_ret,
        &verify.info.name,
        verify.info.span,
        &tag_params,
        diags,
    );

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: key_name,
        pk: None,
        sk: None,
        ct: Vec::new(),
        shared,
        sig: None,
        tag: tag_params.first().map(|p| p.name.clone()),
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}

pub(super) fn check_codec_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let enc = by_role.get("encode").map(|&i| &records[i])?;
    let dec = by_role.get("decode").map(|&i| &records[i])?;
    if enc.info.is_alias || dec.info.is_alias {
        return None;
    }

    let overrides = merge_role_overrides(&[enc, dec]);
    let explicit_msg = first_override(&overrides, "msg");
    let explicit_ct = overrides.get("ct").cloned();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    // Shared params (optional for Codec, e.g. config/alphabet)
    let mut shared = Vec::new();
    for p in &enc.info.params {
        if dec_names.contains(p.name.as_str())
            && explicit_msg.as_deref() != Some(p.name.as_str())
            && !explicit_ct
                .as_ref()
                .is_some_and(|v| v.iter().any(|c| c == &p.name))
        {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();
    for s_name in &shared {
        if let (Some(ep), Some(dp)) = (find_param(&enc.info, s_name), find_param(&dec.info, s_name))
        {
            if !contract_types_compatible(&ep.canon_ty, &dp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    dec.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `encode` but `{}` in `decode`",
                        ep.canon_ty, dp.canon_ty
                    ),
                    format!("Give `{s_name}` compatible types in `encode` and `decode`."),
                );
            }
        }
    }

    let enc_rem: Vec<&MethodParamInfo> = enc
        .info
        .params
        .iter()
        .filter(|p| !p.has_default && !shared_set.contains(p.name.as_str()))
        .collect();
    let msg_param = if let Some(ref m_name) = explicit_msg {
        find_param(&enc.info, m_name)
    } else if enc_rem.len() == 1 {
        Some(enc_rem[0])
    } else if enc_rem.is_empty() && enc.info.params.len() == 1 && dec.info.params.len() == 1 {
        // Common Codec pattern: `encode(x: A) -> B` and `decode(x: B) -> A` reuse `x`.
        shared.clear();
        Some(&enc.info.params[0])
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_ROLE_AMBIGUOUS",
            "W_SCHEME_ROLE_AMBIGUOUS",
            enc.info.span,
            format!("scheme '{scheme_name}': cannot unambiguously identify input parameter of `encode`"),
            "Use distinct input/encoded parameter names or annotate `@roles(msg = \"...\", ct = \"...\")`.".to_string(),
        );
        None
    };

    let shared_set_final: BTreeSet<&str> = shared.iter().map(String::as_str).collect();
    let ct_params: Vec<&MethodParamInfo> = if let Some(ref ct_names) = explicit_ct {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&dec.info, cn))
            .collect()
    } else {
        dec.info
            .params
            .iter()
            .filter(|p| !p.has_default && !shared_set_final.contains(p.name.as_str()))
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &enc.info.name,
        &enc.info.canon_ret,
        &dec.info.name,
        dec.info.span,
        &ct_params,
        diags,
    );

    if let Some(mp) = msg_param {
        if dec.info.canon_ret != CanonType::Any
            && mp.canon_ty != CanonType::Any
            && !is_option_like_type(&dec.info.canon_ret)
            && !contract_types_compatible(&dec.info.canon_ret, &mp.canon_ty)
        {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                dec.info.span,
                format!(
                    "scheme '{scheme_name}': `decode` returns `{}` which does not match `encode` input `{}: {}`",
                    dec.info.canon_ret, mp.name, mp.canon_ty
                ),
                format!("Make `decode` return `{}`.", mp.canon_ty),
            );
        }
    }

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: None,
        pk: None,
        sk: None,
        ct: ct_params.iter().map(|p| p.name.clone()).collect(),
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}
