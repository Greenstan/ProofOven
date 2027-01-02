use std::collections::{BTreeMap, BTreeSet};

use crate::type_canon::CanonType;

use super::contract_helpers::{
    check_ciphertext_shape, contract_types_compatible, find_param, first_override,
    is_aad_param_name, is_context_param_name, is_iv_param_name, is_key_param_name,
    is_nonce_param_name, is_option_like_type, merge_role_overrides, push_contract_diag,
    unique_param_by_exact_type, unique_param_by_type,
};
use super::single::MethodRecord;
use super::types::{InferredRoles, MethodParamInfo, SchemeDiag};

pub(super) fn check_symenc_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let enc = by_role.get("encrypt").map(|&i| &records[i])?;
    let dec = by_role.get("decrypt").map(|&i| &records[i]);
    let kg = by_role.get("keygen").map(|&i| &records[i]);

    // If either partner is a `SchemeAlias` (e.g. `decrypt = encrypt^-1`), do not fail
    // contract signature checks against an empty alias param list; infer basic roles from `encrypt`.
    if enc.info.is_alias || dec.is_none_or(|d| d.info.is_alias) {
        return infer_single_encrypt_roles(enc);
    }
    let dec = dec?;

    let overrides = merge_role_overrides(&[enc, dec]);
    let explicit_msg = enc
        .role_overrides
        .get("msg")
        .and_then(|v| v.first())
        .cloned()
        .or_else(|| first_override(&overrides, "msg"));
    let explicit_ct = dec
        .role_overrides
        .get("ct")
        .cloned()
        .or_else(|| overrides.get("ct").cloned());
    let explicit_key_enc = enc
        .role_overrides
        .get("key")
        .and_then(|v| v.first())
        .cloned()
        .or_else(|| first_override(&overrides, "key"));
    let explicit_key_dec = dec
        .role_overrides
        .get("key")
        .and_then(|v| v.first())
        .cloned()
        .or_else(|| first_override(&overrides, "key"));

    let enc_names: BTreeSet<&str> = enc.info.params.iter().map(|p| p.name.as_str()).collect();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    // 1. Shared context params: same name in both `encrypt` and `decrypt`,
    //    excluding any param explicitly pinned to `msg` or `ct`.
    let mut shared: Vec<String> = Vec::new();
    for p in &enc.info.params {
        if dec_names.contains(p.name.as_str()) {
            let is_pinned_msg = explicit_msg.as_deref() == Some(p.name.as_str());
            let is_pinned_ct = explicit_ct
                .as_ref()
                .is_some_and(|v| v.iter().any(|c| c == &p.name));
            if !is_pinned_msg && !is_pinned_ct {
                shared.push(p.name.clone());
            }
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();

    // Check canonical type compatibility on every shared parameter.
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
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        ep.canon_ty, enc.info.name, dp.canon_ty, dec.info.name
                    ),
                    format!(
                        "Give parameter `{s_name}` compatible canonical types in both `{}` and `{}`.",
                        enc.info.name, dec.info.name
                    ),
                );
            }
        }
    }

    // 2. Remaining params in `encrypt` (excluding shared and explicit key/nonce/iv/aad)
    let mut enc_rem: Vec<&MethodParamInfo> = enc
        .info
        .params
        .iter()
        .filter(|p| {
            !p.has_default
                && !shared_set.contains(p.name.as_str())
                && explicit_key_enc.as_deref() != Some(p.name.as_str())
                && first_override(&overrides, "nonce").as_deref() != Some(p.name.as_str())
                && first_override(&overrides, "iv").as_deref() != Some(p.name.as_str())
                && first_override(&overrides, "aad").as_deref() != Some(p.name.as_str())
        })
        .collect();

    // If `explicit_msg` is set and present in `encrypt`, resolve it directly.
    let mut missing_from_dec: Vec<&MethodParamInfo> = Vec::new();
    let msg_param: Option<&MethodParamInfo> = if let Some(ref m_name) = explicit_msg {
        let found = find_param(&enc.info, m_name);
        // Any remaining non-msg params in `encrypt` must be missing from `decrypt`.
        for p in &enc_rem {
            if p.name != *m_name && !p.has_default {
                missing_from_dec.push(*p);
            }
        }
        found
    } else if enc_rem.len() == 1 {
        Some(enc_rem[0])
    } else if enc_rem.len() > 1 {
        // Partition into recognizable context/key params missing from `decrypt` vs message candidates.
        let (ctx_like, non_ctx): (Vec<&MethodParamInfo>, Vec<&MethodParamInfo>) = enc_rem
            .drain(..)
            .partition(|p| is_context_param_name(&p.name));
        if non_ctx.len() == 1 && !ctx_like.is_empty() {
            missing_from_dec.extend(ctx_like);
            Some(non_ctx[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify the message parameter of `{}` among ({})",
                    enc.info.name,
                    enc.info
                        .params
                        .iter()
                        .filter(|p| !shared_set.contains(p.name.as_str()))
                        .map(|p| p.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                "Align shared parameter names between `encrypt` and `decrypt`, or add `@roles(msg = \"...\", key = \"...\")`.".to_string(),
            );
            None
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_ROLE_AMBIGUOUS",
            "W_SCHEME_ROLE_AMBIGUOUS",
            enc.info.span,
            format!(
                "scheme '{scheme_name}': `{}` has no distinct message parameter (all parameters share names with `{}`)",
                enc.info.name, dec.info.name
            ),
            "Give the plaintext and ciphertext parameters distinct names (e.g. `pt` and `ct`) or annotate `@roles(msg = \"...\", ct = \"...\")`.".to_string(),
        );
        None
    };

    for mp in &missing_from_dec {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            dec.info.span,
            format!(
                "scheme '{scheme_name}': `{}` is missing shared parameter `{}` present in `{}`",
                dec.info.name, mp.name, enc.info.name
            ),
            format!(
                "Add parameter `{}: {}` to `{}` so both partner methods share it.",
                mp.name, mp.canon_ty, dec.info.name
            ),
        );
    }

    // 3. Remaining non-default params in `decrypt` -> ciphertext params (and detect context params missing from `encrypt`).
    let mut missing_from_enc: Vec<&MethodParamInfo> = Vec::new();
    let ct_params: Vec<&MethodParamInfo> = if let Some(ref ct_names) = explicit_ct {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&dec.info, cn))
            .collect()
    } else {
        let dec_rem: Vec<&MethodParamInfo> = dec
            .info
            .params
            .iter()
            .filter(|p| {
                !p.has_default
                    && !shared_set.contains(p.name.as_str())
                    && explicit_key_dec.as_deref() != Some(p.name.as_str())
            })
            .collect();
        if dec_rem.len() > 1 {
            let (ctx_like, non_ctx): (Vec<&MethodParamInfo>, Vec<&MethodParamInfo>) = dec_rem
                .iter()
                .copied()
                .partition(|p| is_context_param_name(&p.name));
            if !ctx_like.is_empty() && !non_ctx.is_empty() {
                missing_from_enc.extend(ctx_like);
                non_ctx
            } else {
                dec_rem
            }
        } else {
            dec_rem
        }
    };

    // Only report missing_from_enc if we didn't already flag a renamed key on the decrypt side.
    for mp in &missing_from_enc {
        let already_flagged_key =
            is_key_param_name(&mp.name) && missing_from_dec.iter().any(|p| is_key_param_name(&p.name));
        if !already_flagged_key {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_MISSING_PARAM",
                "W_SCHEME_CONTRACT_MISSING_PARAM",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` is missing shared parameter `{}` present in `{}`",
                    enc.info.name, mp.name, dec.info.name
                ),
                format!(
                    "Add parameter `{}: {}` to `{}` so both partner methods share it.",
                    mp.name, mp.canon_ty, enc.info.name
                ),
            );
        }
    }

    // 4. Identify `key`, `nonce`, `iv`, `aad` within `shared` (or explicit overrides).
    // Compare canonicalized parameter types against `keygen()`'s return type before
    // falling back to parameter names so renamed keys (e.g. `material: Bits(128)`) infer cleanly.
    let key_name = explicit_key_enc
        .clone()
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            let cands = shared.iter().filter_map(|n| {
                if is_nonce_param_name(n, false) || is_iv_param_name(n) || is_aad_param_name(n) {
                    return None;
                }
                find_param(&enc.info, n)
            });
            unique_param_by_exact_type(&kg.info.canon_ret, cands).map(|p| p.name.clone())
        })
        .or_else(|| {
            shared
                .iter()
                .find(|n| is_key_param_name(n))
                .cloned()
        })
        .or_else(|| {
            if shared.len() == 1
                && !is_nonce_param_name(&shared[0], false)
                && !is_iv_param_name(&shared[0])
                && !is_aad_param_name(&shared[0])
            {
                Some(shared[0].clone())
            } else {
                None
            }
        })
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            let cands = shared.iter().filter_map(|n| {
                if is_nonce_param_name(n, false) || is_iv_param_name(n) || is_aad_param_name(n) {
                    return None;
                }
                find_param(&enc.info, n)
            });
            unique_param_by_type(&kg.info.canon_ret, cands).map(|p| p.name.clone())
        });

    let has_key = key_name.is_some();
    let nonce_name = first_override(&overrides, "nonce").or_else(|| {
        shared
            .iter()
            .find(|n| key_name.as_deref() != Some(n.as_str()) && is_nonce_param_name(n, has_key))
            .cloned()
    });
    let iv_name = first_override(&overrides, "iv").or_else(|| {
        shared
            .iter()
            .find(|n| key_name.as_deref() != Some(n.as_str()) && is_iv_param_name(n))
            .cloned()
    });
    let aad_name = first_override(&overrides, "aad").or_else(|| {
        shared
            .iter()
            .find(|n| key_name.as_deref() != Some(n.as_str()) && is_aad_param_name(n))
            .cloned()
    });

    // If explicit `@roles(key = ...)` on encrypt and decrypt differ in name, still type-check them.
    if let (Some(ke), Some(kd)) = (&explicit_key_enc, &explicit_key_dec) {
        if ke != kd {
            if let (Some(ep), Some(dp)) = (find_param(&enc.info, ke), find_param(&dec.info, kd)) {
                if !contract_types_compatible(&ep.canon_ty, &dp.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                        "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                        dec.info.span,
                        format!(
                            "scheme '{scheme_name}': key parameter `{ke}: {}` in `{}` does not match `{kd}: {}` in `{}`",
                            ep.canon_ty, enc.info.name, dp.canon_ty, dec.info.name
                        ),
                        "Align the canonical key parameter types across `encrypt` and `decrypt`.".to_string(),
                    );
                }
            }
        }
    }

    // 5. Keygen return type vs key parameter type
    if let (Some(kg), Some(k_name)) = (kg.filter(|k| !k.info.is_alias), &key_name) {
        if kg.info.canon_ret != CanonType::Any {
            if let Some(ep) = find_param(&enc.info, k_name) {
                if !contract_types_compatible(&kg.info.canon_ret, &ep.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                        "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                        kg.info.span,
                        format!(
                            "scheme '{scheme_name}': `{}` returns `{}` which does not match key parameter `{k_name}: {}`",
                            kg.info.name, kg.info.canon_ret, ep.canon_ty
                        ),
                        format!(
                            "Align `{}`'s return type with key parameter `{k_name}`.",
                            kg.info.name
                        ),
                    );
                }
            }
        }
    }

    // 6. Ciphertext shape check (`encrypt` return -> `decrypt` ct params)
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

    // 7. Decrypt return type == message parameter type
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
                    "scheme '{scheme_name}': `{}` returns `{}` but `{}` message parameter `{}` has type `{}`",
                    dec.info.name, dec.info.canon_ret, enc.info.name, mp.name, mp.canon_ty
                ),
                format!(
                    "Make `{}` return `{}` to match `{}`'s message type.",
                    dec.info.name, mp.canon_ty, enc.info.name
                ),
            );
        }
    }

    // Ensure `enc_names` isn't flagged unused if only used via shared check above.
    let _ = enc_names;

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: key_name,
        pk: None,
        sk: None,
        ct: ct_params.iter().map(|p| p.name.clone()).collect(),
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce: nonce_name,
        iv: iv_name,
        aad: aad_name,
    })
}

fn infer_single_encrypt_roles(enc: &MethodRecord<'_>) -> Option<InferredRoles> {
    if enc.info.is_alias {
        return None;
    }
    let key = first_override(&enc.role_overrides, "key")
        .or_else(|| {
            enc.info
                .params
                .iter()
                .find(|p| is_key_param_name(&p.name))
                .map(|p| p.name.clone())
        });
    let has_key = key.is_some();
    let nonce = first_override(&enc.role_overrides, "nonce").or_else(|| {
        enc.info
            .params
            .iter()
            .find(|p| key.as_deref() != Some(p.name.as_str()) && is_nonce_param_name(&p.name, has_key))
            .map(|p| p.name.clone())
    });
    let iv = first_override(&enc.role_overrides, "iv").or_else(|| {
        enc.info
            .params
            .iter()
            .find(|p| is_iv_param_name(&p.name))
            .map(|p| p.name.clone())
    });
    let aad = first_override(&enc.role_overrides, "aad").or_else(|| {
        enc.info
            .params
            .iter()
            .find(|p| is_aad_param_name(&p.name))
            .map(|p| p.name.clone())
    });
    let mut shared = Vec::new();
    for opt in [&key, &nonce, &iv, &aad].into_iter().flatten() {
        shared.push(opt.clone());
    }
    let msg = first_override(&enc.role_overrides, "msg").or_else(|| {
        let rem: Vec<&MethodParamInfo> = enc
            .info
            .params
            .iter()
            .filter(|p| !shared.contains(&p.name))
            .collect();
        if rem.len() == 1 {
            Some(rem[0].name.clone())
        } else {
            None
        }
    });
    Some(InferredRoles {
        msg,
        key,
        pk: None,
        sk: None,
        ct: Vec::new(),
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce,
        iv,
        aad,
    })
}
