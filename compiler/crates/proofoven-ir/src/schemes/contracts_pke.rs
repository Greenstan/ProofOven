use std::collections::{BTreeMap, BTreeSet};

use crate::type_canon::CanonType;

use super::contract_helpers::{
    check_ciphertext_shape, contract_types_compatible, extract_keygen_pair_types, find_param,
    first_override, is_context_param_name, is_option_like_type, is_pk_param_name, is_sk_param_name,
    merge_role_overrides, push_contract_diag, unique_param_by_exact_type, unique_param_by_type,
};
use super::single::MethodRecord;
use super::types::{InferredRoles, MethodParamInfo, SchemeDiag};

pub(super) fn check_pke_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let enc = by_role.get("encrypt").map(|&i| &records[i])?;
    let dec = by_role.get("decrypt").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if enc.info.is_alias || dec.info.is_alias {
        return None;
    }

    // 1. Validate `keygen` returns a 2-tuple `(pk, sk)`.
    let (kg_pk_ty, kg_sk_ty) = extract_keygen_pair_types(
        scheme_name,
        "PKE",
        strict,
        kg,
        diags,
    );

    let overrides = merge_role_overrides(&[enc, dec]);
    let enc_names: BTreeSet<&str> = enc.info.params.iter().map(|p| p.name.as_str()).collect();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    // 2. Identify `pk` in `encrypt` and `sk` in `decrypt` (exact keygen tuple type first).
    let pk_param = enc
        .role_overrides
        .get("pk")
        .and_then(|v| v.first())
        .or_else(|| overrides.get("pk").and_then(|v| v.first()))
        .and_then(|n| find_param(&enc.info, n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_pk_ty,
                enc.info
                    .params
                    .iter()
                    .filter(|p| !dec_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            enc.info
                .params
                .iter()
                .find(|p| is_pk_param_name(&p.name) && !dec_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_pk_ty,
                enc.info
                    .params
                    .iter()
                    .filter(|p| !dec_names.contains(p.name.as_str())),
            )
        });

    let sk_param = dec
        .role_overrides
        .get("sk")
        .and_then(|v| v.first())
        .or_else(|| overrides.get("sk").and_then(|v| v.first()))
        .and_then(|n| find_param(&dec.info, n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_sk_ty,
                dec.info
                    .params
                    .iter()
                    .filter(|p| !enc_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            dec.info
                .params
                .iter()
                .find(|p| is_sk_param_name(&p.name) && !enc_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_sk_ty,
                dec.info
                    .params
                    .iter()
                    .filter(|p| !enc_names.contains(p.name.as_str())),
            )
        });

    if let Some(pk) = pk_param {
        if kg_pk_ty != CanonType::Any && !contract_types_compatible(&kg_pk_ty, &pk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` returns public key `{kg_pk_ty}`, which does not match `{}` parameter `{}: {}`",
                    enc.info.name, pk.name, pk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `keygen`'s first tuple element `{kg_pk_ty}`.", enc.info.name, pk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            enc.info.span,
            format!(
                "scheme '{scheme_name}': PKE method `{}` is missing a public key parameter (`pk`)",
                enc.info.name
            ),
            format!("Add a `pk` parameter matching `keygen`'s first tuple element to `{}` (or annotate `@roles(pk = \"...\")`).", enc.info.name),
        );
    }

    if let Some(sk) = sk_param {
        if kg_sk_ty != CanonType::Any && !contract_types_compatible(&kg_sk_ty, &sk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                dec.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` returns secret key `{kg_sk_ty}`, which does not match `{}` parameter `{}: {}`",
                    dec.info.name, sk.name, sk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `keygen`'s second tuple element `{kg_sk_ty}`.", dec.info.name, sk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            dec.info.span,
            format!(
                "scheme '{scheme_name}': PKE method `{}` is missing a secret key parameter (`sk`)",
                dec.info.name
            ),
            format!("Add an `sk` parameter matching `keygen`'s second tuple element to `{}` (or annotate `@roles(sk = \"...\")`).", dec.info.name),
        );
    }

    // 3. Shared context params (excluding pk/sk/msg/ct)
    let explicit_msg = first_override(&overrides, "msg");
    let explicit_ct = dec
        .role_overrides
        .get("ct")
        .cloned()
        .or_else(|| overrides.get("ct").cloned());

    let mut shared = Vec::new();
    for p in &enc.info.params {
        if pk_param.is_some_and(|pk| pk.name == p.name) {
            continue;
        }
        if dec_names.contains(p.name.as_str())
            && sk_param.is_none_or(|sk| sk.name != p.name)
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
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        ep.canon_ty, enc.info.name, dp.canon_ty, dec.info.name
                    ),
                    format!("Give shared parameter `{s_name}` compatible types in `{}` and `{}`.", enc.info.name, dec.info.name),
                );
            }
        }
    }

    // 4. Message param in `encrypt`
    let enc_rem: Vec<&MethodParamInfo> = enc
        .info
        .params
        .iter()
        .filter(|p| {
            !p.has_default
                && pk_param.is_none_or(|pk| pk.name != p.name)
                && !shared_set.contains(p.name.as_str())
        })
        .collect();
    let msg_param = if let Some(ref m_name) = explicit_msg {
        find_param(&enc.info, m_name)
    } else if enc_rem.len() == 1 {
        Some(enc_rem[0])
    } else {
        let (ctx_like, non_ctx): (Vec<&MethodParamInfo>, Vec<&MethodParamInfo>) = enc_rem
            .iter()
            .copied()
            .partition(|p| is_context_param_name(&p.name));
        if non_ctx.len() == 1 && !ctx_like.is_empty() {
            for mp in ctx_like {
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
                    format!("Add `{}: {}` to `{}`.", mp.name, mp.canon_ty, dec.info.name),
                );
            }
            Some(non_ctx[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify message parameter of PKE method `{}`",
                    enc.info.name
                ),
                "Annotate `@roles(pk = \"...\", msg = \"...\")` on `encrypt`.".to_string(),
            );
            None
        }
    };

    // 5. Ciphertext params in `decrypt` (excluding sk, shared, and defaulted params)
    let ct_params: Vec<&MethodParamInfo> = if let Some(ref ct_names) = explicit_ct {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&dec.info, cn))
            .collect()
    } else {
        dec.info
            .params
            .iter()
            .filter(|p| {
                !p.has_default
                    && sk_param.is_none_or(|sk| sk.name != p.name)
                    && !shared_set.contains(p.name.as_str())
            })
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
                    "scheme '{scheme_name}': `{}` returns `{}` which does not match `{}` message parameter `{}: {}`",
                    dec.info.name, dec.info.canon_ret, enc.info.name, mp.name, mp.canon_ty
                ),
                format!("Align `{}`'s return type with `{}`.", dec.info.name, mp.canon_ty),
            );
        }
    }

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: None,
        pk: pk_param.map(|p| p.name.clone()),
        sk: sk_param.map(|p| p.name.clone()),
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
