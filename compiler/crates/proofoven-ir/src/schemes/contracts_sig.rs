use std::collections::{BTreeMap, BTreeSet};

use crate::type_canon::CanonType;

use super::contract_helpers::{
    check_ciphertext_shape, check_verify_returns_bool, contract_types_compatible,
    extract_keygen_pair_types, find_param, first_override, is_context_param_name, is_pk_param_name,
    is_sk_param_name, merge_role_overrides, push_contract_diag, unique_param_by_exact_type,
    unique_param_by_type,
};
use super::single::MethodRecord;
use super::types::{InferredRoles, MethodParamInfo, SchemeDiag};

pub(super) fn check_sig_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let sign = by_role.get("sign").map(|&i| &records[i])?;
    let verify = by_role.get("verify").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if sign.info.is_alias || verify.info.is_alias {
        return None;
    }

    let (kg_pk_ty, kg_sk_ty) = extract_keygen_pair_types(scheme_name, "Sig", strict, kg, diags);
    check_verify_returns_bool(scheme_name, "Sig", strict, verify, diags);

    let overrides = merge_role_overrides(&[sign, verify]);
    let sign_names: BTreeSet<&str> = sign.info.params.iter().map(|p| p.name.as_str()).collect();
    let verify_names: BTreeSet<&str> = verify.info.params.iter().map(|p| p.name.as_str()).collect();

    // Identify `sk` in `sign` and `pk` in `verify` (exact keygen tuple type first).
    let sk_param = first_override(&overrides, "sk")
        .and_then(|n| find_param(&sign.info, &n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_sk_ty,
                sign.info
                    .params
                    .iter()
                    .filter(|p| !verify_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            sign.info
                .params
                .iter()
                .find(|p| is_sk_param_name(&p.name) && !verify_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_sk_ty,
                sign.info
                    .params
                    .iter()
                    .filter(|p| !verify_names.contains(p.name.as_str())),
            )
        });

    let pk_param = first_override(&overrides, "pk")
        .and_then(|n| find_param(&verify.info, &n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_pk_ty,
                verify
                    .info
                    .params
                    .iter()
                    .filter(|p| !sign_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            verify
                .info
                .params
                .iter()
                .find(|p| is_pk_param_name(&p.name) && !sign_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_pk_ty,
                verify
                    .info
                    .params
                    .iter()
                    .filter(|p| !sign_names.contains(p.name.as_str())),
            )
        });

    if let Some(sk) = sk_param {
        if kg_sk_ty != CanonType::Any && !contract_types_compatible(&kg_sk_ty, &sk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                sign.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` secret key `{kg_sk_ty}` does not match `{}` parameter `{}: {}`",
                    sign.info.name, sk.name, sk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_sk_ty}`.", sign.info.name, sk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            sign.info.span,
            format!(
                "scheme '{scheme_name}': Sig method `{}` is missing a secret signing key parameter (`sk`)",
                sign.info.name
            ),
            format!("Add an `sk` parameter to `{}` (or annotate `@roles(sk = \"...\")`).", sign.info.name),
        );
    }

    if let Some(pk) = pk_param {
        if kg_pk_ty != CanonType::Any && !contract_types_compatible(&kg_pk_ty, &pk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                verify.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` public key `{kg_pk_ty}` does not match `{}` parameter `{}: {}`",
                    verify.info.name, pk.name, pk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_pk_ty}`.", verify.info.name, pk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            verify.info.span,
            format!(
                "scheme '{scheme_name}': Sig method `{}` is missing a public verifying key parameter (`pk`)",
                verify.info.name
            ),
            format!("Add a `pk` parameter to `{}` (or annotate `@roles(pk = \"...\")`).", verify.info.name),
        );
    }

    // Shared params between `sign` and `verify` (includes message `m` and any context like `ctx`)
    let mut shared = Vec::new();
    for p in &sign.info.params {
        if sk_param.is_some_and(|sk| sk.name == p.name) {
            continue;
        }
        if verify_names.contains(p.name.as_str()) && pk_param.is_none_or(|pk| pk.name != p.name) {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();
    for s_name in &shared {
        if let (Some(sp), Some(vp)) = (
            find_param(&sign.info, s_name),
            find_param(&verify.info, s_name),
        ) {
            if !contract_types_compatible(&sp.canon_ty, &vp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    verify.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        sp.canon_ty, sign.info.name, vp.canon_ty, verify.info.name
                    ),
                    format!("Give `{s_name}` compatible canonical types in `{}` and `{}`.", sign.info.name, verify.info.name),
                );
            }
        }
    }

    // Message parameter of `sign`
    let sign_non_sk: Vec<&MethodParamInfo> = sign
        .info
        .params
        .iter()
        .filter(|p| sk_param.is_none_or(|sk| sk.name != p.name))
        .collect();
    let msg_param = if let Some(m_name) = first_override(&overrides, "msg") {
        find_param(&sign.info, &m_name)
    } else if sign_non_sk.len() == 1 {
        Some(sign_non_sk[0])
    } else {
        let non_ctx: Vec<&MethodParamInfo> = sign_non_sk
            .iter()
            .copied()
            .filter(|p| !is_context_param_name(&p.name))
            .collect();
        if non_ctx.len() == 1 {
            Some(non_ctx[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                sign.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify message parameter of `{}`",
                    sign.info.name
                ),
                "Annotate `@roles(sk = \"...\", msg = \"...\")` on `sign`.".to_string(),
            );
            None
        }
    };

    // Ensure every non-sk param of `sign` (e.g. `m`) is also present in `verify`.
    for sp in &sign_non_sk {
        if !shared_set.contains(sp.name.as_str())
            && !sp.has_default
            && first_override(&overrides, "msg").as_deref() != Some(sp.name.as_str())
        {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_MISSING_PARAM",
                "W_SCHEME_CONTRACT_MISSING_PARAM",
                verify.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` is missing parameter `{}` present in `{}`",
                    verify.info.name, sp.name, sign.info.name
                ),
                format!("Add `{}: {}` to `{}`.", sp.name, sp.canon_ty, verify.info.name),
            );
        }
    }

    // Remaining non-default params in `verify` -> signature param(s)
    let sig_params: Vec<&MethodParamInfo> = if let Some(sig_names) = overrides.get("sig") {
        sig_names
            .iter()
            .filter_map(|sn| find_param(&verify.info, sn))
            .collect()
    } else {
        verify
            .info
            .params
            .iter()
            .filter(|p| {
                !p.has_default
                    && pk_param.is_none_or(|pk| pk.name != p.name)
                    && !shared_set.contains(p.name.as_str())
                    && msg_param.is_none_or(|m| m.name != p.name)
            })
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &sign.info.name,
        &sign.info.canon_ret,
        &verify.info.name,
        verify.info.span,
        &sig_params,
        diags,
    );

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: None,
        pk: pk_param.map(|p| p.name.clone()),
        sk: sk_param.map(|p| p.name.clone()),
        ct: Vec::new(),
        shared,
        sig: sig_params.first().map(|p| p.name.clone()),
        tag: None,
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}
