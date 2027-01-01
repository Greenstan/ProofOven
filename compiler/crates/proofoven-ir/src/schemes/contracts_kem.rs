use std::collections::BTreeMap;

use crate::type_canon::CanonType;

use super::contract_helpers::{
    check_ciphertext_shape, contract_types_compatible, extract_keygen_pair_types, find_param,
    first_override, is_pk_param_name, is_sk_param_name, merge_role_overrides, push_contract_diag,
};
use super::single::MethodRecord;
use super::types::{InferredRoles, MethodParamInfo, SchemeDiag};

pub(super) fn check_kem_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let encaps = by_role.get("encapsulate").map(|&i| &records[i])?;
    let decaps = by_role.get("decapsulate").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if encaps.info.is_alias || decaps.info.is_alias {
        return None;
    }

    let (kg_pk_ty, kg_sk_ty) = extract_keygen_pair_types(scheme_name, "KEM", strict, kg, diags);
    let overrides = merge_role_overrides(&[encaps, decaps]);

    // `encapsulate` returns `(ct, ss)` 2-tuple.
    let (encaps_ct_ty, encaps_ss_ty) = match &encaps.info.canon_ret {
        CanonType::Tuple(elems) if elems.len() == 2 => (elems[0].clone(), elems[1].clone()),
        CanonType::Any => (CanonType::Any, CanonType::Any),
        CanonType::Named(n) if n == "Tuple" => (CanonType::Any, CanonType::Any),
        other => {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_SHAPE_MISMATCH",
                "W_SCHEME_SHAPE_MISMATCH",
                encaps.info.span,
                format!(
                    "scheme '{scheme_name}': KEM method `{}` must return a 2-tuple `(ct, ss)`, found `{other}`",
                    encaps.info.name
                ),
                format!("Update `{}` to return `(ct, ss)`.", encaps.info.name),
            );
            (CanonType::Any, CanonType::Any)
        }
    };

    // `pk` param of `encapsulate`
    let pk_param = first_override(&overrides, "pk")
        .and_then(|n| find_param(&encaps.info, &n))
        .or_else(|| encaps.info.params.iter().find(|p| is_pk_param_name(&p.name)))
        .or_else(|| {
            if encaps.info.params.len() == 1 {
                Some(&encaps.info.params[0])
            } else {
                None
            }
        });
    if let Some(pk) = pk_param {
        if kg_pk_ty != CanonType::Any && !contract_types_compatible(&kg_pk_ty, &pk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                encaps.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` public key `{kg_pk_ty}` does not match `{}` parameter `{}: {}`",
                    encaps.info.name, pk.name, pk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_pk_ty}`.", encaps.info.name, pk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            encaps.info.span,
            format!(
                "scheme '{scheme_name}': KEM method `{}` is missing a public key parameter (`pk`)",
                encaps.info.name
            ),
            format!("Add a `pk` parameter to `{}`.", encaps.info.name),
        );
    }

    // `sk` param of `decapsulate`
    let sk_param = first_override(&overrides, "sk")
        .and_then(|n| find_param(&decaps.info, &n))
        .or_else(|| decaps.info.params.iter().find(|p| is_sk_param_name(&p.name)))
        .or_else(|| {
            if kg_sk_ty == CanonType::Any {
                return None;
            }
            let cands: Vec<&MethodParamInfo> = decaps
                .info
                .params
                .iter()
                .filter(|p| contract_types_compatible(&kg_sk_ty, &p.canon_ty))
                .collect();
            if cands.len() == 1 {
                Some(cands[0])
            } else {
                None
            }
        });
    if let Some(sk) = sk_param {
        if kg_sk_ty != CanonType::Any && !contract_types_compatible(&kg_sk_ty, &sk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                decaps.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` secret key `{kg_sk_ty}` does not match `{}` parameter `{}: {}`",
                    decaps.info.name, sk.name, sk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_sk_ty}`.", decaps.info.name, sk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            decaps.info.span,
            format!(
                "scheme '{scheme_name}': KEM method `{}` is missing a secret key parameter (`sk`)",
                decaps.info.name
            ),
            format!("Add an `sk` parameter to `{}`.", decaps.info.name),
        );
    }

    // `ct` params of `decapsulate`
    let ct_params: Vec<&MethodParamInfo> = if let Some(ct_names) = overrides.get("ct") {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&decaps.info, cn))
            .collect()
    } else {
        decaps
            .info
            .params
            .iter()
            .filter(|p| !p.has_default && sk_param.is_none_or(|sk| sk.name != p.name))
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &encaps.info.name,
        &encaps_ct_ty,
        &decaps.info.name,
        decaps.info.span,
        &ct_params,
        diags,
    );

    // `decapsulate` return type == `ss` type from `encapsulate`
    if decaps.info.canon_ret != CanonType::Any
        && encaps_ss_ty != CanonType::Any
        && !contract_types_compatible(&decaps.info.canon_ret, &encaps_ss_ty)
    {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_TYPE_MISMATCH",
            "W_SCHEME_CONTRACT_TYPE_MISMATCH",
            decaps.info.span,
            format!(
                "scheme '{scheme_name}': `{}` returns `{}`, which does not match shared secret type `{encaps_ss_ty}` from `{}`",
                decaps.info.name, decaps.info.canon_ret, encaps.info.name
            ),
            format!("Make `{}` return `{encaps_ss_ty}`.", decaps.info.name),
        );
    }

    Some(InferredRoles {
        msg: None,
        key: None,
        pk: pk_param.map(|p| p.name.clone()),
        sk: sk_param.map(|p| p.name.clone()),
        ct: ct_params.iter().map(|p| p.name.clone()).collect(),
        shared: Vec::new(),
        sig: None,
        tag: None,
        ss: first_override(&overrides, "ss").or_else(|| Some("ss".to_string())),
        nonce: None,
        iv: None,
        aad: None,
    })
}
