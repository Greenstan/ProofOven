use std::collections::{BTreeMap, BTreeSet};

use crate::type_canon::CanonType;

use super::contract_helpers::{
    check_verify_returns_bool, contract_types_compatible, find_param, first_override,
    merge_role_overrides, push_contract_diag,
};
use super::single::MethodRecord;
use super::types::{InferredRoles, SchemeDiag};

pub(super) fn check_hash_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let hash_fn = by_role.get("hash").map(|&i| &records[i])?;
    if strict && hash_fn.info.probabilistic {
        diags.push(SchemeDiag {
            code: "E_SCHEME_KIND_MISMATCH".to_string(),
            is_error: true,
            message: format!(
                "scheme '{scheme_name}' declares `is Hash`, but `{}` uses randomness (hash functions must be deterministic)",
                hash_fn.info.name
            ),
            repair: format!(
                "Remove all random sampling (`<-$`, `uniform`, `cbd`, etc.) from `{}`.",
                hash_fn.info.name
            ),
            span: hash_fn.info.span,
        });
    }

    let msg = first_override(&hash_fn.role_overrides, "msg")
        .or_else(|| hash_fn.info.params.first().map(|p| p.name.clone()));

    Some(InferredRoles {
        msg,
        ..InferredRoles::default()
    })
}

pub(super) fn check_commitment_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let commit = by_role.get("commit").map(|&i| &records[i])?;
    let opener = by_role
        .get("open")
        .or_else(|| by_role.get("verify"))
        .map(|&i| &records[i])?;
    if commit.info.is_alias || opener.info.is_alias {
        return None;
    }

    // `verify` must return Bool; `open` typically returns Bool as well.
    if opener.info.name == "verify" || opener.info.canon_ret == CanonType::Bool {
        check_verify_returns_bool(scheme_name, "Commitment", strict, opener, diags);
    }

    let overrides = merge_role_overrides(&[commit, opener]);
    let opener_names: BTreeSet<&str> = opener
        .info
        .params
        .iter()
        .map(|p| p.name.as_str())
        .collect();

    let mut shared = Vec::new();
    for p in &commit.info.params {
        if opener_names.contains(p.name.as_str()) {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();

    for s_name in &shared {
        if let (Some(cp), Some(op)) = (
            find_param(&commit.info, s_name),
            find_param(&opener.info, s_name),
        ) {
            if !contract_types_compatible(&cp.canon_ty, &op.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    opener.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        cp.canon_ty, commit.info.name, op.canon_ty, opener.info.name
                    ),
                    format!(
                        "Give `{s_name}` compatible canonical types in `{}` and `{}`.",
                        commit.info.name, opener.info.name
                    ),
                );
            }
        }
    }

    let setup_param = by_role
        .get("setup")
        .or_else(|| by_role.get("keygen"))
        .and_then(|&i| {
            let s = &records[i];
            if s.info.is_alias {
                return None;
            }
            commit
                .info
                .params
                .iter()
                .find(|p| {
                    matches!(p.name.as_str(), "pp" | "params" | "ck" | "crs")
                        || (s.info.canon_ret != CanonType::Any
                            && contract_types_compatible(&s.info.canon_ret, &p.canon_ty))
                })
                .map(|p| p.name.clone())
        });

    let msg_param = first_override(&overrides, "msg")
        .and_then(|n| find_param(&commit.info, &n))
        .or_else(|| {
            commit
                .info
                .params
                .iter()
                .find(|p| matches!(p.name.as_str(), "m" | "msg" | "message" | "val" | "x"))
        })
        .or_else(|| {
            commit
                .info
                .params
                .iter()
                .find(|p| setup_param.as_deref() != Some(p.name.as_str()))
        });

    let ct_params: Vec<String> = if let Some(ct_names) = overrides.get("ct") {
        ct_names.clone()
    } else {
        opener
            .info
            .params
            .iter()
            .filter(|p| !p.has_default && !shared_set.contains(p.name.as_str()))
            .map(|p| p.name.clone())
            .collect()
    };

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: setup_param,
        pk: None,
        sk: None,
        ct: ct_params,
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}
