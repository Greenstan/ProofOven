use proofoven_syntax::Span;
use std::collections::BTreeMap;

use crate::type_canon::{types_compatible, CanonType};

use super::single::MethodRecord;
use super::types::{MethodParamInfo, SchemeDiag, SchemeMethodInfo};

// ---------------------------------------------------------------------------
// Canonical contract type compatibility (uses `type_canon::types_compatible`)
// ---------------------------------------------------------------------------

pub(super) fn contract_types_compatible(a: &CanonType, b: &CanonType) -> bool {
    if matches!(a, CanonType::Any) || matches!(b, CanonType::Any) {
        return true;
    }
    match (a, b) {
        // Different explicit ring/field moduli (e.g. `Z_26` vs `Z_27`) are incompatible.
        (CanonType::ZMod(m1), CanonType::ZMod(m2)) => m1 == m2,
        (CanonType::Field(f1), CanonType::Field(f2)) => f1 == f2,
        (CanonType::Array(e1, l1), CanonType::Array(e2, l2)) => {
            contract_types_compatible(e1, e2) && (l1.is_none() || l2.is_none() || l1 == l2)
        }
        (CanonType::Tuple(t1), CanonType::Tuple(t2)) => {
            t1.len() == t2.len()
                && t1
                    .iter()
                    .zip(t2.iter())
                    .all(|(x, y)| contract_types_compatible(x, y))
        }
        (CanonType::Set(e1), CanonType::Set(e2)) => contract_types_compatible(e1, e2),
        (CanonType::Map(k1, v1), CanonType::Map(k2, v2)) => {
            contract_types_compatible(k1, k2) && contract_types_compatible(v1, v2)
        }
        _ => types_compatible(a, b),
    }
}

pub(super) fn is_option_like_type(ty: &CanonType) -> bool {
    matches!(ty, CanonType::Named(n) if n == "Option" || n.starts_with("Option"))
}

/// Returns `true` when two concrete canonical types match structurally (so e.g.
/// `Bits(128)` matches `Bits(128)` without conflating with `Bytes`).
fn exact_non_any_type_match(a: &CanonType, b: &CanonType) -> bool {
    !matches!(a, CanonType::Any) && !matches!(b, CanonType::Any) && a == b
}

/// Return the unique candidate matching `target` by exact canonical type equality.
pub(super) fn unique_param_by_exact_type<'a>(
    target: &CanonType,
    candidates: impl IntoIterator<Item = &'a MethodParamInfo>,
) -> Option<&'a MethodParamInfo> {
    if matches!(target, CanonType::Any) {
        return None;
    }
    let matches: Vec<&MethodParamInfo> = candidates
        .into_iter()
        .filter(|p| exact_non_any_type_match(target, &p.canon_ty))
        .collect();
    if matches.len() == 1 {
        Some(matches[0])
    } else {
        None
    }
}

/// Return the unique candidate matching `target` by exact canonical type equality,
/// falling back to broader `contract_types_compatible` only when exact matching yields
/// zero matches (never collapsing multiple exact matches).
pub(super) fn unique_param_by_type<'a>(
    target: &CanonType,
    candidates: impl IntoIterator<Item = &'a MethodParamInfo>,
) -> Option<&'a MethodParamInfo> {
    if matches!(target, CanonType::Any) {
        return None;
    }
    let cands: Vec<&MethodParamInfo> = candidates.into_iter().collect();
    let exact: Vec<&MethodParamInfo> = cands
        .iter()
        .copied()
        .filter(|p| exact_non_any_type_match(target, &p.canon_ty))
        .collect();
    if exact.len() == 1 {
        return Some(exact[0]);
    }
    if exact.len() > 1 {
        return None;
    }
    let compat: Vec<&MethodParamInfo> = cands
        .iter()
        .copied()
        .filter(|p| contract_types_compatible(target, &p.canon_ty))
        .collect();
    if compat.len() == 1 {
        Some(compat[0])
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Diagnostic severity helper (Error under `is`, Warning in inferred/legacy)
// ---------------------------------------------------------------------------

pub(super) fn push_contract_diag(
    diags: &mut Vec<SchemeDiag>,
    strict: bool,
    err_code: &str,
    warn_code: &str,
    span: Span,
    message: String,
    repair: String,
) {
    diags.push(SchemeDiag {
        code: if strict {
            err_code.to_string()
        } else {
            warn_code.to_string()
        },
        is_error: strict,
        message,
        repair,
        span,
    });
}

// ---------------------------------------------------------------------------
// Parameter naming heuristics & `@roles(...)` helpers
// ---------------------------------------------------------------------------

pub(super) fn is_key_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "k" | "key" | "sym_key" | "secret_key" | "mac_key" | "enc_key" | "auth_key" | "sk"
    ) || low.ends_with("_key")
        || low.ends_with("key")
}

pub(super) fn is_pk_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "pk" | "vk" | "ek" | "pub_key" | "public_key" | "verifying_key" | "verify_key" | "enc_key"
    ) || low.ends_with("_pk")
        || low.ends_with("_vk")
}

pub(super) fn is_sk_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "sk" | "dk"
            | "sec_key"
            | "secret_key"
            | "priv_key"
            | "private_key"
            | "signing_key"
            | "sign_key"
            | "dec_key"
    ) || low.ends_with("_sk")
}

pub(super) fn is_nonce_param_name(name: &str, has_other_key: bool) -> bool {
    let low = name.to_ascii_lowercase();
    low == "nonce"
        || low.contains("nonce")
        || (has_other_key && matches!(low.as_str(), "n" | "nc"))
}

pub(super) fn is_iv_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low == "iv" || low.ends_with("_iv")
}

pub(super) fn is_aad_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "aad" | "ad" | "assoc" | "associated_data" | "header"
    )
}

pub(super) fn is_context_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    is_key_param_name(name)
        || is_nonce_param_name(name, false)
        || is_iv_param_name(name)
        || is_aad_param_name(name)
        || matches!(low.as_str(), "tweak" | "salt" | "ctx" | "domain" | "label")
}

pub(super) fn find_param<'a>(method: &'a SchemeMethodInfo, name: &str) -> Option<&'a MethodParamInfo> {
    method.params.iter().find(|p| p.name == name)
}

pub(super) fn merge_role_overrides(methods: &[&MethodRecord<'_>]) -> BTreeMap<String, Vec<String>> {
    let mut merged: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for m in methods {
        for (k, v) in &m.role_overrides {
            merged.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }
    merged
}

pub(super) fn first_override(overrides: &BTreeMap<String, Vec<String>>, role: &str) -> Option<String> {
    overrides.get(role).and_then(|v| v.first()).cloned()
}

pub(super) fn check_ciphertext_shape(
    scheme_name: &str,
    strict: bool,
    fwd_name: &str,
    fwd_ret: &CanonType,
    partner_name: &str,
    partner_span: Span,
    ct_params: &[&MethodParamInfo],
    diags: &mut Vec<SchemeDiag>,
) {
    if ct_params.is_empty() {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_SHAPE_MISMATCH",
            "W_SCHEME_SHAPE_MISMATCH",
            partner_span,
            format!(
                "scheme '{scheme_name}': `{partner_name}` has no input parameter to receive the output of `{fwd_name}`"
            ),
            format!(
                "Add a parameter to `{partner_name}` matching `{fwd_name}`'s return type `{fwd_ret}`, or annotate `@roles(...)`."
            ),
        );
        return;
    }

    if ct_params.len() == 1 {
        let p = ct_params[0];
        if !contract_types_compatible(fwd_ret, &p.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_SHAPE_MISMATCH",
                "W_SCHEME_SHAPE_MISMATCH",
                partner_span,
                format!(
                    "scheme '{scheme_name}': `{fwd_name}` returns `{fwd_ret}`, which does not match `{partner_name}` parameter `{}: {}`",
                    p.name, p.canon_ty
                ),
                format!(
                    "Align `{fwd_name}`'s return type with `{partner_name}`'s `{}` parameter type.",
                    p.name
                ),
            );
        }
        return;
    }

    // Multiple ciphertext/output parameters -> tuple destructuring rule (§6.2).
    match fwd_ret {
        CanonType::Tuple(elems) => {
            if elems.len() != ct_params.len() {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_SHAPE_MISMATCH",
                    "W_SCHEME_SHAPE_MISMATCH",
                    partner_span,
                    format!(
                        "scheme '{scheme_name}': `{fwd_name}` returns a {}-tuple `{fwd_ret}`, but `{partner_name}` expects {} output parameter(s) ({})",
                        elems.len(),
                        ct_params.len(),
                        ct_params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>().join(", ")
                    ),
                    format!(
                        "Match `{partner_name}`'s destructured parameters to `{fwd_name}`'s tuple return type, give extra parameters defaults, or annotate `@roles(...)`."
                    ),
                );
                return;
            }
            for (elem_ty, p) in elems.iter().zip(ct_params.iter()) {
                if !contract_types_compatible(elem_ty, &p.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_SHAPE_MISMATCH",
                        "W_SCHEME_SHAPE_MISMATCH",
                        partner_span,
                        format!(
                            "scheme '{scheme_name}': tuple element `{elem_ty}` returned by `{fwd_name}` does not match `{partner_name}` parameter `{}: {}`",
                            p.name, p.canon_ty
                        ),
                        format!(
                            "Align `{partner_name}` parameter `{}` with `{fwd_name}`'s return tuple element type `{elem_ty}`.",
                            p.name
                        ),
                    );
                }
            }
        }
        CanonType::Any => {}
        CanonType::Named(n) if n == "Tuple" => {}
        other => {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_SHAPE_MISMATCH",
                "W_SCHEME_SHAPE_MISMATCH",
                partner_span,
                format!(
                    "scheme '{scheme_name}': `{fwd_name}` returns non-tuple `{other}`, but `{partner_name}` expects {} parameters ({})",
                    ct_params.len(),
                    ct_params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>().join(", ")
                ),
                format!(
                    "Return a {}-tuple from `{fwd_name}`, take a single parameter in `{partner_name}`, or annotate `@roles(...)`.",
                    ct_params.len()
                ),
            );
        }
    }
}

pub(super) fn extract_keygen_pair_types(
    scheme_name: &str,
    kind_label: &str,
    strict: bool,
    kg: Option<&MethodRecord<'_>>,
    diags: &mut Vec<SchemeDiag>,
) -> (CanonType, CanonType) {
    let Some(kg) = kg.filter(|k| !k.info.is_alias) else {
        return (CanonType::Any, CanonType::Any);
    };
    match &kg.info.canon_ret {
        CanonType::Tuple(elems) if elems.len() == 2 => (elems[0].clone(), elems[1].clone()),
        CanonType::Any => (CanonType::Any, CanonType::Any),
        CanonType::Named(n) if n == "Tuple" => (CanonType::Any, CanonType::Any),
        other => {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                kg.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` in a `{kind_label}` scheme must return a 2-tuple `(pk, sk)`, found `{other}`",
                    kg.info.name
                ),
                format!("Update `{}` to return a `(pk, sk)` 2-tuple.", kg.info.name),
            );
            (CanonType::Any, CanonType::Any)
        }
    }
}

pub(super) fn check_verify_returns_bool(
    scheme_name: &str,
    kind_label: &str,
    strict: bool,
    verify: &MethodRecord<'_>,
    diags: &mut Vec<SchemeDiag>,
) {
    if verify.info.canon_ret != CanonType::Any && verify.info.canon_ret != CanonType::Bool {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_TYPE_MISMATCH",
            "W_SCHEME_CONTRACT_TYPE_MISMATCH",
            verify.info.span,
            format!(
                "scheme '{scheme_name}': `{}` in a `{kind_label}` scheme must return `Bool`, found `{}`",
                verify.info.name, verify.info.canon_ret
            ),
            format!("Change `{}`'s return type annotation to `Bool`.", verify.info.name),
        );
    }
}
