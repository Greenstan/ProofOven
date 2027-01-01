use proofoven_ir::scheme_roles::{declared_param_name, resolve_call_schema, PrimitiveRole};
use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{BinOp, Expr, Pattern};
use std::collections::{BTreeMap, BTreeSet};

use super::sanitize::{resolve_call_args, sanitize_ident};
use super::types::{ModelError, SymTerm};

pub(super) fn expr_callee_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            let mut prefix = expr_callee_path(&base.node)?;
            prefix.push('.');
            prefix.push_str(field);
            Some(prefix)
        }
        _ => None,
    }
}

pub(super) fn eval_concrete_range(expr: &Expr) -> Option<usize> {
    match expr {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            if let (Expr::Int(a), Expr::Int(b)) = (&start.node, &end.node) {
                let end_val = if *inclusive { b + 1 } else { *b };
                if end_val >= *a {
                    return usize::try_from(end_val - a).ok();
                }
            }
            None
        }
        _ => None,
    }
}

/// Match `pk_B` / `sk_A` / `pk_Bob` / `sk_Initiator` to a declared party name.
///
/// Prefers an exact case-sensitive match (distinguishing `Alice` from `ALICE`),
/// then falls back to an unambiguous case-insensitive match, and finally an
/// unambiguous single-letter initial match (e.g. `pk_B` -> `Bob`, `sk_I` -> `Initiator`).
/// Multi-character prefixes (e.g. `pk_auth` -> `Authenticator`) are rejected.
pub(super) fn match_key_owner(ident: &str, prefix: &str, parties: &[String]) -> Option<String> {
    let suffix = ident.strip_prefix(prefix)?;
    if suffix.is_empty() {
        return None;
    }
    // 1. Exact case-sensitive match first.
    for p in parties {
        if p == suffix {
            return Some(p.clone());
        }
    }
    // 2. Unambiguous case-insensitive match.
    let ci_matches: Vec<&String> = parties
        .iter()
        .filter(|p| p.eq_ignore_ascii_case(suffix))
        .collect();
    if ci_matches.len() == 1 {
        return Some(ci_matches[0].clone());
    }
    if ci_matches.len() > 1 {
        return None;
    }
    // 3. Unambiguous single-letter initial match ONLY (e.g. `pk_B` -> `Bob`, `sk_I` -> `Initiator`).
    if suffix.len() == 1 && suffix.as_bytes()[0].is_ascii_alphabetic() {
        let suf_lower = suffix.to_ascii_lowercase();
        let matches: Vec<&String> = parties
            .iter()
            .filter(|p| p.to_ascii_lowercase().starts_with(&suf_lower))
            .collect();
        if matches.len() == 1 {
            return Some(matches[0].clone());
        }
    }
    None
}

pub(super) fn is_fixed_width_bits_dist(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(&callee.node, Expr::Ident(name) if name == "Bits")
                && args.len() == 1
                && args[0].name.is_none()
                && matches!(args[0].value.node, Expr::Int(n) if n >= 0)
        }
        _ => false,
    }
}

pub(super) fn is_fixed_width_concat_lhs(lhs_expr: &Expr, lhs_term: &SymTerm, fw_set: &BTreeSet<String>) -> bool {
    match lhs_expr {
        Expr::Ident(id) => sanitize_ident(id)
            .ok()
            .is_some_and(|s| fw_set.contains(&s)),
        Expr::Bits { .. } => true,
        Expr::Binary {
            op: BinOp::Concat,
            rhs,
            ..
        } => {
            // Left operand of outer concat was already checked when its inner Concat lowered;
            // also check the right operand of that inner Concat so `nonce || "tag" || x` flags unframed.
            is_fixed_width_concat_lhs(&rhs.node, lhs_term, fw_set)
        }
        _ => matches!(lhs_term, SymTerm::Hash(_) | SymTerm::Hmac { .. }),
    }
}

pub(super) fn is_unsupported_prelude_fn(name: &str) -> bool {
    matches!(
        name,
        "len"
            | "str"
            | "int"
            | "bytes"
            | "hex"
            | "slice"
            | "repr"
            | "format"
            | "parse_int"
            | "to_bytes_be"
            | "to_bytes_le"
            | "from_bytes_be"
            | "from_bytes_le"
            | "to_bits"
            | "from_bits"
            | "chunks"
            | "reshape"
            | "flatten"
            | "reversed"
            | "ord"
            | "chr"
            | "byte_len"
            | "bit_len"
            | "utf8"
            | "Utf8"
            | "encode"
            | "decode"
            | "json"
            | "debug"
            | "type_of"
    )
}

pub(super) fn pattern_single_ident(pat: &Pattern) -> Result<String, ModelError> {
    match pat {
        Pattern::Ident(s) => Ok(s.clone()),
        other => Err(ModelError::UnsupportedConstruct(format!(
            "unsupported LHS pattern in symbolic protocol: {other:?}"
        ))),
    }
}

pub(super) fn is_dh_exponent_dist(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s == "Z_q" || s == "Zp" || s == "Exponent",
        _ => false,
    }
}

pub(super) fn is_builtin_fn_name(name: &str) -> bool {
    matches!(
        name,
        "PKE_Enc"
            | "PKE_Dec"
            | "aenc"
            | "adec"
            | "senc"
            | "sdec"
            | "encrypt"
            | "decrypt"
            | "AEAD_Enc"
            | "AEAD_Dec"
            | "aead_enc"
            | "aead_dec"
            | "AES_GCM_Enc"
            | "AES_GCM_Dec"
            | "SHA256"
            | "H"
            | "hash"
            | "HMAC_SHA256"
            | "HMAC"
            | "KDF"
            | "hmac"
            | "kdf"
            | "Sign"
            | "sign"
            | "VerifySig"
            | "verify_sig"
            | "xor_bytes"
            | "declassify"
            | "diff"
            | "Bits"
            | "Z_q"
            | "Zp"
            | "Exponent"
            | "pair_e"
            | "pairing"
    )
}

pub(super) fn collect_key_position_idents(
    expr: &Expr,
    schemes: &BTreeMap<String, SchemeInfo>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(callee_path) = expr_callee_path(&callee.node) {
                let schema = resolve_call_schema(&callee_path, args.len(), schemes);
                let key_idx = if matches!(
                    schema.role,
                    PrimitiveRole::Aead
                        | PrimitiveRole::SymEnc
                        | PrimitiveRole::Mac
                        | PrimitiveRole::Kdf
                        | PrimitiveRole::Prf
                        | PrimitiveRole::Otp
                ) {
                    schema.key_idx
                } else {
                    None
                };
                if let Some(ki) = key_idx {
                    let key_expr_opt = if let Ok(resolved_args) = resolve_call_args(&callee_path, args)
                    {
                        resolved_args.get(ki).copied()
                    } else if args.iter().all(|a| a.name.is_none()) {
                        args.get(ki).map(|a| &a.value.node)
                    } else {
                        declared_param_name(&callee_path, ki, schemes).and_then(|pname| {
                            args.iter()
                                .find(|a| a.name.as_deref() == Some(pname.as_str()))
                                .map(|a| &a.value.node)
                        })
                    };
                    if let Some(mut kexpr) = key_expr_opt {
                        // Unwrap transparent `declassify(k)` in key position.
                        while let Expr::Call {
                            callee: dc,
                            args: da,
                            ..
                        } = kexpr
                        {
                            if matches!(&dc.node, Expr::Ident(n) if n == "declassify") {
                                if let Ok(dr) = resolve_call_args("declassify", da) {
                                    if let Some(inner) = dr.first().copied() {
                                        kexpr = inner;
                                        continue;
                                    }
                                }
                            }
                            break;
                        }
                        if let Expr::Ident(kid) = kexpr {
                            out.insert(kid.clone());
                        }
                    }
                }
            }
            for a in args {
                collect_key_position_idents(&a.value.node, schemes, out);
            }
        }
        Expr::Unary { expr, .. } => collect_key_position_idents(&expr.node, schemes, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_key_position_idents(&lhs.node, schemes, out);
            collect_key_position_idents(&rhs.node, schemes, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_key_position_idents(&x.node, schemes, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_exp_used_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if *op == BinOp::Pow {
                collect_expr_idents(&rhs.node, out);
            }
            collect_exp_used_idents(&lhs.node, out);
            collect_exp_used_idents(&rhs.node, out);
        }
        Expr::Unary { expr, .. } => collect_exp_used_idents(&expr.node, out),
        Expr::Call { args, .. } => {
            for a in args {
                collect_exp_used_idents(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_exp_used_idents(&x.node, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_direct_exposure_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_direct_exposure_idents(&x.node, out);
            }
        }
        Expr::Binary {
            op: BinOp::Concat | BinOp::Xor,
            lhs,
            rhs,
        } => {
            collect_direct_exposure_idents(&lhs.node, out);
            collect_direct_exposure_idents(&rhs.node, out);
        }
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(name) = &callee.node {
                if matches!(name.as_str(), "declassify" | "diff") {
                    for a in args {
                        collect_direct_exposure_idents(&a.value.node, out);
                    }
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. } => collect_expr_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        _ => {}
    }
}

pub(super) fn resolve_expr_ident<'a>(
    party: &str,
    expr: &'a Expr,
    var_rhs: &'a BTreeMap<(String, String), Expr>,
) -> Option<&'a Expr> {
    if let Expr::Ident(id) = expr {
        var_rhs.get(&(party.to_string(), id.clone()))
    } else {
        Some(expr)
    }
}

pub(super) fn extract_aenc_payload(expr: &Expr) -> Option<(&Expr, Vec<&Expr>)> {
    if let Expr::Call { callee, args, .. } = expr {
        if let Expr::Ident(name) = &callee.node {
            if name == "PKE_Enc" || name == "aenc" {
                let resolved = resolve_call_args(name, args).ok()?;
                if resolved.len() == 2 {
                    let pk = resolved[0];
                    let payload = resolved[1];
                    let elems = match payload {
                        Expr::Tuple(xs) => xs.iter().map(|x| &x.node).collect(),
                        other => vec![other],
                    };
                    return Some((pk, elems));
                }
            }
        }
    }
    None
}

pub(super) fn contains_any_ref(expr: Option<&Expr>, refs: &BTreeSet<String>) -> bool {
    let Some(e) = expr else { return false };
    let mut e_refs = BTreeSet::new();
    collect_expr_idents(e, &mut e_refs);
    !e_refs.is_empty() && e_refs.iter().any(|r| refs.contains(r))
}
