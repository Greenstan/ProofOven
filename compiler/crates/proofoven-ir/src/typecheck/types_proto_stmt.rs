use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::type_canon::{
    CanonType, FnSig, TypeAliasTable, eval_const_i128, eval_const_u128, types_compatible,
};

use super::names_scope::collect_handler_arg_bindings;
use super::types_expr::check_and_infer_expr;
use super::types_scope::TypeMeta;
use super::types_stmt::{check_stmt_types, check_stmts_types};

pub(super) fn check_proto_types(
    body: &[Spanned<ProtoStmt>],
    proto_env: &mut BTreeMap<String, CanonType>,
    party_envs: &mut BTreeMap<String, BTreeMap<String, CanonType>>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    meta: &TypeMeta,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(fields) => {
                for (sname, expr) in fields {
                    let ty = check_and_infer_expr(
                        &expr.node, expr.span, proto_env, aliases, sigs, meta, diags,
                    );
                    proto_env.insert(sname.clone(), ty);
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_proto_types(body, proto_env, party_envs, aliases, sigs, meta, diags);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                let _ = check_and_infer_expr(
                    &range.node,
                    range.span,
                    proto_env,
                    aliases,
                    sigs,
                    meta,
                    diags,
                );
                let prev = proto_env.insert(var.clone(), CanonType::Int);
                check_proto_types(body, proto_env, party_envs, aliases, sigs, meta, diags);
                match prev {
                    Some(t) => {
                        proto_env.insert(var.clone(), t);
                    }
                    None => {
                        proto_env.remove(var);
                    }
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                let mut penv = proto_env.clone();
                if let Some(existing) = party_envs.get(party) {
                    for (k, v) in existing {
                        penv.insert(k.clone(), v.clone());
                    }
                }
                check_stmts_types(body, &mut penv, aliases, sigs, meta, None, None, false, diags);
                let entry = party_envs.entry(party.clone()).or_default();
                for (k, v) in penv {
                    if proto_env.get(&k) != Some(&v) {
                        entry.insert(k, v);
                    }
                }
            }
            ProtoStmt::OnHandler {
                args, guard, body, ..
            } => {
                let mut h_env = proto_env.clone();
                let mut h_names = BTreeSet::new();
                for a in args {
                    collect_handler_arg_bindings(&a.node, &mut h_names);
                }
                for name in h_names {
                    h_env.insert(name, CanonType::Any);
                }
                if let Some(g) = guard {
                    let g_ty =
                        check_and_infer_expr(&g.node, g.span, &h_env, aliases, sigs, meta, diags);
                    if g_ty.is_concrete_non_bool() {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                g.span,
                                format!("handler guard must be `Bool`, got `{g_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError),
                        );
                    }
                }
                check_stmts_types(body, &mut h_env, aliases, sigs, meta, None, None, false, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let mut s_env = proto_env.clone();
                if let Some(existing) = party_envs.get(from) {
                    for (k, v) in existing {
                        s_env.insert(k.clone(), v.clone());
                    }
                }
                let msg_ty =
                    check_and_infer_expr(&msg.node, msg.span, &s_env, aliases, sigs, meta, diags);
                if let Expr::Ident(v) = &msg.node {
                    if !proto_env.contains_key(v) {
                        party_envs
                            .entry(to.clone())
                            .or_default()
                            .entry(v.clone())
                            .or_insert(msg_ty);
                    }
                }
            }
            ProtoStmt::Stmt(st) => {
                check_stmt_types(
                    st, ps.span, proto_env, aliases, sigs, meta, None, None, false, diags,
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_expr_against_expected(
    expr: &Expr,
    span: Span,
    actual: &CanonType,
    expected: &CanonType,
    context: &str,
    env: &BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    meta: &TypeMeta,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Check list literals element-by-element so heterogeneous lists like
    // `let xs: Int[*] = [1, "a", true]` and short lists like `let b: Byte[16] = [1, 2, 3, 4]`
    // fail with E_TYPE_MISMATCH rather than collapsing element types to `Any`.
    if let (Expr::List(elems), CanonType::Array(expected_elem, expected_len)) =
        (expr, expected.strip_label())
    {
        if let Some(len) = expected_len {
            if elems.len() as u64 != *len {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "{context} expects `{expected}` (length {len}), got list of length {}",
                            elems.len()
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Provide exactly {len} elements.")),
                );
                return;
            }
        }
        let mut quiet = Vec::new();
        let mut had_err = false;
        for (idx, elem) in elems.iter().enumerate() {
            let elem_ty =
                check_and_infer_expr(&elem.node, elem.span, env, aliases, sigs, meta, &mut quiet);
            let before = diags.len();
            check_expr_against_expected(
                &elem.node,
                elem.span,
                &elem_ty,
                expected_elem,
                &format!("{context} element [{idx}]"),
                env,
                aliases,
                sigs,
                meta,
                diags,
            );
            if diags.len() > before {
                had_err = true;
            }
        }
        if had_err || expected_len.is_none() || elems.len() as u64 == expected_len.unwrap_or(0) {
            return;
        }
    }
    check_value_against_expected(expr, span, actual, expected, context, diags);
}

pub(super) fn check_value_against_expected(
    expr: &Expr,
    span: Span,
    actual: &CanonType,
    expected: &CanonType,
    context: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Secrecy qualifier checks (DEEP-SYN-02 / w6_03):
    // - Never implicitly erase Secret -> Public or Secret -> unlabeled.
    // - Allow promoting unlabeled or Public -> Secret safely.
    match (actual, expected) {
        (CanonType::Secret(a), CanonType::Secret(e))
        | (CanonType::Public(a), CanonType::Public(e)) => {
            check_value_against_expected(expr, span, a, e, context, diags);
            return;
        }
        (CanonType::Secret(_), CanonType::Public(_)) => {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_MISMATCH",
                    OvenVerdict::Raw,
                    span,
                    format!(
                        "{context} expects `{expected}`, got `{actual}` (cannot coerce `Secret` to `Public` without `declassify(...)`)"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair("Call `declassify(...)` explicitly if revealing this value is intended."),
            );
            return;
        }
        (CanonType::Secret(_), _) if !matches!(expected, CanonType::Any) => {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_MISMATCH",
                    OvenVerdict::Raw,
                    span,
                    format!(
                        "{context} expects `{expected}`, got `{actual}` (cannot strip `Secret` qualifier without `declassify(...)`)"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair("Keep the target typed as `Secret(...)` or call `declassify(...)` explicitly."),
            );
            return;
        }
        (a, CanonType::Secret(e)) => {
            check_value_against_expected(expr, span, a.strip_label(), e, context, diags);
            return;
        }
        (CanonType::Public(a), e) => {
            check_value_against_expected(expr, span, a, e, context, diags);
            return;
        }
        (a, CanonType::Public(e)) => {
            check_value_against_expected(expr, span, a, e, context, diags);
            return;
        }
        _ => {}
    }

    // Constant-range checks for fixed-width bitvectors, Byte, and Nat (AUD-IR-62, w6_03).
    match expected {
        CanonType::Nat => {
            if let Some(val) = eval_const_i128(expr) {
                if val < 0 {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Nat`, but constant value `{val}` is negative"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Use a non-negative integer value or change the type to `Int`."),
                    );
                    return;
                }
            }
        }
        CanonType::Bits(Some(w)) => {
            if let Some(val) = eval_const_i128(expr) {
                let overflow = val < 0 || (*w < 128 && (val as u128) >= (1u128 << *w));
                if overflow {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Bits({w})`, but integer value `{val}` does not fit in {w} bits (valid range 0..2^{w})"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Use a value within 0..2^{w} or widen the declared type from `Bits({w})`."
                        )),
                    );
                    return;
                }
            } else if let Expr::BigInt(_) = expr {
                if let Some(val) = eval_const_u128(expr) {
                    if *w < 128 && val >= (1u128 << *w) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "{context} expects `Bits({w})`, but literal exceeds {w} bits"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Use a value within 0..2^{w} or widen `Bits({w})`."
                            )),
                        );
                        return;
                    }
                }
            } else if let Expr::Bits { width: Some(bw), .. } = expr {
                if (*bw as u64) != *w {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Bits({w})`, got fixed-width bit literal of width {bw}"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!("Match the literal width suffix to `:{w}`.")),
                    );
                    return;
                }
            }
        }
        CanonType::Byte => {
            if let Some(val) = eval_const_i128(expr) {
                if val < 0 || val > 255 {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Byte`, but integer value `{val}` is outside 0..=255"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Use a byte value in 0..=255 or change the type to `Int`."),
                    );
                    return;
                }
            } else if matches!(expr, Expr::BigInt(_)) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("{context} expects `Byte`, but integer literal exceeds 0..=255"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use a byte value in 0..=255 or change the type to `Int`."),
                );
                return;
            }
        }
        _ => {}
    }

    if !types_compatible(actual, expected) {
        let mixes_bits_int = matches!(actual.strip_label(), CanonType::Bits(_))
            && matches!(
                expected.strip_label(),
                CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_)
            )
            || matches!(expected.strip_label(), CanonType::Bits(_))
                && matches!(
                    actual.strip_label(),
                    CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_)
                );
        let repair = if mixes_bits_int {
            "`Bits(n)` and `Int` are distinct types; convert explicitly with `int(x)` or `bits(x, n)` (or use a width-suffixed bitvector literal such as `0x1b:8`).".to_string()
        } else {
            format!(
                "Ensure the expression evaluates to `{expected}` or update the type annotation."
            )
        };
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!("{context} expects `{expected}`, got `{actual}`"),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(repair),
        );
    }
}

