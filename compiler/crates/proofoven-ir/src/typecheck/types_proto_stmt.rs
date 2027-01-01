use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::type_canon::{CanonType, FnSig, TypeAliasTable, eval_const_u128, types_compatible};

use super::names_scope::collect_handler_arg_bindings;
use super::types_expr::check_and_infer_expr;
use super::types_stmt::{check_stmt_types, check_stmts_types};

pub(super) fn check_proto_types(
    body: &[Spanned<ProtoStmt>],
    proto_env: &mut BTreeMap<String, CanonType>,
    party_envs: &mut BTreeMap<String, BTreeMap<String, CanonType>>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(fields) => {
                for (sname, expr) in fields {
                    let ty = check_and_infer_expr(
                        &expr.node, expr.span, proto_env, aliases, sigs, diags,
                    );
                    proto_env.insert(sname.clone(), ty);
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_proto_types(body, proto_env, party_envs, aliases, sigs, diags);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                let _ = check_and_infer_expr(
                    &range.node,
                    range.span,
                    proto_env,
                    aliases,
                    sigs,
                    diags,
                );
                let prev = proto_env.insert(var.clone(), CanonType::Int);
                check_proto_types(body, proto_env, party_envs, aliases, sigs, diags);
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
                check_stmts_types(body, &mut penv, aliases, sigs, None, None, diags);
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
                        check_and_infer_expr(&g.node, g.span, &h_env, aliases, sigs, diags);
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
                check_stmts_types(body, &mut h_env, aliases, sigs, None, None, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let mut s_env = proto_env.clone();
                if let Some(existing) = party_envs.get(from) {
                    for (k, v) in existing {
                        s_env.insert(k.clone(), v.clone());
                    }
                }
                let msg_ty =
                    check_and_infer_expr(&msg.node, msg.span, &s_env, aliases, sigs, diags);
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
                check_stmt_types(st, ps.span, proto_env, aliases, sigs, None, None, diags);
            }
        }
    }
}


pub(super) fn check_value_against_expected(
    expr: &Expr,
    span: Span,
    actual: &CanonType,
    expected: &CanonType,
    context: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Fixed-width bitvector / Byte range check for integer literals (e.g. `const K: Bits(8) = 0x1FF`).
    match expected {
        CanonType::Bits(Some(w)) => {
            if let Expr::Int(n) = expr {
                let overflow = *n < 0 || (*w < 128 && (*n as u128) >= (1u128 << *w));
                if overflow {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Bits({w})`, but integer literal `{n}` does not fit in {w} bits (valid range 0..2^{w})"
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
            if let Expr::Int(n) = expr {
                if *n < 0 || *n > 255 {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Byte`, but integer literal `{n}` is outside 0..=255"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Use a byte value in 0..=255 or change the type to `Int`."),
                    );
                    return;
                }
            }
        }
        _ => {}
    }

    if !types_compatible(actual, expected) {
        let mixes_bits_int = matches!(actual, CanonType::Bits(_))
            && matches!(
                expected,
                CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_)
            )
            || matches!(expected, CanonType::Bits(_))
                && matches!(
                    actual,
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

