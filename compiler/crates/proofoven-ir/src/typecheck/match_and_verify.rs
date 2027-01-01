use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::format_expr;
use crate::types::TypedIr;

struct EnumCheckCtx {
    level: Level,
    enums: BTreeMap<String, Vec<String>>,
    variant_to_enums: BTreeMap<String, Vec<String>>,
    unit_fns: BTreeSet<String>,
}

fn type_expr_enum_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named { path, .. } => path.last().map(String::as_str),
        _ => None,
    }
}

fn is_unit_type(ty: &Option<TypeExpr>) -> bool {
    match ty {
        None => true,
        Some(TypeExpr::Named { path, .. }) => {
            path.last().is_some_and(|t| t == "Unit" || t == "Void")
        }
        Some(TypeExpr::Tuple(xs)) if xs.is_empty() => true,
        _ => false,
    }
}

fn is_verify_result_fn_name(name: &str) -> bool {
    matches!(
        name,
        "verify"
            | "verify_sig"
            | "verify_signature"
            | "verify_proof"
            | "verify_zkp"
            | "verify_mac"
            | "verify_tag"
            | "verify_cert"
            | "verify_cert_chain"
            | "verify_open"
            | "verify_opening"
            | "verify_commitment"
            | "verify_transcript"
            | "check_sig"
            | "check_proof"
            | "zkpVfy"
            | "zkp_vfy"
            | "decaps_verify"
    ) || name.starts_with("verify_")
        || name.ends_with("_verify")
}

pub(super) fn check_match_exhaustiveness_and_dropped_verify(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut variant_to_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut unit_fns: BTreeSet<String> = BTreeSet::new();

    for decl in decls {
        match &decl.node {
            TopDecl::Enum { name, variants, .. } => {
                let vnames: Vec<String> = variants.iter().map(|(v, _)| v.clone()).collect();
                for v in &vnames {
                    variant_to_enums.entry(v.clone()).or_default().push(name.clone());
                }
                enums.insert(name.clone(), vnames);
            }
            TopDecl::Fn { name, ret, .. } => {
                if is_unit_type(ret) {
                    unit_fns.insert(name.clone());
                }
            }
            _ => {}
        }
    }

    let ctx = EnumCheckCtx {
        level: ir.level,
        enums,
        variant_to_enums,
        unit_fns,
    };

    for decl in decls {
        match &decl.node {
            TopDecl::Fn { params, ret, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                let allow_tail_expr = !is_unit_type(ret);
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, allow_tail_expr, diags);
            }
            TopDecl::Protocol { params, body, .. }
            | TopDecl::Functionality { params, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                check_proto_match_and_verify(body, &ctx, &mut var_enums, diags);
            }
            TopDecl::Game { params, patches, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                for patch in patches {
                    match &patch.node {
                        GamePatch::OnHandler { body: hb, .. } => {
                            let mut hvars = var_enums.clone();
                            check_stmts_match_and_verify(hb, &ctx, &mut hvars, false, diags);
                        }
                        GamePatch::Stmt(s) => {
                            let slice = [Spanned::new(s.clone(), patch.span)];
                            check_stmts_match_and_verify(&slice, &ctx, &mut var_enums, false, diags);
                        }
                        _ => {}
                    }
                }
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, false, diags);
            }
            TopDecl::Reduction { params, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, false, diags);
            }
            TopDecl::Simulator { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Stub { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. } => {
                let mut var_enums = BTreeMap::new();
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, false, diags);
            }
            TopDecl::Stmt(s) => {
                let mut var_enums = BTreeMap::new();
                let slice = [Spanned::new(s.clone(), decl.span)];
                check_stmts_match_and_verify(&slice, &ctx, &mut var_enums, false, diags);
            }
            _ => {}
        }
    }
}

fn check_proto_match_and_verify(
    stmts: &[Spanned<ProtoStmt>],
    ctx: &EnumCheckCtx,
    var_enums: &mut BTreeMap<String, String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                check_proto_match_and_verify(body, ctx, var_enums, diags);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                let mut local = var_enums.clone();
                check_stmts_match_and_verify(body, ctx, &mut local, false, diags);
            }
            ProtoStmt::Stmt(s) => {
                let slice = [Spanned::new(s.clone(), item.span)];
                check_stmts_match_and_verify(&slice, ctx, var_enums, false, diags);
            }
            _ => {}
        }
    }
}

fn check_stmts_match_and_verify(
    stmts: &[Spanned<Stmt>],
    ctx: &EnumCheckCtx,
    var_enums: &mut BTreeMap<String, String>,
    allow_tail_expr: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let last_idx = stmts.len().saturating_sub(1);
    for (idx, s) in stmts.iter().enumerate() {
        let is_tail = allow_tail_expr && idx == last_idx;
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                if let Pattern::Ident(name) = pattern {
                    if let Some(en) = ty.as_ref().and_then(type_expr_enum_name) {
                        if ctx.enums.contains_key(en) {
                            var_enums.insert(name.clone(), en.to_string());
                        }
                    } else if let Expr::Field { base, field } = &value.node {
                        if let Expr::Ident(b) = &base.node {
                            if ctx
                                .enums
                                .get(b)
                                .is_some_and(|vs| vs.iter().any(|v| v == field))
                            {
                                var_enums.insert(name.clone(), b.clone());
                            }
                        }
                    }
                }
            }
            Stmt::Expr(e) if !is_tail => {
                if let Expr::Call { callee, .. } = &e.node {
                    let leaf_opt = match &callee.node {
                        Expr::Ident(name) => {
                            if ctx.unit_fns.contains(name) {
                                None
                            } else {
                                Some(name.as_str())
                            }
                        }
                        Expr::Field { field, .. } => Some(field.as_str()),
                        _ => None,
                    };
                    if let Some(leaf) = leaf_opt {
                        if is_verify_result_fn_name(leaf) {
                            let call_str = format_expr(&e.node);
                            let msg = format!(
                                "verification call '{call_str}' discards its boolean result; a failed check will silently continue"
                            );
                            let repair = format!(
                                "Check the verification result explicitly: `verify {call_str} else abort(\"verification_failed\")` or bind it with `ok = {call_str}`."
                            );
                            if matches!(ctx.level, Level::L2 | Level::L3) {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_DROPPED_VERIFY",
                                        OvenVerdict::Underbaked,
                                        e.span,
                                        msg,
                                    )
                                    .with_cause(BurnCause::SyntaxOrTypeError)
                                    .with_repair(repair),
                                );
                            } else {
                                diags.push(
                                    DiagnosticEnvelope::warning("W_DROPPED_VERIFY", e.span, msg)
                                        .with_repair(repair),
                                );
                            }
                        }
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                check_match_exhaustiveness(scrutinee, arms, s.span, ctx, var_enums, diags);
                for (_, arm_body) in arms {
                    let mut arm_vars = var_enums.clone();
                    check_stmts_match_and_verify(arm_body, ctx, &mut arm_vars, is_tail, diags);
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                let mut tv = var_enums.clone();
                check_stmts_match_and_verify(then_branch, ctx, &mut tv, is_tail, diags);
                if let Some(eb) = else_branch {
                    let mut ev = var_enums.clone();
                    check_stmts_match_and_verify(eb, ctx, &mut ev, is_tail, diags);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                let mut lv = var_enums.clone();
                check_stmts_match_and_verify(body, ctx, &mut lv, false, diags);
            }
            _ => {}
        }
    }
}

fn check_match_exhaustiveness(
    scrutinee: &Spanned<Expr>,
    arms: &[(Pattern, Vec<Spanned<Stmt>>)],
    stmt_span: Span,
    ctx: &EnumCheckCtx,
    var_enums: &BTreeMap<String, String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if ctx.enums.is_empty() {
        return;
    }

    // 1. Infer enum type from scrutinee variable type, or from enum-qualified patterns in arms.
    let mut target_enum: Option<&str> = None;
    if let Expr::Ident(v) = &scrutinee.node {
        if let Some(en) = var_enums.get(v) {
            target_enum = Some(en.as_str());
        }
    }
    if target_enum.is_none() {
        for (pat, _) in arms {
            match pat {
                Pattern::Field { base, .. } if ctx.enums.contains_key(base) => {
                    target_enum = Some(base.as_str());
                    break;
                }
                Pattern::Constructor { name, .. } => {
                    if let Some((base, _)) = name.split_once('.') {
                        if ctx.enums.contains_key(base) {
                            target_enum = Some(base);
                            break;
                        }
                    } else if let Some(cands) = ctx.variant_to_enums.get(name) {
                        if cands.len() == 1 {
                            target_enum = Some(cands[0].as_str());
                            break;
                        }
                    }
                }
                Pattern::Ident(name) => {
                    if let Some(cands) = ctx.variant_to_enums.get(name) {
                        if cands.len() == 1 {
                            target_enum = Some(cands[0].as_str());
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let Some(enum_name) = target_enum else {
        return;
    };
    let Some(all_variants) = ctx.enums.get(enum_name) else {
        return;
    };

    let mut has_catch_all = false;
    let mut covered: BTreeSet<String> = BTreeSet::new();

    for (pat, _) in arms {
        match pat {
            Pattern::Wildcard => {
                has_catch_all = true;
            }
            Pattern::Field { base, field } if base == enum_name => {
                covered.insert(field.clone());
            }
            Pattern::Constructor { name, .. } => {
                if let Some((base, var)) = name.split_once('.') {
                    if base == enum_name {
                        covered.insert(var.to_string());
                    }
                } else if all_variants.iter().any(|v| v == name) {
                    covered.insert(name.clone());
                }
            }
            Pattern::Ident(id) => {
                if all_variants.iter().any(|v| v == id) {
                    covered.insert(id.clone());
                } else {
                    has_catch_all = true;
                }
            }
            _ => {}
        }
    }

    if has_catch_all {
        return;
    }

    let missing: Vec<&str> = all_variants
        .iter()
        .filter(|v| !covered.contains(v.as_str()))
        .map(String::as_str)
        .collect();

    if !missing.is_empty() {
        let missing_list = missing
            .iter()
            .map(|v| format!("{enum_name}.{v}"))
            .collect::<Vec<_>>()
            .join(", ");
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_NON_EXHAUSTIVE_MATCH",
                OvenVerdict::Raw,
                stmt_span,
                format!(
                    "non-exhaustive match on enum '{enum_name}': missing arm(s) for {missing_list}"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Add match arm(s) for {missing_list} or add a catch-all `_ => ...` arm."
            )),
        );
    }
}

// ===========================================================================
// 12. Refine Target Symbol & Threshold Sanity Validation
// ===========================================================================

