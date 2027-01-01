use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::type_canon::{CanonType, FnSig, TypeAliasTable, canonicalize_type};

use super::names_scope::collect_handler_arg_bindings;
use super::types_expr::check_and_infer_expr;
use super::types_proto_stmt::{check_proto_types, check_value_against_expected};
use super::types_stmt::{check_stmt_types, check_stmts_types};

pub(super) fn check_types_in_scope(
    items: &[Spanned<TopDecl>],
    aliases: &TypeAliasTable,
    outer_sigs: &BTreeMap<String, FnSig>,
    outer_env: &BTreeMap<String, CanonType>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Merge local `TopDecl::Fn` signatures into scope.
    let mut sigs = outer_sigs.clone();
    for item in items {
        if let TopDecl::Fn {
            name, params, ret, ..
        } = &item.node
        {
            sigs.insert(
                name.clone(),
                FnSig::from_ast(params, ret.as_ref(), aliases),
            );
        }
    }

    // Seed scope value environment with `SecParam` and `Const` declarations.
    let mut scope_env = outer_env.clone();
    for item in items {
        match &item.node {
            TopDecl::SecParam { name, .. } => {
                scope_env.insert(name.clone(), CanonType::Nat);
            }
            TopDecl::Const { name, ty, .. } => {
                if let Some(ty_expr) = ty {
                    scope_env.insert(name.clone(), canonicalize_type(ty_expr, aliases));
                }
            }
            _ => {}
        }
    }

    // Check declarations in this scope.
    for item in items {
        match &item.node {
            TopDecl::Const { name, ty, value } => {
                let actual =
                    check_and_infer_expr(&value.node, value.span, &scope_env, aliases, &sigs, diags);
                if let Some(ty_expr) = ty {
                    let expected = canonicalize_type(ty_expr, aliases);
                    check_value_against_expected(
                        &value.node,
                        value.span,
                        &actual,
                        &expected,
                        &format!("const '{name}'"),
                        diags,
                    );
                    scope_env.insert(name.clone(), expected);
                } else {
                    scope_env.insert(name.clone(), actual);
                }
            }
            TopDecl::Fn {
                name,
                params,
                ret,
                body,
                ..
            } => {
                let mut fn_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &fn_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}' of fn '{name}'", p.name),
                                diags,
                            );
                        }
                    }
                    fn_env.insert(p.name.clone(), p_ty);
                }
                let ret_canon = ret.as_ref().map(|r| canonicalize_type(r, aliases));
                check_stmts_types(
                    body,
                    &mut fn_env,
                    aliases,
                    &sigs,
                    ret_canon.as_ref(),
                    Some(name.as_str()),
                    diags,
                );
            }
            TopDecl::ZkTx {
                name,
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let mut zk_env = scope_env.clone();
                for p in public_params.iter().chain(private_params.iter()) {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &zk_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}' of zk_tx '{name}'", p.name),
                                diags,
                            );
                        }
                    }
                    zk_env.insert(p.name.clone(), p_ty);
                }
                for (sname, e) in state {
                    let ty = check_and_infer_expr(&e.node, e.span, &zk_env, aliases, &sigs, diags);
                    zk_env.insert(sname.clone(), ty);
                }
                for req in requires {
                    if let Stmt::Expr(expr) = &req.node {
                        let actual = check_and_infer_expr(
                            &expr.node, expr.span, &zk_env, aliases, &sigs, diags,
                        );
                        check_value_against_expected(
                            &expr.node,
                            expr.span,
                            &actual,
                            &CanonType::Bool,
                            &format!("zk_tx '{name}' require predicate"),
                            diags,
                        );
                    }
                }
            }
            TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. } => {
                let mut test_env = scope_env.clone();
                check_stmts_types(body, &mut test_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                let ty = check_and_infer_expr(&value.node, value.span, &scope_env, aliases, &sigs, diags);
                scope_env.insert(name.clone(), ty);
            }
            TopDecl::Stmt(stmt) => {
                check_stmt_types(stmt, item.span, &mut scope_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::Module { params, body, .. }
            | TopDecl::Scheme { params, body, .. }
            | TopDecl::Algebra { params, body, .. } => {
                let mut child_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or_else(|| {
                            if p.is_secparam {
                                CanonType::Nat
                            } else {
                                CanonType::Any
                            }
                        });
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &child_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    child_env.insert(p.name.clone(), p_ty);
                }
                check_types_in_scope(body, aliases, &sigs, &child_env, diags);
            }
            TopDecl::Reduction {
                params,
                body,
                methods,
                ..
            } => {
                let mut red_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &red_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    red_env.insert(p.name.clone(), p_ty);
                }
                if !body.is_empty() {
                    check_stmts_types(body, &mut red_env, aliases, &sigs, None, None, diags);
                }
                if !methods.is_empty() {
                    check_types_in_scope(methods, aliases, &sigs, &red_env, diags);
                }
            }
            TopDecl::Protocol {
                params,
                parties,
                oracles,
                cohorts,
                body,
                ..
            } => {
                // DS:EXT-GW5-151: statically typecheck protocol bodies (rounds, party blocks,
                // handlers, samples, and binary operators like `na xor "a"`).
                let mut proto_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &proto_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    proto_env.insert(p.name.clone(), p_ty);
                }
                for p in parties {
                    proto_env.entry(p.clone()).or_insert(CanonType::Any);
                }
                for (oname, _) in oracles {
                    proto_env.entry(oname.clone()).or_insert(CanonType::Any);
                }
                for c in cohorts {
                    proto_env.entry(c.node.name.clone()).or_insert(CanonType::Any);
                }
                let mut party_envs: BTreeMap<String, BTreeMap<String, CanonType>> = BTreeMap::new();
                check_proto_types(
                    body,
                    &mut proto_env,
                    &mut party_envs,
                    aliases,
                    &sigs,
                    diags,
                );
            }
            TopDecl::Functionality {
                params,
                parties,
                state,
                cohorts,
                body,
                ..
            } => {
                let mut func_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &func_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    func_env.insert(p.name.clone(), p_ty);
                }
                for p in parties {
                    func_env.entry(p.clone()).or_insert(CanonType::Any);
                }
                for c in cohorts {
                    func_env.entry(c.node.name.clone()).or_insert(CanonType::Any);
                }
                for (sname, expr) in state {
                    let ty = check_and_infer_expr(
                        &expr.node, expr.span, &func_env, aliases, &sigs, diags,
                    );
                    func_env.insert(sname.clone(), ty);
                }
                let mut party_envs: BTreeMap<String, BTreeMap<String, CanonType>> = BTreeMap::new();
                check_proto_types(
                    body,
                    &mut func_env,
                    &mut party_envs,
                    aliases,
                    &sigs,
                    diags,
                );
            }
            TopDecl::Game {
                params,
                patches,
                body,
                ..
            } => {
                let mut game_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &game_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    game_env.insert(p.name.clone(), p_ty);
                }
                for p in patches {
                    match &p.node {
                        GamePatch::Replace {
                            target,
                            replacement,
                        } => {
                            let _ = check_and_infer_expr(
                                &target.node,
                                target.span,
                                &game_env,
                                aliases,
                                &sigs,
                                diags,
                            );
                            let _ = check_and_infer_expr(
                                &replacement.node,
                                replacement.span,
                                &game_env,
                                aliases,
                                &sigs,
                                diags,
                            );
                        }
                        GamePatch::OnHandler {
                            args, guard, body, ..
                        } => {
                            let mut h_env = game_env.clone();
                            let mut h_names = BTreeSet::new();
                            for a in args {
                                collect_handler_arg_bindings(&a.node, &mut h_names);
                            }
                            for name in h_names {
                                h_env.insert(name, CanonType::Any);
                            }
                            if let Some(g) = guard {
                                let g_ty = check_and_infer_expr(
                                    &g.node, g.span, &h_env, aliases, &sigs, diags,
                                );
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
                            check_stmts_types(body, &mut h_env, aliases, &sigs, None, None, diags);
                        }
                        GamePatch::Stmt(s) => {
                            check_stmt_types(
                                s,
                                p.span,
                                &mut game_env,
                                aliases,
                                &sigs,
                                None,
                                None,
                                diags,
                            );
                        }
                    }
                }
                check_stmts_types(body, &mut game_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::Simulator { body, .. } => {
                let mut sim_env = scope_env.clone();
                check_stmts_types(body, &mut sim_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: do not typecheck `impl` bodies.
            }
            _ => {}
        }
    }
}

