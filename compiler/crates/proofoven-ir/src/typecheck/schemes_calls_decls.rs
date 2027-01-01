use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::names_walk::closest_match_in_slice;
use super::schemes_calls_collect::{CallCheckScope, VALID_SCHEME_KIND_SUGGESTIONS, collect_direct_containers, expr_dotted_path, is_valid_scheme_alias_target_expr, is_valid_scheme_kind};
use super::schemes_calls_expr::check_calls_in_expr;
use super::schemes_calls_walk::{check_calls_in_proof, check_calls_in_proto_stmts, check_calls_in_stmt, check_calls_in_stmts};

pub(super) fn check_decls_schemes_impls_and_calls(
    items: &[Spanned<TopDecl>],
    outer_scope: &CallCheckScope,
    is_top_level: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut scope = outer_scope.clone();
    collect_direct_containers(items, &mut scope);
    let mut top_locals = BTreeSet::new();

    for item in items {
        match &item.node {
            TopDecl::Impl { path, .. } => {
                let target_label = if path.is_empty() {
                    "impl".to_string()
                } else {
                    format!("impl {}", path.join("."))
                };
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_IMPL_IGNORED",
                        item.span,
                        format!(
                            "`{target_label}` block is ignored: `impl` bodies are no longer lowered into bare top-level functions"
                        ),
                    )
                    .with_repair(
                        "Move methods into a `scheme` or `module` declaration instead of using `impl`.",
                    ),
                );
            }
            TopDecl::Scheme {
                name,
                params,
                kinds,
                bounds,
                body,
                ..
            } => {
                // Validate declared kinds and legacy `: Bound` entries against built-in scheme kinds.
                let valid_list = proofoven_syntax::keywords::SCHEME_KINDS.join(", ");
                for kind in kinds.iter().chain(bounds.iter()) {
                    if !is_valid_scheme_kind(kind) {
                        let sug = closest_match_in_slice(kind, VALID_SCHEME_KIND_SUGGESTIONS);
                        let msg = match sug {
                            Some(s) => format!(
                                "unknown scheme kind '{kind}' on scheme '{name}' (did you mean '{s}'?); valid kinds are: {valid_list}"
                            ),
                            None => format!(
                                "unknown scheme kind '{kind}' on scheme '{name}'; valid kinds are: {valid_list}"
                            ),
                        };
                        let mut d = DiagnosticEnvelope::error(
                            "E_SCHEME_UNKNOWN_KIND",
                            OvenVerdict::Raw,
                            item.span,
                            msg,
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError);
                        if let Some(s) = sug {
                            d = d.with_repair(format!("Replace unknown scheme kind '{kind}' with '{s}'."));
                        } else {
                            d = d.with_repair(format!(
                                "Use a built-in scheme kind ({valid_list}) or omit the `is` clause for inferred mode."
                            ));
                        }
                        diags.push(d);
                    }
                }

                // Warn when a user scheme shadows a stdlib primitive.
                if let Some(prim) = crate::primitives::lookup_primitive_or_alias(name) {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_SCHEME_SHADOWS_STDLIB",
                            item.span,
                            format!(
                                "user-defined scheme '{name}' shadows stdlib primitive '{}'",
                                prim.name
                            ),
                        )
                        .with_repair(format!(
                            "Rename scheme '{name}' if shadowing stdlib '{}' was unintentional, or keep it knowing the local scheme takes precedence in this file.",
                            prim.name
                        )),
                    );
                }

                let mut child_scope = scope.clone();
                child_scope.in_scheme_body = true;
                let mut param_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &child_scope, &param_locals, diags);
                    }
                    child_scope.containers.remove(&p.name);
                    child_scope.alias_targets.remove(&p.name);
                    param_locals.insert(p.name.clone());
                }
                check_decls_schemes_impls_and_calls(body, &child_scope, false, diags);
            }
            TopDecl::Module { params, body, .. } | TopDecl::Algebra { params, body, .. } => {
                let mut child_scope = scope.clone();
                child_scope.in_scheme_body = false;
                let mut param_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &child_scope, &param_locals, diags);
                    }
                    child_scope.containers.remove(&p.name);
                    child_scope.alias_targets.remove(&p.name);
                    param_locals.insert(p.name.clone());
                }
                check_decls_schemes_impls_and_calls(body, &child_scope, false, diags);
            }
            TopDecl::Const { value, .. } => {
                let empty = BTreeSet::new();
                check_calls_in_expr(&value.node, value.span, &scope, &empty, diags);
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                if !scope.in_scheme_body
                    && !is_valid_scheme_alias_target_expr(&value.node, &scope)
                {
                    let target_desc = match &value.node {
                        Expr::Call { callee, .. } => expr_dotted_path(&callee.node)
                            .map(|p| p.join("."))
                            .unwrap_or_else(|| "expression".to_string()),
                        other => expr_dotted_path(other)
                            .map(|p| p.join("."))
                            .unwrap_or_else(|| "expression".to_string()),
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            value.span,
                            format!(
                                "scheme alias '{name}' target '{target_desc}' does not resolve to a declared scheme, module, algebra, sbox, or stdlib primitive"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Point `scheme {name} = ...` to a declared `scheme`, `module`, `algebra`, `sbox`, or known stdlib primitive/scheme."
                        )),
                    );
                }
                let empty = BTreeSet::new();
                check_calls_in_expr(&value.node, value.span, &scope, &empty, diags);
            }
            TopDecl::Fn { name, params, body, .. } => {
                if is_top_level
                    && let Some(prim) = crate::primitives::lookup_primitive_or_alias(name)
                {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_SCHEME_SHADOWS_STDLIB",
                            item.span,
                            format!(
                                "user-defined function '{name}' shadows stdlib primitive '{}'",
                                prim.name
                            ),
                        )
                        .with_repair(format!(
                            "Rename function '{name}' if shadowing stdlib '{}' was unintentional, or keep it knowing the local function takes precedence in this file.",
                            prim.name
                        )),
                    );
                }
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &scope, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::SBox { param, table, body, .. } => {
                let mut locals = BTreeSet::new();
                locals.insert(param.name.clone());
                if let Some(tbl) = table {
                    for e in tbl {
                        check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                    }
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Oracle { params, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in params {
                    locals.insert(p.name.clone());
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Stub { constraints, body, .. } => {
                let mut locals = BTreeSet::new();
                for law in &constraints.laws {
                    check_calls_in_expr(&law.expr.node, law.expr.span, &scope, &locals, diags);
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Assumption { params, body, games, .. } => {
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &scope, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
                check_decls_schemes_impls_and_calls(games, &scope, false, diags);
            }
            TopDecl::Reduction { params, assumption, body, methods, .. } => {
                let mut child_scope = scope.clone();
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &child_scope, &locals, diags);
                    }
                    child_scope.containers.remove(&p.name);
                    locals.insert(p.name.clone());
                }
                if let Some(a) = assumption {
                    check_calls_in_expr(&a.node, a.span, &child_scope, &locals, diags);
                }
                check_calls_in_stmts(body, &child_scope, &mut locals, diags);
                if !methods.is_empty() {
                    check_decls_schemes_impls_and_calls(methods, &child_scope, false, diags);
                }
            }
            TopDecl::Protocol {
                requires,
                assuming,
                oracles,
                body,
                ..
            } => {
                let mut locals = BTreeSet::new();
                for r in requires {
                    check_calls_in_expr(&r.node, r.span, &scope, &locals, diags);
                }
                for a in assuming {
                    check_calls_in_expr(&a.node, a.span, &scope, &locals, diags);
                }
                for (_, o) in oracles {
                    check_calls_in_expr(&o.node, o.span, &scope, &locals, diags);
                }
                let mut proto_scope = scope.clone();
                proto_scope.in_protocol = true;
                check_calls_in_proto_stmts(body, &proto_scope, &mut locals, diags);
            }
            TopDecl::Functionality { state, body, .. } => {
                let mut locals = BTreeSet::new();
                for (sname, e) in state {
                    check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                    locals.insert(sname.clone());
                }
                let mut proto_scope = scope.clone();
                proto_scope.in_protocol = true;
                check_calls_in_proto_stmts(body, &proto_scope, &mut locals, diags);
            }
            TopDecl::ZkTx {
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let mut locals = BTreeSet::new();
                for p in public_params.iter().chain(private_params.iter()) {
                    locals.insert(p.name.clone());
                }
                for (sname, e) in state {
                    check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                    locals.insert(sname.clone());
                }
                check_calls_in_stmts(requires, &scope, &mut locals, diags);
            }
            TopDecl::Game { patches, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            check_calls_in_expr(&target.node, target.span, &scope, &locals, diags);
                            check_calls_in_expr(
                                &replacement.node,
                                replacement.span,
                                &scope,
                                &locals,
                                diags,
                            );
                        }
                        GamePatch::OnHandler { guard, body, .. } => {
                            let mut hlocals = locals.clone();
                            if let Some(g) = guard {
                                check_calls_in_expr(&g.node, g.span, &scope, &hlocals, diags);
                            }
                            check_calls_in_stmts(body, &scope, &mut hlocals, diags);
                        }
                        GamePatch::Stmt(s) => {
                            check_calls_in_stmt(s, p.span, &scope, &mut locals, diags);
                        }
                    }
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Scenario { attacks, steps, expects, .. } => {
                let mut locals = BTreeSet::new();
                for atk in attacks {
                    let mut alocals = locals.clone();
                    check_calls_in_stmts(&atk.node.body, &scope, &mut alocals, diags);
                }
                check_calls_in_stmts(steps, &scope, &mut locals, diags);
                for e in expects {
                    check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                }
            }
            TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. }
            | TopDecl::Simulator { body, .. }
            | TopDecl::Detector { body, .. }
            | TopDecl::AttackModel { body, .. }
            | TopDecl::Refine { body, .. } => {
                let mut locals = BTreeSet::new();
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Theorem { proof, refine, .. } => {
                check_calls_in_proof(proof, &scope, diags);
                let mut locals = BTreeSet::new();
                check_calls_in_stmts(refine, &scope, &mut locals, diags);
            }
            TopDecl::Lemma { proof, .. } => {
                check_calls_in_proof(proof, &scope, diags);
            }
            TopDecl::Stmt(stmt) => {
                check_calls_in_stmt(stmt, item.span, &scope, &mut top_locals, diags);
            }
            TopDecl::Level(_)
            | TopDecl::Import(_)
            | TopDecl::SecParam { .. }
            | TopDecl::TypeAlias { .. }
            | TopDecl::Struct { .. }
            | TopDecl::Enum { .. }
            | TopDecl::Sketch { .. } => {}
        }
    }
}

