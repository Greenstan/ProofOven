use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::types::TypedIr;

use super::names_scope::check_names_in_scope;
use super::names_walk::closest_match_in_slice;
use super::prelude_builtins::PRELUDE_BUILTINS;
use super::stdlib_catalog::{STD_NAMESPACES, std_namespace_members};

pub(super) fn check_imports_and_names(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    // 18a. Validate all `import std.*` statements across the file.
    validate_imports_in_decls(&ir.ast.items, diags);

    // 18b. At L1-L3 (not L0 sketches), check undefined identifier references in
    //      `Const`, `Fn`, `Test`, and `Property` declarations.
    if ir.level == Level::L0 {
        return;
    }

    let mut base_globals: BTreeSet<String> = PRELUDE_BUILTINS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    collect_scope_declared_names(&ir.ast.items, &mut base_globals);
    check_names_in_scope(&ir.ast.items, &base_globals, diags);
}

fn validate_imports_in_decls(
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            TopDecl::Import(import_items) => {
                for imp in import_items {
                    validate_single_import(imp, item.span, diags);
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                validate_imports_in_decls(body, diags);
            }
            TopDecl::Impl { .. } => {}
            _ => {}
        }
    }
}

fn validate_single_import(
    imp: &ImportItem,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if imp.path.first().map(String::as_str) != Some("std") {
        // Non-std file imports are resolved relative to workspace/search_dirs by proofoven-eval/cli.
        return;
    }

    let Some(ns) = imp.path.get(1).map(String::as_str) else {
        if !imp.group.is_empty() {
            for member in &imp.group {
                if !STD_NAMESPACES.contains(&member.as_str()) {
                    emit_import_not_found(
                        span,
                        format!("unknown standard library namespace `std.{member}`"),
                        closest_match_in_slice(member, STD_NAMESPACES),
                        "std",
                        diags,
                    );
                }
            }
        }
        return;
    };

    let Some(members) = std_namespace_members(ns) else {
        emit_import_not_found(
            span,
            format!("unknown standard library namespace `std.{ns}`"),
            closest_match_in_slice(ns, STD_NAMESPACES),
            "std",
            diags,
        );
        return;
    };

    if !imp.group.is_empty() {
        if imp.path.len() == 2 {
            for member in &imp.group {
                if !members.contains(&member.as_str()) {
                    emit_import_not_found(
                        span,
                        format!("symbol `{member}` not found in `std.{ns}`"),
                        closest_match_in_slice(member, members),
                        &format!("std.{ns}"),
                        diags,
                    );
                } else {
                    let full = format!("std.{ns}.{member}");
                    emit_import_deprecated_alias_warning(&full, span, diags);
                }
            }
        } else if let Some(sub) = imp.path.get(2).map(String::as_str) {
            if !members.contains(&sub) {
                emit_import_not_found(
                    span,
                    format!("symbol `{sub}` not found in `std.{ns}`"),
                    closest_match_in_slice(sub, members),
                    &format!("std.{ns}"),
                    diags,
                );
            } else {
                let full = format!("std.{ns}.{sub}");
                emit_import_deprecated_alias_warning(&full, span, diags);
            }
        }
    } else if let Some(member) = imp.path.get(2).map(String::as_str) {
        if !members.contains(&member) {
            emit_import_not_found(
                span,
                format!("symbol `{member}` not found in `std.{ns}`"),
                closest_match_in_slice(member, members),
                &format!("std.{ns}"),
                diags,
            );
        } else {
            let full = format!("std.{ns}.{member}");
            emit_import_deprecated_alias_warning(&full, span, diags);
        }
    } else {
        emit_import_deprecated_alias_warning(&imp.path.join("."), span, diags);
    }
}

fn emit_import_deprecated_alias_warning(
    full: &str,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(alias) = crate::stdlib_api::lookup_alias(full).filter(|a| a.deprecated) else {
        return;
    };
    diags.push(
        DiagnosticEnvelope::warning(
            "W_DEPRECATED_ATTR",
            span,
            format!(
                "deprecated stdlib alias `{}` (use `{}`); this alias will be removed in a future release",
                alias.alias, alias.canonical
            ),
        )
        .with_repair(format!(
            "Replace `{}` with `{}`.",
            alias.alias, alias.canonical
        )),
    );
}

fn emit_import_not_found(
    span: Span,
    base_msg: String,
    suggestion: Option<&str>,
    prefix: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let msg = match suggestion {
        Some(sug) => format!("{base_msg} (did you mean `{prefix}.{sug}`?)"),
        None => base_msg,
    };
    let mut d = DiagnosticEnvelope::error("E_IMPORT_NOT_FOUND", OvenVerdict::Raw, span, msg)
        .with_cause(BurnCause::SyntaxOrTypeError);
    if let Some(sug) = suggestion {
        d = d.with_repair(format!("Replace with `{prefix}.{sug}`."));
    } else {
        d = d.with_repair("Check the `std.*` module path and member names against the standard library reference.");
    }
    diags.push(d);
}

pub(super) fn collect_scope_declared_names(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Import(import_items) => {
                for imp in import_items {
                    if let Some(alias) = &imp.alias {
                        out.insert(alias.clone());
                    } else if !imp.group.is_empty() {
                        for g in &imp.group {
                            out.insert(g.clone());
                        }
                    } else if let Some(last) = imp.path.last() {
                        out.insert(last.clone());
                    }
                }
            }
            TopDecl::Module { name, .. } => {
                // Step 0 / DCL-07: keep module members scoped to the module; do not leak into outer scope.
                out.insert(name.clone());
            }
            TopDecl::Scheme { name, .. } => {
                // Step 0: keep scheme members scoped to the scheme; do not leak into outer scope.
                out.insert(name.clone());
            }
            TopDecl::Algebra { name, body, .. } => {
                out.insert(name.clone());
                collect_scope_declared_names(body, out);
            }
            TopDecl::Impl { .. } => {
                // D1: do not register `impl` body items into scope.
            }
            TopDecl::SecParam { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Assumption { name, .. }
            | TopDecl::Reduction { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. }
            | TopDecl::Scenario { name, .. }
            | TopDecl::Detector { name, .. }
            | TopDecl::Fn { name, .. }
            | TopDecl::Sketch { name, .. }
            | TopDecl::Lemma { name, .. }
            | TopDecl::Theorem { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::AttackModel { name, body, .. } => {
                out.insert(name.clone());
                // Register symbolic primitive names declared in `forbid = [...]`
                // so custom attack-model plugin specs can reference them without E_NAME_UNDEFINED.
                for st in body {
                    if let Stmt::Assign {
                        pattern: Pattern::Ident(lhs),
                        value,
                        ..
                    } = &st.node
                    {
                        if lhs == "forbid" {
                            if let Expr::List(items) = &value.node {
                                for e in items {
                                    if let Expr::Str(sym) = &e.node {
                                        out.insert(sym.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            TopDecl::Enum { name, variants, .. } => {
                out.insert(name.clone());
                for (vname, _) in variants {
                    out.insert(vname.clone());
                }
            }
            TopDecl::Functionality { name, body, .. } => {
                out.insert(name.clone());
                // Register message constructor tags used inside on input / deliver (mirrors eval.rs)
                for ps in body {
                    if let ProtoStmt::OnHandler {
                        args, body: hbody, ..
                    } = &ps.node
                    {
                        for a in args {
                            if let Expr::Call { callee, .. } = &a.node {
                                if let Expr::Ident(cname) = &callee.node {
                                    out.insert(cname.clone());
                                }
                            }
                        }
                        for st in hbody {
                            if let Stmt::Deliver { msg, .. } = &st.node {
                                if let Expr::Call { callee, .. } = &msg.node {
                                    if let Expr::Ident(cname) = &callee.node {
                                        out.insert(cname.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            TopDecl::SchemeAlias { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Stmt(stmt) => {
                collect_top_stmt_bindings(stmt, out);
            }
            TopDecl::Level(_)
            | TopDecl::Test { .. }
            | TopDecl::Property { .. }
            | TopDecl::Bench { .. }
            | TopDecl::Refine { .. } => {}
        }
    }
}

fn collect_top_stmt_bindings(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, .. }
        | Stmt::Sample { pattern, .. }
        | Stmt::Recv { pattern, .. } => {
            collect_pattern_bound_names(pattern, out);
        }
        Stmt::For { var, body, .. } => {
            collect_pattern_bound_names(var, out);
            for s in body {
                collect_top_stmt_bindings(&s.node, out);
            }
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_top_stmt_bindings(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_top_stmt_bindings(&s.node, out);
                }
            }
        }
        Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_top_stmt_bindings(&s.node, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (pat, body) in arms {
                collect_pattern_bound_names(pat, out);
                for s in body {
                    collect_top_stmt_bindings(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_pattern_bound_names(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(name) if name != "_" => {
            out.insert(name.clone());
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_bound_names(p, out);
            }
        }
        Pattern::Wildcard | Pattern::Literal(_) | Pattern::Index { .. } | Pattern::Field { .. } => {
        }
        _ => {}
    }
}

