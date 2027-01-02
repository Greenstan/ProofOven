use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagnosticEnvelope;
use crate::types::TypedIr;

use super::schemes_calls_decls::check_decls_schemes_impls_and_calls;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ContainerKind {
    Scheme,
    FunctorScheme { arity: usize },
    Module,
    Sketch,
}

#[derive(Default, Clone)]
pub(super) struct CallCheckScope {
    /// Declared `scheme` and `module` names visible in the current lexical scope.
    pub(super) containers: BTreeMap<String, ContainerKind>,
    /// Child `scheme`/`module`/`sketch` members keyed by full module prefix (`"M"`, `"A.B"`, ...).
    pub(super) module_members: BTreeMap<String, BTreeMap<String, ContainerKind>>,
    /// Declared `algebra` and `sbox` names (and validated `scheme` aliases) visible in scope.
    pub(super) alias_targets: BTreeSet<String>,
    /// Child `algebra`/`sbox` members keyed by full module prefix (`"M"`, `"A.B"`, ...).
    pub(super) module_alias_targets: BTreeMap<String, BTreeSet<String>>,
    /// Declared `fn` names visible in the current scope (shadows stdlib names on `scheme Alias = ...`).
    pub(super) fn_names: BTreeSet<String>,
    /// Other non-scheme/non-module value or type bindings in scope (`const`, `secparam`, `struct`, ...).
    pub(super) non_alias_names: BTreeSet<String>,
    /// Local bindings introduced by non-`std` `import` declarations.
    pub(super) imported_bindings: BTreeSet<String>,
    /// True while checking declarations directly inside a `TopDecl::Scheme` body.
    pub(super) in_scheme_body: bool,
    /// True while checking protocol bodies (where `diff(l, r)` is a bi-term annotation).
    pub(super) in_protocol: bool,
}

pub(super) fn expr_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut path = expr_dotted_path(&base.node)?;
            path.push(field.clone());
            Some(path)
        }
        _ => None,
    }
}

fn is_catalog_primitive(name: &str) -> bool {
    crate::primitives::lookup_primitive_or_alias(name).is_some()
        || crate::primitives::lookup_primitive_meta(name).is_some()
}

pub(super) fn is_valid_scheme_alias_target_expr(expr: &Expr, scope: &CallCheckScope) -> bool {
    let target = match expr {
        Expr::Call { callee, .. } => &callee.node,
        other => other,
    };
    let Some(path) = expr_dotted_path(target) else {
        return false;
    };
    if path.len() == 1 {
        let name = &path[0];
        if scope.containers.contains_key(name) || scope.alias_targets.contains(name) {
            return true;
        }
        if scope.fn_names.contains(name) || scope.non_alias_names.contains(name) {
            return false;
        }
        if scope.imported_bindings.contains(name) {
            // An imported binding with the same name as a stdlib primitive shadows the
            // primitive and may be an ordinary function or constant (RT-4-12).
            // Non-catalog imported symbols may refer to external schemes (RT-5-4).
            return !is_catalog_primitive(name);
        }
        return is_catalog_primitive(name);
    }
    let mod_key = path[..path.len() - 1].join(".");
    let member = &path[path.len() - 1];
    if scope
        .module_members
        .get(&mod_key)
        .is_some_and(|m| m.contains_key(member))
        || scope
            .module_alias_targets
            .get(&mod_key)
            .is_some_and(|m| m.contains(member))
    {
        return true;
    }
    let root = &path[0];
    if scope.containers.contains_key(root)
        || scope.fn_names.contains(root)
        || scope.non_alias_names.contains(root)
    {
        return false;
    }
    if scope.imported_bindings.contains(root) {
        return true;
    }
    is_catalog_primitive(&path.join("."))
}

pub(super) const VALID_SCHEME_KIND_SUGGESTIONS: &[&str] = &[
    "SymEnc", "PKE", "KEM", "Sig", "MAC", "Hash", "Codec", "BlockCipher", "Aead",
];

pub(super) fn is_valid_scheme_kind(kind: &str) -> bool {
    proofoven_syntax::keywords::is_scheme_kind(kind) || matches!(kind, "Aead" | "AEAD")
}

fn is_scheme_kind_type_expr(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } if args.is_empty() && path.len() == 1 => {
            is_valid_scheme_kind(&path[0])
        }
        _ => false,
    }
}

fn is_functor_scheme_params(params: &[Param]) -> bool {
    !params.is_empty()
        && params
            .iter()
            .all(|p| !p.is_secparam && p.ty.as_ref().is_some_and(is_scheme_kind_type_expr))
}

pub(super) fn non_callable_literal_kind(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Int(_) => Some("integer"),
        Expr::BigInt(_) => Some("bigint"),
        Expr::Float(_) => Some("float"),
        Expr::Bool(_) => Some("boolean"),
        Expr::Str(_) => Some("string"),
        Expr::Bits { .. } => Some("bitvector"),
        Expr::HexBytes(_) => Some("hex bytes"),
        Expr::List(_) => Some("list"),
        Expr::Set(_) => Some("set"),
        Expr::Tuple(_) => Some("tuple"),
        Expr::Map(_) => Some("map"),
        _ => None,
    }
}

pub(super) fn check_schemes_impls_and_calls(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let base_scope = CallCheckScope::default();
    check_decls_schemes_impls_and_calls(&ir.ast.items, &base_scope, true, diags);
}

fn collect_module_tree(prefix: &str, body: &[Spanned<TopDecl>], scope: &mut CallCheckScope) {
    let mut members = BTreeMap::new();
    let mut m_alias_targets = BTreeSet::new();
    for sub in body {
        match &sub.node {
            TopDecl::Scheme { name, params, .. } => {
                let kind = if is_functor_scheme_params(params) {
                    ContainerKind::FunctorScheme { arity: params.len() }
                } else {
                    ContainerKind::Scheme
                };
                members.insert(name.clone(), kind);
            }
            TopDecl::Module { name, body: sub_body, .. } => {
                members.insert(name.clone(), ContainerKind::Module);
                let child_prefix = format!("{prefix}.{name}");
                collect_module_tree(&child_prefix, sub_body, scope);
            }
            TopDecl::Sketch { name, .. } => {
                members.insert(name.clone(), ContainerKind::Sketch);
            }
            TopDecl::Algebra { name, .. } | TopDecl::SBox { name, .. } => {
                m_alias_targets.insert(name.clone());
            }
            _ => {}
        }
    }
    if !members.is_empty() {
        scope.module_members.insert(prefix.to_string(), members);
    }
    if !m_alias_targets.is_empty() {
        scope
            .module_alias_targets
            .insert(prefix.to_string(), m_alias_targets);
    }
}

fn resolve_pending_aliases_linear(
    pending: BTreeMap<String, &Expr>,
    scope: &mut CallCheckScope,
) {
    let mut resolved_ok: BTreeSet<String> = BTreeSet::new();
    let mut resolved_bad: BTreeSet<String> = BTreeSet::new();

    for start in pending.keys() {
        if resolved_ok.contains(start) || resolved_bad.contains(start) {
            continue;
        }
        let mut path: Vec<String> = Vec::new();
        let mut visiting: BTreeSet<String> = BTreeSet::new();
        let mut cur = start.clone();
        let ok = loop {
            if resolved_ok.contains(&cur) {
                break true;
            }
            if resolved_bad.contains(&cur) || !visiting.insert(cur.clone()) {
                break false;
            }
            path.push(cur.clone());
            let Some(&expr) = pending.get(&cur) else {
                break false;
            };
            match expr {
                Expr::Ident(next) if pending.contains_key(next) => {
                    cur = next.clone();
                }
                other => break is_valid_scheme_alias_target_expr(other, scope),
            }
        };
        if ok {
            for node in path {
                scope.alias_targets.insert(node.clone());
                resolved_ok.insert(node);
            }
        } else {
            for node in path {
                resolved_bad.insert(node);
            }
        }
    }
}

pub(super) fn collect_direct_containers(
    items: &[Spanned<TopDecl>],
    scope: &mut CallCheckScope,
) {
    let mut pending_aliases: BTreeMap<String, &Expr> = BTreeMap::new();
    for item in items {
        match &item.node {
            TopDecl::Scheme { name, params, .. } => {
                let kind = if is_functor_scheme_params(params) {
                    ContainerKind::FunctorScheme { arity: params.len() }
                } else {
                    ContainerKind::Scheme
                };
                scope.containers.insert(name.clone(), kind);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                scope.non_alias_names.remove(name);
                scope.imported_bindings.remove(name);
                pending_aliases.remove(name);
            }
            TopDecl::Module { name, body, .. } => {
                scope.containers.insert(name.clone(), ContainerKind::Module);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                scope.non_alias_names.remove(name);
                scope.imported_bindings.remove(name);
                pending_aliases.remove(name);
                collect_module_tree(name, body, scope);
            }
            TopDecl::Sketch { name, .. } => {
                scope.containers.insert(name.clone(), ContainerKind::Sketch);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                scope.non_alias_names.remove(name);
                scope.imported_bindings.remove(name);
                pending_aliases.remove(name);
            }
            TopDecl::Algebra { name, .. } | TopDecl::SBox { name, .. } => {
                scope.containers.remove(name);
                scope.fn_names.remove(name);
                scope.non_alias_names.remove(name);
                scope.imported_bindings.remove(name);
                pending_aliases.remove(name);
                scope.alias_targets.insert(name.clone());
            }
            TopDecl::Fn { name, .. } => {
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.non_alias_names.remove(name);
                scope.imported_bindings.remove(name);
                pending_aliases.remove(name);
                scope.fn_names.insert(name.clone());
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                scope.non_alias_names.remove(name);
                scope.imported_bindings.remove(name);
                if !scope.in_scheme_body {
                    pending_aliases.insert(name.clone(), &value.node);
                }
            }
            TopDecl::Import(import_items) => {
                for imp in import_items {
                    if imp.path.first().map(String::as_str) == Some("std") {
                        continue;
                    }
                    let bound: Vec<&String> = if let Some(alias) = &imp.alias {
                        vec![alias]
                    } else if !imp.group.is_empty() {
                        imp.group.iter().collect()
                    } else if let Some(last) = imp.path.last() {
                        vec![last]
                    } else {
                        Vec::new()
                    };
                    for name in bound {
                        scope.containers.remove(name);
                        scope.alias_targets.remove(name);
                        scope.fn_names.remove(name);
                        scope.non_alias_names.remove(name);
                        pending_aliases.remove(name);
                        scope.imported_bindings.insert(name.clone());
                    }
                }
            }
            TopDecl::Const { name, .. }
            | TopDecl::SecParam { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. }
            | TopDecl::Reduction { name, .. }
            | TopDecl::Assumption { name, .. } => {
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                scope.imported_bindings.remove(name);
                pending_aliases.remove(name);
                scope.non_alias_names.insert(name.clone());
            }
            _ => {}
        }
    }
    if !scope.in_scheme_body && !pending_aliases.is_empty() {
        resolve_pending_aliases_linear(pending_aliases, scope);
    }
}
