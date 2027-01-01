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
    /// Direct child `scheme` and `module` members of modules visible in scope (e.g. `M.Shift`).
    pub(super) module_members: BTreeMap<String, BTreeMap<String, ContainerKind>>,
    /// Declared `algebra` and `sbox` names (and validated `scheme` aliases) visible in scope.
    pub(super) alias_targets: BTreeSet<String>,
    /// Direct child `algebra` and `sbox` members of modules visible in scope (e.g. `M.G`).
    pub(super) module_alias_targets: BTreeMap<String, BTreeSet<String>>,
    /// Declared `fn` names visible in the current scope (so local functions shadow stdlib names
    /// when validating `scheme Alias = ...` targets).
    pub(super) fn_names: BTreeSet<String>,
    /// True while checking declarations directly inside a `TopDecl::Scheme` body, where
    /// `TopDecl::SchemeAlias` represents derived members like `decrypt = encrypt^-1` or `n = 128`.
    pub(super) in_scheme_body: bool,
    /// True while checking protocol bodies, where `diff(l, r)` is a trace-equivalence
    /// bi-term annotation rather than the deprecated set-difference alias.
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
        if scope.fn_names.contains(name) {
            return false;
        }
        return crate::primitives::lookup_primitive_or_alias(name).is_some()
            || crate::primitives::lookup_primitive_meta(name).is_some();
    }
    if path.len() == 2 {
        let (mod_name, member) = (&path[0], &path[1]);
        if scope
            .module_members
            .get(mod_name)
            .is_some_and(|m| m.contains_key(member))
            || scope
                .module_alias_targets
                .get(mod_name)
                .is_some_and(|m| m.contains(member))
        {
            return true;
        }
    }
    let joined = path.join(".");
    crate::primitives::lookup_primitive_or_alias(&joined).is_some()
        || crate::primitives::lookup_primitive_meta(&joined).is_some()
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

pub(super) fn collect_direct_containers(
    items: &[Spanned<TopDecl>],
    scope: &mut CallCheckScope,
) {
    let mut pending_aliases: Vec<(&str, &Expr)> = Vec::new();
    for item in items {
        match &item.node {
            TopDecl::Scheme { name, params, .. } => {
                let kind = if is_functor_scheme_params(params) {
                    ContainerKind::FunctorScheme {
                        arity: params.len(),
                    }
                } else {
                    ContainerKind::Scheme
                };
                scope.containers.insert(name.clone(), kind);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
            }
            TopDecl::Module { name, body, .. } => {
                scope.containers.insert(name.clone(), ContainerKind::Module);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                let mut members = BTreeMap::new();
                let mut m_alias_targets = BTreeSet::new();
                for sub in body {
                    match &sub.node {
                        TopDecl::Scheme {
                            name: sname,
                            params: sparams,
                            ..
                        } => {
                            let kind = if is_functor_scheme_params(sparams) {
                                ContainerKind::FunctorScheme {
                                    arity: sparams.len(),
                                }
                            } else {
                                ContainerKind::Scheme
                            };
                            members.insert(sname.clone(), kind);
                        }
                        TopDecl::Module { name: mname, .. } => {
                            members.insert(mname.clone(), ContainerKind::Module);
                        }
                        TopDecl::Sketch { name: skname, .. } => {
                            members.insert(skname.clone(), ContainerKind::Sketch);
                        }
                        TopDecl::Algebra { name: aname, .. }
                        | TopDecl::SBox { name: aname, .. } => {
                            m_alias_targets.insert(aname.clone());
                        }
                        _ => {}
                    }
                }
                if !members.is_empty() {
                    scope.module_members.insert(name.clone(), members);
                }
                if !m_alias_targets.is_empty() {
                    scope
                        .module_alias_targets
                        .insert(name.clone(), m_alias_targets);
                }
            }
            TopDecl::Sketch { name, .. } => {
                scope.containers.insert(name.clone(), ContainerKind::Sketch);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
            }
            TopDecl::Algebra { name, .. } | TopDecl::SBox { name, .. } => {
                scope.containers.remove(name);
                scope.fn_names.remove(name);
                scope.alias_targets.insert(name.clone());
            }
            TopDecl::Fn { name, .. } => {
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.insert(name.clone());
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                if !scope.in_scheme_body {
                    pending_aliases.push((name.as_str(), &value.node));
                }
            }
            TopDecl::Const { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. } => {
                // Non-container declaration in this scope shadows an outer container of the same name.
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
            }
            _ => {}
        }
    }
    if !scope.in_scheme_body && !pending_aliases.is_empty() {
        loop {
            let mut progress = false;
            pending_aliases.retain(|(name, value)| {
                if is_valid_scheme_alias_target_expr(value, scope) {
                    scope.alias_targets.insert((*name).to_string());
                    progress = true;
                    false
                } else {
                    true
                }
            });
            if !progress {
                break;
            }
        }
    }
}

