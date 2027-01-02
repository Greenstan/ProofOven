use super::fixpoint::solve_fixpoint;
use super::types::{CallableRole, FunctionFlowSummary};
use proofoven_syntax::{Attr, Expr, SourceFile, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

const EMBEDDED_STDLIB_SOURCES: &[&str] = &[
    include_str!("../../../proofoven-eval/stdlib/hmac_sha256.oven"),
    include_str!("../../../proofoven-eval/stdlib/aes_modes.oven"),
    include_str!("../../../proofoven-eval/stdlib/shamir.oven"),
    include_str!("../../../proofoven-eval/stdlib/elgamal.oven"),
    include_str!("../../../proofoven-eval/stdlib/rabin_gm_paillier.oven"),
    include_str!("../../../proofoven-eval/stdlib/rsa_padding.oven"),
    include_str!("../../../proofoven-eval/stdlib/frontier_modes.oven"),
    include_str!("../../../proofoven-eval/stdlib/protocols.oven"),
    include_str!("../../../proofoven-eval/stdlib/frontier_advanced.oven"),
    include_str!("../../../proofoven-eval/stdlib/zk_and_helpers.oven"),
    include_str!("../../../proofoven-eval/stdlib/classical.oven"),
    include_str!("../../../proofoven-eval/stdlib/legacy_modes.oven"),
    include_str!("../../../proofoven-eval/stdlib/pq_tlp.oven"),
];

pub(super) fn embedded_stdlib_asts() -> &'static [SourceFile] {
    static ASTS: OnceLock<Vec<SourceFile>> = OnceLock::new();
    ASTS.get_or_init(|| {
        EMBEDDED_STDLIB_SOURCES
            .iter()
            .filter_map(|src| proofoven_syntax::parse(src).ok())
            .collect()
    })
}

pub(super) struct CallableDef<'a> {
    pub(super) qualified: String,
    pub(super) scope: Vec<String>,
    pub(super) params: Vec<String>,
    pub(super) body: &'a [Spanned<Stmt>],
    pub(super) role: CallableRole,
    pub(super) role_overrides: BTreeMap<String, Vec<String>>,
    pub(super) is_stdlib: bool,
}

fn strip_json_spans(val: &mut serde_json::Value) {
    match val {
        serde_json::Value::Object(map) => {
            map.remove("span");
            for v in map.values_mut() {
                strip_json_spans(v);
            }
        }
        serde_json::Value::Array(arr) => {
            for v in arr {
                strip_json_spans(v);
            }
        }
        _ => {}
    }
}

fn same_body_ignore_spans(a: &[Spanned<Stmt>], b: &[Spanned<Stmt>]) -> bool {
    if a == b {
        return true;
    }
    if a.len() != b.len() {
        return false;
    }
    let (Ok(mut va), Ok(mut vb)) = (serde_json::to_value(a), serde_json::to_value(b)) else {
        return false;
    };
    strip_json_spans(&mut va);
    strip_json_spans(&mut vb);
    va == vb
}

pub(super) fn same_callable(a: &CallableDef<'_>, b: &CallableDef<'_>) -> bool {
    a.qualified == b.qualified
        && a.scope == b.scope
        && a.params == b.params
        && a.role == b.role
        && a.role_overrides == b.role_overrides
        && same_body_ignore_spans(a.body, b.body)
}

fn parse_roles_attr(attrs: &[Attr]) -> BTreeMap<String, Vec<String>> {
    let mut map = BTreeMap::new();
    for attr in attrs {
        if attr.name != "roles" {
            continue;
        }
        for arg in &attr.args {
            let Some(key) = &arg.name else { continue };
            match &arg.value.node {
                Expr::Str(s) if !s.is_empty() => {
                    map.insert(key.clone(), vec![s.clone()]);
                }
                Expr::List(elems) => {
                    let vals: Vec<String> = elems
                        .iter()
                        .filter_map(|e| match &e.node {
                            Expr::Str(s) if !s.is_empty() => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    if !vals.is_empty() {
                        map.insert(key.clone(), vals);
                    }
                }
                _ => {}
            }
        }
    }
    map
}

fn has_inverse_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "inverse")
}

fn callable_role_for_fn(method_name: &str, attrs: &[Attr]) -> CallableRole {
    if has_inverse_attr(attrs) {
        return CallableRole::Decrypt;
    }
    match crate::schemes::canonical_method_role(method_name) {
        Some("encrypt") => CallableRole::Encrypt,
        Some("decrypt") => CallableRole::Decrypt,
        _ => CallableRole::Function,
    }
}

/// Cached summaries of the embedded self-hosted stdlib. Computed once per process;
/// user ASTs solve only their own callables on top of this fixed point unless they
/// shadow an embedded qualified name.
pub(super) fn embedded_stdlib_summaries() -> &'static BTreeMap<String, FunctionFlowSummary> {
    static SUMMARIES: OnceLock<BTreeMap<String, FunctionFlowSummary>> = OnceLock::new();
    SUMMARIES.get_or_init(|| {
        let mut by_name: BTreeMap<String, CallableDef<'_>> = BTreeMap::new();
        for embedded in embedded_stdlib_asts() {
            collect_decl_defs(&embedded.items, &[], true, &mut by_name);
        }
        let defs: Vec<CallableDef<'_>> = by_name.into_values().collect();
        let mut enum_variants = BTreeSet::new();
        for embedded in embedded_stdlib_asts() {
            collect_enum_variants(&embedded.items, &mut enum_variants);
        }
        solve_fixpoint(&defs, &BTreeMap::new(), &enum_variants)
    })
}

pub(super) fn collect_enum_variants(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Enum { variants, .. } => {
                for (vname, _) in variants {
                    out.insert(vname.clone());
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                collect_enum_variants(body, out);
            }
            TopDecl::Impl { body, .. } => {
                collect_enum_variants(body, out);
            }
            _ => {}
        }
    }
}

pub(super) fn collect_decl_defs<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    is_stdlib: bool,
    out: &mut BTreeMap<String, CallableDef<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn {
                attrs,
                name,
                params,
                body,
                ..
            } => {
                let qualified = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                let params_vec = params.iter().map(|p| p.name.clone()).collect();
                out.insert(
                    qualified.clone(),
                    CallableDef {
                        qualified,
                        scope: prefix.to_vec(),
                        params: params_vec,
                        body: body.as_slice(),
                        role: callable_role_for_fn(name, attrs),
                        role_overrides: parse_roles_attr(attrs),
                        is_stdlib,
                    },
                );
            }
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                collect_decl_defs(body, &child, is_stdlib, out);
            }
            TopDecl::Impl { path, body, .. } => {
                let mut child = prefix.to_vec();
                child.extend(path.iter().cloned());
                collect_decl_defs(body, &child, is_stdlib, out);
            }
            _ => {}
        }
    }
}
