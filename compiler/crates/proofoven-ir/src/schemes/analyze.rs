use proofoven_syntax::{Expr, Param, SourceFile, Spanned, Stmt, TopDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

use crate::flow::ProgramFlowAnalysis;
use crate::type_canon::TypeAliasTable;

use super::attrs::{attrs_have_allow_tag, source_has_unattached_allow_tag};
use super::probabilistic::compute_probabilistic_fn_closure;
use super::single::analyze_single_scheme;
use super::types::SchemeInfo;

// ===========================================================================
// 4. Standalone Entry Point: `analyze_all_schemes`
// ===========================================================================

/// Analyze every `scheme` declaration in `ast` (including nested schemes inside `module`s).
///
/// Pure function over `SourceFile`: requires no lowering and performs no I/O.
pub fn analyze_all_schemes(ast: &SourceFile) -> Vec<SchemeInfo> {
    if !contains_scheme_decl(&ast.items) {
        return Vec::new();
    }
    let prob_closure = compute_probabilistic_fn_closure(ast);
    let flow_analysis = ProgramFlowAnalysis::new(ast);
    let derive_ctx = crate::invert::context_from_source_file(ast);
    let file_allow_missing_inverse = source_has_unattached_allow_tag(&ast.source, "scheme_missing_inverse");
    let mut root_aliases = TypeAliasTable::new();
    collect_local_type_aliases(&ast.items, &mut root_aliases);
    let mut root_fns = BTreeMap::new();
    collect_local_fns(&ast.items, &[], &mut root_fns);

    let mut results = Vec::new();
    analyze_decls_recursive(
        &ast.items,
        &[],
        &root_aliases,
        &root_fns,
        &prob_closure,
        &flow_analysis,
        &derive_ctx,
        file_allow_missing_inverse,
        &mut results,
    );
    results
}

#[derive(Clone)]
pub(super) struct VisibleFn<'a> {
    pub(super) qualified_name: String,
    pub(super) params: &'a [Param],
    pub(super) ret: Option<&'a TypeExpr>,
    pub(super) body: &'a [Spanned<Stmt>],
}

fn collect_local_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    module_prefix: &[String],
    fns: &mut BTreeMap<String, VisibleFn<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn {
                name,
                params,
                ret,
                body,
                ..
            } => {
                let qualified_name = if module_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_prefix.join("."))
                };
                let entry = VisibleFn {
                    qualified_name: qualified_name.clone(),
                    params,
                    ret: ret.as_ref(),
                    body,
                };
                if module_prefix.is_empty() {
                    fns.insert(name.clone(), entry.clone());
                } else {
                    fns.entry(name.clone()).or_insert_with(|| entry.clone());
                }
                fns.insert(qualified_name, entry);
            }
            TopDecl::Module { name, body, .. } => {
                let mut child = module_prefix.to_vec();
                child.push(name.clone());
                collect_local_fns(body, &child, fns);
            }
            _ => {}
        }
    }
}

pub(super) fn expr_fn_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            let prefix = expr_fn_path(&base.node)?;
            Some(format!("{prefix}.{field}"))
        }
        _ => None,
    }
}

fn contains_scheme_decl(items: &[Spanned<TopDecl>]) -> bool {
    for item in items {
        match &item.node {
            TopDecl::Scheme { .. } => return true,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if contains_scheme_decl(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_local_type_aliases(items: &[Spanned<TopDecl>], aliases: &mut TypeAliasTable) {
    for item in items {
        if let TopDecl::TypeAlias {
            name,
            target: Some(target),
            ..
        } = &item.node
        {
            aliases.insert(name.clone(), target.clone());
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_decls_recursive<'a>(
    items: &'a [Spanned<TopDecl>],
    module_prefix: &[String],
    inherited_aliases: &TypeAliasTable,
    inherited_fns: &BTreeMap<String, VisibleFn<'a>>,
    prob_closure: &BTreeSet<String>,
    flow_analysis: &ProgramFlowAnalysis,
    derive_ctx: &crate::invert::DeriveContext,
    inherited_allow_missing_inverse: bool,
    out: &mut Vec<SchemeInfo>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module {
                attrs, name, body, ..
            } => {
                let mut child_prefix = module_prefix.to_vec();
                child_prefix.push(name.clone());
                let mut child_aliases = inherited_aliases.clone();
                collect_local_type_aliases(body, &mut child_aliases);
                let mut child_fns = inherited_fns.clone();
                collect_local_fns(body, &child_prefix, &mut child_fns);
                let child_allow = inherited_allow_missing_inverse
                    || attrs_have_allow_tag(attrs, "scheme_missing_inverse");
                analyze_decls_recursive(
                    body,
                    &child_prefix,
                    &child_aliases,
                    &child_fns,
                    prob_closure,
                    flow_analysis,
                    derive_ctx,
                    child_allow,
                    out,
                );
            }
            TopDecl::Scheme {
                attrs,
                name,
                kinds,
                bounds,
                body,
                ..
            } => {
                let qualified_name = if module_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_prefix.join("."))
                };
                let mut scheme_aliases = inherited_aliases.clone();
                collect_local_type_aliases(body, &mut scheme_aliases);
                let mut scheme_prefix = module_prefix.to_vec();
                scheme_prefix.push(name.clone());
                let mut scheme_fns = inherited_fns.clone();
                collect_local_fns(body, &scheme_prefix, &mut scheme_fns);
                let info = analyze_single_scheme(
                    name,
                    &qualified_name,
                    item.span,
                    attrs,
                    kinds,
                    bounds,
                    body,
                    &scheme_aliases,
                    &scheme_fns,
                    prob_closure,
                    flow_analysis,
                    derive_ctx,
                    inherited_allow_missing_inverse,
                );
                out.push(info);
            }
            _ => {}
        }
    }
}
