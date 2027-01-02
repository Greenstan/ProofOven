use super::rewrite_stmts::rewrite_expr;
use proofoven_ir::names::{QualifiedName, display_from_any_internal};
use proofoven_syntax::{Param, Pattern, PlaceStep, Spanned, TopDecl, TypeArg, TypeExpr};
use std::collections::{BTreeMap, HashSet};

#[derive(Debug, Clone, Default)]
pub(super) struct NamespaceCtx {
    pub(super) module_path: Vec<String>,
    pub(super) scheme: Option<String>,
}

impl NamespaceCtx {
    pub(super) fn is_top_level(&self) -> bool {
        self.module_path.is_empty() && self.scheme.is_none()
    }

    pub(super) fn key_for(&self, member: &str) -> String {
        if self.is_top_level() {
            member.to_string()
        } else {
            QualifiedName::new(self.module_path.clone(), self.scheme.clone(), member)
                .internal_name()
        }
    }

    pub(super) fn enter_module(&self, name: &str) -> Self {
        let mut path = self.module_path.clone();
        if let Some(s) = &self.scheme {
            path.push(s.clone());
        }
        path.push(name.to_string());
        Self {
            module_path: path,
            scheme: None,
        }
    }

    pub(super) fn enter_scheme(&self, name: &str) -> Self {
        let mut path = self.module_path.clone();
        if let Some(s) = &self.scheme {
            path.push(s.clone());
        }
        Self {
            module_path: path,
            scheme: Some(name.to_string()),
        }
    }
}

pub(super) fn collect_namespace_siblings(
    ctx: &NamespaceCtx,
    params: &[Param],
    body: &[Spanned<TopDecl>],
    parent_siblings: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut siblings = parent_siblings.clone();
    for p in params {
        siblings.insert(p.name.clone(), ctx.key_for(&p.name));
    }
    for item in body {
        let member_name = match &item.node {
            TopDecl::Fn { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::SecParam { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Algebra { name, .. }
            | TopDecl::SchemeAlias { name, .. }
            | TopDecl::Module { name, .. }
            | TopDecl::Scheme { name, .. } => Some(name.as_str()),
            _ => None,
        };
        if let Some(name) = member_name {
            siblings.insert(name.to_string(), ctx.key_for(name));
        }
    }
    siblings
}

pub(super) fn format_type_expr(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let base = path
                .iter()
                .map(|seg| display_from_any_internal(seg))
                .collect::<Vec<_>>()
                .join(".");
            if args.is_empty() {
                base
            } else {
                format!("{base}(...)")
            }
        }
        TypeExpr::Bits(Some(_)) => "Bits(...)".to_string(),
        TypeExpr::Bits(None) => "Bits(*)".to_string(),
        TypeExpr::Word(_) => "Word(...)".to_string(),
        TypeExpr::Array { elem, len } => {
            let e = format_type_expr(elem);
            if len.is_some() {
                format!("{e}[...]")
            } else {
                format!("{e}[*]")
            }
        }
        TypeExpr::Tuple(xs) => {
            let inner: Vec<String> = xs.iter().map(format_type_expr).collect();
            format!("({})", inner.join(", "))
        }
        TypeExpr::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(format_type_expr).collect();
            format!("({}) -> {}", ps.join(", "), format_type_expr(ret))
        }
        TypeExpr::Circuit { input, output } => {
            format!("Circuit({} -> {})", format_type_expr(input), format_type_expr(output))
        }
        TypeExpr::Share { inner, .. } => format!("Share({})", format_type_expr(inner)),
    }
}

pub(super) fn rewrite_type_expr(ty: &mut TypeExpr, siblings: &BTreeMap<String, String>) {
    let empty = HashSet::new();
    match ty {
        TypeExpr::Named { path, args } => {
            if path.len() == 1 {
                if let Some(mangled) = siblings.get(&path[0]) {
                    path[0] = mangled.clone();
                } else if let Some(prefix) = path[0]
                    .strip_prefix("Z_")
                    .map(|s| ("Z_", s))
                    .or_else(|| path[0].strip_prefix("F_").map(|s| ("F_", s)))
                {
                    if let Some(mangled) = siblings.get(prefix.1) {
                        path[0] = format!("{}{}", prefix.0, mangled);
                    }
                }
            }
            for arg in args {
                rewrite_type_arg(arg, siblings);
            }
        }
        TypeExpr::Bits(Some(e)) => rewrite_expr(e, siblings, &empty),
        TypeExpr::Bits(None) => {}
        TypeExpr::Word(e) => rewrite_expr(e, siblings, &empty),
        TypeExpr::Array { elem, len } => {
            rewrite_type_expr(elem, siblings);
            if let Some(l) = len {
                rewrite_expr(l, siblings, &empty);
            }
        }
        TypeExpr::Tuple(xs) => {
            for x in xs {
                rewrite_type_expr(x, siblings);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                rewrite_type_expr(p, siblings);
            }
            rewrite_type_expr(ret, siblings);
        }
        TypeExpr::Circuit { input, output } => {
            rewrite_type_expr(input, siblings);
            rewrite_type_expr(output, siblings);
        }
        TypeExpr::Share { inner, threshold } => {
            rewrite_type_expr(inner, siblings);
            rewrite_expr(threshold, siblings, &empty);
        }
    }
}

fn rewrite_type_arg(arg: &mut TypeArg, siblings: &BTreeMap<String, String>) {
    let empty = HashSet::new();
    match arg {
        TypeArg::Type(t) => rewrite_type_expr(t, siblings),
        TypeArg::Expr(e) => rewrite_expr(e, siblings, &empty),
        TypeArg::Named { value, .. } => rewrite_type_arg(value, siblings),
        TypeArg::Star => {}
    }
}

pub(super) fn rewrite_param(
    param: &mut Param,
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    if let Some(ty) = param.ty.as_mut() {
        rewrite_type_expr(ty, siblings);
    }
    if let Some(def) = param.default.as_mut() {
        rewrite_expr(def, siblings, shadowed);
    }
    shadowed.insert(param.name.clone());
}

pub(super) fn rewrite_params(
    params: &mut [Param],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for p in params {
        rewrite_param(p, siblings, shadowed);
    }
}

pub(super) fn collect_pattern_bindings(pat: &Pattern, out: &mut HashSet<String>) {
    match pat {
        Pattern::Ident(n) => {
            if n != "_" {
                out.insert(n.clone());
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Wildcard
        | Pattern::Index { .. }
        | Pattern::Field { .. }
        | Pattern::Place { .. }
        | Pattern::Literal(_) => {}
    }
}

pub(super) fn rewrite_pattern_exprs(
    pat: &mut Pattern,
    siblings: &BTreeMap<String, String>,
    shadowed: &HashSet<String>,
) {
    match pat {
        Pattern::Index { base, index } => {
            if !shadowed.contains(base.as_str()) {
                if let Some(mangled) = siblings.get(base.as_str()) {
                    *base = mangled.clone();
                }
            }
            rewrite_expr(index, siblings, shadowed);
        }
        Pattern::Field { base, .. } => {
            if !shadowed.contains(base.as_str()) {
                if let Some(mangled) = siblings.get(base.as_str()) {
                    *base = mangled.clone();
                }
            }
        }
        Pattern::Place { root, steps } => {
            if !shadowed.contains(root.as_str()) {
                if let Some(mangled) = siblings.get(root.as_str()) {
                    *root = mangled.clone();
                }
            }
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    rewrite_expr(index, siblings, shadowed);
                }
            }
        }
        Pattern::Literal(e) => rewrite_expr(e, siblings, shadowed),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                rewrite_pattern_exprs(p, siblings, shadowed);
            }
        }
        Pattern::Ident(_) | Pattern::Wildcard => {}
    }
}
