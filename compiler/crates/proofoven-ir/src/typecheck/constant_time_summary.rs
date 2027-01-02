use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::attrs::{has_ct_attr, has_secret_attr};
use crate::diag::DiagnosticEnvelope;
use crate::lower::collect_pattern_idents;

use super::constant_time_branch::check_secret_branch_stmts;
use super::constant_time_branch::expr_uses_secret;

pub(super) struct FnDeclRef<'a> {
    pub(super) attrs: &'a [Attr],
    pub(super) params: &'a [Param],
    pub(super) param_names: Vec<String>,
    pub(super) ret: &'a Option<TypeExpr>,
    pub(super) body: &'a [Spanned<Stmt>],
    pub(super) scope_prefix: Vec<String>,
}

#[derive(Default, Clone)]
pub(super) struct FnSecretSummary {
    pub(super) always_returns_secret: bool,
    pub(super) propagates_params: BTreeSet<usize>,
    pub(super) param_names: Vec<String>,
}

#[derive(Clone, Default)]
pub(super) struct SecretState<'a> {
    pub(super) tainted: BTreeSet<String>,
    pub(super) declassified: BTreeSet<String>,
    pub(super) local_lambdas: BTreeMap<String, Vec<(&'a [Param], &'a LambdaBody)>>,
    pub(super) fn_aliases: BTreeMap<String, Vec<String>>,
    pub(super) struct_fields: Rc<BTreeMap<String, Vec<String>>>,
}

fn literal_index_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Int(n) => Some(format!("[{n}]")),
        Expr::BigInt(s) => Some(format!("[{}]", s.trim())),
        Expr::Str(s) => Some(format!("[{s:?}]")),
        _ => None,
    }
}

fn strip_callable_prefix<'s>(key: &'s str, prefix: &str) -> Option<&'s str> {
    let rest = key.strip_prefix(prefix)?;
    (rest.is_empty() || rest.starts_with('.') || rest.starts_with('[')).then_some(rest)
}

pub(super) fn expr_callable_key(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            Some(format!("{}.{field}", expr_callable_key(&base.node)?))
        }
        Expr::Index { base, index } => Some(format!(
            "{}{}",
            expr_callable_key(&base.node)?,
            literal_index_key(&index.node)?
        )),
        _ => None,
    }
}

fn push_unique_lambda<'a>(
    dst: &mut Vec<(&'a [Param], &'a LambdaBody)>,
    lam: (&'a [Param], &'a LambdaBody),
) {
    let ptr = lam.1 as *const LambdaBody as usize;
    if !dst
        .iter()
        .any(|existing| existing.1 as *const LambdaBody as usize == ptr)
    {
        dst.push(lam);
    }
}

fn push_unique_alias(dst: &mut Vec<String>, alias: String) {
    if !dst.iter().any(|existing| existing == &alias) {
        dst.push(alias);
    }
}

impl<'a> SecretState<'a> {
    pub(super) fn mark_secret(&mut self, name: String) {
        self.declassified.remove(&name);
        self.tainted.insert(name);
    }

    pub(super) fn mark_public(&mut self, name: &str) {
        self.tainted.remove(name);
        self.declassified.insert(name.to_string());
    }

    pub(super) fn clear_callable_prefix(&mut self, prefix: &str) {
        self.local_lambdas
            .retain(|k, _| strip_callable_prefix(k, prefix).is_none());
        self.fn_aliases
            .retain(|k, _| strip_callable_prefix(k, prefix).is_none());
    }

    fn collect_callable_expr(
        &self,
        prefix: &str,
        expr: &'a Expr,
        caller_scope: &[String],
        summaries: &BTreeMap<String, FnSecretSummary>,
        out_lams: &mut BTreeMap<String, Vec<(&'a [Param], &'a LambdaBody)>>,
        out_aliases: &mut BTreeMap<String, Vec<String>>,
    ) {
        match expr {
            Expr::Lambda { params, body } => {
                push_unique_lambda(out_lams.entry(prefix.to_string()).or_default(), (params, body));
            }
            Expr::Tuple(elems) => {
                for (idx, elem) in elems.iter().enumerate() {
                    let sub = format!("{prefix}.{idx}");
                    self.collect_callable_expr(
                        &sub,
                        &elem.node,
                        caller_scope,
                        summaries,
                        out_lams,
                        out_aliases,
                    );
                }
            }
            Expr::List(elems) => {
                for (idx, elem) in elems.iter().enumerate() {
                    let sub = format!("{prefix}[{idx}]");
                    self.collect_callable_expr(
                        &sub,
                        &elem.node,
                        caller_scope,
                        summaries,
                        out_lams,
                        out_aliases,
                    );
                }
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    if let Some(ksuf) = literal_index_key(&k.node) {
                        let sub = format!("{prefix}{ksuf}");
                        self.collect_callable_expr(
                            &sub,
                            &v.node,
                            caller_scope,
                            summaries,
                            out_lams,
                            out_aliases,
                        );
                    }
                }
            }
            Expr::Call { callee, args, .. } => {
                let sfields =
                    resolve_qualified_key(&callee.node, caller_scope, &self.struct_fields)
                        .and_then(|k| self.struct_fields.get(&k));
                let is_known_fn = sfields.is_none()
                    && resolve_qualified_key(&callee.node, caller_scope, summaries).is_some();
                if sfields.is_some() || (!is_known_fn && args.iter().any(|a| a.name.is_some())) {
                    for (idx, arg) in args.iter().enumerate() {
                        let fname = arg
                            .name
                            .as_deref()
                            .or_else(|| sfields.and_then(|fs| fs.get(idx).map(String::as_str)));
                        if let Some(fname) = fname {
                            let sub = format!("{prefix}.{fname}");
                            self.collect_callable_expr(
                                &sub,
                                &arg.value.node,
                                caller_scope,
                                summaries,
                                out_lams,
                                out_aliases,
                            );
                        }
                    }
                }
            }
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                self.collect_callable_expr(
                    prefix,
                    &then_expr.node,
                    caller_scope,
                    summaries,
                    out_lams,
                    out_aliases,
                );
                self.collect_callable_expr(
                    prefix,
                    &else_expr.node,
                    caller_scope,
                    summaries,
                    out_lams,
                    out_aliases,
                );
            }
            _ => {
                if let Some(src_key) = expr_callable_key(expr) {
                    for (k, lams) in &self.local_lambdas {
                        if let Some(suf) = strip_callable_prefix(k, &src_key) {
                            let entry = out_lams.entry(format!("{prefix}{suf}")).or_default();
                            for lam in lams {
                                push_unique_lambda(entry, *lam);
                            }
                        }
                    }
                    for (k, aliases) in &self.fn_aliases {
                        if let Some(suf) = strip_callable_prefix(k, &src_key) {
                            let entry = out_aliases.entry(format!("{prefix}{suf}")).or_default();
                            for alias in aliases {
                                push_unique_alias(entry, alias.clone());
                            }
                        }
                    }
                }
                if let Some(qkey) = resolve_qualified_key(expr, caller_scope, summaries) {
                    push_unique_alias(out_aliases.entry(prefix.to_string()).or_default(), qkey);
                }
            }
        }
    }

    fn collect_callable_pattern(
        &self,
        pattern: &Pattern,
        expr: &'a Expr,
        caller_scope: &[String],
        summaries: &BTreeMap<String, FnSecretSummary>,
        clear_prefixes: &mut Vec<String>,
        out_lams: &mut BTreeMap<String, Vec<(&'a [Param], &'a LambdaBody)>>,
        out_aliases: &mut BTreeMap<String, Vec<String>>,
    ) {
        match (pattern, expr) {
            (Pattern::Ident(name), value) if name != "_" => {
                clear_prefixes.push(name.clone());
                self.collect_callable_expr(
                    name,
                    value,
                    caller_scope,
                    summaries,
                    out_lams,
                    out_aliases,
                );
            }
            (Pattern::Tuple(ps), Expr::Tuple(vs)) => {
                for (p, v) in ps.iter().zip(vs.iter()) {
                    self.collect_callable_pattern(
                        p,
                        &v.node,
                        caller_scope,
                        summaries,
                        clear_prefixes,
                        out_lams,
                        out_aliases,
                    );
                }
                for p in ps.iter().skip(vs.len()) {
                    collect_pattern_idents(p, clear_prefixes);
                }
            }
            (pat, _) => {
                collect_pattern_idents(pat, clear_prefixes);
            }
        }
    }

    pub(super) fn record_callable_pattern_binding(
        &mut self,
        pattern: &Pattern,
        value: &'a Expr,
        caller_scope: &[String],
        summaries: &BTreeMap<String, FnSecretSummary>,
    ) {
        let mut clear_prefixes = Vec::new();
        let mut new_lams = BTreeMap::new();
        let mut new_aliases = BTreeMap::new();
        self.collect_callable_pattern(
            pattern,
            value,
            caller_scope,
            summaries,
            &mut clear_prefixes,
            &mut new_lams,
            &mut new_aliases,
        );
        for prefix in clear_prefixes {
            self.clear_callable_prefix(&prefix);
        }
        for (k, v) in new_lams {
            self.local_lambdas.insert(k, v);
        }
        for (k, v) in new_aliases {
            self.fn_aliases.insert(k, v);
        }
    }

    pub(super) fn is_ident_secret(&self, name: &str) -> bool {
        if self.tainted.contains(name) {
            return true;
        }
        if self.declassified.contains(name) {
            return false;
        }
        is_secret_ident(name)
    }

    pub(super) fn union_from(&mut self, other: SecretState<'a>) {
        for t in other.tainted {
            self.declassified.remove(&t);
            self.tainted.insert(t);
        }
        for (name, lams) in other.local_lambdas {
            let entry = self.local_lambdas.entry(name).or_default();
            for lam in lams {
                push_unique_lambda(entry, lam);
            }
        }
        for (name, aliases) in other.fn_aliases {
            let entry = self.fn_aliases.entry(name).or_default();
            for alias in aliases {
                push_unique_alias(entry, alias);
            }
        }
    }
}

pub(super) fn is_trusted_declassify_call<'a, V>(
    expr: &Expr,
    caller_scope: &[String],
    user_fns: &BTreeMap<String, V>,
    state: &SecretState<'a>,
) -> bool {
    matches!(expr, Expr::Ident(n) if n == "declassify")
        && !state.local_lambdas.contains_key("declassify")
        && !state.fn_aliases.contains_key("declassify")
        && resolve_qualified_key(expr, caller_scope, user_fns).is_none()
}

pub(super) fn is_trusted_declassify_value<'a, V>(
    expr: &Expr,
    caller_scope: &[String],
    user_fns: &BTreeMap<String, V>,
    state: &SecretState<'a>,
) -> bool {
    matches!(
        expr,
        Expr::Call { callee, .. }
            if is_trusted_declassify_call(&callee.node, caller_scope, user_fns, state)
    )
}

pub(super) fn resolve_call_arg_param_indices(
    args: &[CallArg],
    param_names: &[String],
) -> Vec<Option<usize>> {
    let mut pos = 0usize;
    args.iter()
        .map(|a| {
            if let Some(name) = &a.name {
                param_names.iter().position(|p| p == name)
            } else {
                let idx = pos;
                pos += 1;
                (idx < param_names.len()).then_some(idx)
            }
        })
        .collect()
}

pub(super) fn expr_dotted_segments(expr: &Expr) -> Option<Vec<&str>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.as_str()]),
        Expr::Field { base, field } => {
            let mut segs = expr_dotted_segments(&base.node)?;
            segs.push(field.as_str());
            Some(segs)
        }
        _ => None,
    }
}

pub(super) fn resolve_qualified_key<V>(
    callee: &Expr,
    caller_scope: &[String],
    map: &BTreeMap<String, V>,
) -> Option<String> {
    let segs = expr_dotted_segments(callee)?;
    let tail = segs.join(".");
    for len in (0..=caller_scope.len()).rev() {
        let candidate = if len == 0 {
            tail.clone()
        } else {
            format!("{}.{tail}", caller_scope[..len].join("."))
        };
        if map.contains_key(&candidate) {
            return Some(candidate);
        }
    }
    None
}

fn collect_nested_decl_ptrs(decls: &[Spanned<TopDecl>], nested: &mut BTreeSet<usize>) {
    for d in decls {
        let children: &[Spanned<TopDecl>] = match &d.node {
            TopDecl::Module { body, .. } | TopDecl::Algebra { body, .. } | TopDecl::Scheme { body, .. } => body,
            TopDecl::Assumption { games, .. } => games,
            _ => continue,
        };
        for child in children {
            nested.insert(&child.node as *const TopDecl as usize);
        }
        collect_nested_decl_ptrs(children, nested);
    }
}

pub(super) fn root_decls<'a>(decls: &[&'a Spanned<TopDecl>]) -> Vec<&'a Spanned<TopDecl>> {
    let mut nested = BTreeSet::new();
    for d in decls {
        let children: &[Spanned<TopDecl>] = match &d.node {
            TopDecl::Module { body, .. } | TopDecl::Algebra { body, .. } | TopDecl::Scheme { body, .. } => body,
            TopDecl::Assumption { games, .. } => games,
            _ => continue,
        };
        for child in children {
            nested.insert(&child.node as *const TopDecl as usize);
        }
        collect_nested_decl_ptrs(children, &mut nested);
    }
    decls.iter().copied().filter(|d| !nested.contains(&(&d.node as *const TopDecl as usize))).collect()
}

pub(super) fn is_secret_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.last().map(|s| s.as_str()).unwrap_or("");
            if head == "Secret" || head.starts_with("Secret<") {
                return true;
            }
            args.iter().any(type_arg_is_secret)
        }
        TypeExpr::Array { elem, .. } => is_secret_type(elem),
        TypeExpr::Tuple(xs) => xs.iter().any(is_secret_type),
        TypeExpr::Share { .. } => true,
        _ => false,
    }
}

fn type_arg_is_secret(arg: &TypeArg) -> bool {
    match arg {
        TypeArg::Type(t) => is_secret_type(t),
        TypeArg::Named { value, .. } => type_arg_is_secret(value),
        TypeArg::Expr(_) | TypeArg::Star => false,
    }
}

pub(super) fn is_secret_param(p: &Param) -> bool {
    has_secret_attr(&p.attrs)
        || is_secret_ident(&p.name)
        || p.ty.as_ref().is_some_and(is_secret_type)
}

pub(super) fn is_secret_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    if matches!(
        low.as_str(),
        "pk" | "vk" | "pubkey" | "public_key" | "key_len" | "key_size"
    ) {
        return false;
    }
    if matches!(low.as_str(), "secret" | "sk" | "key") {
        return true;
    }
    low.split('_')
        .any(|tok| matches!(tok, "secret" | "sk" | "key"))
        && !low.contains("pub")
        && !low.ends_with("_len")
        && !low.ends_with("_size")
}

fn build_fn_secret_summaries<'a>(
    fn_map: &BTreeMap<String, FnDeclRef<'a>>,
    struct_fields: &Rc<BTreeMap<String, Vec<String>>>,
) -> BTreeMap<String, FnSecretSummary> {
    let mut summaries: BTreeMap<String, FnSecretSummary> = BTreeMap::new();
    for (name, f) in fn_map {
        let mut s = FnSecretSummary {
            param_names: f.param_names.clone(),
            ..Default::default()
        };
        if has_secret_attr(f.attrs) || f.ret.as_ref().is_some_and(is_secret_type) {
            s.always_returns_secret = true;
        }
        summaries.insert(name.clone(), s);
    }

    // Fixed-point propagation across interprocedural calls (converges quickly for DAGs/cycles).
    for _ in 0..8 {
        let mut changed = false;
        let prev = summaries.clone();
        for (name, f) in fn_map {
            let Some(entry) = summaries.get_mut(name) else {
                continue;
            };
            if !entry.always_returns_secret {
                let mut st = SecretState {
                    struct_fields: Rc::clone(struct_fields),
                    ..Default::default()
                };
                for p in f.params { if is_secret_param(p) { st.mark_secret(p.name.clone()); } }
                if stmts_return_secret(f.body, &f.scope_prefix, &mut st, &prev) {
                    entry.always_returns_secret = true; changed = true;
                }
            }
            for (idx, param) in f.params.iter().enumerate() {
                if entry.propagates_params.contains(&idx) { continue; }
                let mut st = SecretState {
                    struct_fields: Rc::clone(struct_fields),
                    ..Default::default()
                };
                for p in f.params { if is_secret_param(p) { st.mark_secret(p.name.clone()); } }
                st.mark_secret(param.name.clone());
                if stmts_return_secret(f.body, &f.scope_prefix, &mut st, &prev) {
                    entry.propagates_params.insert(idx); changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    summaries
}

pub(super) fn stmts_return_secret<'a>(
    stmts: &'a [Spanned<Stmt>],
    caller_scope: &[String],
    state: &mut SecretState<'a>,
    summaries: &BTreeMap<String, FnSecretSummary>,
) -> bool {
    let mut returns_secret = false;
    for (idx, item) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match &item.node {
            Stmt::Assign { pattern, ty, value } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_declassified =
                    is_trusted_declassify_value(&value.node, caller_scope, summaries, state)
                        && !ty.as_ref().is_some_and(is_secret_type);
                if is_declassified {
                    for b in &bound {
                        state.mark_public(b);
                    }
                } else if ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&value.node, caller_scope, state, summaries).is_some()
                {
                    for b in &bound {
                        state.mark_secret(b.clone());
                    }
                } else {
                    for b in &bound {
                        state.mark_public(b);
                    }
                }
                state.record_callable_pattern_binding(pattern, &value.node, caller_scope, summaries);
            }
            Stmt::Recv { pattern, ty, source, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let src_secret = ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&source.node, caller_scope, state, summaries).is_some();
                for b in bound {
                    state.clear_callable_prefix(&b);
                    if src_secret {
                        state.mark_secret(b);
                    } else if !is_secret_ident(&b) {
                        state.mark_public(&b);
                    }
                }
            }
            Stmt::Sample { pattern, ty, dist } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let src_secret = ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&dist.node, caller_scope, state, summaries).is_some();
                for b in bound {
                    state.clear_callable_prefix(&b);
                    if src_secret {
                        state.mark_secret(b);
                    }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                if expr_uses_secret(&e.node, caller_scope, state, summaries).is_some() {
                    returns_secret = true;
                }
            }
            Stmt::Expr(e) if is_last => {
                if expr_uses_secret(&e.node, caller_scope, state, summaries).is_some() {
                    returns_secret = true;
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                let mut then_st = state.clone();
                if stmts_return_secret(then_branch, caller_scope, &mut then_st, summaries) {
                    returns_secret = true;
                }
                if let Some(eb) = else_branch {
                    let mut else_st = state.clone();
                    if stmts_return_secret(eb, caller_scope, &mut else_st, summaries) {
                        returns_secret = true;
                    }
                    state.union_from(then_st);
                    state.union_from(else_st);
                } else {
                    state.union_from(then_st);
                }
            }
            Stmt::While { body, .. } | Stmt::For { body, .. } | Stmt::Loop { body } => {
                if stmts_return_secret(body, caller_scope, state, summaries) {
                    returns_secret = true;
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    let mut arm_st = state.clone();
                    if stmts_return_secret(body, caller_scope, &mut arm_st, summaries) {
                        returns_secret = true;
                    }
                    state.union_from(arm_st);
                }
            }
            _ => {}
        }
    }
    returns_secret
}

fn collect_scoped_ct_fns<'a>(
    items: &[&'a Spanned<TopDecl>],
    scope: &mut Vec<String>,
    fn_map: &mut BTreeMap<String, FnDeclRef<'a>>,
    struct_fields: &mut BTreeMap<String, Vec<String>>,
) {
    for decl in items {
        match &decl.node {
            TopDecl::Fn { attrs, name, params, ret, body, .. } => {
                let qname = if scope.is_empty() { name.clone() } else { format!("{}.{name}", scope.join(".")) };
                fn_map.insert(qname, FnDeclRef {
                    attrs, params,
                    param_names: params.iter().map(|p| p.name.clone()).collect(),
                    ret, body, scope_prefix: scope.clone(),
                });
            }
            TopDecl::Struct { name, fields, .. } => {
                let qname = if scope.is_empty() { name.clone() } else { format!("{}.{name}", scope.join(".")) };
                struct_fields.insert(qname, fields.iter().map(|(fname, _)| fname.clone()).collect());
            }
            TopDecl::Module { name, body, .. } | TopDecl::Algebra { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                scope.push(name.clone());
                let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                collect_scoped_ct_fns(&refs, scope, fn_map, struct_fields);
                scope.pop();
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_ct_in_scope<'a>(
    items: &[&'a Spanned<TopDecl>],
    scope: &mut Vec<String>,
    fn_map: &BTreeMap<String, FnDeclRef<'a>>,
    struct_fields: &Rc<BTreeMap<String, Vec<String>>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    checked_lambdas: &mut BTreeSet<(usize, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in items {
        match &decl.node {
            TopDecl::Fn { attrs, name, params, body, .. } if has_ct_attr(attrs) => {
                let mut state = SecretState {
                    struct_fields: Rc::clone(struct_fields),
                    ..Default::default()
                };
                for p in params { if is_secret_param(p) { state.mark_secret(p.name.clone()); } }
                check_secret_branch_stmts(name, scope, body, &mut state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            TopDecl::SBox { attrs, name, param, body, .. } if has_ct_attr(attrs) && !body.is_empty() => {
                let mut state = SecretState {
                    struct_fields: Rc::clone(struct_fields),
                    ..Default::default()
                };
                if is_secret_param(param) { state.mark_secret(param.name.clone()); }
                check_secret_branch_stmts(name, scope, body, &mut state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            TopDecl::Module { name, body, .. } | TopDecl::Algebra { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                scope.push(name.clone());
                let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                check_ct_in_scope(&refs, scope, fn_map, struct_fields, summaries, checked_calls, checked_lambdas, diags);
                scope.pop();
            }
            _ => {}
        }
    }
}

pub(super) fn check_constant_time_decls(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    let roots = root_decls(decls);
    let mut fn_map: BTreeMap<String, FnDeclRef<'_>> = BTreeMap::new();
    let mut struct_fields_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut scope = Vec::new();
    collect_scoped_ct_fns(&roots, &mut scope, &mut fn_map, &mut struct_fields_map);
    let struct_fields = Rc::new(struct_fields_map);
    let summaries = build_fn_secret_summaries(&fn_map, &struct_fields);
    let mut checked_calls: BTreeSet<(String, Vec<bool>)> = BTreeSet::new();
    let mut checked_lambdas: BTreeSet<(usize, Vec<bool>)> = BTreeSet::new();
    check_ct_in_scope(&roots, &mut scope, &fn_map, &struct_fields, &summaries, &mut checked_calls, &mut checked_lambdas, diags);
}

pub(super) fn is_lattice_vartime_method(name: &str) -> bool {
    matches!(
        name,
        "lll"
            | "lll_with_transform"
            | "bkz"
            | "bkz_with_transform"
            | "svp"
            | "cvp_exact"
            | "hnf"
    )
}

