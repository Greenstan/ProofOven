use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::attrs::{has_ct_attr, has_secret_attr};
use crate::diag::DiagnosticEnvelope;
use crate::lower::{callee_base_name_of_call, collect_pattern_idents};

use super::constant_time_branch::check_secret_branch_stmts;
use super::constant_time_check::expr_uses_secret;

pub(super) struct FnDeclRef<'a> {
    pub(super) attrs: &'a [Attr],
    pub(super) params: &'a [Param],
    pub(super) ret: &'a Option<TypeExpr>,
    pub(super) body: &'a [Spanned<Stmt>],
}

#[derive(Default, Clone)]
pub(super) struct FnSecretSummary {
    pub(super) always_returns_secret: bool,
    pub(super) propagates_params: BTreeSet<usize>,
}

#[derive(Clone, Default)]
pub(super) struct SecretState {
    pub(super) tainted: BTreeSet<String>,
    pub(super) declassified: BTreeSet<String>,
}

impl SecretState {
    pub(super) fn mark_secret(&mut self, name: String) {
        self.declassified.remove(&name);
        self.tainted.insert(name);
    }

    pub(super) fn mark_public(&mut self, name: &str) {
        self.tainted.remove(name);
        self.declassified.insert(name.to_string());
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

    pub(super) fn union_from(&mut self, other: SecretState) {
        for t in other.tainted {
            self.declassified.remove(&t);
            self.tainted.insert(t);
        }
    }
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
    is_secret_ident(&p.name) || p.ty.as_ref().is_some_and(is_secret_type)
}

fn is_secret_ident(name: &str) -> bool {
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

fn build_fn_secret_summaries(
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
) -> BTreeMap<String, FnSecretSummary> {
    let mut summaries: BTreeMap<String, FnSecretSummary> = BTreeMap::new();
    for (name, f) in fn_map {
        let mut s = FnSecretSummary::default();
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
            // 1. Check whether body returns secret even with no extra tainted arguments
            if !entry.always_returns_secret {
                let mut st = SecretState::default();
                for p in f.params {
                    if is_secret_param(p) {
                        st.mark_secret(p.name.clone());
                    }
                }
                if stmts_return_secret(f.body, &mut st, &prev) {
                    entry.always_returns_secret = true;
                    changed = true;
                }
            }
            // 2. Check parameter-to-return taint propagation for each parameter index
            for (idx, param) in f.params.iter().enumerate() {
                if entry.propagates_params.contains(&idx) {
                    continue;
                }
                let mut st = SecretState::default();
                for p in f.params {
                    if is_secret_param(p) {
                        st.mark_secret(p.name.clone());
                    }
                }
                st.mark_secret(param.name.clone());
                if stmts_return_secret(f.body, &mut st, &prev) {
                    entry.propagates_params.insert(idx);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    summaries
}

fn stmts_return_secret(
    stmts: &[Spanned<Stmt>],
    state: &mut SecretState,
    summaries: &BTreeMap<String, FnSecretSummary>,
) -> bool {
    let mut returns_secret = false;
    for (idx, item) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match &item.node {
            Stmt::Assign { pattern, ty, value } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_declassified = callee_base_name_of_call(&value.node) == Some("declassify")
                    && !ty.as_ref().is_some_and(is_secret_type);
                if is_declassified {
                    for b in &bound {
                        state.mark_public(b);
                    }
                } else if ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&value.node, state, summaries).is_some()
                {
                    for b in bound {
                        state.mark_secret(b);
                    }
                } else {
                    for b in &bound {
                        state.mark_public(b);
                    }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                if expr_uses_secret(&e.node, state, summaries).is_some() {
                    returns_secret = true;
                }
            }
            Stmt::Expr(e) if is_last => {
                if expr_uses_secret(&e.node, state, summaries).is_some() {
                    returns_secret = true;
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                let mut then_st = state.clone();
                if stmts_return_secret(then_branch, &mut then_st, summaries) {
                    returns_secret = true;
                }
                if let Some(eb) = else_branch {
                    let mut else_st = state.clone();
                    if stmts_return_secret(eb, &mut else_st, summaries) {
                        returns_secret = true;
                    }
                    state.union_from(then_st);
                    state.union_from(else_st);
                } else {
                    state.union_from(then_st);
                }
            }
            Stmt::While { body, .. } | Stmt::For { body, .. } | Stmt::Loop { body } => {
                if stmts_return_secret(body, state, summaries) {
                    returns_secret = true;
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    let mut arm_st = state.clone();
                    if stmts_return_secret(body, &mut arm_st, summaries) {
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

pub(super) fn check_constant_time_decls(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    let mut fn_map: BTreeMap<String, FnDeclRef<'_>> = BTreeMap::new();
    for decl in decls {
        if let TopDecl::Fn { attrs, name, params, ret, body, .. } = &decl.node {
            fn_map.insert(
                name.clone(),
                FnDeclRef {
                    attrs,
                    params,
                    ret,
                    body,
                },
            );
        }
    }
    let summaries = build_fn_secret_summaries(&fn_map);
    let mut checked_calls: BTreeSet<(String, Vec<bool>)> = BTreeSet::new();

    for decl in decls {
        match &decl.node {
            TopDecl::Fn { attrs, name, params, body, .. } if has_ct_attr(attrs) => {
                let mut state = SecretState::default();
                for p in params {
                    if is_secret_param(p) {
                        state.mark_secret(p.name.clone());
                    }
                }
                check_secret_branch_stmts(
                    name,
                    body,
                    &mut state,
                    &fn_map,
                    &summaries,
                    &mut checked_calls,
                    diags,
                );
            }
            TopDecl::SBox { attrs, name, param, body, .. }
                if has_ct_attr(attrs) && !body.is_empty() =>
            {
                let mut state = SecretState::default();
                if is_secret_param(param) {
                    state.mark_secret(param.name.clone());
                }
                check_secret_branch_stmts(
                    name,
                    body,
                    &mut state,
                    &fn_map,
                    &summaries,
                    &mut checked_calls,
                    diags,
                );
            }
            _ => {}
        }
    }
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

