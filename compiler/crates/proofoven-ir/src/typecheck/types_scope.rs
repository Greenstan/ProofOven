use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::type_canon::{CanonType, FnSig, TypeAliasTable, canonicalize_type};

use super::names_scope::collect_handler_arg_bindings;
use super::types_expr::{
    check_and_infer_expr, collect_lambda_call_passthroughs, infer_fn_pt_val,
};
use super::types_proto_stmt::{check_proto_types, check_expr_against_expected};
use super::types_stmt::{check_stmt_types, check_stmts_types};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct PassthroughVal {
    pub(super) direct: BTreeSet<usize>,
    pub(super) tuple: Vec<BTreeSet<usize>>,
}

impl PassthroughVal {
    pub(super) fn is_empty(&self) -> bool {
        self.direct.is_empty() && self.tuple.iter().all(BTreeSet::is_empty)
    }
    pub(super) fn merge_from(&mut self, other: &PassthroughVal) -> bool {
        let mut changed = false;
        for &p in &other.direct { changed |= self.direct.insert(p); }
        if self.tuple.len() < other.tuple.len() {
            self.tuple.resize_with(other.tuple.len(), BTreeSet::new);
            changed = true;
        }
        for (dst, src) in self.tuple.iter_mut().zip(other.tuple.iter()) {
            for &p in src { changed |= dst.insert(p); }
        }
        changed
    }
    pub(super) fn project(&self, idx: usize) -> PassthroughVal {
        PassthroughVal { direct: self.tuple.get(idx).cloned().unwrap_or_default(), tuple: Vec::new() }
    }
    pub(super) fn direct_vec(&self) -> Vec<usize> { self.direct.iter().copied().collect() }
    pub(super) fn tuple_vec(&self) -> Vec<Vec<usize>> { self.tuple.iter().map(|s| s.iter().copied().collect()).collect() }
}

struct PtFnDef<'a> {
    mod_prefix: Option<String>,
    name: String,
    params: &'a [Param],
    body: &'a [Spanned<Stmt>],
}

fn compute_scope_passthrough_fixpoint(defs: &[PtFnDef<'_>], sigs: &BTreeMap<String, FnSig>, meta: &mut TypeMeta) {
    for _ in 0..16 {
        let mut changed = false;
        for def in defs {
            let pt = infer_fn_pt_val(def.params, def.body, def.mod_prefix.as_deref(), sigs, meta);
            let (direct, tuple) = (pt.direct_vec(), pt.tuple_vec());
            let has_tuple = tuple.iter().any(|s| !s.is_empty());
            let (d_map, t_map) = match &def.mod_prefix {
                Some(mp) => (
                    meta.module_fn_passthrough.entry(mp.clone()).or_default(),
                    meta.module_fn_tuple_passthrough.entry(mp.clone()).or_default(),
                ),
                None => (&mut meta.fn_passthrough, &mut meta.fn_tuple_passthrough),
            };
            if !direct.is_empty() && d_map.get(&def.name) != Some(&direct) {
                d_map.insert(def.name.clone(), direct);
                changed = true;
            }
            if has_tuple && t_map.get(&def.name) != Some(&tuple) {
                t_map.insert(def.name.clone(), tuple);
                changed = true;
            }
        }
        if !changed { break; }
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct TypeMeta {
    pub(super) structs: BTreeMap<String, Vec<(String, CanonType)>>,
    pub(super) enums: BTreeMap<String, BTreeSet<String>>,
    pub(super) module_fns: BTreeMap<String, BTreeMap<String, FnSig>>,
    pub(super) module_fn_passthrough: BTreeMap<String, BTreeMap<String, Vec<usize>>>,
    pub(super) module_fn_tuple_passthrough: BTreeMap<String, BTreeMap<String, Vec<Vec<usize>>>>,
    pub(super) module_members: BTreeMap<String, BTreeSet<String>>,
    pub(super) fn_passthrough: BTreeMap<String, Vec<usize>>,
    pub(super) fn_tuple_passthrough: BTreeMap<String, Vec<Vec<usize>>>,
    pub(super) lambda_call_pt: BTreeMap<(usize, usize), (Vec<String>, PassthroughVal)>,
}

fn collect_module_meta<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &str,
    outer_aliases: &TypeAliasTable,
    meta: &mut TypeMeta,
    mod_fn_defs: &mut Vec<PtFnDef<'a>>,
) {
    let aliases = outer_aliases.clone_with_items(items);
    for item in items {
        if let TopDecl::Module { name, body, .. }
        | TopDecl::Scheme { name, body, .. } = &item.node
        {
            let full = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}.{name}")
            };
            let child_aliases = aliases.clone_with_items(body);
            let mut fns = BTreeMap::new();
            let mut members = BTreeSet::new();
            for sub in body {
                match &sub.node {
                    TopDecl::Fn {
                        name: fname,
                        params,
                        ret,
                        body: fbody,
                        ..
                    } => {
                        let sig = FnSig::from_ast(params, ret.as_ref(), &child_aliases);
                        if matches!(sig.ret, CanonType::Any) {
                            mod_fn_defs.push(PtFnDef {
                                mod_prefix: Some(full.clone()),
                                name: fname.clone(),
                                params,
                                body: fbody,
                            });
                        }
                        fns.insert(fname.clone(), sig);
                        members.insert(fname.clone());
                    }
                    TopDecl::Enum {
                        name: ename,
                        variants,
                        ..
                    } => {
                        let vnames: BTreeSet<String> =
                            variants.iter().map(|(v, _)| v.clone()).collect();
                        meta.enums.insert(format!("{full}.{ename}"), vnames);
                        members.insert(ename.clone());
                    }
                    TopDecl::Const { name: n, .. }
                    | TopDecl::SecParam { name: n, .. }
                    | TopDecl::TypeAlias { name: n, .. }
                    | TopDecl::Struct { name: n, .. }
                    | TopDecl::Module { name: n, .. }
                    | TopDecl::Scheme { name: n, .. }
                    | TopDecl::SchemeAlias { name: n, .. }
                    | TopDecl::Algebra { name: n, .. }
                    | TopDecl::SBox { name: n, .. }
                    | TopDecl::Sketch { name: n, .. }
                    | TopDecl::Protocol { name: n, .. }
                    | TopDecl::Functionality { name: n, .. }
                    | TopDecl::Game { name: n, .. }
                    | TopDecl::Oracle { name: n, .. }
                    | TopDecl::Stub { name: n, .. }
                    | TopDecl::Reduction { name: n, .. }
                    | TopDecl::Simulator { name: n, .. }
                    | TopDecl::Theorem { name: n, .. }
                    | TopDecl::Lemma { name: n, .. } => {
                        members.insert(n.clone());
                    }
                    TopDecl::Import(imps) => {
                        for imp in imps {
                            if let Some(a) = &imp.alias {
                                members.insert(a.clone());
                            } else if !imp.group.is_empty() {
                                for g in &imp.group {
                                    members.insert(g.clone());
                                }
                            } else if let Some(last) = imp.path.last() {
                                members.insert(last.clone());
                            }
                        }
                    }
                    _ => {}
                }
            }
            meta.module_fns.insert(full.clone(), fns);
            meta.module_fn_passthrough.insert(full.clone(), BTreeMap::new());
            meta.module_fn_tuple_passthrough.insert(full.clone(), BTreeMap::new());
            meta.module_members.insert(full.clone(), members);
            collect_module_meta(body, &full, &child_aliases, meta, mod_fn_defs);
        }
    }
}

pub(super) fn check_types_in_scope(
    items: &[Spanned<TopDecl>],
    outer_aliases: &TypeAliasTable,
    outer_sigs: &BTreeMap<String, FnSig>,
    outer_env: &BTreeMap<String, CanonType>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let base_meta = TypeMeta::default();
    check_types_in_scope_with_meta(items, outer_aliases, outer_sigs, outer_env, &base_meta, diags);
}

fn check_types_in_scope_with_meta(
    items: &[Spanned<TopDecl>],
    outer_aliases: &TypeAliasTable,
    outer_sigs: &BTreeMap<String, FnSig>,
    outer_env: &BTreeMap<String, CanonType>,
    outer_meta: &TypeMeta,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // R5-SYN-02: extend a cloned child `TypeAliasTable` for this scope only.
    let aliases = outer_aliases.clone_with_items(items);

    let mut meta = outer_meta.clone();
    meta.lambda_call_pt.clear();
    for item in items {
        match &item.node {
            TopDecl::Struct { name, fields, .. } => {
                let f_canon = fields
                    .iter()
                    .map(|(fname, fty)| (fname.clone(), canonicalize_type(fty, &aliases)))
                    .collect();
                meta.structs.insert(name.clone(), f_canon);
            }
            TopDecl::Enum { name, variants, .. } => {
                let vnames: BTreeSet<String> =
                    variants.iter().map(|(v, _)| v.clone()).collect();
                meta.enums.insert(name.clone(), vnames);
            }
            _ => {}
        }
    }
    let mut pt_fn_defs = Vec::new();
    collect_module_meta(items, "", &aliases, &mut meta, &mut pt_fn_defs);

    // Merge local `TopDecl::Fn` signatures and fixpoint passthrough metadata into scope.
    let mut sigs = outer_sigs.clone();
    for item in items {
        if let TopDecl::Fn {
            name,
            params,
            ret,
            body,
            ..
        } = &item.node
        {
            let sig = FnSig::from_ast(params, ret.as_ref(), &aliases);
            meta.fn_passthrough.remove(name);
            meta.fn_tuple_passthrough.remove(name);
            if matches!(sig.ret, CanonType::Any) {
                pt_fn_defs.push(PtFnDef {
                    mod_prefix: None,
                    name: name.clone(),
                    params,
                    body,
                });
            }
            sigs.insert(name.clone(), sig);
        }
    }
    compute_scope_passthrough_fixpoint(&pt_fn_defs, &sigs, &mut meta);

    // Seed scope value environment with `SecParam` and `Const` declarations.
    let mut scope_env = outer_env.clone();
    for item in items {
        match &item.node {
            TopDecl::SecParam { name, .. } => {
                scope_env.insert(name.clone(), CanonType::Nat);
            }
            TopDecl::Const { name, ty, .. } => {
                if let Some(ty_expr) = ty {
                    scope_env.insert(name.clone(), canonicalize_type(ty_expr, &aliases));
                }
            }
            _ => {}
        }
    }

    // Check declarations in this scope.
    for item in items {
        match &item.node {
            TopDecl::SecParam {
                name,
                default: Some(value),
            } => {
                let actual = check_and_infer_expr(
                    &value.node,
                    value.span,
                    &scope_env,
                    &aliases,
                    &sigs,
                    &meta,
                    diags,
                );
                check_expr_against_expected(
                    &value.node,
                    value.span,
                    &actual,
                    &CanonType::Nat,
                    &format!("secparam '{name}'"),
                    &scope_env,
                    &aliases,
                    &sigs,
                    &meta,
                    diags,
                );
            }
            TopDecl::Const { name, ty, value } => {
                let actual = check_and_infer_expr(
                    &value.node,
                    value.span,
                    &scope_env,
                    &aliases,
                    &sigs,
                    &meta,
                    diags,
                );
                if let Some(ty_expr) = ty {
                    let expected = canonicalize_type(ty_expr, &aliases);
                    check_expr_against_expected(
                        &value.node,
                        value.span,
                        &actual,
                        &expected,
                        &format!("const '{name}'"),
                        &scope_env,
                        &aliases,
                        &sigs,
                        &meta,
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
                        .map(|t| canonicalize_type(t, &aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &fn_env, &aliases, &sigs, &meta, diags,
                        );
                        if p.ty.is_some() {
                            check_expr_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}' of fn '{name}'", p.name),
                                &fn_env,
                                &aliases,
                                &sigs,
                                &meta,
                                diags,
                            );
                        }
                    }
                    fn_env.insert(p.name.clone(), p_ty);
                }
                let ret_canon = ret.as_ref().map(|r| canonicalize_type(r, &aliases));
                collect_lambda_call_passthroughs(body, &sigs, &mut meta);
                check_stmts_types(
                    body,
                    &mut fn_env,
                    &aliases,
                    &sigs,
                    &meta,
                    ret_canon.as_ref(),
                    Some(name.as_str()),
                    true,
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
                        .map(|t| canonicalize_type(t, &aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &zk_env, &aliases, &sigs, &meta, diags,
                        );
                        if p.ty.is_some() {
                            check_expr_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}' of zk_tx '{name}'", p.name),
                                &zk_env,
                                &aliases,
                                &sigs,
                                &meta,
                                diags,
                            );
                        }
                    }
                    zk_env.insert(p.name.clone(), p_ty);
                }
                for (sname, e) in state {
                    let ty = check_and_infer_expr(
                        &e.node, e.span, &zk_env, &aliases, &sigs, &meta, diags,
                    );
                    zk_env.insert(sname.clone(), ty);
                }
                for req in requires {
                    if let Stmt::Expr(expr) = &req.node {
                        let actual = check_and_infer_expr(
                            &expr.node, expr.span, &zk_env, &aliases, &sigs, &meta, diags,
                        );
                        check_expr_against_expected(
                            &expr.node,
                            expr.span,
                            &actual,
                            &CanonType::Bool,
                            &format!("zk_tx '{name}' require predicate"),
                            &zk_env,
                            &aliases,
                            &sigs,
                            &meta,
                            diags,
                        );
                    }
                }
            }
            TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Stub { body, .. }
            | TopDecl::Assumption { body, .. }
            | TopDecl::Detector { body, .. }
            | TopDecl::AttackModel { body, .. } => {
                let mut test_env = scope_env.clone();
                collect_lambda_call_passthroughs(body, &sigs, &mut meta);
                check_stmts_types(
                    body, &mut test_env, &aliases, &sigs, &meta, None, None, false, diags,
                );
            }
            TopDecl::Scenario { steps, .. } => {
                let mut scen_env = scope_env.clone();
                collect_lambda_call_passthroughs(steps, &sigs, &mut meta);
                check_stmts_types(
                    steps, &mut scen_env, &aliases, &sigs, &meta, None, None, false, diags,
                );
            }
            TopDecl::Theorem { proof, .. } | TopDecl::Lemma { proof, .. } => {
                check_proof_types(proof, &scope_env, &aliases, &sigs, &meta, diags);
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                let ty = check_and_infer_expr(
                    &value.node, value.span, &scope_env, &aliases, &sigs, &meta, diags,
                );
                scope_env.insert(name.clone(), ty);
            }
            TopDecl::Stmt(stmt) => {
                meta.lambda_call_pt.clear();
                check_stmt_types(
                    stmt,
                    item.span,
                    &mut scope_env,
                    &aliases,
                    &sigs,
                    &meta,
                    None,
                    None,
                    false,
                    diags,
                );
            }
            TopDecl::Module { params, body, .. }
            | TopDecl::Scheme { params, body, .. }
            | TopDecl::Algebra { params, body, .. } => {
                let mut child_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, &aliases))
                        .unwrap_or_else(|| {
                            if p.is_secparam {
                                CanonType::Nat
                            } else {
                                CanonType::Any
                            }
                        });
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &child_env, &aliases, &sigs, &meta, diags,
                        );
                        if p.ty.is_some() {
                            check_expr_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                &child_env,
                                &aliases,
                                &sigs,
                                &meta,
                                diags,
                            );
                        }
                    }
                    child_env.insert(p.name.clone(), p_ty);
                }
                check_types_in_scope_with_meta(body, &aliases, &sigs, &child_env, &meta, diags);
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
                        .map(|t| canonicalize_type(t, &aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &red_env, &aliases, &sigs, &meta, diags,
                        );
                        if p.ty.is_some() {
                            check_expr_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                &red_env,
                                &aliases,
                                &sigs,
                                &meta,
                                diags,
                            );
                        }
                    }
                    red_env.insert(p.name.clone(), p_ty);
                }
                if !body.is_empty() {
                    collect_lambda_call_passthroughs(body, &sigs, &mut meta);
                    check_stmts_types(
                        body, &mut red_env, &aliases, &sigs, &meta, None, None, false, diags,
                    );
                }
                if !methods.is_empty() {
                    check_types_in_scope_with_meta(
                        methods, &aliases, &sigs, &red_env, &meta, diags,
                    );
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
                let mut proto_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, &aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &proto_env, &aliases, &sigs, &meta, diags,
                        );
                        if p.ty.is_some() {
                            check_expr_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                &proto_env,
                                &aliases,
                                &sigs,
                                &meta,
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
                    &aliases,
                    &sigs,
                    &meta,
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
                        .map(|t| canonicalize_type(t, &aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &func_env, &aliases, &sigs, &meta, diags,
                        );
                        if p.ty.is_some() {
                            check_expr_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                &func_env,
                                &aliases,
                                &sigs,
                                &meta,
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
                        &expr.node, expr.span, &func_env, &aliases, &sigs, &meta, diags,
                    );
                    func_env.insert(sname.clone(), ty);
                }
                let mut party_envs: BTreeMap<String, BTreeMap<String, CanonType>> = BTreeMap::new();
                check_proto_types(
                    body,
                    &mut func_env,
                    &mut party_envs,
                    &aliases,
                    &sigs,
                    &meta,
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
                        .map(|t| canonicalize_type(t, &aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &game_env, &aliases, &sigs, &meta, diags,
                        );
                        if p.ty.is_some() {
                            check_expr_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                &game_env,
                                &aliases,
                                &sigs,
                                &meta,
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
                                &aliases,
                                &sigs,
                                &meta,
                                diags,
                            );
                            let _ = check_and_infer_expr(
                                &replacement.node,
                                replacement.span,
                                &game_env,
                                &aliases,
                                &sigs,
                                &meta,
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
                                    &g.node, g.span, &h_env, &aliases, &sigs, &meta, diags,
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
                            collect_lambda_call_passthroughs(body, &sigs, &mut meta);
                            check_stmts_types(
                                body, &mut h_env, &aliases, &sigs, &meta, None, None, false, diags,
                            );
                        }
                        GamePatch::Stmt(s) => {
                            check_stmt_types(
                                s,
                                p.span,
                                &mut game_env,
                                &aliases,
                                &sigs,
                                &meta,
                                None,
                                None,
                                false,
                                diags,
                            );
                        }
                    }
                }
                collect_lambda_call_passthroughs(body, &sigs, &mut meta);
                check_stmts_types(
                    body, &mut game_env, &aliases, &sigs, &meta, None, None, false, diags,
                );
            }
            TopDecl::Simulator { body, .. } => {
                let mut sim_env = scope_env.clone();
                collect_lambda_call_passthroughs(body, &sigs, &mut meta);
                check_stmts_types(
                    body, &mut sim_env, &aliases, &sigs, &meta, None, None, false, diags,
                );
            }
            TopDecl::Impl { .. } => {
                // D1: do not typecheck `impl` bodies.
            }
            _ => {}
        }
    }
}

fn check_proof_types(
    items: &[Spanned<ProofItem>],
    env: &BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    meta: &TypeMeta,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut local_env = env.clone();
    for item in items {
        match &item.node {
            ProofItem::Stmt(st) => {
                check_stmt_types(
                    st,
                    item.span,
                    &mut local_env,
                    aliases,
                    sigs,
                    meta,
                    None,
                    None,
                    false,
                    diags,
                );
            }
            ProofItem::Case { body, .. } => {
                check_proof_types(body, &local_env, aliases, sigs, meta, diags);
            }
            ProofItem::Game { patches, body, .. } => {
                let mut g_env = local_env.clone();
                for p in patches {
                    match &p.node {
                        GamePatch::Replace {
                            target,
                            replacement,
                        } => {
                            let _ = check_and_infer_expr(
                                &target.node,
                                target.span,
                                &g_env,
                                aliases,
                                sigs,
                                meta,
                                diags,
                            );
                            let _ = check_and_infer_expr(
                                &replacement.node,
                                replacement.span,
                                &g_env,
                                aliases,
                                sigs,
                                meta,
                                diags,
                            );
                        }
                        GamePatch::OnHandler {
                            args, guard, body, ..
                        } => {
                            let mut h_env = g_env.clone();
                            let mut h_names = BTreeSet::new();
                            for a in args {
                                collect_handler_arg_bindings(&a.node, &mut h_names);
                            }
                            for n in h_names {
                                h_env.insert(n, CanonType::Any);
                            }
                            if let Some(g) = guard {
                                let g_ty = check_and_infer_expr(
                                    &g.node, g.span, &h_env, aliases, sigs, meta, diags,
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
                            check_stmts_types(
                                body, &mut h_env, aliases, sigs, meta, None, None, false, diags,
                            );
                        }
                        GamePatch::Stmt(s) => {
                            check_stmt_types(
                                s, p.span, &mut g_env, aliases, sigs, meta, None, None, false,
                                diags,
                            );
                        }
                    }
                }
                check_stmts_types(
                    body, &mut g_env, aliases, sigs, meta, None, None, false, diags,
                );
            }
            ProofItem::HopChain { .. }
            | ProofItem::ByStrategy(_)
            | ProofItem::CheckBound { .. } => {}
        }
    }
}

