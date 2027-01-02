use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;

use super::constant_time_summary::{resolve_qualified_key, root_decls};
use super::linear_walk::{check_linear_expr, check_linear_stmt, check_linear_stmts};

#[derive(Clone, Debug)]
pub(super) enum LinearStatus {
    Live,
    Consumed(Span),
}

#[derive(Clone, Default, Debug)]
pub(super) struct LinearEnv {
    pub(super) vars: BTreeMap<String, LinearStatus>,
}

impl LinearEnv {
    pub(super) fn declare_live(&mut self, name: String) {
        self.vars.insert(name, LinearStatus::Live);
    }

    pub(super) fn declare_classical(&mut self, name: &str) {
        self.vars.remove(name);
    }

    pub(super) fn mark_consumed(&mut self, name: &str, span: Span) {
        if self.vars.contains_key(name) {
            self.vars.insert(name.to_string(), LinearStatus::Consumed(span));
        }
    }

    pub(super) fn merge_consumed_from(&mut self, other: &LinearEnv) {
        let keys: Vec<String> = self.vars.keys().cloned().collect();
        for k in keys {
            if let Some(LinearStatus::Consumed(sp)) = other.vars.get(&k) {
                self.vars.insert(k, LinearStatus::Consumed(*sp));
            }
        }
    }

    pub(super) fn merge_branches(&mut self, then_env: &LinearEnv, else_env: &LinearEnv) {
        let keys: Vec<String> = self.vars.keys().cloned().collect();
        for k in keys {
            if let Some(LinearStatus::Consumed(sp)) = then_env.vars.get(&k) {
                self.vars.insert(k, LinearStatus::Consumed(*sp));
            } else if let Some(LinearStatus::Consumed(sp)) = else_env.vars.get(&k) {
                self.vars.insert(k, LinearStatus::Consumed(*sp));
            }
        }
    }

    pub(super) fn live_vars(&self) -> BTreeSet<String> {
        self.vars
            .iter()
            .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
            .collect()
    }
}

#[derive(Default)]
pub(super) struct LinearCtx<'a> {
    pub(super) aliases: BTreeMap<String, &'a TypeExpr>,
    pub(super) structs: BTreeMap<String, &'a [(String, TypeExpr)]>,
    pub(super) enums: BTreeMap<String, &'a [(String, Vec<TypeExpr>)]>,
    pub(super) fn_rets: BTreeMap<String, &'a Option<TypeExpr>>,
}

impl<'a> LinearCtx<'a> {
    pub(super) fn is_user_fn(&self, callee: &Expr, scope: &[String]) -> bool {
        resolve_qualified_key(callee, scope, &self.fn_rets).is_some()
    }

    pub(super) fn fn_ret_type(&self, callee: &Expr, scope: &[String]) -> Option<&'a Option<TypeExpr>> {
        let key = resolve_qualified_key(callee, scope, &self.fn_rets)?;
        self.fn_rets.get(&key).copied()
    }
}

fn qualify(scope: &[String], name: &str) -> String {
    if scope.is_empty() {
        name.to_string()
    } else {
        format!("{}.{name}", scope.join("."))
    }
}

fn collect_linear_ctx<'a>(items: &[&'a Spanned<TopDecl>], scope: &mut Vec<String>, ctx: &mut LinearCtx<'a>) {
    for decl in items {
        match &decl.node {
            TopDecl::TypeAlias { name, target: Some(target), .. } => {
                ctx.aliases.insert(qualify(scope, name), target);
            }
            TopDecl::Struct { name, fields, .. } => {
                ctx.structs.insert(qualify(scope, name), fields.as_slice());
            }
            TopDecl::Enum { name, variants, .. } => {
                ctx.enums.insert(qualify(scope, name), variants.as_slice());
            }
            TopDecl::Fn { name, ret, .. } => {
                ctx.fn_rets.insert(qualify(scope, name), ret);
            }
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                scope.push(name.clone());
                let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                collect_linear_ctx(&refs, scope, ctx);
                scope.pop();
            }
            _ => {}
        }
    }
}

fn resolve_type_key<V>(path: &[String], scope: &[String], map: &BTreeMap<String, V>) -> Option<String> {
    if path.is_empty() {
        return None;
    }
    let tail = path.join(".");
    for len in (0..=scope.len()).rev() {
        let candidate = if len == 0 {
            tail.clone()
        } else {
            format!("{}.{tail}", scope[..len].join("."))
        };
        if map.contains_key(&candidate) {
            return Some(candidate);
        }
    }
    None
}

pub(super) fn is_linear_type_ctx(ty: &TypeExpr, ctx: &LinearCtx<'_>, scope: &[String]) -> bool {
    let mut visiting = BTreeSet::new();
    is_linear_type_inner(ty, ctx, scope, &mut visiting)
}

fn is_linear_type_inner(
    ty: &TypeExpr,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    visiting: &mut BTreeSet<String>,
) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            if path.iter().any(|seg| {
                matches!(
                    seg.as_str(),
                    "Qubit" | "QReg" | "QNote" | "QuantumNote" | "Linear" | "linear" | "QState" | "EPR" | "BellPair"
                )
            }) {
                return true;
            }
            if let Some(key) = resolve_type_key(path, scope, &ctx.aliases) {
                if visiting.insert(format!("a:{key}")) {
                    let hit = ctx
                        .aliases
                        .get(&key)
                        .is_some_and(|target| is_linear_type_inner(target, ctx, scope, visiting));
                    visiting.remove(&format!("a:{key}"));
                    if hit {
                        return true;
                    }
                }
            }
            if let Some(key) = resolve_type_key(path, scope, &ctx.structs) {
                if visiting.insert(format!("s:{key}")) {
                    let hit = ctx.structs.get(&key).is_some_and(|fields| {
                        fields.iter().any(|(_, fty)| is_linear_type_inner(fty, ctx, scope, visiting))
                    });
                    visiting.remove(&format!("s:{key}"));
                    if hit {
                        return true;
                    }
                }
            }
            if let Some(key) = resolve_type_key(path, scope, &ctx.enums) {
                if visiting.insert(format!("e:{key}")) {
                    let hit = ctx.enums.get(&key).is_some_and(|variants| {
                        variants
                            .iter()
                            .any(|(_, tys)| tys.iter().any(|vt| is_linear_type_inner(vt, ctx, scope, visiting)))
                    });
                    visiting.remove(&format!("e:{key}"));
                    if hit {
                        return true;
                    }
                }
            }
            args.iter().any(|a| type_arg_is_linear_inner(a, ctx, scope, visiting))
        }
        TypeExpr::Tuple(elems) => elems.iter().any(|e| is_linear_type_inner(e, ctx, scope, visiting)),
        TypeExpr::Array { elem, .. } => is_linear_type_inner(elem, ctx, scope, visiting),
        TypeExpr::Share { inner, .. } => is_linear_type_inner(inner, ctx, scope, visiting),
        TypeExpr::Bits(_) | TypeExpr::Word(_) | TypeExpr::Fn { .. } | TypeExpr::Circuit { .. } => false,
    }
}

fn type_arg_is_linear_inner(
    arg: &TypeArg,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    visiting: &mut BTreeSet<String>,
) -> bool {
    match arg {
        TypeArg::Type(inner) => is_linear_type_inner(inner, ctx, scope, visiting),
        TypeArg::Named { value, .. } => type_arg_is_linear_inner(value, ctx, scope, visiting),
        TypeArg::Expr(_) | TypeArg::Star => false,
    }
}

pub(super) fn is_linear_producer_expr(expr: &Expr, ctx: &LinearCtx<'_>, scope: &[String]) -> bool {
    match expr {
        Expr::Call { callee, .. } => {
            if let Some(Some(ret_ty)) = ctx.fn_ret_type(&callee.node, scope) {
                return is_linear_type_ctx(ret_ty, ctx, scope);
            }
            match &callee.node {
                Expr::Ident(name) => matches!(
                    name.as_str(),
                    "qalloc" | "q_alloc" | "bell_pair" | "epr_pair" | "q_init" | "qinit"
                        | "prepare_qubit" | "prepare_bb84" | "Qubit" | "QReg"
                        | "ket0" | "ket1" | "ket_plus" | "ket_minus" | "linear"
                ),
                Expr::Field { base, field } => {
                    let base_is_quantum = matches!(
                        callee_base_name(&base.node),
                        Some("QReg" | "Qubit" | "Quantum" | "QNote" | "QuantumNote")
                    );
                    let field_is_alloc = matches!(
                        field.as_str(),
                        "alloc" | "new" | "zero" | "one" | "plus" | "minus" | "bell_pair" | "epr_pair" | "from_bit" | "prepare" | "mint" | "create"
                    );
                    base_is_quantum && field_is_alloc
                }
                _ => false,
            }
        }
        _ => false,
    }
}

pub(super) fn is_linear_clone_call(callee: &Expr) -> bool {
    matches!(callee_base_name(callee), Some("copy" | "clone" | "dup"))
}

pub(super) fn is_linear_consuming_builtin(callee: &Expr) -> bool {
    matches!(
        callee_base_name(callee),
        Some(
            "measure" | "q_measure" | "qmeasure" | "measure_basis" | "measure_all"
                | "q_discard" | "qdiscard" | "discard" | "drop" | "consume"
                | "spend" | "nullify" | "burn" | "send" | "q_send" | "transfer"
                | "copy" | "clone" | "dup"
        )
    )
}

pub(super) fn is_linear_readonly_query_call(callee: &Expr, ctx: &LinearCtx<'_>, scope: &[String]) -> bool {
    !ctx.is_user_fn(callee, scope) && matches!(callee_base_name(callee), Some("len" | "width" | "size" | "dim"))
}

pub(super) fn is_linear_extract_method(field: &str) -> bool {
    matches!(field, "get" | "pop" | "remove" | "take" | "first" | "last" | "unwrap")
}

pub(super) fn is_unit_enum_variant_name(name: &str, ctx: &LinearCtx<'_>) -> bool {
    ctx.enums
        .values()
        .any(|variants| variants.iter().any(|(v, tys)| v == name && tys.is_empty()))
}

pub(super) fn is_linear_in_place_gate(callee: &Expr, ctx: &LinearCtx<'_>, scope: &[String]) -> bool {
    match callee {
        Expr::Ident(name) if !ctx.is_user_fn(callee, scope) => matches!(
            name.as_str(),
            "H" | "X" | "Y" | "Z" | "S" | "T" | "Sdg" | "Tdg"
                | "CNOT" | "CX" | "CZ" | "CY" | "SWAP" | "CSWAP"
                | "CCX" | "Toffoli" | "RX" | "RY" | "RZ" | "U3"
                | "Phase" | "CP" | "CRX" | "CRY" | "CRZ" | "I"
        ),
        _ => false,
    }
}

pub(super) fn emit_linear_use_after_move(
    var: &str,
    span: Span,
    reason: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    diags.push(
        DiagnosticEnvelope::error(
            "E_TYPE_LINEAR_USE_AFTER_MOVE",
            OvenVerdict::Raw,
            span,
            format!("linear quantum/resource variable '{var}' cannot be reused or cloned ({reason})"),
        )
        .with_cause(BurnCause::SyntaxOrTypeError)
        .with_repair(format!(
            "Quantum No-Cloning Theorem forbids duplicating linear state '{var}': consume '{var}' at most once (measure, send, or discard), allocate a fresh qubit/register via `qalloc(...)` / `QReg.alloc(...)`, or measure into a classical variable before reusing."
        )),
    );
}

pub(super) fn check_linear_quantum_decls(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    let roots = root_decls(decls);
    let mut ctx = LinearCtx::default();
    let mut scope = Vec::new();
    collect_linear_ctx(&roots, &mut scope, &mut ctx);
    check_linear_in_scope(&roots, &mut scope, &ctx, diags);
}

fn check_linear_in_scope<'a>(
    items: &[&'a Spanned<TopDecl>],
    scope: &mut Vec<String>,
    ctx: &LinearCtx<'a>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in items {
        match &decl.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                scope.push(name.clone());
                let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                check_linear_in_scope(&refs, scope, ctx, diags);
                scope.pop();
            }
            TopDecl::Assumption { body, games, .. } => {
                let mut env = LinearEnv::default();
                check_linear_stmts(body, &mut env, ctx, scope, diags);
                let refs: Vec<&'a Spanned<TopDecl>> = games.iter().collect();
                check_linear_in_scope(&refs, scope, ctx, diags);
            }
            TopDecl::Fn { params, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope)) {
                        env.declare_live(p.name.clone());
                    }
                }
                check_linear_stmts(body, &mut env, ctx, scope, diags);
            }
            TopDecl::Protocol { params, body, .. } | TopDecl::Functionality { params, body, .. } => {
                let mut shared_env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope)) {
                        shared_env.declare_live(p.name.clone());
                    }
                }
                let mut party_envs: BTreeMap<String, LinearEnv> = BTreeMap::new();
                check_linear_proto(body, &mut shared_env, &mut party_envs, ctx, scope, diags);
            }
            TopDecl::Game { params, patches, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope)) {
                        env.declare_live(p.name.clone());
                    }
                }
                for p in patches {
                    if let GamePatch::OnHandler { body: hb, .. } = &p.node {
                        let mut henv = env.clone();
                        check_linear_stmts(hb, &mut henv, ctx, scope, diags);
                    } else if let GamePatch::Stmt(s) = &p.node {
                        check_linear_stmt(s, p.span, &mut env, ctx, scope, diags);
                    }
                }
                check_linear_stmts(body, &mut env, ctx, scope, diags);
            }
            TopDecl::Reduction { params, body, methods, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope)) {
                        env.declare_live(p.name.clone());
                    }
                }
                check_linear_stmts(body, &mut env, ctx, scope, diags);
                let refs: Vec<&'a Spanned<TopDecl>> = methods.iter().collect();
                check_linear_in_scope(&refs, scope, ctx, diags);
            }
            TopDecl::Simulator { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Stub { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. } => {
                let mut env = LinearEnv::default();
                check_linear_stmts(body, &mut env, ctx, scope, diags);
            }
            TopDecl::Scenario { attacks, steps, .. } => {
                for atk in attacks {
                    let mut env = LinearEnv::default();
                    check_linear_stmts(&atk.node.body, &mut env, ctx, scope, diags);
                }
                let mut env = LinearEnv::default();
                check_linear_stmts(steps, &mut env, ctx, scope, diags);
            }
            TopDecl::Stmt(s) => {
                let mut env = LinearEnv::default();
                check_linear_stmt(s, decl.span, &mut env, ctx, scope, diags);
            }
            _ => {}
        }
    }
}

fn check_linear_proto(
    stmts: &[Spanned<ProtoStmt>],
    shared_env: &mut LinearEnv,
    party_envs: &mut BTreeMap<String, LinearEnv>,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, e) in fields {
                    let (mut seen, mut used) = (BTreeSet::new(), Vec::new());
                    check_linear_expr(&e.node, e.span, shared_env, &mut seen, &mut used, true, ctx, scope, diags);
                    for (v, sp) in &used {
                        shared_env.mark_consumed(v, *sp);
                    }
                    if is_linear_producer_expr(&e.node, ctx, scope) || !used.is_empty() {
                        shared_env.declare_live(name.clone());
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_linear_proto(body, shared_env, party_envs, ctx, scope, diags);
            }
            ProtoStmt::LoopRound { body, .. } => {
                let outer_shared_live = shared_env.live_vars();
                let outer_party_live: BTreeMap<String, BTreeSet<String>> =
                    party_envs.iter().map(|(p, env)| (p.clone(), env.live_vars())).collect();
                check_linear_proto(body, shared_env, party_envs, ctx, scope, diags);
                for v in &outer_shared_live {
                    if let Some(LinearStatus::Consumed(sp)) = shared_env.vars.get(v) {
                        emit_linear_use_after_move(v, *sp, "linear quantum value from outer scope cannot be consumed inside a repeatable loop round", diags);
                    }
                }
                for (p, live_set) in &outer_party_live {
                    if let Some(penv) = party_envs.get(p) {
                        for v in live_set {
                            if let Some(LinearStatus::Consumed(sp)) = penv.vars.get(v) {
                                emit_linear_use_after_move(v, *sp, "linear quantum value from outer scope cannot be consumed inside a repeatable loop round", diags);
                            }
                        }
                    }
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                let env = party_envs.entry(party.clone()).or_insert_with(|| shared_env.clone());
                check_linear_stmts(body, env, ctx, scope, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let from_env = party_envs.entry(from.clone()).or_insert_with(|| shared_env.clone());
                let (mut seen, mut used) = (BTreeSet::new(), Vec::new());
                check_linear_expr(&msg.node, msg.span, from_env, &mut seen, &mut used, true, ctx, scope, diags);
                for (v, sp) in &used {
                    from_env.mark_consumed(v, *sp);
                }
                if !used.is_empty() {
                    let to_env = party_envs.entry(to.clone()).or_insert_with(|| shared_env.clone());
                    for (v, _) in &used {
                        to_env.declare_live(v.clone());
                    }
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                let mut env = shared_env.clone();
                check_linear_stmts(body, &mut env, ctx, scope, diags);
            }
            ProtoStmt::Stmt(s) => check_linear_stmt(s, item.span, shared_env, ctx, scope, diags),
        }
    }
}
