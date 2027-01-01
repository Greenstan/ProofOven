use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;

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
            let consumed_then = matches!(then_env.vars.get(&k), Some(LinearStatus::Consumed(_)));
            let consumed_else = matches!(else_env.vars.get(&k), Some(LinearStatus::Consumed(_)));
            if consumed_then {
                if let Some(LinearStatus::Consumed(sp)) = then_env.vars.get(&k) {
                    self.vars.insert(k, LinearStatus::Consumed(*sp));
                }
            } else if consumed_else {
                if let Some(LinearStatus::Consumed(sp)) = else_env.vars.get(&k) {
                    self.vars.insert(k, LinearStatus::Consumed(*sp));
                }
            }
        }
    }
}

pub(super) fn is_linear_type(ty: &TypeExpr) -> bool {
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
            args.iter().any(type_arg_is_linear)
        }
        TypeExpr::Tuple(elems) => elems.iter().any(is_linear_type),
        TypeExpr::Array { elem, .. } => is_linear_type(elem),
        _ => false,
    }
}

fn type_arg_is_linear(arg: &TypeArg) -> bool {
    match arg {
        TypeArg::Type(inner) => is_linear_type(inner),
        TypeArg::Named { value, .. } => type_arg_is_linear(value),
        TypeArg::Expr(_) | TypeArg::Star => false,
    }
}

pub(super) fn is_linear_producer_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, .. } => match &callee.node {
            Expr::Ident(name) => matches!(
                name.as_str(),
                "qalloc"
                    | "q_alloc"
                    | "bell_pair"
                    | "epr_pair"
                    | "q_init"
                    | "qinit"
                    | "prepare_qubit"
                    | "prepare_bb84"
                    | "Qubit"
                    | "QReg"
                    | "ket0"
                    | "ket1"
                    | "ket_plus"
                    | "ket_minus"
                    | "linear"
            ),
            Expr::Field { base, field } => {
                let base_is_quantum = matches!(
                    callee_base_name(&base.node),
                    Some("QReg" | "Qubit" | "Quantum" | "QNote" | "QuantumNote")
                );
                let field_is_alloc = matches!(
                    field.as_str(),
                    "alloc"
                        | "new"
                        | "zero"
                        | "one"
                        | "plus"
                        | "minus"
                        | "bell_pair"
                        | "epr_pair"
                        | "from_bit"
                        | "prepare"
                        | "mint"
                        | "create"
                );
                base_is_quantum && field_is_alloc
            }
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn is_linear_clone_call(callee: &Expr) -> bool {
    matches!(callee_base_name(callee), Some("copy" | "clone" | "dup"))
}

pub(super) fn is_linear_consuming_call(callee: &Expr) -> bool {
    matches!(
        callee_base_name(callee),
        Some(
            "measure"
                | "q_measure"
                | "qmeasure"
                | "measure_basis"
                | "measure_all"
                | "q_discard"
                | "qdiscard"
                | "discard"
                | "drop"
                | "consume"
                | "spend"
                | "nullify"
                | "burn"
                | "send"
                | "q_send"
                | "transfer"
                | "copy"
                | "clone"
                | "dup"
        )
    )
}

pub(super) fn is_linear_readonly_query_call(callee: &Expr) -> bool {
    matches!(callee_base_name(callee), Some("len" | "width" | "size" | "dim"))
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
            format!(
                "linear quantum/resource variable '{var}' cannot be reused or cloned ({reason})"
            ),
        )
        .with_cause(BurnCause::SyntaxOrTypeError)
        .with_repair(format!(
            "Quantum No-Cloning Theorem forbids duplicating linear state '{var}': consume '{var}' at most once (measure, send, or discard), allocate a fresh qubit/register via `qalloc(...)` / `QReg.alloc(...)`, or measure into a classical variable before reusing."
        )),
    );
}

pub(super) fn check_linear_quantum_decls(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    for decl in decls {
        match &decl.node {
            TopDecl::Fn { params, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        env.declare_live(p.name.clone());
                    }
                }
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Protocol { params, body, .. }
            | TopDecl::Functionality { params, body, .. } => {
                let mut shared_env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        shared_env.declare_live(p.name.clone());
                    }
                }
                let mut party_envs: BTreeMap<String, LinearEnv> = BTreeMap::new();
                check_linear_proto(body, &mut shared_env, &mut party_envs, diags);
            }
            TopDecl::Game { params, patches, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        env.declare_live(p.name.clone());
                    }
                }
                for p in patches {
                    if let GamePatch::OnHandler { body: hb, .. } = &p.node {
                        let mut henv = env.clone();
                        check_linear_stmts(hb, &mut henv, diags);
                    } else if let GamePatch::Stmt(s) = &p.node {
                        check_linear_stmt(s, p.span, &mut env, diags);
                    }
                }
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Reduction { params, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        env.declare_live(p.name.clone());
                    }
                }
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Simulator { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Stub { body, .. }
            | TopDecl::Assumption { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. } => {
                let mut env = LinearEnv::default();
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Scenario { attacks, steps, .. } => {
                for atk in attacks {
                    let mut env = LinearEnv::default();
                    check_linear_stmts(&atk.node.body, &mut env, diags);
                }
                let mut env = LinearEnv::default();
                check_linear_stmts(steps, &mut env, diags);
            }
            TopDecl::Stmt(s) => {
                let mut env = LinearEnv::default();
                check_linear_stmt(s, decl.span, &mut env, diags);
            }
            _ => {}
        }
    }
}

fn check_linear_proto(
    stmts: &[Spanned<ProtoStmt>],
    shared_env: &mut LinearEnv,
    party_envs: &mut BTreeMap<String, LinearEnv>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, e) in fields {
                    let mut used = Vec::new();
                    let mut seen = BTreeSet::new();
                    check_linear_expr(&e.node, e.span, shared_env, &mut seen, &mut used, true, diags);
                    for (v, sp) in &used {
                        shared_env.mark_consumed(v, *sp);
                    }
                    if is_linear_producer_expr(&e.node) || !used.is_empty() {
                        shared_env.declare_live(name.clone());
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_linear_proto(body, shared_env, party_envs, diags);
            }
            ProtoStmt::LoopRound { body, .. } => {
                let outer_shared_live: BTreeSet<String> = shared_env
                    .vars
                    .iter()
                    .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                    .collect();
                let outer_party_live: BTreeMap<String, BTreeSet<String>> = party_envs
                    .iter()
                    .map(|(p, env)| {
                        let live = env
                            .vars
                            .iter()
                            .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                            .collect();
                        (p.clone(), live)
                    })
                    .collect();
                check_linear_proto(body, shared_env, party_envs, diags);
                for v in &outer_shared_live {
                    if let Some(LinearStatus::Consumed(sp)) = shared_env.vars.get(v) {
                        emit_linear_use_after_move(
                            v,
                            *sp,
                            "linear quantum value from outer scope cannot be consumed inside a repeatable loop round",
                            diags,
                        );
                    }
                }
                for (p, live_set) in &outer_party_live {
                    if let Some(penv) = party_envs.get(p) {
                        for v in live_set {
                            if let Some(LinearStatus::Consumed(sp)) = penv.vars.get(v) {
                                emit_linear_use_after_move(
                                    v,
                                    *sp,
                                    "linear quantum value from outer scope cannot be consumed inside a repeatable loop round",
                                    diags,
                                );
                            }
                        }
                    }
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                let env = party_envs
                    .entry(party.clone())
                    .or_insert_with(|| shared_env.clone());
                check_linear_stmts(body, env, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let from_env = party_envs
                    .entry(from.clone())
                    .or_insert_with(|| shared_env.clone());
                let mut seen = BTreeSet::new();
                let mut used = Vec::new();
                check_linear_expr(&msg.node, msg.span, from_env, &mut seen, &mut used, true, diags);
                for (v, sp) in &used {
                    from_env.mark_consumed(v, *sp);
                }
                // Linear quantum resources transferred over `from -> to` become live at receiver `to`.
                if !used.is_empty() {
                    let to_env = party_envs
                        .entry(to.clone())
                        .or_insert_with(|| shared_env.clone());
                    for (v, _) in &used {
                        to_env.declare_live(v.clone());
                    }
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                let mut env = shared_env.clone();
                check_linear_stmts(body, &mut env, diags);
            }
            ProtoStmt::Stmt(s) => {
                check_linear_stmt(s, item.span, shared_env, diags);
            }
        }
    }
}

