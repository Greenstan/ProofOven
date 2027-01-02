use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::collect_expr_idents;

use super::imports_and_scope::{collect_pattern_bound_names, collect_scope_declared_names};
use super::names_walk::{check_names_in_expr, check_names_in_stmt, check_names_in_stmts};
use super::prelude_builtins::PRELUDE_BUILTINS;

pub(super) fn check_names_in_scope(
    items: &[Spanned<TopDecl>],
    globals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut top_stmt_locals = BTreeSet::new();
    for item in items {
        match &item.node {
            TopDecl::Module { params, body, .. }
            | TopDecl::Scheme { params, body, .. }
            | TopDecl::Algebra { params, body, .. } => {
                let mut child_globals = globals.clone();
                let empty_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, &child_globals, &empty_locals, diags);
                    }
                    child_globals.insert(p.name.clone());
                }
                collect_scope_declared_names(body, &mut child_globals);
                check_names_in_scope(body, &child_globals, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: do not name-check or register `impl` bodies.
            }
            TopDecl::Const { value, .. } => {
                let empty_locals = BTreeSet::new();
                check_names_in_expr(&value.node, value.span, globals, &empty_locals, diags);
            }
            TopDecl::SecParam {
                default: Some(value),
                ..
            } => {
                // Kimi:RT-4-18: resolve identifiers in `secparam` default expressions.
                let empty_locals = BTreeSet::new();
                check_names_in_expr(&value.node, value.span, globals, &empty_locals, diags);
            }
            TopDecl::Theorem { proof, .. } | TopDecl::Lemma { proof, .. } => {
                // W6-12 / AUD-IR-17: check proof-body statements for undefined identifiers.
                check_names_in_proof(proof, globals, diags);
            }
            TopDecl::SchemeAlias { value, .. } => {
                let empty_locals = BTreeSet::new();
                if let Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: inner,
                } = &value.node
                {
                    // Preserve E_NAME_UNDEFINED for undefined sibling aliases
                    // (`decrypt = missing_encrypt^-1`).
                    check_names_in_expr(&inner.node, inner.span, globals, &empty_locals, diags);
                } else {
                    check_names_in_expr(&value.node, value.span, globals, &empty_locals, diags);
                }
            }
            TopDecl::Fn { params, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                check_names_in_stmts(body, globals, &mut locals, diags);
            }
            TopDecl::Reduction {
                params,
                assumption,
                methods,
                ..
            } => {
                if !methods.is_empty() {
                    let mut red_globals = globals.clone();
                    let empty_locals = BTreeSet::new();
                    for p in params {
                        if let Some(def) = &p.default {
                            check_names_in_expr(&def.node, def.span, &red_globals, &empty_locals, diags);
                        }
                        red_globals.insert(p.name.clone());
                    }
                    if let Some(a) = assumption {
                        check_names_in_expr(&a.node, a.span, &red_globals, &empty_locals, diags);
                    }
                    collect_scope_declared_names(methods, &mut red_globals);
                    for m in methods {
                        if let TopDecl::Fn {
                            params: mparams,
                            body: mbody,
                            ..
                        } = &m.node
                        {
                            let mut locals = BTreeSet::new();
                            for mp in mparams {
                                if let Some(def) = &mp.default {
                                    check_names_in_expr(&def.node, def.span, &red_globals, &locals, diags);
                                }
                                locals.insert(mp.name.clone());
                            }
                            check_names_in_stmts(mbody, &red_globals, &mut locals, diags);
                        }
                    }
                }
            }
            TopDecl::ZkTx {
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let mut locals = BTreeSet::new();
                for p in public_params.iter().chain(private_params.iter()) {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                for (sname, e) in state {
                    check_names_in_expr(&e.node, e.span, globals, &locals, diags);
                    locals.insert(sname.clone());
                }
                for req in requires {
                    if let Stmt::Expr(expr) = &req.node {
                        check_names_in_expr(&expr.node, expr.span, globals, &locals, diags);
                    }
                }
            }
            TopDecl::Test { body, .. } | TopDecl::Property { body, .. } | TopDecl::Bench { body, .. } => {
                let mut locals = BTreeSet::new();
                check_names_in_stmts(body, globals, &mut locals, diags);
            }
            TopDecl::Scenario { steps, .. } => {
                let mut locals = BTreeSet::new();
                check_names_in_stmts(steps, globals, &mut locals, diags);
            }
            TopDecl::Functionality {
                params,
                parties,
                state,
                body,
                cohorts,
                ..
            } => {
                let mut func_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &func_locals, diags);
                    }
                    func_locals.insert(p.name.clone());
                }
                for p in parties {
                    func_locals.insert(p.clone());
                }
                for c in cohorts {
                    func_locals.insert(c.node.name.clone());
                }
                for (sname, expr) in state {
                    check_names_in_expr(&expr.node, expr.span, globals, &func_locals, diags);
                    func_locals.insert(sname.clone());
                }
                for ps in body {
                    match &ps.node {
                        ProtoStmt::State(inits) => {
                            for (sname, expr) in inits {
                                check_names_in_expr(&expr.node, expr.span, globals, &func_locals, diags);
                                func_locals.insert(sname.clone());
                            }
                        }
                        ProtoStmt::OnHandler { args, body: hbody, .. } => {
                            let mut hloc = func_locals.clone();
                            for a in args {
                                collect_handler_arg_bindings(&a.node, &mut hloc);
                            }
                            check_leak_and_output_names_in_stmts(
                                hbody,
                                globals,
                                &mut hloc,
                                true,
                                diags,
                            );
                        }
                        _ => {}
                    }
                }
            }
            TopDecl::Protocol {
                params,
                parties,
                oracles,
                body,
                cohorts,
                ..
            } => {
                let mut proto_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &proto_locals, diags);
                    }
                    proto_locals.insert(p.name.clone());
                }
                for p in parties {
                    proto_locals.insert(p.clone());
                }
                for (oname, _) in oracles {
                    proto_locals.insert(oname.clone());
                }
                for c in cohorts {
                    proto_locals.insert(c.node.name.clone());
                }
                let mut party_locals: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
                check_protocol_names(
                    body,
                    globals,
                    &mut proto_locals,
                    &mut party_locals,
                    diags,
                );
            }
            TopDecl::Stmt(stmt) => {
                check_names_in_stmt(stmt, item.span, globals, &mut top_stmt_locals, diags);
            }
            _ => {}
        }
    }
}

fn check_names_in_proof(
    items: &[Spanned<ProofItem>],
    globals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut proof_globals = globals.clone();
    proof_globals.insert("admit".to_string());
    let mut locals = BTreeSet::new();
    for item in items {
        match &item.node {
            ProofItem::Stmt(stmt) => {
                check_names_in_stmt(stmt, item.span, &proof_globals, &mut locals, diags);
            }
            ProofItem::Case { body, .. } => {
                check_names_in_proof(body, &proof_globals, diags);
            }
            ProofItem::Game { .. }
            | ProofItem::HopChain { .. }
            | ProofItem::ByStrategy(_)
            | ProofItem::CheckBound { .. } => {
                // Consistent with `TopDecl::Game`: proof-local game definitions/patches
                // may reference host game/protocol state and idealized oracle symbols.
            }
        }
    }
}

pub(super) fn collect_handler_arg_bindings(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) if name != "_" => {
            out.insert(name.clone());
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_handler_arg_bindings(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_handler_arg_bindings(&x.node, out);
            }
        }
        _ => {}
    }
}

fn check_output_expr_names(
    expr: &Expr,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    allow_implicit_call_args: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            let is_upper_ident = matches!(
                &callee.node,
                Expr::Ident(name) if name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            );
            let is_declared_upper = matches!(
                &callee.node,
                Expr::Ident(name)
                    if is_upper_ident && PRELUDE_BUILTINS.contains(&name.as_str())
            );
            let is_ctor_tag = is_upper_ident && !is_declared_upper;
            if !is_ctor_tag {
                check_names_in_expr(&callee.node, callee.span, globals, locals, diags);
            }
            for (_, v) in using {
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
            }
            if is_ctor_tag {
                for a in args {
                    check_output_expr_names(
                        &a.value.node,
                        a.value.span,
                        globals,
                        locals,
                        allow_implicit_call_args,
                        diags,
                    );
                }
            } else if !allow_implicit_call_args || matches!(&callee.node, Expr::Ident(_)) {
                // Kimi:RT-5-7: always name-check arguments of declared/direct calls in `output`
                // (including uppercase builtins like `SHA256`), while preserving implicit party-key
                // tolerance for protocol method calls nested inside symbolic constructors (e.g.
                // `output RoundCard(r, enc.combine_dlog_small(sk_l, d_r, m_max))`).
                for a in args {
                    check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
                }
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_output_expr_names(&x.node, x.span, globals, locals, allow_implicit_call_args, diags);
            }
        }
        Expr::Ident(name)
            if allow_implicit_call_args
                && name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) =>
        {
            // Nullary protocol message tag (e.g. `output Accept`).
        }
        _ => check_names_in_expr(expr, span, globals, locals, diags),
    }
}

fn check_leak_and_output_names_in_stmts(
    stmts: &[Spanned<Stmt>],
    globals: &BTreeSet<String>,
    locals: &mut BTreeSet<String>,
    check_leak: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. }
            | Stmt::Sample { pattern, .. }
            | Stmt::Recv { pattern, .. } => {
                collect_pattern_bound_names(pattern, locals);
            }
            Stmt::Output(e) => {
                check_output_expr_names(&e.node, e.span, globals, locals, !check_leak, diags);
            }
            Stmt::Leak(args) if check_leak => {
                for a in args {
                    check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
                }
            }
            Stmt::For { var, body, .. } => {
                let mut inner = locals.clone();
                collect_pattern_bound_names(var, &mut inner);
                check_leak_and_output_names_in_stmts(body, globals, &mut inner, check_leak, diags);
                locals.extend(inner);
            }
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                check_leak_and_output_names_in_stmts(body, globals, locals, check_leak, diags);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut tloc = locals.clone();
                check_leak_and_output_names_in_stmts(then_branch, globals, &mut tloc, check_leak, diags);
                let mut eloc = locals.clone();
                if let Some(eb) = else_branch {
                    check_leak_and_output_names_in_stmts(eb, globals, &mut eloc, check_leak, diags);
                }
                locals.extend(tloc);
                locals.extend(eloc);
            }
            Stmt::Match { arms, .. } => {
                let mut merged = locals.clone();
                for (pat, body) in arms {
                    let mut aloc = locals.clone();
                    collect_pattern_bound_names(pat, &mut aloc);
                    check_leak_and_output_names_in_stmts(body, globals, &mut aloc, check_leak, diags);
                    merged.extend(aloc);
                }
                *locals = merged;
            }
            _ => {}
        }
    }
}

fn check_protocol_names(
    body: &[Spanned<ProtoStmt>],
    globals: &BTreeSet<String>,
    proto_locals: &mut BTreeSet<String>,
    party_locals: &mut BTreeMap<String, BTreeSet<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(inits) => {
                for (sname, expr) in inits {
                    check_names_in_expr(&expr.node, expr.span, globals, proto_locals, diags);
                    proto_locals.insert(sname.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_protocol_names(body, globals, proto_locals, party_locals, diags);
            }
            ProtoStmt::LoopRound { var, body, .. } => {
                let inserted = proto_locals.insert(var.clone());
                check_protocol_names(body, globals, proto_locals, party_locals, diags);
                if inserted {
                    proto_locals.remove(var);
                }
            }
            ProtoStmt::SendArrow { to, msg, .. } => {
                let mut idents = BTreeSet::new();
                collect_expr_idents(&msg.node, &mut idents);
                let entry = party_locals.entry(to.clone()).or_default();
                entry.extend(idents);
            }
            ProtoStmt::PartyBlock { party, body } => {
                let mut combined = proto_locals.clone();
                if let Some(existing) = party_locals.get(party) {
                    combined.extend(existing.iter().cloned());
                }
                check_leak_and_output_names_in_stmts(body, globals, &mut combined, false, diags);
                let entry = party_locals.entry(party.clone()).or_default();
                for name in combined {
                    if !proto_locals.contains(&name) {
                        entry.insert(name);
                    }
                }
            }
            ProtoStmt::OnHandler { args, body, .. } => {
                let mut hloc = proto_locals.clone();
                for a in args {
                    collect_handler_arg_bindings(&a.node, &mut hloc);
                }
                check_leak_and_output_names_in_stmts(body, globals, &mut hloc, false, diags);
            }
            ProtoStmt::Stmt(st) => match st {
                Stmt::Assign { pattern, .. }
                | Stmt::Sample { pattern, .. }
                | Stmt::Recv { pattern, .. } => {
                    collect_pattern_bound_names(pattern, proto_locals);
                }
                Stmt::Output(e) => {
                    check_output_expr_names(&e.node, e.span, globals, proto_locals, true, diags);
                }
                Stmt::Expr(e) if matches!(&e.node, Expr::Ident(s) if s == "realizes") => {
                    // Kimi:RT-5-9: reject misplaced `realizes ...` inside protocol bodies.
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_SYN_UNEXPECTED_TOKEN",
                            OvenVerdict::Raw,
                            ps.span,
                            "`realizes` requires a functionality name and belongs in the protocol header",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Move `realizes <FunctionalityName>` into the `protocol` header before `:`.",
                        ),
                    );
                }
                _ => {}
            },
        }
    }
}

