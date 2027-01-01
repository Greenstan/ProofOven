use super::consts::{
    collect_root_constants, eval_const_int, file_allows_two_time_pad, has_allow_two_time_pad,
};
use super::types::{KeyReuseFinding, NonceEnv, SampleId};
use crate::diag::DiagnosticEnvelope;
use crate::flow::ProgramFlowAnalysis;
use crate::types::TypedIr;
use proofoven_syntax::{GamePatch, Pattern, ProtoStmt, Spanned, TopDecl};
use std::collections::BTreeMap;

pub(super) struct FreshnessChecker<'a> {
    pub(super) flow: &'a ProgramFlowAnalysis,
    pub(super) diags: &'a mut Vec<DiagnosticEnvelope>,
    pub(super) findings: Vec<KeyReuseFinding>,
    pub(super) current_target: Option<String>,
    pub(super) current_is_function: bool,
    pub(super) next_sample_id: SampleId,
    /// When true (`@allow(two_time_pad)`), downgrade errors to warnings.
    pub(super) allow_two_time_pad: bool,
}

pub(crate) fn check_nonce_freshness_decls(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let flow = ProgramFlowAnalysis::new(&ir.ast);
    let mut root_consts = BTreeMap::new();
    collect_root_constants(&ir.ast.items, &mut root_consts);
    let mut checker = FreshnessChecker {
        flow: &flow,
        diags,
        findings: Vec::new(),
        current_target: None,
        current_is_function: false,
        next_sample_id: 0,
        allow_two_time_pad: file_allows_two_time_pad(&ir.ast.source),
    };
    checker.check_items(&ir.ast.items, &[], &root_consts);
}

/// Scan declarations for `OneTimeMask` / `UniqueNonce` reuse findings without
/// emitting diagnostics (used by the Phase 6 `BRK-25` attack re-execution probe).
pub fn scan_key_reuse(ir: &TypedIr) -> Vec<KeyReuseFinding> {
    let flow = ProgramFlowAnalysis::new(&ir.ast);
    let mut root_consts = BTreeMap::new();
    collect_root_constants(&ir.ast.items, &mut root_consts);
    let mut diags = Vec::new();
    let mut checker = FreshnessChecker {
        flow: &flow,
        diags: &mut diags,
        findings: Vec::new(),
        current_target: None,
        current_is_function: false,
        next_sample_id: 0,
        allow_two_time_pad: file_allows_two_time_pad(&ir.ast.source),
    };
    checker.check_items(&ir.ast.items, &[], &root_consts);
    checker.findings
}

impl<'a> FreshnessChecker<'a> {
    pub(super) fn check_items(
        &mut self,
        items: &[Spanned<TopDecl>],
        prefix: &[String],
        consts: &BTreeMap<String, i64>,
    ) {
        for item in items {
            let mut local_consts = consts.clone();
            match &item.node {
                TopDecl::Module {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                }
                | TopDecl::Scheme {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            if let Some(v) = eval_const_int(&def.node, &local_consts) {
                                local_consts.insert(p.name.clone(), v);
                            }
                        }
                    }
                    let mut child = prefix.to_vec();
                    child.push(name.clone());
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    self.check_items(body, &child, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Algebra {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            if let Some(v) = eval_const_int(&def.node, &local_consts) {
                                local_consts.insert(p.name.clone(), v);
                            }
                        }
                    }
                    let mut child = prefix.to_vec();
                    child.push(name.clone());
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    self.check_items(body, &child, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Impl {
                    attrs, path, body, ..
                } => {
                    let mut child = prefix.to_vec();
                    child.extend(path.iter().cloned());
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    self.check_items(body, &child, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            if let Some(v) = eval_const_int(&def.node, &local_consts) {
                                local_consts.insert(p.name.clone(), v);
                            }
                        }
                    }
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut target_parts = prefix.to_vec();
                    target_parts.push(name.clone());
                    let prev_target = self.current_target.replace(target_parts.join("."));
                    let prev_is_fn = self.current_is_function;
                    self.current_is_function = true;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.current_target = prev_target;
                    self.current_is_function = prev_is_fn;
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Reduction { attrs, body, .. }
                | TopDecl::Simulator { attrs, body, .. }
                | TopDecl::Oracle { attrs, body, .. } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Protocol { attrs, body, .. }
                | TopDecl::Functionality { attrs, body, .. } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_proto(body, 0, &mut env, prefix);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Game {
                    attrs,
                    name,
                    patches,
                    body,
                    ..
                } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut target_parts = prefix.to_vec();
                    target_parts.push(name.clone());
                    let prev_target = self.current_target.replace(target_parts.join("."));
                    let prev_is_fn = self.current_is_function;
                    self.current_is_function = false;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    for p in patches {
                        match &p.node {
                            GamePatch::OnHandler { body: hb, .. } => {
                                let mut henv = env.clone();
                                self.check_stmts(hb, 0, &mut henv, prefix);
                            }
                            GamePatch::Stmt(s) => {
                                let slice = [Spanned::new(s.clone(), p.span)];
                                self.check_stmts(&slice, 0, &mut env, prefix);
                            }
                            _ => {}
                        }
                    }
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.current_target = prev_target;
                    self.current_is_function = prev_is_fn;
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Assumption {
                    attrs, body, games, ..
                } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.check_items(games, prefix, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Stmt(s) => {
                    // Top-level script statements were not part of the original pass;
                    // keep that scope stable.
                    let _ = s;
                }
                _ => {}
            }
        }
    }

    fn check_proto(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (name, e) in fields {
                        self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                        self.bind_pattern_from_expr(
                            &Pattern::Ident(name.clone()),
                            &e.node,
                            env,
                            loop_depth,
                        );
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.check_proto(body, loop_depth, env, scope);
                }
                ProtoStmt::LoopRound { body, .. } => {
                    self.check_proto(body, loop_depth + 1, env, scope);
                }
                ProtoStmt::PartyBlock { body, .. } => {
                    self.check_stmts(body, loop_depth, env, scope);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    let mut henv = env.clone();
                    self.check_stmts(body, loop_depth, &mut henv, scope);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.check_expr(&msg.node, msg.span, &[], loop_depth, env, scope);
                    env.last_sent = Some(msg.node.clone());
                }
                ProtoStmt::Stmt(s) => {
                    let slice = [Spanned::new(s.clone(), item.span)];
                    self.check_stmts(&slice, loop_depth, env, scope);
                }
            }
        }
    }
}
