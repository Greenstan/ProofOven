use super::consts::{eval_const_int, file_allows_two_time_pad, has_allow_two_time_pad};
use super::nonce_schedule::{analyze_nonce_schedules, NonceScheduleInfo};
use super::types::{KeyReuseFinding, NonceEnv, SampleId};
use crate::diag::DiagnosticEnvelope;
use crate::flow::ProgramFlowAnalysis;
use crate::lower::collect_pattern_idents;
use crate::types::TypedIr;
use proofoven_syntax::{GamePatch, Pattern, ProtoStmt, Spanned, TopDecl};
use std::collections::BTreeMap;

pub(super) struct FreshnessChecker<'a> {
    pub(super) flow: &'a ProgramFlowAnalysis,
    pub(super) nonce_schedules: &'a NonceScheduleInfo,
    pub(super) diags: &'a mut Vec<DiagnosticEnvelope>,
    pub(super) findings: Vec<KeyReuseFinding>,
    pub(super) current_target: Option<String>,
    pub(super) current_is_function: bool,
    pub(super) next_sample_id: SampleId,
    pub(super) next_var_version: usize,
    pub(super) lambda_call_depth: usize,
    /// When true (`@allow(two_time_pad)`), downgrade errors to warnings.
    pub(super) allow_two_time_pad: bool,
    /// Declared struct field names in order (for positional/named struct constructor tracking).
    pub(super) struct_fields: BTreeMap<String, Vec<String>>,
}

pub(crate) fn check_nonce_freshness_decls(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let flow = ProgramFlowAnalysis::new(&ir.ast);
    let nonce_schedules = analyze_nonce_schedules(&ir.ast.items);
    let mut root_consts = BTreeMap::new();
    collect_root_constants(&ir.ast.items, &mut root_consts);
    let mut struct_fields = BTreeMap::new();
    collect_struct_fields(&ir.ast.items, &mut struct_fields);
    let mut checker = FreshnessChecker {
        flow: &flow,
        nonce_schedules: &nonce_schedules,
        diags,
        findings: Vec::new(),
        current_target: None,
        current_is_function: false,
        next_sample_id: 0,
        next_var_version: 0,
        lambda_call_depth: 0,
        allow_two_time_pad: file_allows_two_time_pad(&ir.ast.source),
        struct_fields,
    };
    checker.check_items(&ir.ast.items, &[], &root_consts);
}

/// Scan declarations for `OneTimeMask` / `UniqueNonce` reuse findings without
/// emitting diagnostics (used by the Phase 6 `BRK-25` attack re-execution probe).
pub fn scan_key_reuse(ir: &TypedIr) -> Vec<KeyReuseFinding> {
    let flow = ProgramFlowAnalysis::new(&ir.ast);
    let nonce_schedules = analyze_nonce_schedules(&ir.ast.items);
    let mut root_consts = BTreeMap::new();
    collect_root_constants(&ir.ast.items, &mut root_consts);
    let mut struct_fields = BTreeMap::new();
    collect_struct_fields(&ir.ast.items, &mut struct_fields);
    let mut diags = Vec::new();
    let mut checker = FreshnessChecker {
        flow: &flow,
        nonce_schedules: &nonce_schedules,
        diags: &mut diags,
        findings: Vec::new(),
        current_target: None,
        current_is_function: false,
        next_sample_id: 0,
        next_var_version: 0,
        lambda_call_depth: 0,
        allow_two_time_pad: file_allows_two_time_pad(&ir.ast.source),
        struct_fields,
    };
    checker.check_items(&ir.ast.items, &[], &root_consts);
    checker.findings
}

fn collect_struct_fields(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, Vec<String>>) {
    for item in items {
        match &item.node {
            TopDecl::Struct { name, fields, .. } => {
                out.insert(
                    name.clone(),
                    fields.iter().map(|(fname, _)| fname.clone()).collect(),
                );
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => collect_struct_fields(body, out),
            _ => {}
        }
    }
}

fn collect_root_constants(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, i64>) {
    super::consts::collect_root_constants(items, out);
}

impl<'a> FreshnessChecker<'a> {
    pub(super) fn is_verified_schedule_sample(&self, var_name: &str) -> bool {
        let Some(target) = self.current_target.as_deref() else {
            return false;
        };
        self.current_is_function
            && self
                .nonce_schedules
                .verified_fn_samples
                .contains(&(target.to_string(), var_name.to_string()))
    }

    pub(super) fn bump_var_version(&mut self, name: &str, env: &mut NonceEnv) {
        if name != "_" {
            self.next_var_version += 1;
            env.var_versions
                .insert(name.to_string(), self.next_var_version);
        }
    }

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
                }
                | TopDecl::Algebra {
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
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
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
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Protocol { attrs, body, .. }
                | TopDecl::Functionality { attrs, body, .. } => {
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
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
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    let mut target_parts = prefix.to_vec();
                    target_parts.push(name.clone());
                    let prev_target = self.current_target.replace(target_parts.join("."));
                    let prev_is_fn = self.current_is_function;
                    self.current_is_function = false;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    // Populate setup state from body + statement patches before checking handlers
                    // so `OnHandler` reuse across `on query` handlers is detected (`AUD-IR-01`).
                    self.check_stmts(body, 0, &mut env, prefix);
                    for p in patches {
                        if let GamePatch::Stmt(s) = &p.node {
                            let slice = [Spanned::new(s.clone(), p.span)];
                            self.check_stmts(&slice, 0, &mut env, prefix);
                        }
                    }
                    for p in patches {
                        if let GamePatch::OnHandler {
                            args, body: hb, ..
                        } = &p.node
                        {
                            let mut henv = env.clone();
                            for a in args {
                                let mut ids = std::collections::BTreeSet::new();
                                crate::lower::collect_expr_idents(&a.node, &mut ids);
                                for id in ids {
                                    henv.bindings.remove(&id);
                                    henv.ct_bindings.remove(&id);
                                    self.bump_var_version(&id, &mut henv);
                                }
                            }
                            self.check_stmts(hb, 0, &mut henv, prefix);
                            env.absorb_sample_uses_only(&henv);
                        }
                    }
                    self.current_target = prev_target;
                    self.current_is_function = prev_is_fn;
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Assumption {
                    attrs, body, games, ..
                } => {
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.check_items(games, prefix, &local_consts);
                    self.allow_two_time_pad = prev_allow;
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
                        let prov = self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
                        if matches!(e.node, proofoven_syntax::Expr::InlineSample(_)) {
                            self.register_inline_sample(
                                &Pattern::Ident(name.clone()),
                                &e.node,
                                loop_depth,
                                env,
                            );
                        } else {
                            self.bind_pattern_from_prov(
                                &Pattern::Ident(name.clone()),
                                &prov,
                                env,
                            );
                        }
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
                ProtoStmt::OnHandler { args, body, .. } => {
                    let mut henv = env.clone();
                    for a in args {
                        let mut ids = std::collections::BTreeSet::new();
                        crate::lower::collect_expr_idents(&a.node, &mut ids);
                        for id in ids {
                            henv.bindings.remove(&id);
                            henv.ct_bindings.remove(&id);
                            self.bump_var_version(&id, &mut henv);
                        }
                    }
                    self.check_stmts(body, loop_depth, &mut henv, scope);
                    // Preserve cross-handler reuse on persistent `state:` pads/nonces (`AUD-IR-01`).
                    env.absorb_sample_uses_only(&henv);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.check_expr_prov(&msg.node, msg.span, &[], loop_depth, env, scope);
                    env.last_sent = Some(msg.node.clone());
                }
                ProtoStmt::Stmt(s) => {
                    let slice = [Spanned::new(s.clone(), item.span)];
                    self.check_stmts(&slice, loop_depth, env, scope);
                }
            }
        }
    }

    pub(super) fn register_inline_sample(
        &mut self,
        pattern: &Pattern,
        value_expr: &proofoven_syntax::Expr,
        loop_depth: usize,
        env: &mut NonceEnv,
    ) {
        let mut bound = Vec::new();
        collect_pattern_idents(pattern, &mut bound);
        if bound.is_empty() {
            return;
        }
        let first_name = bound[0].clone();
        let modulus = match value_expr {
            proofoven_syntax::Expr::InlineSample(inner) => {
                super::consts::parse_dist_modulus(&inner.node, &env.consts)
            }
            _ => super::consts::parse_dist_modulus(value_expr, &env.consts),
        };
        let verified = self.is_verified_schedule_sample(&first_name);
        let id = self.next_sample_id;
        self.next_sample_id += 1;
        env.samples.insert(
            id,
            super::types::NonceSampleInfo {
                var_name: first_name,
                loop_depth,
                modulus,
                sink_uses: Vec::new(),
                otp_plaintexts: Vec::new(),
                otp_ciphertexts: std::collections::BTreeSet::new(),
                verified_nonce_schedule: verified,
            },
        );
        for v in bound {
            env.bindings.insert(
                v.clone(),
                vec![super::types::Binding::must(
                    id,
                    super::types::SliceRange::full(),
                )],
            );
            env.ct_bindings.remove(&v);
            env.containers.remove(&v);
            env.container_cts.remove(&v);
            env.container_lens.remove(&v);
            env.lambdas.remove(&v);
            self.bump_var_version(&v, env);
        }
    }
}
