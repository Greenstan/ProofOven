use proofoven_syntax::{Expr, ProtoStmt, Spanned, Stmt, TopDecl};
use std::collections::BTreeSet;
use super::expr_predicates::is_zero_expr;
use super::lattice::{FlowVal, Label, pick_span};
use super::scheme_helpers::{collect_pattern_idents, has_secret_param_attr, is_secret_name};
use super::state::{InfoFlowAnalyzer, PcState, ScopeEnv};

pub(super) fn contains_non_fn_entry_decl(decls: &[Spanned<TopDecl>]) -> bool {
    for item in decls {
        match &item.node {
            TopDecl::Protocol { .. }
            | TopDecl::Scheme { .. }
            | TopDecl::Game { .. }
            | TopDecl::Theorem { .. }
            | TopDecl::ZkTx { .. } => return true,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if contains_non_fn_entry_decl(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_published_public_coins_in_proto(
    stmts: &[Spanned<ProtoStmt>],
    active_party: Option<&str>,
    out: &mut BTreeSet<(String, String)>,
) {
    for ps in stmts {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_published_public_coins_in_proto(body, active_party, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                collect_published_public_coins_in_stmts(body, Some(party.as_str()), out);
            }
            ProtoStmt::SendArrow { from, msg, .. } => {
                if is_verifier_party(from) {
                    collect_bare_challenge_idents(&msg.node, from, out);
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                collect_published_public_coins_in_stmts(body, active_party, out);
            }
            ProtoStmt::Stmt(s) => {
                collect_published_public_coins_in_stmt(s, active_party, out);
            }
            ProtoStmt::State(_) => {}
        }
    }
}

fn collect_published_public_coins_in_stmts(
    stmts: &[Spanned<Stmt>],
    active_party: Option<&str>,
    out: &mut BTreeSet<(String, String)>,
) {
    for s in stmts {
        collect_published_public_coins_in_stmt(&s.node, active_party, out);
    }
}

fn collect_published_public_coins_in_stmt(
    stmt: &Stmt,
    active_party: Option<&str>,
    out: &mut BTreeSet<(String, String)>,
) {
    match stmt {
        Stmt::Send { msg, .. } => {
            if let Some(p) = active_party {
                if is_verifier_party(p) {
                    collect_bare_challenge_idents(&msg.node, p, out);
                }
            }
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_published_public_coins_in_stmts(then_branch, active_party, out);
            if let Some(eb) = else_branch {
                collect_published_public_coins_in_stmts(eb, active_party, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, b) in arms {
                collect_published_public_coins_in_stmts(b, active_party, out);
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            collect_published_public_coins_in_stmts(body, active_party, out);
        }
        _ => {}
    }
}

fn collect_bare_challenge_idents(expr: &Expr, party: &str, out: &mut BTreeSet<(String, String)>) {
    match expr {
        Expr::Ident(name) if is_public_coin_challenge_name(name) => {
            out.insert((party.to_string(), name.clone()));
        }
        Expr::Tuple(elems) => {
            for e in elems {
                collect_bare_challenge_idents(&e.node, party, out);
            }
        }
        _ => {}
    }
}

fn is_verifier_party(party: &str) -> bool {
    matches!(party, "V" | "Verifier" | "verifier")
}

fn is_public_coin_challenge_name(var: &str) -> bool {
    matches!(
        var.to_ascii_lowercase().as_str(),
        "c" | "e" | "chal" | "challenge"
    )
}

pub(super) fn collect_assigned_and_aborts_in_proto(
    stmts: &[Spanned<ProtoStmt>],
    assigned: &mut BTreeSet<String>,
    has_abort: &mut bool,
) {
    for ps in stmts {
        match &ps.node {
            ProtoStmt::State(entries) => {
                for (k, _) in entries {
                    assigned.insert(k.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_assigned_and_aborts_in_proto(body, assigned, has_abort);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                collect_assigned_and_aborts_in_stmts(body, assigned, has_abort);
            }
            ProtoStmt::Stmt(s) => collect_assigned_and_aborts_in_stmt(s, assigned, has_abort),
            ProtoStmt::SendArrow { .. } => {}
        }
    }
}

pub(super) fn collect_assigned_and_aborts_in_stmts(
    stmts: &[Spanned<Stmt>],
    assigned: &mut BTreeSet<String>,
    has_abort: &mut bool,
) {
    for s in stmts {
        collect_assigned_and_aborts_in_stmt(&s.node, assigned, has_abort);
    }
}

fn collect_assigned_and_aborts_in_stmt(
    stmt: &Stmt,
    assigned: &mut BTreeSet<String>,
    has_abort: &mut bool,
) {
    match stmt {
        Stmt::Assign { pattern, .. }
        | Stmt::Sample { pattern, .. }
        | Stmt::Recv { pattern, .. } => {
            let mut ids = Vec::new();
            collect_pattern_idents(pattern, &mut ids);
            assigned.extend(ids);
        }
        Stmt::Abort(_) | Stmt::Verify { .. } | Stmt::Assert { .. } => {
            *has_abort = true;
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_assigned_and_aborts_in_stmts(then_branch, assigned, has_abort);
            if let Some(eb) = else_branch {
                collect_assigned_and_aborts_in_stmts(eb, assigned, has_abort);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, b) in arms {
                collect_assigned_and_aborts_in_stmts(b, assigned, has_abort);
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            collect_assigned_and_aborts_in_stmts(body, assigned, has_abort);
        }
        _ => {}
    }
}

impl InfoFlowAnalyzer {
    // -----------------------------------------------------------------------
    // Entry Traversal
    // -----------------------------------------------------------------------

    pub(super) fn visit_top_decls(&mut self, decls: &[Spanned<TopDecl>]) {
        self.emit_effects = true;
        self.compute_fn_effects();
        self.visit_top_decls_inner(decls);
    }

    fn visit_top_decls_inner(&mut self, decls: &[Spanned<TopDecl>]) {
        for item in decls {
            match &item.node {
                TopDecl::Module { name, body, .. }
                | TopDecl::Scheme { name, body, .. }
                | TopDecl::Algebra { name, body, .. } => {
                    self.module_stack.push(name.clone());
                    self.visit_top_decls_inner(body);
                    self.module_stack.pop();
                }
                TopDecl::Impl { path, body, .. } => {
                    let prev_len = self.module_stack.len();
                    self.module_stack.extend(path.iter().cloned());
                    self.visit_top_decls_inner(body);
                    self.module_stack.truncate(prev_len);
                }
                TopDecl::Protocol {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    let mut env = ScopeEnv::default();
                    let param_names: BTreeSet<String> =
                        params.iter().map(|p| p.name.clone()).collect();
                    let scope = self.module_stack.clone();
                    let mut structural_secrets = BTreeSet::new();
                    let mut visited_fns = BTreeSet::new();
                    self.collect_secret_params_in_proto(
                        body,
                        &param_names,
                        &scope,
                        &mut structural_secrets,
                        &mut visited_fns,
                    );
                    let prev_pub_coins = std::mem::take(&mut self.published_public_coins);
                    collect_published_public_coins_in_proto(
                        body,
                        None,
                        &mut self.published_public_coins,
                    );
                    for p in params {
                        let mut fvis = BTreeSet::new();
                        let type_is_secret = p
                            .ty
                            .as_ref()
                            .is_some_and(|t| self.is_secret_type_resolved(t, &scope, &mut fvis));
                        let force_secret = has_secret_param_attr(attrs, &p.name)
                            || structural_secrets.contains(&p.name)
                            || is_secret_name(&p.name);
                        let val = if let Some(ty) = &p.ty {
                            let mut fv_vis = BTreeSet::new();
                            let typed_val = self.flow_val_for_type(ty, &p.name, &scope, &mut fv_vis);
                            if force_secret && typed_val.label() != Label::Secret {
                                self.secret_vars.insert(p.name.clone());
                                FlowVal::secret(Some(p.name.clone()))
                            } else {
                                if type_is_secret || typed_val.label() == Label::Secret {
                                    self.secret_vars.insert(p.name.clone());
                                }
                                typed_val
                            }
                        } else if force_secret {
                            self.secret_vars.insert(p.name.clone());
                            FlowVal::secret(Some(p.name.clone()))
                        } else {
                            FlowVal::public()
                        };
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &scope, &mut env);
                    }
                    let qualified_proto = if scope.is_empty() {
                        name.clone()
                    } else {
                        format!("{}.{name}", scope.join("."))
                    };
                    let prev_proto = self.active_protocol.replace(qualified_proto.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    let prev_term = self.call_term_pc.take();
                    self.visit_proto_stmts(&qualified_proto, body, &mut env, PcState::PUBLIC);
                    self.call_term_pc = prev_term;
                    self.stmt_consumed_masks = prev_consumed;
                    self.active_protocol = prev_proto;
                    self.published_public_coins = prev_pub_coins;
                }
                TopDecl::ZkTx {
                    name,
                    public_params,
                    private_params,
                    state,
                    requires,
                    ..
                } => {
                    let scope = self.module_stack.clone();
                    let mut env = ScopeEnv::default();
                    for p in public_params {
                        let val = if let Some(ty) = &p.ty {
                            let mut fv_vis = BTreeSet::new();
                            self.flow_val_for_type(ty, &p.name, &scope, &mut fv_vis)
                        } else {
                            FlowVal::public()
                        };
                        if val.label() == Label::Secret {
                            self.secret_vars.insert(p.name.clone());
                        }
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &scope, &mut env);
                    }
                    for p in private_params {
                        env.set_overwrite(&p.name, FlowVal::secret(Some(p.name.clone())));
                        self.mark_param_metadata(p, &scope, &mut env);
                        self.secret_vars.insert(p.name.clone());
                    }
                    let qualified_zk = if scope.is_empty() {
                        name.clone()
                    } else {
                        format!("{}.{name}", scope.join("."))
                    };
                    let prev_proto = self.active_protocol.replace(qualified_zk.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    let prev_term = self.call_term_pc.take();
                    for (k, v) in state {
                        let prev_span = self.current_span;
                        self.current_span = pick_span(v.span, prev_span);
                        let val = self.eval_expr_val(&v.node, &env, PcState::PUBLIC);
                        self.current_span = prev_span;
                        self.commit_consumed_masks(&mut env);
                        if val.label() == Label::Secret {
                            self.secret_vars.insert(k.clone());
                        }
                        let mut stored = val;
                        if is_zero_expr(&v.node) {
                            stored.is_known_zero = true;
                        }
                        env.set_overwrite(k, stored);
                    }
                    self.visit_stmts(&qualified_zk, None, requires, &mut env, PcState::PUBLIC);
                    self.call_term_pc = prev_term;
                    self.stmt_consumed_masks = prev_consumed;
                    self.active_protocol = prev_proto;
                }
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    // When a file declares at least one protocol, scheme, game, theorem,
                    // or zk_tx, skip uncalled standalone `fn` definitions (reachable ones
                    // are analyzed context-sensitively from their entry points).
                    if self.has_non_fn_entry_decl {
                        continue;
                    }
                    let scope = self.module_stack.clone();
                    let mut env = ScopeEnv::default();
                    for p in params {
                        let mut fvis = BTreeSet::new();
                        let type_is_secret = p
                            .ty
                            .as_ref()
                            .is_some_and(|t| self.is_secret_type_resolved(t, &scope, &mut fvis));
                        let force_secret = has_secret_param_attr(attrs, &p.name)
                            || is_secret_name(&p.name);
                        let val = if let Some(ty) = &p.ty {
                            let mut fv_vis = BTreeSet::new();
                            let typed_val = self.flow_val_for_type(ty, &p.name, &scope, &mut fv_vis);
                            if force_secret && typed_val.label() != Label::Secret {
                                self.secret_vars.insert(p.name.clone());
                                FlowVal::secret(Some(p.name.clone()))
                            } else {
                                if type_is_secret || typed_val.label() == Label::Secret {
                                    self.secret_vars.insert(p.name.clone());
                                }
                                typed_val
                            }
                        } else if force_secret {
                            self.secret_vars.insert(p.name.clone());
                            FlowVal::secret(Some(p.name.clone()))
                        } else {
                            FlowVal::public()
                        };
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &scope, &mut env);
                    }
                    let qualified_fn = if scope.is_empty() {
                        name.clone()
                    } else {
                        format!("{}.{name}", scope.join("."))
                    };
                    let prev_proto = self.active_protocol.replace(qualified_fn.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    let prev_term = self.call_term_pc.take();
                    self.visit_stmts(&qualified_fn, None, body, &mut env, PcState::PUBLIC);
                    self.call_term_pc = prev_term;
                    self.stmt_consumed_masks = prev_consumed;
                    self.active_protocol = prev_proto;
                }
                _ => {}
            }
        }
    }
}
