use proofoven_syntax::{Pattern, Span, Stmt};
use std::collections::BTreeSet;
use super::expr_predicates::{is_literal_expr, is_zero_expr_in_env};
use super::lattice::{FlowKind, FlowVal, Label, join_opt_pc, join_owned_pc, join_pc, merge_env, pick_span};
use super::scheme_helpers::{collect_pattern_idents, is_secret_name};
use super::state::{BlockOutcome, InfoFlowAnalyzer, MAX_LOOP_FIXPOINT_ITERS, OwnedPc, PcState, ScopeEnv};

impl InfoFlowAnalyzer {
    pub(super) fn visit_stmt_inner(
        &mut self,
        proto: &str,
        party: Option<&str>,
        stmt: &Stmt,
        stmt_span: Span,
        env: &mut ScopeEnv,
        pc: PcState<'_>,
    ) -> BlockOutcome {
        match stmt {
            Stmt::Assign {
                pattern,
                ty,
                value,
            } => {
                let mut val = self.eval_expr_val(&value.node, env, pc);
                self.commit_consumed_masks(env);
                let scope = self.module_stack.clone();
                if let Some(annot_ty) = ty {
                    let mut fvis = BTreeSet::new();
                    if self.is_secret_type_resolved(annot_ty, &scope, &mut fvis)
                        && val.label() != Label::Declassified
                    {
                        let orig = val.secret_origin().map(str::to_string).or_else(|| {
                            let mut ids = Vec::new();
                            collect_pattern_idents(pattern, &mut ids);
                            ids.into_iter().next()
                        });
                        if matches!(val.kind, FlowKind::Record(..)) {
                            let mut fv_vis = BTreeSet::new();
                            let typed_val = self.flow_val_for_type(
                                annot_ty,
                                orig.as_deref().unwrap_or("secret"),
                                &scope,
                                &mut fv_vis,
                            );
                            val = FlowVal::join(&val, &typed_val);
                        } else {
                            val = FlowVal::secret(orig);
                        }
                    }
                }
                if val.label() == Label::Declassified && self.emit_effects {
                    for id in self.collect_declassified_idents(&value.node, env, &scope) {
                        self.declassified_vars.insert(id);
                    }
                }
                if is_zero_expr_in_env(&value.node, env) {
                    val.is_known_zero = true;
                }
                if is_literal_expr(&value.node) {
                    val.is_known_constant = true;
                }
                if !pc.is_secret() && self.is_verified_pow_generator(&value.node, env) {
                    val.is_verified_generator = true;
                }
                let (is_crypto, is_pk) = self.is_trusted_crypto_init(&value.node, env, &scope);
                self.bind_pattern_val(pattern, &val, env, pc, true);
                if let Pattern::Ident(name) = pattern {
                    if is_crypto {
                        env.trusted_crypto_owners.insert(name.clone());
                        if is_pk {
                            env.pk_crypto_owners.insert(name.clone());
                        }
                    }
                }
                BlockOutcome::normal()
            }
            Stmt::Sample { pattern, dist, .. } => {
                let (is_hiding, dist_is_secret) = self.eval_sample_dist(&dist.node, env, pc);
                self.commit_consumed_masks(env);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for var in bound {
                    let is_pub_coin = party.is_some_and(|p| {
                        self.published_public_coins
                            .contains(&(p.to_string(), var.clone()))
                    });
                    let mut val = if is_hiding {
                        // Calls like `(C_r, wit) <-$ enc.encrypt_batch(...)` produce public
                        // ciphertexts/proofs alongside optional secret witness components.
                        if is_secret_name(&var) {
                            FlowVal::secret(Some(var.clone()))
                        } else {
                            FlowVal::public()
                        }
                    } else if is_pub_coin {
                        // Verifier challenge that is actually published bare in this protocol.
                        FlowVal::public()
                    } else {
                        // Direct random sampling (`r <-$ Z_q`, `k <-$ uniform(...)`) creates
                        // a fresh secret coin / one-time pad mask.
                        FlowVal::secret(Some(var.clone()))
                    };
                    val = val.apply_pc(pc.label, pc.origin);
                    // Fresh random sampling yields an unnarrowed full-domain secret mask.
                    if !is_hiding && !is_pub_coin && !pc.is_secret() && !dist_is_secret {
                        val.is_narrowed = false;
                        let mid = self.alloc_mask_id(&var, pick_span(dist.span, stmt_span));
                        env.spent_masks.remove(&mid);
                        val.mask_id = Some(mid);
                    }
                    if val.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(var.clone());
                    }
                    env.set_overwrite(&var, val);
                }
                BlockOutcome::normal()
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let val = self.eval_expr_val(&source.node, env, pc);
                self.commit_consumed_masks(env);
                self.bind_pattern_val(pattern, &val, env, pc, true);
                BlockOutcome::normal()
            }
            Stmt::Send { msg, to } => {
                let sink = format!("send({to})");
                let fallback = pick_span(msg.span, stmt_span);
                self.check_sink_spanned(proto, &sink, msg, fallback, env, pc);
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Output(expr) => {
                let fallback = pick_span(expr.span, stmt_span);
                self.check_sink_spanned(proto, "output", expr, fallback, env, pc);
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Leak(args) => {
                for arg in args {
                    let fallback = pick_span(arg.value.span, stmt_span);
                    self.check_sink_spanned(proto, "leak", &arg.value, fallback, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                self.commit_consumed_masks(env);
                let joined = join_pc(pc, &cond_val, &cond.node, env);
                let abort = if joined.is_secret() {
                    Some(joined)
                } else {
                    None
                };
                BlockOutcome {
                    terminated: false,
                    term_pc: abort.clone(),
                    abort_pc: abort,
                }
            }
            Stmt::Return(opt_expr) => {
                if let Some(expr) = opt_expr {
                    let val = self.eval_expr_val(&expr.node, env, pc);
                    self.commit_consumed_masks(env);
                    self.record_return(val);
                }
                BlockOutcome {
                    terminated: true,
                    term_pc: if pc.is_secret() {
                        Some(OwnedPc::from_pc(pc))
                    } else {
                        None
                    },
                    abort_pc: None,
                }
            }
            Stmt::Abort(_) => {
                let abort = if pc.is_secret() {
                    Some(OwnedPc::from_pc(pc))
                } else {
                    None
                };
                BlockOutcome {
                    terminated: true,
                    term_pc: abort.clone(),
                    abort_pc: abort,
                }
            }
            Stmt::Break(opt_expr) => {
                if let Some(expr) = opt_expr {
                    let _ = self.eval_expr_val(&expr.node, env, pc);
                    self.commit_consumed_masks(env);
                }
                BlockOutcome {
                    terminated: true,
                    term_pc: if pc.is_secret() {
                        Some(OwnedPc::from_pc(pc))
                    } else {
                        None
                    },
                    abort_pc: None,
                }
            }
            Stmt::Continue => BlockOutcome {
                terminated: true,
                term_pc: if pc.is_secret() {
                    Some(OwnedPc::from_pc(pc))
                } else {
                    None
                },
                abort_pc: None,
            },
            Stmt::For { var, iter, body } => {
                let iter_val = self.eval_expr_val(&iter.node, env, pc);
                let iter_call_term = self.call_term_pc.take();
                self.commit_consumed_masks(env);
                let mut loop_pc = join_pc(pc, &iter_val, &iter.node, env);
                if let Some(tpc) = &iter_call_term {
                    loop_pc = join_owned_pc(&loop_pc, tpc);
                }
                let elem_val = iter_val
                    .as_scalar()
                    .apply_pc(loop_pc.label, loop_pc.origin.as_deref());

                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.in_loop_fixpoint += 1;
                self.fixpoint_epoch_counter += 1;
                let prev_epoch = self.current_fixpoint_epoch;
                self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                let mut iter_env = env.clone();
                let mut loop_term_pc: Option<OwnedPc> = iter_call_term.clone();
                let mut loop_abort_pc: Option<OwnedPc> = iter_call_term;
                let mut converged = false;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let before_term = loop_term_pc.clone();
                    let before_abort = loop_abort_pc.clone();
                    let mut body_env = iter_env.clone();
                    self.bind_pattern_val(var, &elem_val, &mut body_env, loop_pc.as_ref(), true);
                    let out =
                        self.visit_stmts(proto, party, body, &mut body_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before
                        && loop_term_pc == before_term
                        && loop_abort_pc == before_abort
                    {
                        converged = true;
                        break;
                    }
                }
                if !converged {
                    self.fail_closed_non_convergent_stmt_loop(
                        body,
                        &mut iter_env,
                        &mut loop_term_pc,
                        &mut loop_abort_pc,
                    );
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let mut final_env = iter_env.clone();
                    self.bind_pattern_val(var, &elem_val, &mut final_env, loop_pc.as_ref(), true);
                    let out =
                        self.visit_stmts(proto, party, body, &mut final_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                self.current_fixpoint_epoch = prev_epoch;
                self.in_loop_fixpoint -= 1;
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                    abort_pc: loop_abort_pc,
                }
            }
            Stmt::While { cond, body, .. } => {
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.in_loop_fixpoint += 1;
                self.fixpoint_epoch_counter += 1;
                let prev_epoch = self.current_fixpoint_epoch;
                self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                let mut iter_env = env.clone();
                let mut loop_pc = OwnedPc::from_pc(pc);
                let mut loop_term_pc: Option<OwnedPc> = None;
                let mut loop_abort_pc: Option<OwnedPc> = None;
                let mut converged = false;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let before_pc = loop_pc.clone();
                    let before_term = loop_term_pc.clone();
                    let before_abort = loop_abort_pc.clone();
                    let cond_val = self.eval_expr_val(&cond.node, &iter_env, pc);
                    let cond_call_term = self.call_term_pc.take();
                    self.commit_consumed_masks(&mut iter_env);
                    loop_pc = join_pc(loop_pc.as_ref(), &cond_val, &cond.node, &iter_env);
                    if let Some(tpc) = cond_call_term {
                        loop_pc = join_owned_pc(&loop_pc, &tpc);
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &tpc));
                    }
                    let mut body_env = iter_env.clone();
                    let out =
                        self.visit_stmts(proto, party, body, &mut body_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before
                        && loop_pc == before_pc
                        && loop_term_pc == before_term
                        && loop_abort_pc == before_abort
                    {
                        converged = true;
                        break;
                    }
                }
                if !converged {
                    self.fail_closed_non_convergent_stmt_loop(
                        body,
                        &mut iter_env,
                        &mut loop_term_pc,
                        &mut loop_abort_pc,
                    );
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let cond_val = self.eval_expr_val(&cond.node, &iter_env, pc);
                    let cond_call_term = self.call_term_pc.take();
                    self.commit_consumed_masks(&mut iter_env);
                    loop_pc = join_pc(loop_pc.as_ref(), &cond_val, &cond.node, &iter_env);
                    if let Some(tpc) = cond_call_term {
                        loop_pc = join_owned_pc(&loop_pc, &tpc);
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &tpc));
                    }
                    let mut final_env = iter_env.clone();
                    let out =
                        self.visit_stmts(proto, party, body, &mut final_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                self.current_fixpoint_epoch = prev_epoch;
                self.in_loop_fixpoint -= 1;
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                    abort_pc: loop_abort_pc,
                }
            }
            Stmt::Loop { body } => {
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.in_loop_fixpoint += 1;
                self.fixpoint_epoch_counter += 1;
                let prev_epoch = self.current_fixpoint_epoch;
                self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                let mut iter_env = env.clone();
                let mut loop_term_pc: Option<OwnedPc> = None;
                let mut loop_abort_pc: Option<OwnedPc> = None;
                let mut converged = false;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let before_term = loop_term_pc.clone();
                    let before_abort = loop_abort_pc.clone();
                    let mut body_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut body_env, pc);
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before
                        && loop_term_pc == before_term
                        && loop_abort_pc == before_abort
                    {
                        converged = true;
                        break;
                    }
                }
                if !converged {
                    self.fail_closed_non_convergent_stmt_loop(
                        body,
                        &mut iter_env,
                        &mut loop_term_pc,
                        &mut loop_abort_pc,
                    );
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let mut final_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut final_env, pc);
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                self.current_fixpoint_epoch = prev_epoch;
                self.in_loop_fixpoint -= 1;
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                    abort_pc: loop_abort_pc,
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                let cond_call_term = self.call_term_pc.take();
                self.commit_consumed_masks(env);
                let mut branch_pc = join_pc(pc, &cond_val, &cond.node, env);
                if let Some(tpc) = &cond_call_term {
                    branch_pc = join_owned_pc(&branch_pc, tpc);
                }
                let mut then_env = env.clone();
                let then_out =
                    self.visit_stmts(proto, party, then_branch, &mut then_env, branch_pc.as_ref());
                let (else_out, else_env_opt) = if let Some(eb) = else_branch {
                    let mut else_env = env.clone();
                    let out =
                        self.visit_stmts(proto, party, eb, &mut else_env, branch_pc.as_ref());
                    (out, Some(else_env))
                } else {
                    (BlockOutcome::normal(), None)
                };

                let mut out_term_pc: Option<OwnedPc> = cond_call_term.clone();
                let mut out_abort_pc: Option<OwnedPc> = cond_call_term;
                if let Some(tpc) = then_out.term_pc {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                }
                if let Some(tpc) = else_out.term_pc {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                }
                if let Some(apc) = then_out.abort_pc {
                    out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &apc));
                }
                if let Some(apc) = else_out.abort_pc {
                    out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &apc));
                }

                if then_out.terminated && else_out.terminated {
                    if branch_pc.is_secret() {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &branch_pc));
                    }
                    return BlockOutcome {
                        terminated: true,
                        term_pc: out_term_pc,
                        abort_pc: out_abort_pc,
                    };
                }
                if then_out.terminated || else_out.terminated {
                    if branch_pc.is_secret() {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &branch_pc));
                    }
                    if !then_out.terminated {
                        merge_env(env, &then_env);
                    }
                    if !else_out.terminated {
                        if let Some(else_env) = &else_env_opt {
                            merge_env(env, else_env);
                        }
                    }
                } else {
                    merge_env(env, &then_env);
                    if let Some(else_env) = &else_env_opt {
                        merge_env(env, else_env);
                    }
                }
                BlockOutcome {
                    terminated: false,
                    term_pc: out_term_pc,
                    abort_pc: out_abort_pc,
                }
            }
            Stmt::Match { scrutinee, arms } => {
                let scrut_val = self.eval_expr_val(&scrutinee.node, env, pc);
                let scrut_call_term = self.call_term_pc.take();
                self.commit_consumed_masks(env);
                let mut arm_pc = join_pc(pc, &scrut_val, &scrutinee.node, env);
                if let Some(tpc) = &scrut_call_term {
                    arm_pc = join_owned_pc(&arm_pc, tpc);
                }
                let pat_val = scrut_val
                    .as_scalar()
                    .apply_pc(arm_pc.label, arm_pc.origin.as_deref());
                let base = env.clone();
                let mut any_terminated = false;
                let mut all_terminated = !arms.is_empty();
                let mut out_term_pc: Option<OwnedPc> = scrut_call_term.clone();
                let mut out_abort_pc: Option<OwnedPc> = scrut_call_term;
                for (pat, arm_body) in arms {
                    let mut arm_env = base.clone();
                    self.bind_pattern_val(pat, &pat_val, &mut arm_env, arm_pc.as_ref(), true);
                    let out =
                        self.visit_stmts(proto, party, arm_body, &mut arm_env, arm_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &apc));
                    }
                    if out.terminated {
                        any_terminated = true;
                    } else {
                        all_terminated = false;
                        merge_env(env, &arm_env);
                    }
                }
                if any_terminated && arm_pc.is_secret() {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &arm_pc));
                }
                let exhaustive = arms
                    .iter()
                    .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
                BlockOutcome {
                    terminated: all_terminated && exhaustive,
                    term_pc: out_term_pc,
                    abort_pc: out_abort_pc,
                }
            }
            Stmt::Expr(e) => {
                let scope = self.module_stack.clone();
                if !pc.is_secret()
                    && self.is_effective_declassify_call(&e.node, env, &scope)
                    && self.emit_effects
                {
                    let _ = self.eval_expr_val(&e.node, env, pc);
                    self.commit_consumed_masks(env);
                    for id in self.collect_declassified_idents(&e.node, env, &scope) {
                        self.declassified_vars.insert(id.clone());
                        env.set_overwrite(id, FlowVal::declassified(None));
                    }
                } else {
                    // Execute bare call expressions (e.g. `helper_sink(secret)`) so
                    // callee sink effects are emitted context-sensitively.
                    let _ = self.eval_expr_val(&e.node, env, pc);
                    self.commit_consumed_masks(env);
                }
                BlockOutcome::normal()
            }
            Stmt::Yield(e) | Stmt::StepRound { round: e } | Stmt::Deliver { msg: e, .. } => {
                let _ = self.eval_expr_val(&e.node, env, pc);
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    let _ = self.eval_expr_val(&e.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Plot { args } => {
                for a in args {
                    let _ = self.eval_expr_val(&a.value.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Time { expr, iters, .. } => {
                let _ = self.eval_expr_val(&expr.node, env, pc);
                if let Some(it) = iters {
                    let _ = self.eval_expr_val(&it.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::BigO { target, vary } => {
                let _ = self.eval_expr_val(&target.node, env, pc);
                for (_, v) in vary {
                    let _ = self.eval_expr_val(&v.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
        }
    }
}
