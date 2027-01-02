use proofoven_syntax::{Expr, Pattern, ProtoStmt, Span, Spanned, Stmt};
use std::collections::BTreeSet;
use super::entry::{collect_assigned_and_aborts_in_proto, collect_assigned_and_aborts_in_stmts};
use super::expr_predicates::is_zero_expr_in_env;
use super::lattice::{FlowKind, FlowVal, Label, join_opt_pc, join_owned_pc, join_pc, merge_env, pick_span};
use super::state::{BlockOutcome, InfoFlowAnalyzer, MAX_LOOP_FIXPOINT_ITERS, OwnedPc, PcState, ScopeEnv};

impl InfoFlowAnalyzer {
    // -----------------------------------------------------------------------
    // Protocol / Statement Traversal with Program-Counter (`pc`) Tracking
    // -----------------------------------------------------------------------

    pub(super) fn visit_proto_stmts(
        &mut self,
        proto: &str,
        stmts: &[Spanned<ProtoStmt>],
        env: &mut ScopeEnv,
        pc: PcState<'_>,
    ) -> BlockOutcome {
        let mut cur_pc = OwnedPc::from_pc(pc);
        let mut term_pc: Option<OwnedPc> = None;
        let mut abort_pc: Option<OwnedPc> = None;
        for ps in stmts {
            let prev_span = self.current_span;
            self.current_span = pick_span(ps.span, prev_span);
            let step_out = match &ps.node {
                ProtoStmt::State(entries) => {
                    for (k, v) in entries {
                        let prev_t = self.call_term_pc.take();
                        let val = self.eval_expr_val(&v.node, env, cur_pc.as_ref());
                        let ct = self.call_term_pc.take();
                        self.call_term_pc = prev_t;
                        self.commit_consumed_masks(env);
                        let mut stored = val;
                        if is_zero_expr_in_env(&v.node, env) {
                            stored.is_known_zero = true;
                        }
                        if stored.label() == Label::Secret && self.emit_effects {
                            self.secret_vars.insert(k.clone());
                        }
                        let scope = self.module_stack.clone();
                        let (is_crypto, is_pk) = self.is_trusted_crypto_init(&v.node, env, &scope);
                        if self.is_verified_pow_generator(&v.node, env) {
                            stored.is_verified_generator = true;
                        }
                        env.set_overwrite(k, stored);
                        if is_crypto {
                            env.trusted_crypto_owners.insert(k.clone());
                            if is_pk {
                                env.pk_crypto_owners.insert(k.clone());
                            }
                        }
                        if let Some(tpc) = ct {
                            abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &tpc));
                            term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
                            cur_pc = join_owned_pc(&cur_pc, &tpc);
                        }
                    }
                    BlockOutcome::normal()
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.visit_proto_stmts(proto, body, env, cur_pc.as_ref())
                }
                ProtoStmt::LoopRound { var, range, body } => {
                    let prev_t = self.call_term_pc.take();
                    let range_val = self.eval_expr_val(&range.node, env, cur_pc.as_ref());
                    let ct = self.call_term_pc.take();
                    self.call_term_pc = prev_t;
                    self.commit_consumed_masks(env);
                    let mut loop_pc = join_pc(cur_pc.as_ref(), &range_val, &range.node, env);
                    if let Some(tpc) = &ct {
                        loop_pc = join_owned_pc(&loop_pc, tpc);
                    }
                    let elem_val =
                        FlowVal::public().apply_pc(loop_pc.label, loop_pc.origin.as_deref());

                    let prev_emit = self.emit_effects;
                    self.emit_effects = false;
                    self.in_loop_fixpoint += 1;
                    self.fixpoint_epoch_counter += 1;
                    let prev_epoch = self.current_fixpoint_epoch;
                    self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                    let mut iter_env = env.clone();
                    let mut loop_term_pc: Option<OwnedPc> = ct.clone();
                    let mut loop_abort_pc: Option<OwnedPc> = ct;
                    let mut converged = false;
                    for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                        let before = iter_env.clone();
                        let before_term = loop_term_pc.clone();
                        let before_abort = loop_abort_pc.clone();
                        let mut body_env = iter_env.clone();
                        let prev_var = body_env.labels.insert(var.clone(), elem_val.clone());
                        let was_bound = body_env.locally_bound.insert(var.clone());
                        let out =
                            self.visit_proto_stmts(proto, body, &mut body_env, loop_pc.as_ref());
                        if let Some(old) = prev_var {
                            body_env.labels.insert(var.clone(), old);
                        } else {
                            body_env.labels.remove(var);
                        }
                        if !was_bound {
                            body_env.locally_bound.remove(var);
                        }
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
                        self.fail_closed_non_convergent_proto_loop(
                            body,
                            &mut iter_env,
                            &mut loop_term_pc,
                            &mut loop_abort_pc,
                        );
                    }

                    self.emit_effects = prev_emit;
                    if self.emit_effects {
                        let mut final_env = iter_env.clone();
                        let prev_var = final_env.labels.insert(var.clone(), elem_val);
                        let was_bound = final_env.locally_bound.insert(var.clone());
                        let out =
                            self.visit_proto_stmts(proto, body, &mut final_env, loop_pc.as_ref());
                        if let Some(old) = prev_var {
                            final_env.labels.insert(var.clone(), old);
                        } else {
                            final_env.labels.remove(var);
                        }
                        if !was_bound {
                            final_env.locally_bound.remove(var);
                        }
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
                ProtoStmt::PartyBlock { party, body } => {
                    self.visit_stmts(proto, Some(party.as_str()), body, env, cur_pc.as_ref())
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    let sink = format!("{from} -> {to}");
                    let fallback = pick_span(msg.span, ps.span);
                    let prev_t = self.call_term_pc.take();
                    self.check_sink_spanned(proto, &sink, msg, fallback, env, cur_pc.as_ref());
                    let ct = self.call_term_pc.take();
                    self.call_term_pc = prev_t;
                    self.commit_consumed_masks(env);
                    BlockOutcome {
                        terminated: false,
                        term_pc: ct.clone(),
                        abort_pc: ct,
                    }
                }
                ProtoStmt::OnHandler { guard, body, .. } => {
                    let mut handler_pc = OwnedPc::from_pc(cur_pc.as_ref());
                    let mut handler_abort = None;
                    if let Some(g) = guard {
                        let prev_t = self.call_term_pc.take();
                        let g_val = self.eval_expr_val(&g.node, env, cur_pc.as_ref());
                        let ct = self.call_term_pc.take();
                        self.call_term_pc = prev_t;
                        self.commit_consumed_masks(env);
                        handler_pc = join_pc(cur_pc.as_ref(), &g_val, &g.node, env);
                        if let Some(tpc) = ct {
                            handler_pc = join_owned_pc(&handler_pc, &tpc);
                            handler_abort = Some(tpc);
                        }
                    }
                    let mut handler_env = env.clone();
                    let _ =
                        self.visit_stmts(proto, None, body, &mut handler_env, handler_pc.as_ref());
                    BlockOutcome {
                        terminated: false,
                        term_pc: handler_abort.clone(),
                        abort_pc: handler_abort,
                    }
                }
                ProtoStmt::Stmt(s) => {
                    self.visit_stmt(proto, None, s, ps.span, env, cur_pc.as_ref())
                }
            };
            self.current_span = prev_span;
            if let Some(tpc) = step_out.term_pc {
                cur_pc = join_owned_pc(&cur_pc, &tpc);
                term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
            }
            if let Some(apc) = step_out.abort_pc {
                abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
            }
            if step_out.terminated {
                return BlockOutcome {
                    terminated: true,
                    term_pc,
                    abort_pc,
                };
            }
        }
        BlockOutcome {
            terminated: false,
            term_pc,
            abort_pc,
        }
    }

    fn fail_closed_non_convergent_proto_loop(
        &self,
        body: &[Spanned<ProtoStmt>],
        env: &mut ScopeEnv,
        term_pc: &mut Option<OwnedPc>,
        abort_pc: &mut Option<OwnedPc>,
    ) {
        let mut assigned = BTreeSet::new();
        let mut has_abort = false;
        collect_assigned_and_aborts_in_proto(body, &mut assigned, &mut has_abort);
        let taint = FlowVal::secret(Some("<loop_non_convergent>".to_string()));
        for name in assigned {
            env.set_overwrite(name, taint.clone());
        }
        if has_abort {
            let apc = OwnedPc {
                label: Label::Secret,
                origin: Some("<loop_non_convergent>".to_string()),
            };
            *term_pc = Some(join_opt_pc(term_pc.as_ref(), &apc));
            *abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
        }
    }

    pub(super) fn fail_closed_non_convergent_stmt_loop(
        &self,
        body: &[Spanned<Stmt>],
        env: &mut ScopeEnv,
        term_pc: &mut Option<OwnedPc>,
        abort_pc: &mut Option<OwnedPc>,
    ) {
        let mut assigned = BTreeSet::new();
        let mut has_abort = false;
        collect_assigned_and_aborts_in_stmts(body, &mut assigned, &mut has_abort);
        let taint = FlowVal::secret(Some("<loop_non_convergent>".to_string()));
        for name in assigned {
            env.set_overwrite(name, taint.clone());
        }
        if has_abort {
            let apc = OwnedPc {
                label: Label::Secret,
                origin: Some("<loop_non_convergent>".to_string()),
            };
            *term_pc = Some(join_opt_pc(term_pc.as_ref(), &apc));
            *abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
        }
    }

    pub(super) fn visit_stmts(
        &mut self,
        proto: &str,
        party: Option<&str>,
        stmts: &[Spanned<Stmt>],
        env: &mut ScopeEnv,
        pc: PcState<'_>,
    ) -> BlockOutcome {
        let mut cur_pc = OwnedPc::from_pc(pc);
        let mut term_pc: Option<OwnedPc> = None;
        let mut abort_pc: Option<OwnedPc> = None;
        for s in stmts {
            let out = self.visit_stmt(proto, party, &s.node, s.span, env, cur_pc.as_ref());
            if let Some(tpc) = out.term_pc {
                cur_pc = join_owned_pc(&cur_pc, &tpc);
                term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
            }
            if let Some(apc) = out.abort_pc {
                abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
            }
            if out.terminated {
                return BlockOutcome {
                    terminated: true,
                    term_pc,
                    abort_pc,
                };
            }
        }
        BlockOutcome {
            terminated: false,
            term_pc,
            abort_pc,
        }
    }

    fn visit_stmt(
        &mut self,
        proto: &str,
        party: Option<&str>,
        stmt: &Stmt,
        stmt_span: Span,
        env: &mut ScopeEnv,
        pc: PcState<'_>,
    ) -> BlockOutcome {
        let prev_term = self.call_term_pc.take();
        let prev_span = self.current_span;
        self.current_span = pick_span(stmt_span, prev_span);
        let mut out = self.visit_stmt_inner(proto, party, stmt, stmt_span, env, pc);
        self.current_span = prev_span;
        if let Some(ct) = self.call_term_pc.take() {
            out.term_pc = Some(join_opt_pc(out.term_pc.as_ref(), &ct));
            out.abort_pc = Some(join_opt_pc(out.abort_pc.as_ref(), &ct));
        }
        self.call_term_pc = prev_term;
        out
    }

    pub(super) fn bind_pattern_val(
        &mut self,
        pat: &Pattern,
        val: &FlowVal,
        env: &mut ScopeEnv,
        pc: PcState<'_>,
        overwrite: bool,
    ) {
        match pat {
            Pattern::Ident(var) => {
                if val.label() == Label::Declassified && self.emit_effects {
                    self.declassified_vars.insert(var.clone());
                } else if val.label() == Label::Secret && self.emit_effects {
                    self.secret_vars.insert(var.clone());
                }
                if overwrite {
                    env.set_overwrite(var.clone(), val.clone());
                } else {
                    let merged = match env.get(var) {
                        Some(existing) => FlowVal::join(existing, val),
                        None => val.clone(),
                    };
                    env.set_overwrite(var.clone(), merged);
                }
            }
            Pattern::Tuple(ps) => {
                if let FlowKind::Tuple(vs) = &val.kind {
                    if ps.len() == vs.len() {
                        for (p, v) in ps.iter().zip(vs.iter()) {
                            self.bind_pattern_val(p, v, env, pc, overwrite);
                        }
                        return;
                    }
                }
                let scalar = val.as_scalar();
                for p in ps {
                    self.bind_pattern_val(p, &scalar, env, pc, overwrite);
                }
            }
            Pattern::Constructor { args, .. } => {
                let scalar = val.as_scalar();
                for p in args {
                    self.bind_pattern_val(p, &scalar, env, pc, overwrite);
                }
            }
            Pattern::Index { base, index } => {
                let idx_val = self.eval_expr_val(&index.node, env, pc);
                let elem_val = FlowVal::join(val, &idx_val);
                if let Some(existing) = env.get(base).cloned() {
                    let updated = match (existing.kind.clone(), &index.node) {
                        (FlowKind::Tuple(mut elems), Expr::Int(i))
                            if *i >= 0 && (*i as usize) < elems.len() && !pc.is_secret() =>
                        {
                            elems[*i as usize] = elem_val;
                            FlowVal::tuple(elems)
                        }
                        (FlowKind::Record(mut fields), Expr::Str(k)) if !pc.is_secret() => {
                            fields.insert(k.clone(), elem_val);
                            FlowVal::record(fields)
                        }
                        _ => FlowVal::join(&existing, &elem_val.as_scalar()),
                    };
                    if updated.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), updated);
                } else {
                    let scalar = elem_val.as_scalar();
                    if scalar.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), scalar);
                }
            }
            Pattern::Field { base, field } => {
                if let Some(existing) = env.get(base).cloned() {
                    let updated = match existing.kind.clone() {
                        FlowKind::Record(mut fields) if !pc.is_secret() => {
                            let new_f = if overwrite {
                                val.clone()
                            } else {
                                match fields.get(field) {
                                    Some(old) => FlowVal::join(old, val),
                                    None => val.clone(),
                                }
                            };
                            fields.insert(field.clone(), new_f);
                            FlowVal::record(fields)
                        }
                        FlowKind::Tuple(mut elems) if !pc.is_secret() => {
                            if let Ok(idx) = field.parse::<usize>() {
                                if idx < elems.len() {
                                    elems[idx] = if overwrite {
                                        val.clone()
                                    } else {
                                        FlowVal::join(&elems[idx], val)
                                    };
                                    FlowVal::tuple(elems)
                                } else {
                                    FlowVal::join(&existing, &val.as_scalar())
                                }
                            } else {
                                FlowVal::join(&existing, &val.as_scalar())
                            }
                        }
                        _ => FlowVal::join(&existing, &val.as_scalar()),
                    };
                    if updated.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), updated);
                } else {
                    let scalar = val.as_scalar();
                    if scalar.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), scalar);
                }
            }
            Pattern::Wildcard | Pattern::Literal(_) => {}
            Pattern::Place { root, steps } => {
                let mut elem_val = val.clone();
                for step in steps {
                    if let proofoven_syntax::PlaceStep::Index(index) = step {
                        let idx_val = self.eval_expr_val(&index.node, env, pc);
                        elem_val = FlowVal::join(&elem_val, &idx_val);
                    }
                }
                let updated = if let Some(existing) = env.get(root).cloned() {
                    FlowVal::join(&existing, &elem_val.as_scalar())
                } else {
                    elem_val.as_scalar()
                };
                if updated.label() == Label::Secret && self.emit_effects {
                    self.secret_vars.insert(root.clone());
                }
                env.set_overwrite(root.clone(), updated);
            }
        }
    }

    pub(super) fn record_return(&mut self, val: FlowVal) {
        self.return_acc = Some(match self.return_acc.take() {
            Some(prev) => FlowVal::join(&prev, &val),
            None => val,
        });
    }
}
