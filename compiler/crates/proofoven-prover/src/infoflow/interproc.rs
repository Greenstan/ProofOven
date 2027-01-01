use proofoven_syntax::{CallArg, Spanned, Stmt};
use std::collections::BTreeSet;
use super::lattice::{FlowVal, Label, LabelKey, join_opt_pc, join_pc, retarget_secret_origin};
use super::scheme_helpers::is_secret_name;
use super::state::{InfoFlowAnalyzer, MAX_SUMMARY_CALL_DEPTH, OwnedPc, PcState, ScopeEnv, UserFnDef};

impl InfoFlowAnalyzer {
    pub(super) fn eval_user_fn_call(
        &mut self,
        fn_key: &str,
        args: &[CallArg],
        caller_env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let arg_vals: Vec<(Option<String>, FlowVal)> = args
            .iter()
            .map(|a| {
                (
                    a.name.clone(),
                    self.eval_expr_val(&a.value.node, caller_env, pc),
                )
            })
            .collect();
        self.eval_user_fn_call_with_vals(fn_key, &arg_vals, caller_env, pc)
    }

    pub(super) fn eval_user_fn_call_with_vals(
        &mut self,
        fn_key: &str,
        arg_vals: &[(Option<String>, FlowVal)],
        caller_env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let mut caller_arg_masks = BTreeSet::new();
        for (_, v) in arg_vals {
            v.any_mask_id_in_tree(&mut caller_arg_masks);
        }

        // Cycle or recursion-depth overflow: fail closed on may-sink / may-abort
        // and conservatively propagate all argument taint.
        if self.call_stack.iter().any(|k| k == fn_key)
            || self.call_stack.len() + self.closure_call_stack.len() >= MAX_SUMMARY_CALL_DEPTH
        {
            self.hit_cycle_or_limit = true;
            let mut acc = FlowVal::public();
            for (_, v) in arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            let secret_origin = acc
                .secret_origin()
                .or(pc.origin)
                .map(str::to_string);
            let is_secret_ctx = acc.label() == Label::Secret || pc.is_secret();
            if is_secret_ctx {
                if self.fn_may_sink.contains(fn_key) && self.emit_effects {
                    let proto_name = self
                        .active_protocol
                        .clone()
                        .unwrap_or_else(|| fn_key.to_string());
                    self.findings_push_leak(
                        &proto_name,
                        &format!("call({fn_key})"),
                        secret_origin.clone().unwrap_or_else(|| fn_key.to_string()),
                        secret_origin.clone(),
                        self.current_span,
                    );
                }
                if self.fn_may_abort.contains(fn_key) {
                    let apc = OwnedPc {
                        label: Label::Secret,
                        origin: secret_origin,
                    };
                    self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &apc));
                }
            }
            return acc.apply_pc(pc.label, pc.origin);
        }

        let Some(def) = self.user_fns.get(fn_key).cloned() else {
            let mut acc = FlowVal::public();
            for (_, v) in arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            return acc.apply_pc(pc.label, pc.origin);
        };

        let mut callee_env = ScopeEnv::default();
        callee_env.spent_masks.extend(caller_env.spent_masks.iter().cloned());
        callee_env.spent_masks.extend(self.stmt_consumed_masks.iter().cloned());

        let mut used_arg = vec![false; arg_vals.len()];
        let mut arg_cache_keys = Vec::with_capacity(def.params.len());
        let mut fallback_secret_origin: Option<String> = None;
        let mut has_callable_arg = false;
        let has_mask_arg = !caller_arg_masks.is_empty();

        // First pass: named args.
        let mut assigned_param: Vec<Option<FlowVal>> = vec![None; def.params.len()];
        for (idx, p) in def.params.iter().enumerate() {
            if let Some((ai, (_, v))) = arg_vals.iter().enumerate().find(|(ai, (name, _))| {
                !used_arg[*ai] && name.as_deref() == Some(p.name.as_str())
            }) {
                used_arg[ai] = true;
                assigned_param[idx] = Some(v.clone());
            }
        }
        // Second pass: positional args.
        let pos_indices: Vec<usize> = arg_vals
            .iter()
            .enumerate()
            .filter(|(ai, (name, _))| !used_arg[*ai] && name.is_none())
            .map(|(ai, _)| ai)
            .collect();
        let mut pos_iter = pos_indices.into_iter();
        for slot in &mut assigned_param {
            if slot.is_none() {
                if let Some(ai) = pos_iter.next() {
                    used_arg[ai] = true;
                    *slot = Some(arg_vals[ai].1.clone());
                }
            }
        }

        for (p, slot) in def.params.iter().zip(assigned_param.into_iter()) {
            let bound = slot.unwrap_or_else(|| {
                if let Some(ty) = &p.ty {
                    let mut fvis = BTreeSet::new();
                    let tv = self.flow_val_for_type(ty, &p.name, &def.module_scope, &mut fvis);
                    if is_secret_name(&p.name) && tv.label() != Label::Secret {
                        FlowVal::secret(Some(p.name.clone()))
                    } else {
                        tv
                    }
                } else if is_secret_name(&p.name) {
                    FlowVal::secret(Some(p.name.clone()))
                } else {
                    FlowVal::public()
                }
            });
            if bound.has_callable() {
                has_callable_arg = true;
            }
            if fallback_secret_origin.is_none() {
                if let Some(orig) = bound.secret_origin() {
                    fallback_secret_origin = Some(orig.to_string());
                }
            }
            arg_cache_keys.push(bound.cache_key());
            callee_env.set_overwrite(&p.name, bound);
            self.mark_param_metadata(p, &def.module_scope, &mut callee_env);
        }

        let mut extra_taint = FlowVal::public();
        for (ai, (_, v)) in arg_vals.iter().enumerate() {
            if !used_arg[ai] {
                extra_taint = FlowVal::join(&extra_taint, v);
            }
        }

        // Bypass summary cache when effects/aborts may fire, when callables or fresh
        // masks are passed, or when a cached value might carry fresh masks/closures.
        let must_execute_effects = (self.emit_effects && self.fn_may_sink.contains(fn_key))
            || self.fn_may_abort.contains(fn_key);
        let cache_key = (fn_key.to_string(), arg_cache_keys);
        let raw_ret = if !must_execute_effects && !has_callable_arg && !has_mask_arg {
            if let Some(cached) = self.summary_cache.get(&cache_key) {
                retarget_secret_origin(cached, fallback_secret_origin.as_deref())
            } else {
                self.execute_user_fn_body(
                    fn_key,
                    def,
                    &mut callee_env,
                    pc,
                    cache_key,
                    has_callable_arg,
                    has_mask_arg,
                    &caller_arg_masks,
                    fallback_secret_origin.as_deref(),
                )
            }
        } else {
            self.execute_user_fn_body(
                fn_key,
                def,
                &mut callee_env,
                pc,
                cache_key,
                has_callable_arg,
                has_mask_arg,
                &caller_arg_masks,
                fallback_secret_origin.as_deref(),
            )
        };

        let combined = if extra_taint.label() == Label::Secret {
            FlowVal::join(&raw_ret, &extra_taint)
        } else {
            raw_ret
        };
        combined.apply_pc(pc.label, pc.origin)
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_user_fn_body(
        &mut self,
        fn_key: &str,
        def: UserFnDef,
        callee_env: &mut ScopeEnv,
        pc: PcState<'_>,
        cache_key: (String, Vec<LabelKey>),
        has_callable_arg: bool,
        has_mask_arg: bool,
        caller_arg_masks: &BTreeSet<String>,
        fallback_secret_origin: Option<&str>,
    ) -> FlowVal {
        let prev_module = std::mem::replace(&mut self.module_stack, def.module_scope);
        let prev_ret = self.return_acc.take();
        let prev_cycle = self.hit_cycle_or_limit;
        let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
        let prev_term = self.call_term_pc.take();
        self.hit_cycle_or_limit = false;
        self.call_stack.push(fn_key.to_string());
        let proto_name = self
            .active_protocol
            .clone()
            .unwrap_or_else(|| fn_key.to_string());

        let call_pc = if (self.emit_effects && self.fn_may_sink.contains(fn_key))
            || self.fn_may_abort.contains(fn_key)
        {
            pc
        } else {
            PcState::PUBLIC
        };
        let body_out = self.visit_stmts(&proto_name, None, &def.body, callee_env, call_pc);
        let inner_abort = self.call_term_pc.take();
        let mut out_abort_pc = body_out.abort_pc;
        if let Some(ia) = inner_abort {
            out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &ia));
        }

        let prev_emit = self.emit_effects;
        self.emit_effects = false;
        self.eval_tail_stmt_return(&def.body, callee_env, call_pc);
        self.emit_effects = prev_emit;

        let delta_consumed: Vec<String> = self
            .stmt_consumed_masks
            .iter()
            .chain(callee_env.spent_masks.iter())
            .filter(|m| caller_arg_masks.contains(*m))
            .cloned()
            .collect();

        self.call_stack.pop();
        let hit_cycle = self.hit_cycle_or_limit;
        let ret = self.return_acc.take().unwrap_or_else(FlowVal::public);
        self.return_acc = prev_ret;
        self.hit_cycle_or_limit = prev_cycle || hit_cycle;
        self.stmt_consumed_masks = prev_consumed;
        self.stmt_consumed_masks.extend(delta_consumed);
        self.call_term_pc = prev_term;
        self.module_stack = prev_module;

        if let Some(apc) = out_abort_pc {
            if apc.is_secret() {
                let retargeted = OwnedPc {
                    label: Label::Secret,
                    origin: apc
                        .origin
                        .or_else(|| fallback_secret_origin.map(str::to_string)),
                };
                self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &retargeted));
            }
        }

        let mut ret_masks = BTreeSet::new();
        ret.any_mask_id_in_tree(&mut ret_masks);
        let has_abort = self.fn_may_abort.contains(fn_key);
        let has_ret_closure = !ret.closures.is_empty();
        // Only cache pure summaries without cycles, secret pc, callables, fresh masks, or aborts.
        if !hit_cycle
            && !call_pc.is_secret()
            && !has_callable_arg
            && !has_mask_arg
            && ret_masks.is_empty()
            && !has_ret_closure
            && !has_abort
        {
            self.summary_cache.insert(cache_key, ret.clone());
        }
        ret
    }

    pub(super) fn eval_tail_stmt_return(
        &mut self,
        stmts: &[Spanned<Stmt>],
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) {
        let Some(last) = stmts.last() else {
            return;
        };
        match &last.node {
            Stmt::Expr(e) => {
                let val = self.eval_expr_val(&e.node, env, pc);
                self.record_return(val);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                let branch_pc = join_pc(pc, &cond_val, &cond.node, env);
                self.eval_tail_stmt_return(then_branch, env, branch_pc.as_ref());
                if let Some(eb) = else_branch {
                    self.eval_tail_stmt_return(eb, env, branch_pc.as_ref());
                }
            }
            Stmt::Match { scrutinee, arms } => {
                let scrut_val = self.eval_expr_val(&scrutinee.node, env, pc);
                let arm_pc = join_pc(pc, &scrut_val, &scrutinee.node, env);
                for (_, arm_body) in arms {
                    self.eval_tail_stmt_return(arm_body, env, arm_pc.as_ref());
                }
            }
            _ => {}
        }
    }
}
