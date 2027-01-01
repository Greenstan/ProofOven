use proofoven_syntax::{CallArg, Expr, LambdaBody};
use std::collections::BTreeSet;
use super::lattice::{FlowVal, Label, join_opt_pc};
use super::scheme_helpers::{callee_path, is_secret_name};
use super::state::{ClosureDef, InfoFlowAnalyzer, MAX_SUMMARY_CALL_DEPTH, OwnedPc, PcState, ScopeEnv};

impl InfoFlowAnalyzer {
    // -----------------------------------------------------------------------
    // Expression Evaluation & Interprocedural User `fn` / `scheme` Summaries
    // -----------------------------------------------------------------------

    /// Evaluates a `Stmt::Sample` distribution expression.
    /// Returns `(is_hiding_call, dist_is_secret)`.
    pub(super) fn eval_sample_dist(&mut self, expr: &Expr, env: &ScopeEnv, pc: PcState<'_>) -> (bool, bool) {
        let Expr::Call {
            callee,
            using,
            args,
        } = expr
        else {
            let val = self.eval_expr_val(expr, env, pc);
            return (false, val.label() == Label::Secret);
        };
        let mut using_taint = FlowVal::public();
        for (_, u_expr) in using {
            let uv = self.eval_expr_val(&u_expr.node, env, pc);
            using_taint = FlowVal::join(&using_taint, &uv);
        }
        let scope = self.module_stack.clone();
        if let Expr::Lambda { params, body } = &callee.node {
            let def = ClosureDef {
                params: params.clone(),
                body: body.clone(),
                captured_env: env.clone(),
                module_scope: scope,
                fixpoint_epoch: if self.in_loop_fixpoint > 0 {
                    self.current_fixpoint_epoch
                } else {
                    0
                },
            };
            let val = self.eval_closure_def(None, def, args, env, pc);
            let combined = FlowVal::join(&val, &using_taint);
            return (combined.label() == Label::Public, combined.label() == Label::Secret);
        }
        if let Expr::Ident(name) = &callee.node {
            if env.locally_bound.contains(name) {
                let callee_val = env.get(name).cloned().unwrap_or_else(FlowVal::public);
                let val = self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc);
                return (val.label() == Label::Public, val.label() == Label::Secret);
            }
        }
        if let Expr::Field { .. } = &callee.node {
            let raw = callee_path(&callee.node);
            let root = raw.split('.').next().unwrap_or(&raw);
            if env.locally_bound.contains(root) && !env.trusted_crypto_owners.contains(root) {
                let callee_val = self.eval_expr_val(&callee.node, env, pc);
                let val = self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc);
                return (val.label() == Label::Public, val.label() == Label::Secret);
            }
        }
        if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &scope) {
            let val = self.eval_user_fn_call(&fn_key, args, env, pc);
            let combined = FlowVal::join(&val, &using_taint);
            return (combined.label() == Label::Public, combined.label() == Label::Secret);
        }
        if self.is_shadowed_by_user_def(&callee.node, env, &scope) {
            let mut acc = using_taint;
            for a in args {
                acc = FlowVal::join(&acc, &self.eval_expr_val(&a.value.node, env, pc));
            }
            return (false, acc.label() == Label::Secret);
        }
        if self.is_effective_hiding_callee(&callee.node, env, &scope) {
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                arg_vals.push(self.eval_expr_val(&a.value.node, env, pc));
            }
            let hides = self.hiding_call_actually_hides(&callee.node, args, &arg_vals, env, &scope)
                && using_taint.label() != Label::Secret;
            let secret = !hides;
            return (hides, secret);
        }
        // Standard distributions (`uniform(Bits(128))`, etc.): evaluate args under pc.
        let mut arg_taint = using_taint;
        for a in args {
            arg_taint = FlowVal::join(&arg_taint, &self.eval_expr_val(&a.value.node, env, pc));
        }
        // `uniform(secret_bound)` is still a distribution, not a failed hiding call.
        let is_dist_ctor = matches!(
            callee_path(&callee.node).rsplit('.').next().unwrap_or(""),
            "uniform" | "sample" | "random" | "Bits" | "Byte" | "Bytes" | "Z_q" | "Set"
        );
        (false, !is_dist_ctor && arg_taint.label() == Label::Secret)
    }

    pub(super) fn eval_dynamic_callee_call(
        &mut self,
        callee_val: FlowVal,
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let arg_vals: Vec<(Option<String>, FlowVal)> = args
            .iter()
            .map(|a| (a.name.clone(), self.eval_expr_val(&a.value.node, env, pc)))
            .collect();
        if callee_val.has_callable() {
            let mut acc: Option<FlowVal> = None;
            let cls: Vec<usize> = callee_val.closures.iter().copied().collect();
            for cid in cls {
                let rv = self.eval_closure_call_with_vals(cid, &arg_vals, &env.spent_masks, pc);
                acc = Some(match acc {
                    Some(prev) => FlowVal::join(&prev, &rv),
                    None => rv,
                });
            }
            let fns: Vec<String> = callee_val.fn_refs.iter().cloned().collect();
            for fn_key in fns {
                let rv = self.eval_user_fn_call_with_vals(&fn_key, &arg_vals, env, pc);
                acc = Some(match acc {
                    Some(prev) => FlowVal::join(&prev, &rv),
                    None => rv,
                });
            }
            let mut res = acc.unwrap_or_else(FlowVal::public);
            // Join callee's own scalar label (e.g. `if sk == 0 then (() => 0) else (() => 1)()`).
            if callee_val.label() == Label::Secret {
                let callee_lbl =
                    FlowVal::secret(callee_val.secret_origin().map(str::to_string));
                res = FlowVal::join(&res, &callee_lbl);
            }
            if using_taint.label() == Label::Secret {
                res = FlowVal::join(&res, using_taint);
            }
            res
        } else {
            let mut arg_taint = using_taint.clone();
            for (_, av) in &arg_vals {
                arg_taint = FlowVal::join(&arg_taint, av);
            }
            FlowVal::join(&callee_val.as_scalar(), &arg_taint.as_scalar())
        }
    }

    fn eval_closure_call_with_vals(
        &mut self,
        closure_id: usize,
        arg_vals: &[(Option<String>, FlowVal)],
        caller_spent_masks: &BTreeSet<String>,
        pc: PcState<'_>,
    ) -> FlowVal {
        let Some(def) = self.closure_defs.get(closure_id).cloned() else {
            let mut acc = FlowVal::public();
            for (_, v) in arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            return acc.apply_pc(pc.label, pc.origin);
        };
        self.eval_closure_def_with_vals(
            Some(closure_id),
            def,
            arg_vals.to_vec(),
            caller_spent_masks,
            pc,
        )
    }

    pub(super) fn eval_closure_def(
        &mut self,
        closure_id: Option<usize>,
        def: ClosureDef,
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
        self.eval_closure_def_with_vals(closure_id, def, arg_vals, &caller_env.spent_masks, pc)
    }

    fn eval_closure_def_with_vals(
        &mut self,
        closure_id: Option<usize>,
        def: ClosureDef,
        arg_vals: Vec<(Option<String>, FlowVal)>,
        caller_spent_masks: &BTreeSet<String>,
        pc: PcState<'_>,
    ) -> FlowVal {

        // Collect all mask IDs reachable from caller args and captured env for consumption deltas.
        let mut tracked_masks = BTreeSet::new();
        for (_, v) in &arg_vals {
            v.any_mask_id_in_tree(&mut tracked_masks);
        }
        for v in def.captured_env.labels.values() {
            v.any_mask_id_in_tree(&mut tracked_masks);
        }

        let is_cycle = closure_id.is_some_and(|cid| self.closure_call_stack.contains(&cid));
        if is_cycle
            || self.call_stack.len() + self.closure_call_stack.len() >= MAX_SUMMARY_CALL_DEPTH
        {
            self.hit_cycle_or_limit = true;
            let mut acc = FlowVal::public();
            for (_, v) in &arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            for v in def.captured_env.labels.values() {
                if v.label() == Label::Secret {
                    acc = FlowVal::join(&acc, v);
                }
            }
            if acc.label() == Label::Secret || pc.is_secret() {
                let origin = acc
                    .secret_origin()
                    .or(pc.origin)
                    .map(str::to_string);
                if self.emit_effects {
                    let proto_name = self
                        .active_protocol
                        .clone()
                        .unwrap_or_else(|| "<lambda>".to_string());
                    self.findings_push_leak(
                        &proto_name,
                        "call(<lambda>)",
                        origin.clone().unwrap_or_else(|| "<lambda>".to_string()),
                        origin.clone(),
                        self.current_span,
                    );
                }
                let apc = OwnedPc {
                    label: Label::Secret,
                    origin,
                };
                self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &apc));
            }
            return acc.apply_pc(pc.label, pc.origin);
        }

        let mut callee_env = def.captured_env;
        callee_env
            .spent_masks
            .extend(caller_spent_masks.iter().cloned());
        callee_env
            .spent_masks
            .extend(self.stmt_consumed_masks.iter().cloned());
        let mut used_arg = vec![false; arg_vals.len()];
        let mut assigned_param: Vec<Option<FlowVal>> = vec![None; def.params.len()];
        for (idx, p) in def.params.iter().enumerate() {
            if let Some((ai, (_, v))) = arg_vals.iter().enumerate().find(|(ai, (name, _))| {
                !used_arg[*ai] && name.as_deref() == Some(p.name.as_str())
            }) {
                used_arg[ai] = true;
                assigned_param[idx] = Some(v.clone());
            }
        }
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
        let mut fallback_secret_origin: Option<String> = None;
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
            if fallback_secret_origin.is_none() {
                if let Some(orig) = bound.secret_origin() {
                    fallback_secret_origin = Some(orig.to_string());
                }
            }
            callee_env.set_overwrite(&p.name, bound);
            self.mark_param_metadata(p, &def.module_scope, &mut callee_env);
        }
        let mut extra_taint = FlowVal::public();
        for (ai, (_, v)) in arg_vals.iter().enumerate() {
            if !used_arg[ai] {
                extra_taint = FlowVal::join(&extra_taint, v);
            }
        }

        let prev_module = std::mem::replace(&mut self.module_stack, def.module_scope);
        let prev_ret = self.return_acc.take();
        let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
        let prev_term = self.call_term_pc.take();
        if let Some(cid) = closure_id {
            self.closure_call_stack.push(cid);
        }
        let proto_name = self
            .active_protocol
            .clone()
            .unwrap_or_else(|| "<lambda>".to_string());

        let (raw_ret, callee_abort_pc) = match def.body {
            LambdaBody::Expr(e) => {
                let rv = self.eval_expr_val(&e.node, &callee_env, pc);
                let ct = self.call_term_pc.take();
                (rv, ct)
            }
            LambdaBody::Block(stmts) => {
                let body_out = self.visit_stmts(&proto_name, None, &stmts, &mut callee_env, pc);
                let ct = self.call_term_pc.take();
                let mut apc = body_out.abort_pc;
                if let Some(c) = ct {
                    apc = Some(join_opt_pc(apc.as_ref(), &c));
                }
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.eval_tail_stmt_return(&stmts, &callee_env, pc);
                self.emit_effects = prev_emit;
                let rv = self.return_acc.take().unwrap_or_else(FlowVal::public);
                (rv, apc)
            }
        };

        let delta_consumed: Vec<String> = self
            .stmt_consumed_masks
            .iter()
            .chain(callee_env.spent_masks.iter())
            .filter(|m| tracked_masks.contains(*m))
            .cloned()
            .collect();

        if closure_id.is_some() {
            self.closure_call_stack.pop();
        }
        self.return_acc = prev_ret;
        self.stmt_consumed_masks = prev_consumed;
        self.stmt_consumed_masks.extend(delta_consumed);
        self.call_term_pc = prev_term;
        self.module_stack = prev_module;

        if let Some(apc) = callee_abort_pc {
            if apc.is_secret() {
                let retargeted = OwnedPc {
                    label: Label::Secret,
                    origin: apc.origin.or(fallback_secret_origin),
                };
                self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &retargeted));
            }
        }

        let combined = if extra_taint.label() == Label::Secret {
            FlowVal::join(&raw_ret, &extra_taint)
        } else {
            raw_ret
        };
        combined.apply_pc(pc.label, pc.origin)
    }
}
