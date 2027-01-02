use super::checker::FreshnessChecker;
use super::prov::ExprProvenance;
use super::sinks::{is_xor_bytes_call, resolve_primitive_callee, select_nonce_arg_expr};
use super::types::{ContainerKey, CtOrigin, MaskOp, NonceEnv, SampleId};
use crate::flow::{HofMaskCall, ParamPolicy};
use crate::primitives::CapTag;
use proofoven_syntax::{CallArg, Expr, LambdaBody, Span};
use std::collections::BTreeSet;

impl<'a> FreshnessChecker<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_call_expr(
        &mut self,
        callee: &proofoven_syntax::Spanned<Expr>,
        using: &[(String, proofoven_syntax::Spanned<Expr>)],
        args: &[CallArg],
        span: Span,
        lhs_names: &[String],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) -> ExprProvenance {
        for (_, e) in using {
            self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
        }
        let mut arg_provs = Vec::with_capacity(args.len());
        let mut arg_reprs = Vec::with_capacity(args.len());
        for a in args {
            let p = self.check_expr_prov(&a.value.node, a.value.span, &[], loop_depth, env, scope);
            let r = self.canonical_expr_repr(&a.value.node, env);
            arg_provs.push(p);
            arg_reprs.push(r);
        }

        // Direct pipe-lambda or immediately invoked lambda (`w6_06`, `R5-SYN-01`).
        if let Expr::Lambda { params, body } = &callee.node {
            let cap_b = env.bindings.clone();
            let cap_r = env.repr_overrides.clone();
            return self.check_lambda_invocation(
                params,
                body,
                &arg_provs,
                &arg_reprs,
                &cap_b,
                &cap_r,
                lhs_names,
                loop_depth,
                env,
                scope,
            );
        }

        // Local lambda closure call (`let g = (x) => x xor r; return g(m)`, `EXT-GW5-198`).
        if let Expr::Ident(cname) = &callee.node {
            if let Some(closures) = env.lambdas.get(cname).cloned() {
                if closures.len() == 1 {
                    let c = &closures[0];
                    return self.check_lambda_invocation(
                        &c.params,
                        &c.body,
                        &arg_provs,
                        &arg_reprs,
                        &c.captured_bindings,
                        &c.captured_reprs,
                        lhs_names,
                        loop_depth,
                        env,
                        scope,
                    );
                }
                let mut branch_envs = Vec::with_capacity(closures.len());
                let mut out_prov: Option<ExprProvenance> = None;
                for c in &closures {
                    let mut benv = env.clone();
                    let p = self.check_lambda_invocation(
                        &c.params,
                        &c.body,
                        &arg_provs,
                        &arg_reprs,
                        &c.captured_bindings,
                        &c.captured_reprs,
                        lhs_names,
                        loop_depth,
                        &mut benv,
                        scope,
                    );
                    branch_envs.push(benv);
                    out_prov = Some(match out_prov {
                        None => p,
                        Some(mut prev) => {
                            prev.merge_from(&p);
                            prev
                        }
                    });
                }
                env.merge_multi_branches(&branch_envs, &mut self.next_var_version);
                return out_prov.unwrap_or_default();
            }
        }

        self.check_expr_prov(&callee.node, callee.span, &[], loop_depth, env, scope);

        // Container `.push(elem)` mutation (RT #4).
        if let Expr::Field { base, field } = &callee.node {
            if field == "push"
                && args.len() == 1
                && self.flow.resolve_callee(&callee.node, scope).is_none()
                && resolve_primitive_callee(&callee.node).is_none()
            {
                self.record_container_push(&base.node, &arg_provs[0], env);
                return ExprProvenance::default();
            }
        }

        // Struct constructor call (`Box(v = r)` / `Box { v: r }`, RT #1).
        if let Some(fields) = self.is_struct_ctor_call(&callee.node, args, scope) {
            let mut out = ExprProvenance::default();
            for (i, a) in args.iter().enumerate() {
                let key = self.struct_arg_key(fields, i, a);
                out.insert_child(key, &arg_provs[i]);
            }
            return out;
        }

        if is_xor_bytes_call(&callee.node) && args.len() == 2 {
            for b0 in arg_provs[0].bindings.clone() {
                self.consume_otp_mask_binding(
                    b0,
                    Some(&args[1].value.node),
                    None,
                    lhs_names,
                    span,
                    "xor_bytes",
                    MaskOp::Xor,
                    true,
                    Some(CtOrigin::Xor),
                    loop_depth,
                    env,
                    scope,
                );
            }
            for b1 in arg_provs[1].bindings.clone() {
                self.consume_otp_mask_binding(
                    b1,
                    Some(&args[0].value.node),
                    None,
                    lhs_names,
                    span,
                    "xor_bytes",
                    MaskOp::Xor,
                    true,
                    Some(CtOrigin::Xor),
                    loop_depth,
                    env,
                    scope,
                );
            }
            return ExprProvenance::default();
        }

        // Rev #1: user-defined (non-stdlib) overrides MUST win over catalog primitives.
        let flow_match = self.flow.resolve_callee(&callee.node, scope).map(|(name, sum)| {
            (
                name.to_string(),
                sum.is_stdlib,
                sum.data_param,
                sum.params.clone(),
                sum.param_flows.clone(),
                sum.return_param_aliases.clone(),
                sum.return_tuple_aliases.clone(),
                sum.hof_mask_calls.clone(),
                sum.exempt_domain_pads.clone(),
                sum.return_hof_sources.clone(),
            )
        });
        if let Some((
            callee_name,
            false,
            data_param,
            params,
            param_flows,
            ret_aliases,
            ret_tuple,
            hof_calls,
            exempt_domain_pads,
            return_hof_sources,
        )) = flow_match.as_ref()
        {
            return self.check_flow_callee_call(
                callee_name,
                callee,
                args,
                &arg_provs,
                *data_param,
                params,
                param_flows,
                ret_aliases,
                ret_tuple,
                hof_calls,
                exempt_domain_pads,
                return_hof_sources,
                span,
                lhs_names,
                loop_depth,
                env,
                scope,
            );
        }

        // Catalog primitive fast-path (avoids self-hosted `aes_modes.oven` internal loops).
        if let Some((info, method, _owner_path)) = resolve_primitive_callee(&callee.node) {
            if info.caps.contains(&CapTag::StreamOtp) {
                let spec = crate::stdlib_api::lookup_arg_order(&format!("{}.{}", info.name, method));
                let key_idx = args
                    .iter()
                    .enumerate()
                    .find_map(|(i, a)| {
                        let name = a
                            .name
                            .as_deref()
                            .or_else(|| spec.and_then(|s| s.params.get(i).copied()));
                        name.is_some_and(|n| matches!(n, "key" | "k" | "pad"))
                            .then_some(i)
                    })
                    .or_else(|| args.first().is_some_and(|a| a.name.is_none()).then_some(0));
                if let Some(ki) = key_idx {
                    if let Some(kp) = arg_provs.get(ki) {
                        let other_expr = (0..args.len())
                            .find(|i| *i != ki)
                            .and_then(|i| args.get(i))
                            .map(|a| &a.value.node);
                        let sink = format!("{} -> StreamOtp", info.name);
                        for binding in kp.bindings.clone() {
                            self.consume_otp_mask_binding(
                                binding,
                                other_expr,
                                None,
                                lhs_names,
                                span,
                                &sink,
                                MaskOp::Xor,
                                true,
                                Some(CtOrigin::Xor),
                                loop_depth,
                                env,
                                scope,
                            );
                        }
                    }
                }
            }
            self.consume_selected_nonce_arg(&callee.node, args, &arg_provs, loop_depth, env);
            return ExprProvenance::default();
        }

        // Non-catalog self-hosted stdlib helper summary.
        if let Some((
            callee_name,
            _,
            data_param,
            params,
            param_flows,
            ret_aliases,
            ret_tuple,
            hof_calls,
            exempt_domain_pads,
            return_hof_sources,
        )) = flow_match
        {
            return self.check_flow_callee_call(
                &callee_name,
                callee,
                args,
                &arg_provs,
                data_param,
                &params,
                &param_flows,
                &ret_aliases,
                &ret_tuple,
                &hof_calls,
                &exempt_domain_pads,
                &return_hof_sources,
                span,
                lhs_names,
                loop_depth,
                env,
                scope,
            );
        }

        self.consume_selected_nonce_arg(&callee.node, args, &arg_provs, loop_depth, env);
        ExprProvenance::default()
    }

    fn consume_selected_nonce_arg(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        arg_provs: &[ExprProvenance],
        loop_depth: usize,
        env: &mut NonceEnv,
    ) {
        if let Some((nonce_arg, sink_desc)) = select_nonce_arg_expr(callee, args) {
            let bs = args
                .iter()
                .position(|a| std::ptr::eq(&a.value, nonce_arg))
                .and_then(|i| arg_provs.get(i))
                .map(|p| p.bindings.clone())
                .unwrap_or_else(|| self.bindings_of_expr(&nonce_arg.node, env));
            for binding in bs {
                self.consume_nonce_binding(binding, nonce_arg.span, &sink_desc, loop_depth, env);
            }
        }
    }

    fn fn_arg_aliases_param(
        &self,
        fn_expr: &Expr,
        arg_index: usize,
        env: &NonceEnv,
        scope: &[String],
    ) -> Option<String> {
        if let Some((fn_name, fn_sum)) = self.flow.resolve_callee(fn_expr, scope) {
            return fn_sum
                .return_param_aliases
                .contains(&arg_index)
                .then(|| fn_name.to_string());
        }
        if let Expr::Lambda {
            params,
            body: LambdaBody::Expr(body),
        } = fn_expr
        {
            if params
                .get(arg_index)
                .is_some_and(|p| matches!(&body.node, Expr::Ident(id) if id == &p.name))
            {
                return Some("<lambda>".to_string());
            }
        }
        if let Expr::Ident(lname) = fn_expr {
            if let Some(closures) = env.lambdas.get(lname) {
                if closures.iter().any(|c| {
                    matches!(&c.body, LambdaBody::Expr(body) if c
                        .params
                        .get(arg_index)
                        .is_some_and(|p| matches!(&body.node, Expr::Ident(id) if id == &p.name)))
                }) {
                    return Some(lname.clone());
                }
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn check_flow_callee_call(
        &mut self,
        callee_name: &str,
        callee: &proofoven_syntax::Spanned<Expr>,
        args: &[CallArg],
        arg_provs: &[ExprProvenance],
        data_param: Option<usize>,
        params: &[String],
        param_flows: &[crate::flow::ParamFlow],
        return_param_aliases: &[usize],
        return_tuple_aliases: &[Vec<usize>],
        hof_mask_calls: &[HofMaskCall],
        exempt_domain_pads: &[(usize, String, String)],
        return_hof_sources: &BTreeSet<(usize, usize, usize)>,
        span: Span,
        lhs_names: &[String],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) -> ExprProvenance {
        let mapping = crate::flow::map_call_args_to_params(&callee.node, args, params);
        let arg_for_param = |pidx: usize| -> Option<usize> {
            mapping.iter().find_map(|(ai, pi)| (*pi == pidx).then_some(*ai))
        };

        // Detect duplicate sample passed to >= 2 non-reusable parameters (RT #4).
        let mut shared_mask_or_nonce: BTreeSet<(usize, SampleId)> = BTreeSet::new();
        let mut cross_policy_shared: BTreeSet<(usize, SampleId)> = BTreeSet::new();
        for (idx1, (ai1, pi1)) in mapping.iter().enumerate() {
            let p1 = param_flows[*pi1].policy();
            if p1 == ParamPolicy::Reusable {
                continue;
            }
            for (ai2, pi2) in &mapping[idx1 + 1..] {
                if pi1 == pi2 {
                    continue;
                }
                let p2 = param_flows[*pi2].policy();
                if p2 == ParamPolicy::Reusable {
                    continue;
                }
                for b1 in &arg_provs[*ai1].bindings {
                    if arg_provs[*ai2]
                        .bindings
                        .iter()
                        .any(|b2| b1.sample == b2.sample && b1.range.overlaps(&b2.range))
                    {
                        shared_mask_or_nonce.insert((*pi1, b1.sample));
                        shared_mask_or_nonce.insert((*pi2, b1.sample));
                        if p1 != p2 {
                            cross_policy_shared.insert((*pi1, b1.sample));
                            cross_policy_shared.insert((*pi2, b1.sample));
                        }
                    }
                }
            }
        }

        for (arg_idx, pidx) in &mapping {
            let pf = &param_flows[*pidx];
            let Some(ap) = arg_provs.get(*arg_idx) else {
                continue;
            };
            match pf.policy() {
                ParamPolicy::OneTimeMask => {
                    let sink = format!(
                        "{callee_name} -> {}",
                        pf.mask_sink.as_deref().unwrap_or("mask")
                    );
                    let data_idx = data_param
                        .filter(|d| *d != *pidx)
                        .and_then(arg_for_param)
                        .or_else(|| mapping.iter().find_map(|(ai, pi)| (*pi != *pidx).then_some(*ai)));
                    let other_expr = data_idx.and_then(|i| args.get(i)).map(|a| &a.value.node);
                    let (mask_op, allow_dec, origin) = if sink.to_ascii_lowercase().contains("xor") {
                        (MaskOp::Xor, true, Some(CtOrigin::Xor))
                    } else {
                        (MaskOp::Unknown, false, None)
                    };
                    if !ap.bindings.is_empty() {
                        for binding in ap.bindings.clone() {
                            if cross_policy_shared.contains(&(*pidx, binding.sample)) {
                                self.consume_nonce_binding(binding, span, &sink, loop_depth, env);
                            }
                            if shared_mask_or_nonce.contains(&(*pidx, binding.sample)) {
                                let repr = format!("{callee_name}#param{pidx}");
                                self.consume_otp_mask_binding(
                                    binding,
                                    other_expr,
                                    Some(repr),
                                    lhs_names,
                                    span,
                                    &sink,
                                    mask_op,
                                    allow_dec,
                                    origin,
                                    loop_depth,
                                    env,
                                    scope,
                                );
                            } else if pf.mask_use_count >= 2 {
                                for u in 1..=2 {
                                    self.consume_otp_mask_binding(
                                        binding,
                                        other_expr,
                                        Some(format!("{callee_name}#use{u}")),
                                        lhs_names,
                                        span,
                                        &sink,
                                        mask_op,
                                        allow_dec,
                                        origin,
                                        loop_depth,
                                        env,
                                        scope,
                                    );
                                }
                            } else {
                                self.consume_otp_mask_binding(
                                    binding,
                                    other_expr,
                                    None,
                                    lhs_names,
                                    span,
                                    &sink,
                                    mask_op,
                                    allow_dec,
                                    origin,
                                    loop_depth,
                                    env,
                                    scope,
                                );
                            }
                        }
                    } else if !ap.containers.is_empty() {
                        let mut seq = 0usize;
                        for (elem_key, &cnt) in &pf.mask_elem_uses {
                            let elem_bs = match elem_key {
                                Some(i) => ap.project_prefix(&[ContainerKey::Index(*i)]).bindings,
                                None => ap.containers.values().flatten().copied().collect(),
                            };
                            for binding in elem_bs {
                                for _ in 0..cnt.max(1) {
                                    seq += 1;
                                    self.consume_otp_mask_binding(
                                        binding,
                                        other_expr,
                                        Some(format!("{callee_name}#elem{seq}")),
                                        lhs_names,
                                        span,
                                        &sink,
                                        mask_op,
                                        allow_dec,
                                        origin,
                                        loop_depth,
                                        env,
                                        scope,
                                    );
                                }
                            }
                        }
                    }
                }
                ParamPolicy::UniqueNonce => {
                    let sink = format!(
                        "{callee_name} -> {}",
                        pf.nonce_sink.as_deref().unwrap_or("nonce")
                    );
                    if !ap.bindings.is_empty() {
                        for binding in ap.bindings.clone() {
                            for _ in 0..pf.nonce_use_count.max(1) {
                                self.consume_nonce_binding(binding, span, &sink, loop_depth, env);
                            }
                        }
                    } else if !ap.containers.is_empty() {
                        for (elem_key, &cnt) in &pf.nonce_elem_uses {
                            let elem_bs = match elem_key {
                                Some(i) => ap.project_prefix(&[ContainerKey::Index(*i)]).bindings,
                                None => ap.containers.values().flatten().copied().collect(),
                            };
                            for binding in elem_bs {
                                for _ in 0..cnt.max(1) {
                                    self.consume_nonce_binding(binding, span, &sink, loop_depth, env);
                                }
                            }
                        }
                    }
                }
                ParamPolicy::Reusable => {}
            }
        }

        for (pidx, ck, sink) in exempt_domain_pads {
            for (arg_idx, mapped_pidx) in &mapping {
                if mapped_pidx != pidx {
                    continue;
                }
                let Some(ap) = arg_provs.get(*arg_idx) else {
                    continue;
                };
                let bindings: Vec<_> = if !ap.bindings.is_empty() {
                    ap.bindings.clone()
                } else {
                    ap.containers.values().flatten().copied().collect()
                };
                for binding in bindings {
                    let Some((var_name, modulus, verified, has_raw_mask_use)) =
                        env.samples.get(&binding.sample).map(|info| {
                            (
                                info.var_name.clone(),
                                info.modulus,
                                info.verified_nonce_schedule,
                                info.otp_plaintexts
                                    .iter()
                                    .any(|(_, _, r)| r.overlaps(&binding.range)),
                            )
                        })
                    else {
                        continue;
                    };
                    if verified {
                        continue;
                    }
                    let key = (binding.sample, ck.clone());
                    let prev_other = env
                        .domain_pad_uses
                        .get(&key)
                        .and_then(|set| set.iter().find(|p| p.as_str() != callee_name).cloned());
                    if let Some(prev) = prev_other {
                        self.emit_nonce_reuse(
                            &var_name,
                            span,
                            format!(
                                "OneTimeMask policy violated: key/pad sampled via `<-$` reuses domain-separated XOR constant '{ck}' across '{prev}' and '{callee_name} -> {sink}'"
                            ),
                            super::types::ReusePolicy::OneTimeMask,
                            super::types::ReuseOperation::Xor,
                            modulus,
                        );
                    } else if has_raw_mask_use {
                        self.emit_nonce_reuse(
                            &var_name,
                            span,
                            format!(
                                "OneTimeMask policy violated: key/pad sampled via `<-$` was already consumed as a raw one-time mask and is reused in domain-separated XOR pad '{callee_name} -> {sink}' ('{ck}')"
                            ),
                            super::types::ReusePolicy::OneTimeMask,
                            super::types::ReuseOperation::Xor,
                            modulus,
                        );
                    }
                    env.domain_pad_uses
                        .entry(key)
                        .or_default()
                        .insert(callee_name.to_string());
                }
            }
        }

        for hc in hof_mask_calls {
            let Some(fn_ai) = arg_for_param(hc.fn_param) else {
                continue;
            };
            let Some(val_ai) = arg_for_param(hc.val_param) else {
                continue;
            };
            let Some(fn_name) =
                self.fn_arg_aliases_param(&args[fn_ai].value.node, hc.arg_index, env, scope)
            else {
                continue;
            };
            let Some(ap) = arg_provs.get(val_ai) else {
                continue;
            };
            let sink = format!("{callee_name} -> {fn_name} -> {}", hc.sink);
            let uses = hc.use_count.max(1);
            let other_expr = mapping
                .iter()
                .find_map(|(ai, pi)| (*pi != hc.fn_param && *pi != hc.val_param).then_some(*ai))
                .and_then(|i| args.get(i))
                .map(|a| &a.value.node);
            let (mask_op, allow_dec, origin) = if hc.sink.to_ascii_lowercase().contains("xor") {
                (MaskOp::Xor, true, Some(CtOrigin::Xor))
            } else {
                (MaskOp::Unknown, false, None)
            };
            let bindings: Vec<_> = if !ap.bindings.is_empty() {
                ap.bindings.clone()
            } else {
                ap.containers.values().flatten().copied().collect()
            };
            for binding in bindings {
                if uses >= 2 {
                    for u in 1..=2 {
                        self.consume_otp_mask_binding(
                            binding,
                            other_expr,
                            Some(format!("{callee_name}#{fn_name}#use{u}")),
                            lhs_names,
                            span,
                            &sink,
                            mask_op,
                            allow_dec,
                            origin,
                            loop_depth,
                            env,
                            scope,
                        );
                    }
                } else {
                    self.consume_otp_mask_binding(
                        binding,
                        other_expr,
                        None,
                        lhs_names,
                        span,
                        &sink,
                        mask_op,
                        allow_dec,
                        origin,
                        loop_depth,
                        env,
                        scope,
                    );
                }
            }
        }

        // Propagate return parameter aliases (`fn id(x): return x`, `fn dup(x): return (x, x)`).
        let mut out_prov = ExprProvenance::default();
        if !return_param_aliases.is_empty() {
            let mut merged: Option<ExprProvenance> = None;
            for &pidx in return_param_aliases {
                for (ai, mapped_pidx) in &mapping {
                    if *mapped_pidx == pidx {
                        let p = arg_provs[*ai].clone();
                        merged = Some(match merged {
                            None => p,
                            Some(mut prev) => {
                                prev.merge_from(&p);
                                prev
                            }
                        });
                    }
                }
            }
            if let Some(mut m) = merged {
                if return_param_aliases.len() > 1 {
                    m = m.as_may_alias();
                }
                out_prov = m;
            }
        }
        for (ei, pset) in return_tuple_aliases.iter().enumerate() {
            for &pidx in pset {
                for (ai, mapped_pidx) in &mapping {
                    if *mapped_pidx == pidx {
                        let mut el = arg_provs[*ai].clone();
                        if pset.len() > 1 {
                            el = el.as_may_alias();
                        }
                        out_prov.insert_child(ContainerKey::Index(ei as i64), &el);
                    }
                }
            }
        }
        for &(fn_pidx, val_pidx, arg_i) in return_hof_sources {
            let (Some(fn_ai), Some(val_ai)) = (arg_for_param(fn_pidx), arg_for_param(val_pidx))
            else {
                continue;
            };
            if self
                .fn_arg_aliases_param(&args[fn_ai].value.node, arg_i, env, scope)
                .is_some()
            {
                if let Some(vp) = arg_provs.get(val_ai) {
                    out_prov.merge_from(vp);
                }
            }
        }
        out_prov
    }
}
