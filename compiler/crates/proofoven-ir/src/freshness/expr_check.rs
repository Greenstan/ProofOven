use super::checker::FreshnessChecker;
use super::sinks::{
    expr_is_multiplicative, is_xor_bytes_call, resolve_primitive_callee, select_nonce_arg_expr,
};
use super::types::NonceEnv;
use crate::flow::ParamPolicy;
use crate::lower::collect_pattern_idents;
use crate::primitives::CapTag;
use proofoven_syntax::{BinOp, Expr, LambdaBody, Span};

impl<'a> FreshnessChecker<'a> {
    pub(super) fn check_expr(
        &mut self,
        expr: &Expr,
        span: Span,
        lhs_names: &[String],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        match expr {
            Expr::Call {
                callee,
                using,
                args,
            } => {
                self.check_expr(&callee.node, callee.span, &[], loop_depth, env, scope);
                for (_, e) in using {
                    self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                }
                for a in args {
                    self.check_expr(&a.value.node, a.value.span, &[], loop_depth, env, scope);
                }

                if is_xor_bytes_call(&callee.node) && args.len() == 2 {
                    let a0 = &args[0].value;
                    let a1 = &args[1].value;
                    if let Some(b0) = self.binding_of_expr(&a0.node, env) {
                        self.consume_otp_mask_binding(
                            b0,
                            Some(&a1.node),
                            lhs_names,
                            span,
                            "xor_bytes",
                            loop_depth,
                            env,
                        );
                    }
                    if let Some(b1) = self.binding_of_expr(&a1.node, env) {
                        self.consume_otp_mask_binding(
                            b1,
                            Some(&a0.node),
                            lhs_names,
                            span,
                            "xor_bytes",
                            loop_depth,
                            env,
                        );
                    }
                    return;
                }

                // User / self-hosted callable policy summary from flow.rs.
                if let Some((callee_name, role, data_param, params, param_flows)) = self
                    .flow
                    .resolve_callee(&callee.node, scope)
                    .map(|(name, sum)| {
                        (
                            name.to_string(),
                            sum.role,
                            sum.data_param,
                            sum.params.clone(),
                            sum.param_flows.clone(),
                        )
                    })
                {
                    let mapping =
                        crate::flow::map_call_args_to_params(&callee.node, args, &params);
                    let arg_for_param = |pidx: usize| -> Option<usize> {
                        mapping
                            .iter()
                            .find_map(|(ai, pi)| (*pi == pidx).then_some(*ai))
                    };
                    for (arg_idx, pidx) in &mapping {
                        let pf = &param_flows[*pidx];
                        let Some(arg) = args.get(*arg_idx) else {
                            continue;
                        };
                        if let Some(binding) = self.binding_of_expr(&arg.value.node, env) {
                            match pf.policy() {
                                ParamPolicy::OneTimeMask => {
                                    let data_idx = data_param
                                        .filter(|d| *d != *pidx)
                                        .and_then(arg_for_param)
                                        .or_else(|| {
                                            mapping
                                                .iter()
                                                .find_map(|(ai, pi)| (*pi != *pidx).then_some(*ai))
                                        });
                                    let other_expr = data_idx
                                        .and_then(|i| args.get(i))
                                        .map(|a| &a.value.node);
                                    let sink = format!(
                                        "{} -> {}",
                                        callee_name,
                                        pf.mask_sink.as_deref().unwrap_or("mask")
                                    );
                                    self.consume_otp_mask_binding(
                                        binding,
                                        other_expr,
                                        lhs_names,
                                        span,
                                        &sink,
                                        loop_depth,
                                        env,
                                    );
                                }
                                ParamPolicy::UniqueNonce => {
                                    let sink = format!(
                                        "{} -> {}",
                                        callee_name,
                                        pf.nonce_sink.as_deref().unwrap_or("nonce")
                                    );
                                    self.consume_nonce_binding(
                                        binding, span, &sink, loop_depth, env,
                                    );
                                }
                                ParamPolicy::Reusable => {}
                            }
                        }
                    }
                    let _ = role;
                    return;
                }

                // Primitive stdlib call: StreamOtp key mapping + nonce/IV slot.
                if let Some((info, method, owner_path)) = resolve_primitive_callee(&callee.node) {
                    if info.caps.contains(&CapTag::StreamOtp) {
                        let spec = crate::stdlib_api::lookup_arg_order(&format!(
                            "{}.{}",
                            info.name, method
                        ));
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
                            .unwrap_or(0);
                        if let Some(arg) = args.get(key_idx) {
                            if let Some(binding) = self.binding_of_expr(&arg.value.node, env) {
                                let other_idx = (0..args.len()).find(|i| *i != key_idx);
                                let other_expr = other_idx
                                    .and_then(|i| args.get(i))
                                    .map(|a| &a.value.node);
                                let sink = format!("{} -> StreamOtp", info.name);
                                self.consume_otp_mask_binding(
                                    binding,
                                    other_expr,
                                    lhs_names,
                                    span,
                                    &sink,
                                    loop_depth,
                                    env,
                                );
                            }
                        }
                    }
                    if let Some((nonce_arg, sink_desc)) =
                        select_nonce_arg_expr(&callee.node, args)
                    {
                        if let Some(binding) = self.binding_of_expr(&nonce_arg.node, env) {
                            self.consume_nonce_binding(
                                binding,
                                nonce_arg.span,
                                &sink_desc,
                                loop_depth,
                                env,
                            );
                        }
                    }
                    let _ = owner_path;
                    return;
                }

                // Fallback for unresolved call whose callee matches a nonce sink name:
                // new code calls are covered by flow summaries; this preserves existing
                // stdlib/dynamic sink recognition.
                if let Some((nonce_arg, sink_desc)) = select_nonce_arg_expr(&callee.node, args) {
                    if let Some(binding) = self.binding_of_expr(&nonce_arg.node, env) {
                        self.consume_nonce_binding(
                            binding,
                            nonce_arg.span,
                            &sink_desc,
                            loop_depth,
                            env,
                        );
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                self.check_expr(&lhs.node, lhs.span, lhs_names, loop_depth, env, scope);
                self.check_expr(&rhs.node, rhs.span, &[], loop_depth, env, scope);
                if matches!(op, BinOp::Xor) {
                    if let Some(b) = self.binding_of_expr(&lhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&rhs.node),
                            lhs_names,
                            span,
                            "xor",
                            loop_depth,
                            env,
                        );
                    }
                    if let Some(b) = self.binding_of_expr(&rhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&lhs.node),
                            lhs_names,
                            span,
                            "xor",
                            loop_depth,
                            env,
                        );
                    }
                } else if matches!(op, BinOp::Add | BinOp::Sub)
                    && !expr_is_multiplicative(&lhs.node)
                    && !expr_is_multiplicative(&rhs.node)
                {
                    if let Some(b) = self.binding_of_expr(&lhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&rhs.node),
                            lhs_names,
                            span,
                            "additive mask",
                            loop_depth,
                            env,
                        );
                    }
                    if let Some(b) = self.binding_of_expr(&rhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&lhs.node),
                            lhs_names,
                            span,
                            "additive mask",
                            loop_depth,
                            env,
                        );
                    }
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::InlineSample(inner)
            | Expr::Card(inner)
            | Expr::Prob(inner) => {
                self.check_expr(&inner.node, inner.span, lhs_names, loop_depth, env, scope);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.check_expr(&x.node, x.span, &[], loop_depth, env, scope);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.check_expr(&k.node, k.span, &[], loop_depth, env, scope);
                    self.check_expr(&v.node, v.span, &[], loop_depth, env, scope);
                }
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            }
            | Expr::SetComp {
                elem,
                var,
                iter,
                filter,
            } => {
                self.check_expr(&iter.node, iter.span, &[], loop_depth, env, scope);
                let mut body_env = env.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for v in bound {
                    body_env.bindings.remove(&v);
                    body_env.ct_bindings.remove(&v);
                }
                self.check_expr(
                    &elem.node,
                    elem.span,
                    &[],
                    loop_depth + 1,
                    &mut body_env,
                    scope,
                );
                if let Some(f) = filter {
                    self.check_expr(
                        &f.node,
                        f.span,
                        &[],
                        loop_depth + 1,
                        &mut body_env,
                        scope,
                    );
                }
                env.absorb_uses_from(&body_env);
            }
            Expr::Lambda { params, body } => {
                let mut body_env = env.clone();
                for p in params {
                    body_env.bindings.remove(&p.name);
                    body_env.ct_bindings.remove(&p.name);
                }
                match body {
                    LambdaBody::Expr(e) => {
                        self.check_expr(
                            &e.node,
                            e.span,
                            &[],
                            loop_depth + 1,
                            &mut body_env,
                            scope,
                        );
                    }
                    LambdaBody::Block(stmts) => {
                        self.check_stmts(stmts, loop_depth + 1, &mut body_env, scope);
                    }
                }
                env.absorb_uses_from(&body_env);
            }
            Expr::Field { base, .. } => {
                self.check_expr(&base.node, base.span, &[], loop_depth, env, scope);
            }
            Expr::Index { base, index } => {
                self.check_expr(&base.node, base.span, &[], loop_depth, env, scope);
                self.check_expr(&index.node, index.span, &[], loop_depth, env, scope);
            }
            Expr::Slice { base, start, end } => {
                self.check_expr(&base.node, base.span, &[], loop_depth, env, scope);
                if let Some(s) = start {
                    self.check_expr(&s.node, s.span, &[], loop_depth, env, scope);
                }
                if let Some(e) = end {
                    self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                }
            }
            Expr::Range { start, end, .. } => {
                self.check_expr(&start.node, start.span, &[], loop_depth, env, scope);
                self.check_expr(&end.node, end.span, &[], loop_depth, env, scope);
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
                let mut te = env.clone();
                self.check_expr(
                    &then_expr.node,
                    then_expr.span,
                    lhs_names,
                    loop_depth,
                    &mut te,
                    scope,
                );
                let mut ee = env.clone();
                self.check_expr(
                    &else_expr.node,
                    else_expr.span,
                    lhs_names,
                    loop_depth,
                    &mut ee,
                    scope,
                );
                env.merge_branches(&te, &ee);
            }
            Expr::Realizes { proto, func } => {
                self.check_expr(&proto.node, proto.span, &[], loop_depth, env, scope);
                self.check_expr(&func.node, func.span, &[], loop_depth, env, scope);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.check_expr(
                    &construction.node,
                    construction.span,
                    &[],
                    loop_depth,
                    env,
                    scope,
                );
                self.check_expr(&ideal.node, ideal.span, &[], loop_depth, env, scope);
                if let Some(s) = simulator {
                    self.check_expr(&s.node, s.span, &[], loop_depth, env, scope);
                }
            }
            _ => {}
        }
    }
}
