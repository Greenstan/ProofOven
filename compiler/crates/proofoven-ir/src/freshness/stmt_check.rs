use super::checker::FreshnessChecker;
use super::consts::{eval_const_bool, eval_const_int, parse_dist_modulus, static_for_trip_count};
use super::types::{Binding, LambdaClosure, NonceEnv, NonceSampleInfo, SliceRange};
use crate::lower::collect_pattern_idents;
use proofoven_syntax::{Expr, Pattern, PlaceStep, Span, Spanned, Stmt};
use std::collections::BTreeSet;

impl<'a> FreshnessChecker<'a> {
    pub(super) fn check_stmts(
        &mut self,
        stmts: &[Spanned<Stmt>],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        for s in stmts {
            self.check_stmt(&s.node, s.span, loop_depth, env, scope);
        }
    }

    fn check_pattern_exprs(
        &mut self,
        pattern: &Pattern,
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        match pattern {
            Pattern::Index { index, .. } => {
                self.check_expr_prov(&index.node, index.span, &[], loop_depth, env, scope);
            }
            Pattern::Place { steps, .. } => {
                for st in steps {
                    if let PlaceStep::Index(e) = st {
                        self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
                    }
                }
            }
            Pattern::Literal(e) => {
                self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
            }
            Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
                for p in ps {
                    self.check_pattern_exprs(p, loop_depth, env, scope);
                }
            }
            _ => {}
        }
    }

    fn check_stmt(
        &mut self,
        stmt: &Stmt,
        _span: Span,
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        match stmt {
            Stmt::Sample { pattern, dist, .. } => {
                self.check_pattern_exprs(pattern, loop_depth, env, scope);
                self.check_expr_prov(&dist.node, dist.span, &[], loop_depth, env, scope);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                if !bound.is_empty() {
                    let first_name = bound[0].clone();
                    let verified = self.is_verified_schedule_sample(&first_name);
                    let id = self.next_sample_id;
                    self.next_sample_id += 1;
                    env.samples.insert(
                        id,
                        NonceSampleInfo {
                            var_name: first_name,
                            loop_depth,
                            modulus: parse_dist_modulus(&dist.node, &env.consts),
                            sink_uses: Vec::new(),
                            otp_plaintexts: Vec::new(),
                            otp_ciphertexts: BTreeSet::new(),
                            verified_nonce_schedule: verified,
                        },
                    );
                    for v in bound {
                        env.bindings.insert(
                            v.clone(),
                            vec![Binding::must(id, SliceRange::full())],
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
            Stmt::Assign { pattern, value, .. } => {
                // Capture local lambda definitions as closures evaluated at call site (`EXT-GW5-198`).
                if let (Pattern::Ident(name), Expr::Lambda { params, body }) =
                    (pattern, &value.node)
                {
                    env.bindings.remove(name);
                    env.ct_bindings.remove(name);
                    env.containers.remove(name);
                    env.container_cts.remove(name);
                    env.container_lens.remove(name);
                    env.consts.remove(name);
                    env.lambdas.insert(
                        name.clone(),
                        vec![LambdaClosure {
                            params: params.clone(),
                            body: body.clone(),
                            captured_bindings: env.bindings.clone(),
                            captured_reprs: env.repr_overrides.clone(),
                        }],
                    );
                    self.bump_var_version(name, env);
                    return;
                }

                // Rev #11: scan LHS `Pattern::Index` / `Pattern::Place` index expressions.
                self.check_pattern_exprs(pattern, loop_depth, env, scope);

                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_container_mut = matches!(
                    pattern,
                    Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Place { .. }
                );
                if !is_container_mut {
                    for v in &bound {
                        env.bindings.remove(v);
                        env.ct_bindings.remove(v);
                        env.containers.remove(v);
                        env.container_cts.remove(v);
                        env.container_lens.remove(v);
                        env.lambdas.remove(v);
                    }
                }
                let val_prov =
                    self.check_expr_prov(&value.node, value.span, &bound, loop_depth, env, scope);
                if matches!(value.node, Expr::InlineSample(_)) {
                    self.register_inline_sample(pattern, &value.node, loop_depth, env);
                } else {
                    self.bind_pattern_from_prov(pattern, &val_prov, env);
                    for v in &bound {
                        self.bump_var_version(v, env);
                    }
                }
                if let Pattern::Ident(name) = pattern {
                    if let Some(c) = eval_const_int(&value.node, &env.consts) {
                        env.consts.insert(name.clone(), c);
                    } else {
                        env.consts.remove(name);
                    }
                }
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                self.check_pattern_exprs(pattern, loop_depth, env, scope);
                let mut bound_pre = Vec::new();
                collect_pattern_idents(pattern, &mut bound_pre);
                for v in &bound_pre {
                    env.bindings.remove(v);
                    env.ct_bindings.remove(v);
                    env.containers.remove(v);
                    env.container_cts.remove(v);
                    env.container_lens.remove(v);
                    env.lambdas.remove(v);
                }
                let src_prov =
                    self.check_expr_prov(&source.node, source.span, &[], loop_depth, env, scope);
                let mut resolved = false;
                if !src_prov.is_empty() {
                    self.bind_pattern_from_prov(pattern, &src_prov, env);
                    resolved = true;
                }
                if !resolved {
                    if let Some(last) = env.last_sent.clone() {
                        let last_prov = self.simple_expr_prov(&last, env);
                        self.bind_pattern_from_prov(pattern, &last_prov, env);
                        if let Some(ct) = last_prov.ct_bindings {
                            for v in &bound_pre {
                                env.ct_bindings.insert(v.clone(), ct.clone());
                            }
                        }
                    }
                }
                for v in &bound_pre {
                    self.bump_var_version(v, env);
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.check_expr_prov(&cond.node, cond.span, &[], loop_depth, env, scope);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    self.check_expr_prov(&x.node, x.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.check_expr_prov(&msg.node, msg.span, &[], loop_depth, env, scope);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.check_expr_prov(&a.value.node, a.value.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.check_expr_prov(&cond.node, cond.span, &[], loop_depth, env, scope);
                match eval_const_bool(&cond.node, &env.consts) {
                    Some(true) => {
                        self.check_stmts(then_branch, loop_depth, env, scope);
                    }
                    Some(false) => {
                        if let Some(eb) = else_branch {
                            self.check_stmts(eb, loop_depth, env, scope);
                        }
                    }
                    None => {
                        let mut then_env = env.clone();
                        self.check_stmts(then_branch, loop_depth, &mut then_env, scope);
                        let mut else_env = env.clone();
                        if let Some(eb) = else_branch {
                            self.check_stmts(eb, loop_depth, &mut else_env, scope);
                        }
                        env.merge_multi_branches(&[then_env, else_env], &mut self.next_var_version);
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.check_expr_prov(&scrutinee.node, scrutinee.span, &[], loop_depth, env, scope);
                if arms.is_empty() {
                    return;
                }
                let mut arm_envs = Vec::with_capacity(arms.len());
                for (pat, arm_body) in arms {
                    let mut arm_env = env.clone();
                    self.check_pattern_exprs(pat, loop_depth, &mut arm_env, scope);
                    self.check_stmts(arm_body, loop_depth, &mut arm_env, scope);
                    arm_envs.push(arm_env);
                }
                // Arm-order-independent merge (`EXT-GW5-135`).
                env.merge_multi_branches(&arm_envs, &mut self.next_var_version);
            }
            Stmt::For {
                var, iter, body, ..
            } => {
                self.check_pattern_exprs(var, loop_depth, env, scope);
                self.check_expr_prov(&iter.node, iter.span, &[], loop_depth, env, scope);
                let trips = static_for_trip_count(&iter.node, &env.consts);
                if trips == Some(0) {
                    return;
                }
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for v in &bound {
                    env.bindings.remove(v);
                    env.ct_bindings.remove(v);
                    env.containers.remove(v);
                    env.container_cts.remove(v);
                    env.container_lens.remove(v);
                    env.lambdas.remove(v);
                    self.bump_var_version(v, env);
                }
                let body_depth = if trips == Some(1) {
                    loop_depth
                } else {
                    loop_depth + 1
                };
                self.check_stmts(body, body_depth, env, scope);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.check_expr_prov(&cond.node, cond.span, &[], loop_depth, env, scope);
                if let Some(it) = expected_iters {
                    self.check_expr_prov(&it.node, it.span, &[], loop_depth, env, scope);
                }
                if eval_const_bool(&cond.node, &env.consts) == Some(false) {
                    return;
                }
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::Loop { body } => {
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::Time { expr, iters, .. } => {
                self.check_expr_prov(&expr.node, expr.span, &[], loop_depth, env, scope);
                if let Some(it) = iters {
                    self.check_expr_prov(&it.node, it.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::BigO { target, vary } => {
                self.check_expr_prov(&target.node, target.span, &[], loop_depth, env, scope);
                for (_, e) in vary {
                    self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::StepRound { round } => {
                self.check_expr_prov(&round.node, round.span, &[], loop_depth, env, scope);
            }
            _ => {}
        }
    }
}
