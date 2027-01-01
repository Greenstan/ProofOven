use super::checker::FreshnessChecker;
use super::consts::{eval_const_int, parse_dist_modulus};
use super::types::{Binding, NonceEnv, NonceSampleInfo, SliceRange};
use crate::lower::collect_pattern_idents;
use proofoven_syntax::{Expr, Pattern, Span, Spanned, Stmt};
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

    fn check_stmt(
        &mut self,
        stmt: &Stmt,
        _span: Span,
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        match stmt {
            Stmt::Sample { pattern, dist } => {
                self.check_expr(&dist.node, dist.span, &[], loop_depth, env, scope);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                if !bound.is_empty() {
                    let id = self.next_sample_id;
                    self.next_sample_id += 1;
                    env.samples.insert(
                        id,
                        NonceSampleInfo {
                            var_name: bound.first().cloned().unwrap_or_default(),
                            loop_depth,
                            modulus: parse_dist_modulus(&dist.node, &env.consts),
                            sink_uses: Vec::new(),
                            otp_plaintexts: Vec::new(),
                            otp_ciphertexts: BTreeSet::new(),
                        },
                    );
                    for v in bound {
                        env.bindings.insert(
                            v.clone(),
                            Binding {
                                sample: id,
                                range: SliceRange::full(),
                            },
                        );
                        env.ct_bindings.remove(&v);
                    }
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in &bound {
                    env.bindings.remove(v);
                    env.ct_bindings.remove(v);
                }
                self.check_expr(&value.node, value.span, &bound, loop_depth, env, scope);
                if matches!(value.node, Expr::InlineSample(_)) {
                    if !bound.is_empty() {
                        let id = self.next_sample_id;
                        self.next_sample_id += 1;
                        env.samples.insert(
                            id,
                            NonceSampleInfo {
                                var_name: bound.first().cloned().unwrap_or_default(),
                                loop_depth,
                                modulus: match &value.node {
                                    Expr::InlineSample(inner) => {
                                        parse_dist_modulus(&inner.node, &env.consts)
                                    }
                                    _ => None,
                                },
                                sink_uses: Vec::new(),
                                otp_plaintexts: Vec::new(),
                                otp_ciphertexts: BTreeSet::new(),
                            },
                        );
                        for v in bound {
                            env.bindings.insert(
                                v.clone(),
                                Binding {
                                    sample: id,
                                    range: SliceRange::full(),
                                },
                            );
                            env.ct_bindings.remove(&v);
                        }
                    }
                } else {
                    self.bind_pattern_from_expr(pattern, &value.node, env, loop_depth);
                }
                if let (Pattern::Ident(name), Some(c)) =
                    (pattern, eval_const_int(&value.node, &env.consts))
                {
                    env.consts.insert(name.clone(), c);
                }
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let mut bound_pre = Vec::new();
                collect_pattern_idents(pattern, &mut bound_pre);
                for v in &bound_pre {
                    env.bindings.remove(v);
                    env.ct_bindings.remove(v);
                }
                self.check_expr(&source.node, source.span, &[], loop_depth, env, scope);
                let mut resolved = false;
                if self.binding_of_expr(&source.node, env).is_some() {
                    self.bind_pattern_from_expr(pattern, &source.node, env, loop_depth);
                    resolved = true;
                }
                if let Some(ct) = self.ct_bindings_of_expr(&source.node, env) {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    for v in bound {
                        env.ct_bindings.insert(v, ct.clone());
                    }
                    resolved = true;
                }
                if !resolved {
                    if let Some(last) = env.last_sent.clone() {
                        self.bind_pattern_from_expr(pattern, &last, env, loop_depth);
                        if let Some(ct) = self.ct_bindings_of_expr(&last, env) {
                            let mut bound = Vec::new();
                            collect_pattern_idents(pattern, &mut bound);
                            for v in bound {
                                env.ct_bindings.insert(v, ct.clone());
                            }
                        }
                    } else {
                        let mut bound = Vec::new();
                        collect_pattern_idents(pattern, &mut bound);
                        for v in bound {
                            env.bindings.remove(&v);
                            env.ct_bindings.remove(&v);
                        }
                    }
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    self.check_expr(&x.node, x.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.check_expr(&msg.node, msg.span, &[], loop_depth, env, scope);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.check_expr(&a.value.node, a.value.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
                let mut then_env = env.clone();
                self.check_stmts(then_branch, loop_depth, &mut then_env, scope);
                let mut else_env = env.clone();
                if let Some(eb) = else_branch {
                    self.check_stmts(eb, loop_depth, &mut else_env, scope);
                }
                env.merge_branches(&then_env, &else_env);
            }
            Stmt::Match { scrutinee, arms } => {
                self.check_expr(&scrutinee.node, scrutinee.span, &[], loop_depth, env, scope);
                let mut merged = env.clone();
                for (_, arm_body) in arms {
                    let mut arm_env = env.clone();
                    self.check_stmts(arm_body, loop_depth, &mut arm_env, scope);
                    merged.merge_branches(&arm_env, env);
                }
                *env = merged;
            }
            Stmt::For {
                var, iter, body, ..
            } => {
                self.check_expr(&iter.node, iter.span, &[], loop_depth, env, scope);
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for v in bound {
                    env.bindings.remove(&v);
                    env.ct_bindings.remove(&v);
                }
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::While { cond, body, .. } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::Loop { body } => {
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::Time { expr, iters, .. } => {
                self.check_expr(&expr.node, expr.span, &[], loop_depth, env, scope);
                if let Some(it) = iters {
                    self.check_expr(&it.node, it.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::BigO { target, vary } => {
                self.check_expr(&target.node, target.span, &[], loop_depth, env, scope);
                for (_, e) in vary {
                    self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::StepRound { round } => {
                self.check_expr(&round.node, round.span, &[], loop_depth, env, scope);
            }
            _ => {}
        }
    }
}
