use super::checker::FreshnessChecker;
use super::consts::eval_const_int;
use super::types::{
    Binding, KeyReuseFinding, NonceEnv, ReuseOperation, ReusePolicy, SampleId, SliceRange,
};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_expr_idents, collect_pattern_idents, format_expr};
use proofoven_syntax::{Expr, Pattern, Span};
use std::collections::BTreeSet;

impl<'a> FreshnessChecker<'a> {
    pub(super) fn binding_of_expr(&self, expr: &Expr, env: &NonceEnv) -> Option<Binding> {
        match expr {
            Expr::Ident(name) => env.bindings.get(name).cloned(),
            Expr::Slice { base, start, end } => {
                let base_b = self.binding_of_expr(&base.node, env)?;
                let a = match start {
                    None => 0u64,
                    Some(s) => match eval_const_int(&s.node, &env.consts) {
                        Some(v) if v >= 0 => v as u64,
                        _ => {
                            return Some(Binding {
                                sample: base_b.sample,
                                range: SliceRange::unknown(),
                            })
                        }
                    },
                };
                let b = match end {
                    None => None,
                    Some(e) => match eval_const_int(&e.node, &env.consts) {
                        Some(v) if v >= 0 => Some(v as u64),
                        _ => {
                            return Some(Binding {
                                sample: base_b.sample,
                                range: SliceRange::unknown(),
                            })
                        }
                    },
                };
                let range = match (base_b.range.start, base_b.range.end) {
                    (Some(bs), Some(be)) => {
                        let ns = bs.saturating_add(a);
                        let ne = match b {
                            Some(bb) => Some(bs.saturating_add(bb).min(be)),
                            None => Some(be),
                        };
                        SliceRange {
                            start: Some(ns),
                            end: ne,
                        }
                    }
                    (Some(bs), None) => {
                        let ns = bs.saturating_add(a);
                        let ne = b.map(|bb| bs.saturating_add(bb));
                        SliceRange {
                            start: Some(ns),
                            end: ne,
                        }
                    }
                    _ => SliceRange::unknown(),
                };
                Some(Binding {
                    sample: base_b.sample,
                    range,
                })
            }
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                let tb = self.binding_of_expr(&then_expr.node, env)?;
                let eb = self.binding_of_expr(&else_expr.node, env)?;
                if tb.sample == eb.sample {
                    Some(Binding {
                        sample: tb.sample,
                        range: tb.range.union(&eb.range),
                    })
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn ct_bindings_of_expr(
        &self,
        expr: &Expr,
        env: &NonceEnv,
    ) -> Option<BTreeSet<SampleId>> {
        match expr {
            Expr::Ident(name) => env.ct_bindings.get(name).cloned(),
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                let a = self.ct_bindings_of_expr(&then_expr.node, env)?;
                let b = self.ct_bindings_of_expr(&else_expr.node, env)?;
                let mut out = a;
                out.extend(b);
                Some(out)
            }
            Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.ct_bindings_of_expr(&base.node, env)
            }
            _ => None,
        }
    }

    fn clear_pattern_bindings(pattern: &Pattern, env: &mut NonceEnv) {
        let mut names = Vec::new();
        collect_pattern_idents(pattern, &mut names);
        for n in names {
            env.bindings.remove(&n);
            env.ct_bindings.remove(&n);
        }
    }

    pub(super) fn bind_pattern_from_expr(
        &mut self,
        pattern: &Pattern,
        expr: &Expr,
        env: &mut NonceEnv,
        _loop_depth: usize,
    ) {
        match pattern {
            Pattern::Ident(name) if name != "_" => {
                if let Some(b) = self.binding_of_expr(expr, env) {
                    env.bindings.insert(name.clone(), b);
                }
                if let Some(ct) = self.ct_bindings_of_expr(expr, env) {
                    env.ct_bindings.insert(name.clone(), ct);
                }
            }
            Pattern::Tuple(ps) => {
                if let Expr::Tuple(es) = expr
                    && es.len() == ps.len()
                {
                    for (p, e) in ps.iter().zip(es.iter()) {
                        self.bind_pattern_from_expr(p, &e.node, env, _loop_depth);
                    }
                    return;
                }
                Self::clear_pattern_bindings(pattern, env);
            }
            Pattern::Constructor { args, .. } => {
                if !args.is_empty() {
                    Self::clear_pattern_bindings(pattern, env);
                }
            }
            Pattern::Ident(_) | Pattern::Wildcard | Pattern::Literal(_) => {}
            Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
                env.bindings.remove(base);
                env.ct_bindings.remove(base);
            }
        }
    }

    fn is_ciphertext_expr_of(&self, expr: &Expr, sample: SampleId, env: &NonceEnv) -> bool {
        match expr {
            Expr::Ident(name) => env
                .ct_bindings
                .get(name)
                .is_some_and(|set| set.contains(&sample)),
            Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.is_ciphertext_expr_of(&base.node, sample, env)
            }
            other => {
                let mut ids = BTreeSet::new();
                collect_expr_idents(other, &mut ids);
                ids.iter().any(|id| {
                    env.ct_bindings
                        .get(id)
                        .is_some_and(|set| set.contains(&sample))
                })
            }
        }
    }

    fn expr_mentions_same_sample(&self, expr: &Expr, sample: SampleId, env: &NonceEnv) -> bool {
        let mut ids = BTreeSet::new();
        collect_expr_idents(expr, &mut ids);
        ids.iter()
            .any(|id| env.bindings.get(id).is_some_and(|b| b.sample == sample))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn consume_otp_mask_binding(
        &mut self,
        binding: Binding,
        other_expr: Option<&Expr>,
        lhs_names: &[String],
        use_span: Span,
        sink_desc: &str,
        loop_depth: usize,
        env: &mut NonceEnv,
    ) {
        // Decrypting a ciphertext produced with this pad is not reuse.
        if let Some(other) = other_expr {
            if self.is_ciphertext_expr_of(other, binding.sample, env) {
                return;
            }
            // Single-expression key whitening (e.g. Even-Mansour `P(x xor k) xor k`).
            if self.expr_mentions_same_sample(other, binding.sample, env) {
                return;
            }
        }
        let other_repr = other_expr.map(format_expr).unwrap_or_default();
        let var_name = match env.samples.get(&binding.sample) {
            Some(i) => i.var_name.clone(),
            None => return,
        };
        let mut emitted = Vec::new();
        if let Some(info) = env.samples.get(&binding.sample) {
            if loop_depth > info.loop_depth {
                emitted.push(format!(
                    "OneTimeMask policy violated: one-time pad sampled outside a loop is reused in '{sink_desc}' inside the loop"
                ));
            } else if let Some((_, prev_pt, prev_range)) = info
                .otp_plaintexts
                .iter()
                .find(|(_, pt, r)| r.overlaps(&binding.range) && pt != &other_repr)
            {
                emitted.push(format!(
                    "OneTimeMask policy violated: one-time pad sampled via `<-$` masks two distinct values ('{prev_pt}' and '{other_repr}') in '{sink_desc}'"
                ));
                let _ = prev_range;
            }
        }
        let op = if sink_desc.to_ascii_lowercase().contains("additive") {
            ReuseOperation::Additive
        } else if sink_desc.to_ascii_lowercase().contains("xor") {
            ReuseOperation::Xor
        } else {
            ReuseOperation::Unknown
        };
        let modulus = env.samples.get(&binding.sample).and_then(|i| i.modulus);
        for reason in emitted {
            self.emit_nonce_reuse(
                &var_name,
                use_span,
                reason,
                ReusePolicy::OneTimeMask,
                op,
                modulus,
            );
        }
        if let Some(info) = env.samples.get_mut(&binding.sample) {
            info.otp_plaintexts
                .push((use_span, other_repr, binding.range));
            for n in lhs_names {
                info.otp_ciphertexts.insert(n.clone());
            }
        }
        for n in lhs_names {
            env.ct_bindings
                .entry(n.clone())
                .or_default()
                .insert(binding.sample);
        }
    }

    pub(super) fn consume_nonce_binding(
        &mut self,
        binding: Binding,
        use_span: Span,
        sink_desc: &str,
        loop_depth: usize,
        env: &mut NonceEnv,
    ) {
        let var_name = match env.samples.get(&binding.sample) {
            Some(i) => i.var_name.clone(),
            None => return,
        };
        let mut emitted = Vec::new();
        if let Some(info) = env.samples.get(&binding.sample) {
            if loop_depth > info.loop_depth {
                emitted.push(format!(
                    "UniqueNonce policy violated: randomness sampled outside a loop is reused as the nonce/randomness argument in '{sink_desc}' inside the loop"
                ));
            } else if let Some((_, prev_sink, _)) = info
                .sink_uses
                .iter()
                .find(|(_, _, r)| r.overlaps(&binding.range))
            {
                emitted.push(format!(
                    "UniqueNonce policy violated: randomness sampled via `<-$` is reused in '{sink_desc}' (already consumed by '{prev_sink}')"
                ));
            }
        }
        for reason in emitted {
            self.emit_nonce_reuse(
                &var_name,
                use_span,
                reason,
                ReusePolicy::UniqueNonce,
                ReuseOperation::Unknown,
                None,
            );
        }
        if let Some(info) = env.samples.get_mut(&binding.sample) {
            info.sink_uses
                .push((use_span, sink_desc.to_string(), binding.range));
        }
    }

    fn emit_nonce_reuse(
        &mut self,
        var: &str,
        span: Span,
        reason: String,
        policy: ReusePolicy,
        operation: ReuseOperation,
        modulus: Option<u64>,
    ) {
        if let Some(target) = self.current_target.clone() {
            self.findings.push(KeyReuseFinding {
                target,
                in_function: self.current_is_function,
                var_name: var.to_string(),
                policy,
                operation,
                modulus,
                span,
            });
        }
        if self.allow_two_time_pad {
            self.diags.push(
                DiagnosticEnvelope::warning(
                    "W_TYPE_KEY_REUSE_ALLOWED",
                    span,
                    format!(
                        "@allow(two_time_pad) suppressed one-time key/nonce reuse on '{var}': {reason}; the program runs, but any theorem whose game contains this reuse cannot be PROOFED/BAKED with loss 0"
                    ),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(
                    "Remove `@allow(two_time_pad)` and sample a fresh independent randomness value per consumer, or keep this suppression only for teaching/attack demos.",
                ),
            );
        } else {
            self.diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_NONCE_REUSE",
                    OvenVerdict::Burnt,
                    span,
                    format!("one-time key/nonce reused on '{var}': {reason}"),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(format!(
                    "The one-time mask / nonce freshness policy requires a distinct sample per consumer: sample a fresh independent randomness value via `{var} <-$ ...` inside the loop or before each encryption/signature/masking call."
                )),
            );
        }
    }
}
