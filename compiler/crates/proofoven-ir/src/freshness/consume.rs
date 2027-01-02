use super::checker::FreshnessChecker;
use super::consts::eval_const_int;
use super::prov::ExprProvenance;
use super::sinks::{is_xor_bytes_call, resolve_primitive_callee};
use super::types::{
    mark_may_alias, merge_binding_list, merge_ct_map, Binding, ContainerKey, CtOrigin,
    KeyReuseFinding, MaskOp, NonceEnv, ReuseOperation, ReusePolicy, SampleId,
};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::primitives::{CapTag, PrimitiveKind};
use proofoven_syntax::{BinOp, Expr, LambdaBody, Param, Span, Stmt};
use std::collections::{BTreeMap, BTreeSet};

impl<'a> FreshnessChecker<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_lambda_invocation(
        &mut self,
        params: &[Param],
        body: &LambdaBody,
        arg_provs: &[ExprProvenance],
        arg_reprs: &[String],
        captured_bindings: &BTreeMap<String, Vec<Binding>>,
        captured_reprs: &BTreeMap<String, String>,
        lhs_names: &[String],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) -> ExprProvenance {
        if self.lambda_call_depth >= 16 {
            return ExprProvenance::default();
        }
        let mut call_env = env.clone();
        // Prefer captured closure bindings/reprs over call-site bindings (Rev #12).
        for (k, v) in captured_bindings {
            call_env.bindings.insert(k.clone(), v.clone());
        }
        for (k, v) in captured_reprs {
            call_env.repr_overrides.insert(k.clone(), v.clone());
        }
        for (i, p) in params.iter().enumerate() {
            call_env.bindings.remove(&p.name);
            call_env.ct_bindings.remove(&p.name);
            call_env.containers.remove(&p.name);
            call_env.container_cts.remove(&p.name);
            call_env.container_lens.remove(&p.name);
            call_env.repr_overrides.remove(&p.name);
            if let Some(ap) = arg_provs.get(i) {
                ap.apply_to_var(&p.name, &mut call_env);
            }
            if let Some(repr) = arg_reprs.get(i) {
                call_env.repr_overrides.insert(p.name.clone(), repr.clone());
            }
        }
        self.lambda_call_depth += 1;
        let ret_prov = match body {
            LambdaBody::Expr(e) => {
                // Single-use lambdas and pipe-lambdas run at call-site `loop_depth` (`EXT-GW5-198`).
                self.check_expr_prov(&e.node, e.span, lhs_names, loop_depth, &mut call_env, scope)
            }
            LambdaBody::Block(stmts) => {
                self.check_stmts(stmts, loop_depth, &mut call_env, scope);
                self.collect_block_return_prov(stmts, &call_env)
            }
        };
        self.lambda_call_depth -= 1;
        env.absorb_sample_uses_only(&call_env);
        for n in lhs_names {
            if let Some(ct) = call_env.ct_bindings.get(n) {
                merge_ct_map(env.ct_bindings.entry(n.clone()).or_default(), ct);
            }
        }
        ret_prov
    }

    fn collect_block_return_prov(&self, stmts: &[proofoven_syntax::Spanned<Stmt>], env: &NonceEnv) -> ExprProvenance {
        let mut out: Option<ExprProvenance> = None;
        for s in stmts {
            let candidate = match &s.node {
                Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                    Some(self.simple_expr_prov(&e.node, env))
                }
                _ => None,
            };
            if let Some(p) = candidate {
                out = Some(match out {
                    None => p,
                    Some(mut prev) => {
                        prev.merge_from(&p);
                        prev
                    }
                });
            }
        }
        if let Some(p) = out {
            return p;
        }
        if let Some(last) = stmts.last() {
            if let Stmt::Expr(e) = &last.node {
                return self.simple_expr_prov(&e.node, env);
            }
        }
        ExprProvenance::default()
    }

    fn exact_ct_origins(
        &self,
        expr: &Expr,
        sample: SampleId,
        env: &NonceEnv,
    ) -> Option<BTreeSet<CtOrigin>> {
        match expr {
            Expr::Ident(name) => env.ct_bindings.get(name)?.get(&sample).cloned(),
            Expr::Slice { base, .. } => self.exact_ct_origins(&base.node, sample, env),
            Expr::Field { base, .. } => {
                if let Some((root, path)) = super::bindings::expr_container_path(expr, &env.consts)
                {
                    if let Some(m) = env.container_cts.get(&root) {
                        return m.get(&path)?.get(&sample).cloned();
                    }
                }
                self.exact_ct_origins(&base.node, sample, env)
            }
            Expr::Index { .. } => {
                let (root, path) = super::bindings::expr_container_path(expr, &env.consts)?;
                env.container_cts.get(&root)?.get(&path)?.get(&sample).cloned()
            }
            _ => None,
        }
    }

    /// Strict decryption exemption coupled to ciphertext origin and outer mask operation:
    /// - `MaskOp::Xor`: only exact `ct` (ident/slice/field/index) with `CtOrigin::Xor`.
    /// - `MaskOp::Sub` (`ct - pad`): only exact `ct` with `Add | ModAdd(_)`, or `(ct + c)` /
    ///   `(c + ct)` where `ct` has `ModAdd(q)` (`q >= 2`) and `c > 0 && c % q == 0`.
    /// - `MaskOp::Add` (`ct + pad`): only exact `ct` with `Sub | ModSub(_)`, or `(ct - c)`
    ///   where `ct` has `ModSub(q)` (`q >= 2`) and `c > 0 && c % q == 0`.
    /// Never allows `% m` inside `is_ciphertext_expr_of`.
    fn is_ciphertext_expr_of(
        &self,
        expr: &Expr,
        sample: SampleId,
        op: MaskOp,
        env: &NonceEnv,
    ) -> bool {
        match op {
            MaskOp::Xor => self
                .exact_ct_origins(expr, sample, env)
                .is_some_and(|os| os.contains(&CtOrigin::Xor)),
            MaskOp::Sub => {
                if self.exact_ct_origins(expr, sample, env).is_some_and(|os| {
                    os.iter()
                        .any(|o| matches!(o, CtOrigin::Add | CtOrigin::ModAdd(_)))
                }) {
                    return true;
                }
                if let Expr::Binary {
                    op: BinOp::Add,
                    lhs,
                    rhs,
                } = expr
                {
                    if let Some(c) = eval_const_int(&rhs.node, &env.consts) {
                        if c > 0
                            && self
                                .exact_ct_origins(&lhs.node, sample, env)
                                .is_some_and(|os| {
                                    os.iter().any(
                                        |o| matches!(o, CtOrigin::ModAdd(q) if *q >= 2 && c % *q == 0),
                                    )
                                })
                        {
                            return true;
                        }
                    }
                    if let Some(c) = eval_const_int(&lhs.node, &env.consts) {
                        if c > 0
                            && self
                                .exact_ct_origins(&rhs.node, sample, env)
                                .is_some_and(|os| {
                                    os.iter().any(
                                        |o| matches!(o, CtOrigin::ModAdd(q) if *q >= 2 && c % *q == 0),
                                    )
                                })
                        {
                            return true;
                        }
                    }
                }
                false
            }
            MaskOp::Add => {
                if self.exact_ct_origins(expr, sample, env).is_some_and(|os| {
                    os.iter()
                        .any(|o| matches!(o, CtOrigin::Sub | CtOrigin::ModSub(_)))
                }) {
                    return true;
                }
                if let Expr::Binary {
                    op: BinOp::Sub,
                    lhs,
                    rhs,
                } = expr
                {
                    if let Some(c) = eval_const_int(&rhs.node, &env.consts) {
                        if c > 0
                            && self
                                .exact_ct_origins(&lhs.node, sample, env)
                                .is_some_and(|os| {
                                    os.iter().any(
                                        |o| matches!(o, CtOrigin::ModSub(q) if *q >= 2 && c % *q == 0),
                                    )
                                })
                        {
                            return true;
                        }
                    }
                }
                false
            }
            MaskOp::Unknown => false,
        }
    }

    /// Exact XOR involution exemption: requires exact matching non-unknown `SliceRange`
    /// and MUST-alias (`!may_alias`) on both sides (Rev #2).
    pub(super) fn is_direct_xor_involution_of(
        &self,
        expr: &Expr,
        binding: Binding,
        env: &NonceEnv,
    ) -> bool {
        if binding.may_alias || binding.range.start.is_none() {
            return false;
        }
        let Expr::Binary {
            op: BinOp::Xor,
            lhs,
            rhs,
        } = expr
        else {
            return false;
        };
        let exact_match = |e: &Expr| -> bool {
            self.bindings_of_expr(e, env)
                .iter()
                .any(|b| b.sample == binding.sample && b.range == binding.range && !b.may_alias)
        };
        exact_match(&lhs.node) ^ exact_match(&rhs.node)
    }

    /// Narrow single-expression key-whitening exemption (`EXT-GW5-92`): allows genuine
    /// Even-Mansour whitening via catalog PRP/PRF/Hash/BlockCipher primitives or
    /// undeclared symbolic oracles `P(m xor k) xor k`, while rejecting user helpers
    /// (`fn noop(x): return 0`), `xor_bytes`, and unwhitened calls like `len(r) xor r`.
    fn is_key_whitening_call_of(
        &self,
        expr: &Expr,
        sample: SampleId,
        env: &NonceEnv,
        scope: &[String],
    ) -> bool {
        let Expr::Call { callee, args, .. } = expr else {
            return false;
        };
        if is_xor_bytes_call(&callee.node) {
            return false;
        }
        if matches!(&callee.node, Expr::Ident(name) if env.lambdas.contains_key(name)) {
            return false;
        }
        if self
            .flow
            .resolve_callee(&callee.node, scope)
            .is_some_and(|(_, sum)| !sum.is_stdlib)
        {
            return false;
        }
        if let Some((info, _, _)) = resolve_primitive_callee(&callee.node) {
            let is_crypto_fn = matches!(
                info.kind,
                PrimitiveKind::BlockCipher
                    | PrimitiveKind::Hash
                    | PrimitiveKind::Mac
                    | PrimitiveKind::Kdf
                    | PrimitiveKind::Aead
                    | PrimitiveKind::StreamCipher
            ) || info.caps.iter().any(|c| {
                matches!(
                    c,
                    CapTag::Prp | CapTag::Prf | CapTag::RandomOracle | CapTag::TrapdoorPermutation
                )
            });
            return is_crypto_fn
                && args
                    .iter()
                    .any(|a| self.arg_directly_whitens_sample(&a.value.node, sample, env, true));
        }
        if self.flow.resolve_callee(&callee.node, scope).is_some() {
            return false;
        }
        // Uninterpreted symbolic oracle (e.g. `P(m1 xor em_k) xor em_k`): require a real
        // binary whitening mix with a non-zero non-self term (rejects `len(r)`, `id(r)`).
        args.iter()
            .any(|a| self.arg_directly_whitens_sample(&a.value.node, sample, env, false))
    }

    fn arg_directly_whitens_sample(
        &self,
        expr: &Expr,
        sample: SampleId,
        env: &NonceEnv,
        allow_bare: bool,
    ) -> bool {
        let has_sample = |e: &Expr| -> bool {
            self.bindings_of_expr(e, env)
                .iter()
                .any(|b| b.sample == sample)
        };
        match expr {
            Expr::Ident(_) | Expr::Slice { .. } | Expr::Index { .. } | Expr::Field { .. } => {
                allow_bare && has_sample(expr)
            }
            Expr::Binary {
                op: BinOp::Xor | BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
            } => {
                let l_has = self.arg_directly_whitens_sample(&lhs.node, sample, env, true);
                let r_has = self.arg_directly_whitens_sample(&rhs.node, sample, env, true);
                if allow_bare {
                    l_has || r_has
                } else {
                    (l_has
                        && !r_has
                        && eval_const_int(&rhs.node, &env.consts) != Some(0))
                        || (r_has
                            && !l_has
                            && eval_const_int(&lhs.node, &env.consts) != Some(0))
                }
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn consume_otp_mask_binding(
        &mut self,
        binding: Binding,
        other_expr: Option<&Expr>,
        other_repr_override: Option<String>,
        lhs_names: &[String],
        use_span: Span,
        sink_desc: &str,
        mask_op: MaskOp,
        allow_ct_decrypt: bool,
        record_origin: Option<CtOrigin>,
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        if let Some(info) = env.samples.get(&binding.sample) {
            if info.verified_nonce_schedule {
                return;
            }
        }
        if let Some(other) = other_expr {
            if allow_ct_decrypt && self.is_ciphertext_expr_of(other, binding.sample, mask_op, env) {
                return;
            }
            if matches!(mask_op, MaskOp::Xor)
                && self.is_direct_xor_involution_of(other, binding, env)
            {
                return;
            }
            if self.is_key_whitening_call_of(other, binding.sample, env, scope) {
                return;
            }
        }
        let other_repr = other_repr_override
            .or_else(|| other_expr.map(|e| self.canonical_expr_repr(e, env)))
            .unwrap_or_default();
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
            } else if let Some((_, prev_pt, _)) = info
                .otp_plaintexts
                .iter()
                .find(|(_, pt, r)| r.overlaps(&binding.range) && pt != &other_repr)
            {
                emitted.push(format!(
                    "OneTimeMask policy violated: one-time pad sampled via `<-$` masks two distinct values ('{prev_pt}' and '{other_repr}') in '{sink_desc}'"
                ));
            }
        }
        if let Some(((_, ck), prev_callees)) = env
            .domain_pad_uses
            .iter()
            .find(|((sid, _), _)| *sid == binding.sample)
        {
            let prev = prev_callees
                .iter()
                .next()
                .map(String::as_str)
                .unwrap_or("domain-pad");
            emitted.push(format!(
                "OneTimeMask policy violated: key/pad sampled via `<-$` was already used in domain-separated XOR pad ('{ck}') inside '{prev}' and is reused in '{sink_desc}'"
            ));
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
            if record_origin.is_some() {
                for n in lhs_names {
                    info.otp_ciphertexts.insert(n.clone());
                }
            }
        }
        if let Some(orig) = record_origin {
            for n in lhs_names {
                env.ct_bindings
                    .entry(n.clone())
                    .or_default()
                    .entry(binding.sample)
                    .or_default()
                    .insert(orig);
            }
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

    pub(super) fn record_container_push(
        &self,
        base: &Expr,
        elem_prov: &ExprProvenance,
        env: &mut NonceEnv,
    ) {
        let Some((root, mut path)) = super::bindings::expr_container_path(base, &env.consts) else {
            return;
        };
        let key = if path.is_empty() {
            if let Some(len) = env.container_lens.get(&root).copied() {
                env.container_lens.insert(root.clone(), len + 1);
                ContainerKey::Index(len as i64)
            } else {
                ContainerKey::Unknown
            }
        } else {
            ContainerKey::Unknown
        };
        path.push(key);
        if path.last() == Some(&ContainerKey::Unknown) && !elem_prov.bindings.is_empty() {
            let entry = env
                .containers
                .entry(root)
                .or_default()
                .entry(path)
                .or_default();
            let may_bs = mark_may_alias(elem_prov.bindings.clone());
            merge_binding_list(entry, &may_bs);
            return;
        }
        self.write_container_path(&root, &path, elem_prov, env);
    }

    pub(super) fn emit_nonce_reuse(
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
                .with_repair("Remove `@allow(two_time_pad)` and sample a fresh independent randomness value per consumer, or keep this suppression only for teaching/attack demos."),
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
