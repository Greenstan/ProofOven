use proofoven_ir::call_schema::{hiding_key_arg_indices, resolve_call_args_aead_flex};
use proofoven_ir::scheme_roles::{PrimitiveRole, resolve_call_schema, scheme_info_to_role};
use proofoven_ir::schemes::canonical_method_role;
use proofoven_syntax::{BinOp, CallArg, Expr, LambdaBody, ProtoStmt, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};
use super::expr_predicates::is_mul_generator_expr;
use super::scheme_helpers::{callee_path, collect_param_idents, find_call_arg_for_param, find_scheme_method_info, is_secret_kwarg_name, lookup_scheme_info_scoped, nth_positional_arg, split_path_owner};
use super::state::{InfoFlowAnalyzer, ScopeEnv};

impl InfoFlowAnalyzer {
    // -----------------------------------------------------------------------
    // Structural Secret Parameter Seeding (key / secret / exponent slots)
    // -----------------------------------------------------------------------

    pub(super) fn collect_secret_params_in_proto(
        &self,
        stmts: &[Spanned<ProtoStmt>],
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
        visited_fns: &mut BTreeSet<String>,
    ) {
        if params.is_empty() {
            return;
        }
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (_, v) in entries {
                        self.collect_secret_params_in_expr(
                            &v.node,
                            params,
                            scope,
                            out,
                            visited_fns,
                        );
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.collect_secret_params_in_proto(body, params, scope, out, visited_fns);
                }
                ProtoStmt::LoopRound { range, body, .. } => {
                    self.collect_secret_params_in_expr(
                        &range.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                    self.collect_secret_params_in_proto(body, params, scope, out, visited_fns);
                }
                ProtoStmt::PartyBlock { body, .. } => {
                    self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.collect_secret_params_in_expr(
                        &msg.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
                ProtoStmt::OnHandler {
                    args, guard, body, ..
                } => {
                    for a in args {
                        self.collect_secret_params_in_expr(
                            &a.node,
                            params,
                            scope,
                            out,
                            visited_fns,
                        );
                    }
                    if let Some(g) = guard {
                        self.collect_secret_params_in_expr(
                            &g.node,
                            params,
                            scope,
                            out,
                            visited_fns,
                        );
                    }
                    self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
                }
                ProtoStmt::Stmt(s) => {
                    self.collect_secret_params_in_stmt(s, params, scope, out, visited_fns);
                }
            }
        }
    }

    fn collect_secret_params_in_stmts(
        &self,
        stmts: &[Spanned<Stmt>],
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
        visited_fns: &mut BTreeSet<String>,
    ) {
        for s in stmts {
            self.collect_secret_params_in_stmt(&s.node, params, scope, out, visited_fns);
        }
    }

    fn collect_secret_params_in_stmt(
        &self,
        stmt: &Stmt,
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
        visited_fns: &mut BTreeSet<String>,
    ) {
        match stmt {
            Stmt::Assign { value, .. }
            | Stmt::Sample { dist: value, .. }
            | Stmt::Recv { source: value, .. }
            | Stmt::Output(value)
            | Stmt::Yield(value)
            | Stmt::StepRound { round: value }
            | Stmt::Expr(value) => {
                self.collect_secret_params_in_expr(&value.node, params, scope, out, visited_fns);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
                }
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.collect_secret_params_in_expr(&msg.node, params, scope, out, visited_fns);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.collect_secret_params_in_expr(
                        &a.value.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
            }
            Stmt::For { iter, body, .. } => {
                self.collect_secret_params_in_expr(&iter.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
                if let Some(ei) = expected_iters {
                    self.collect_secret_params_in_expr(&ei.node, params, scope, out, visited_fns);
                }
                self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
            }
            Stmt::Loop { body } => {
                self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_stmts(then_branch, params, scope, out, visited_fns);
                if let Some(eb) = else_branch {
                    self.collect_secret_params_in_stmts(eb, params, scope, out, visited_fns);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.collect_secret_params_in_expr(
                    &scrutinee.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                for (_, arm_body) in arms {
                    self.collect_secret_params_in_stmts(arm_body, params, scope, out, visited_fns);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                self.collect_secret_params_in_expr(&expr.node, params, scope, out, visited_fns);
                if let Some(it) = iters {
                    self.collect_secret_params_in_expr(&it.node, params, scope, out, visited_fns);
                }
            }
            Stmt::BigO { target, vary } => {
                self.collect_secret_params_in_expr(&target.node, params, scope, out, visited_fns);
                for (_, v) in vary {
                    self.collect_secret_params_in_expr(&v.node, params, scope, out, visited_fns);
                }
            }
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
        }
    }

    fn collect_secret_params_in_expr(
        &self,
        expr: &Expr,
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
        visited_fns: &mut BTreeSet<String>,
    ) {
        match expr {
            Expr::Binary { op, lhs, rhs } => {
                // Exponent of `g^x` (or general `base^x`) is a secret-slot usage.
                if *op == BinOp::Pow {
                    collect_param_idents(&rhs.node, params, out);
                }
                // Elliptic-curve scalar multiplication `G * x` / `x * G`.
                if *op == BinOp::Mul {
                    if is_mul_generator_expr(&lhs.node) {
                        collect_param_idents(&rhs.node, params, out);
                    } else if is_mul_generator_expr(&rhs.node) {
                        collect_param_idents(&lhs.node, params, out);
                    }
                }
                self.collect_secret_params_in_expr(&lhs.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&rhs.node, params, scope, out, visited_fns);
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                self.mark_call_secret_arg_params(
                    &callee.node,
                    args,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                self.collect_secret_params_in_expr(&callee.node, params, scope, out, visited_fns);
                for (_, u_expr) in using {
                    self.collect_secret_params_in_expr(
                        &u_expr.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
                for a in args {
                    self.collect_secret_params_in_expr(
                        &a.value.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => {
                self.collect_secret_params_in_expr(&inner.node, params, scope, out, visited_fns);
            }
            Expr::Field { base, .. } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out, visited_fns);
            }
            Expr::Index { base, index } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&index.node, params, scope, out, visited_fns);
            }
            Expr::Slice {
                base, start, end, ..
            } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out, visited_fns);
                if let Some(s) = start {
                    self.collect_secret_params_in_expr(&s.node, params, scope, out, visited_fns);
                }
                if let Some(e) = end {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
                }
            }
            Expr::Range { start, end, .. } => {
                self.collect_secret_params_in_expr(&start.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&end.node, params, scope, out, visited_fns);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.collect_secret_params_in_expr(&x.node, params, scope, out, visited_fns);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.collect_secret_params_in_expr(&k.node, params, scope, out, visited_fns);
                    self.collect_secret_params_in_expr(&v.node, params, scope, out, visited_fns);
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(
                    &then_expr.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                self.collect_secret_params_in_expr(
                    &else_expr.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                self.collect_secret_params_in_expr(&elem.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&iter.node, params, scope, out, visited_fns);
                if let Some(f) = filter {
                    self.collect_secret_params_in_expr(&f.node, params, scope, out, visited_fns);
                }
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(e) => {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
                }
                LambdaBody::Block(stmts) => {
                    self.collect_secret_params_in_stmts(stmts, params, scope, out, visited_fns);
                }
            },
            Expr::Realizes { proto, func } => {
                self.collect_secret_params_in_expr(&proto.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&func.node, params, scope, out, visited_fns);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.collect_secret_params_in_expr(
                    &construction.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                self.collect_secret_params_in_expr(&ideal.node, params, scope, out, visited_fns);
                if let Some(sim) = simulator {
                    self.collect_secret_params_in_expr(&sim.node, params, scope, out, visited_fns);
                }
            }
            Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_)
            | Expr::Ident(_) => {}
        }
    }

    fn mark_call_secret_arg_params(
        &self,
        callee: &Expr,
        args: &[CallArg],
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
        visited_fns: &mut BTreeSet<String>,
    ) {
        // Explicit named secret/key arguments always mark referenced parameters.
        for a in args {
            if let Some(name) = &a.name {
                if is_secret_kwarg_name(name) {
                    collect_param_idents(&a.value.node, params, out);
                }
            }
        }

        let empty = ScopeEnv::default();
        let raw_path = callee_path(callee);
        let canon_path = self.canonicalize_path(&raw_path, &empty, scope);

        // Interprocedural structural inference into user-defined functions.
        if let Some(fn_key) = self.resolve_user_fn(callee, &empty, scope) {
            if visited_fns.insert(fn_key.clone()) {
                if let Some(def) = self.user_fns.get(&fn_key).cloned() {
                    let callee_params: BTreeSet<String> =
                        def.params.iter().map(|p| p.name.clone()).collect();
                    let mut callee_secret_params = BTreeSet::new();
                    self.collect_secret_params_in_stmts(
                        &def.body,
                        &callee_params,
                        &def.module_scope,
                        &mut callee_secret_params,
                        visited_fns,
                    );
                    for (idx, p) in def.params.iter().enumerate() {
                        if callee_secret_params.contains(&p.name) {
                            if let Some(arg) = find_call_arg_for_param(args, idx, &p.name) {
                                collect_param_idents(&arg.value.node, params, out);
                            }
                        }
                    }
                }
                visited_fns.remove(&fn_key);
            }
            // Do not stop before checking SchemeKind metadata (e.g. spoofed `FakeEnc is SymEnc`).
        }

        // Positional secret slots keyed on SchemeInfo / `@roles` (even for spoofed
        // schemes like `FakeEnc is SymEnc`, whose key slot is still declared secret).
        if let Some((Some(owner), method)) = split_path_owner(&canon_path)
            .or_else(|| split_path_owner(&raw_path))
        {
            if let Some(info) = lookup_scheme_info_scoped(&self.schemes, &owner, scope) {
                let role = canonical_method_role(&method);
                let prim_role = scheme_info_to_role(info);
                let schema_callee = format!("{}.{method}", info.qualified_name);
                let schema = resolve_call_schema(&schema_callee, args.len(), &self.schemes);
                let default_secret_idx = match (prim_role, role) {
                    (PrimitiveRole::Aead | PrimitiveRole::SymEnc, Some("encrypt" | "decrypt")) => {
                        Some(0)
                    }
                    (PrimitiveRole::Pke, Some("decrypt")) => Some(0),
                    (PrimitiveRole::Kem, Some("decapsulate")) => Some(0),
                    (PrimitiveRole::Mac, Some("tag" | "verify")) => Some(0),
                    (PrimitiveRole::Signature, Some("sign")) => Some(0),
                    _ => None,
                };
                if default_secret_idx.is_some() {
                    if let Some(idx) = schema.key_idx.or(default_secret_idx) {
                        let declared_key_name = schema.key_idx.and_then(|ki| {
                            find_scheme_method_info(info, &method, role)
                                .and_then(|m| m.params.get(ki))
                                .map(|p| p.name.as_str())
                        });
                        if let Some(arg) = args
                            .iter()
                            .find(|a| {
                                a.name.as_deref().is_some_and(|n| {
                                    is_secret_kwarg_name(n) || declared_key_name == Some(n)
                                })
                            })
                            .or_else(|| nth_positional_arg(args, idx))
                        {
                            collect_param_idents(&arg.value.node, params, out);
                        }
                    }
                }
                return;
            }
        }

        // Skip primitive key-slot fallback if shadowed by a user definition.
        if self.is_shadowed_by_user_def(callee, &empty, scope) {
            return;
        }

        let last = canon_path.rsplit('.').next().unwrap_or(&canon_path);
        let lower_last = last.to_ascii_lowercase();
        let mrole = canonical_method_role(&lower_last);

        // Exact stdlib primitive role lookup (declared schemes were handled above).
        // Unannotated user identifiers (e.g. `aes_fake`, `hmac_evil`, `mac_machine`,
        // `Machine.verify`) resolve to `PrimitiveRole::Unknown` and fail closed.
        let empty_schemes = BTreeMap::new();
        let schema = resolve_call_schema(&canon_path, args.len(), &empty_schemes);
        let is_keygen =
            matches!(mrole, Some("keygen" | "setup")) || lower_last == "kem_keygen";
        let is_secret_key_call = match schema.role {
            PrimitiveRole::Aead | PrimitiveRole::SymEnc | PrimitiveRole::Mac => true,
            PrimitiveRole::Kdf | PrimitiveRole::Prf => true,
            PrimitiveRole::Pke => {
                mrole == Some("decrypt") || matches!(lower_last.as_str(), "pke_dec" | "adec")
            }
            PrimitiveRole::Kem => mrole == Some("decapsulate") || lower_last == "kem_decaps",
            PrimitiveRole::Signature => mrole == Some("sign") || lower_last == "ds_sign",
            PrimitiveRole::Hash | PrimitiveRole::Otp | PrimitiveRole::Unknown => {
                // Exact `aead_seal` compatibility (`w5_infoflow_tests.rs:941`).
                lower_last == "aead_seal"
            }
        };
        if !is_secret_key_call || is_keygen {
            return;
        }

        // Canonical schema resolution for named-argument reordering on exact stdlib calls
        // (intentionally exclude `pke_enc`/`aenc` because slot 0 is a public key).
        if !matches!(lower_last.as_str(), "pke_enc" | "aenc") {
            if let Ok(resolved) = resolve_call_args_aead_flex(&canon_path, args) {
                if let Some(key_indices) = hiding_key_arg_indices(&canon_path, resolved.len()) {
                    for &idx in key_indices {
                        if let Some(expr) = resolved.get(idx) {
                            collect_param_idents(expr, params, out);
                        }
                    }
                    return;
                }
                let dec_idx = match lower_last.as_str() {
                    "sdec" => match resolved.len() {
                        2 => Some(1),
                        3 | 4 => Some(0),
                        _ => None,
                    },
                    "aead_dec" | "aead_decrypt" | "aes_gcm_dec" | "decrypt" | "pke_dec"
                    | "adec" => Some(0),
                    _ => None,
                };
                if let Some(idx) = dec_idx {
                    if let Some(expr) = resolved.get(idx) {
                        collect_param_idents(expr, params, out);
                    }
                    return;
                }
            }
        }

        // Positional fallback strictly from `ResolvedCallSchema` (or exact `aead_seal`).
        let secret_idx = schema
            .key_idx
            .or_else(|| (lower_last == "aead_seal").then_some(0));
        if let Some(idx) = secret_idx {
            if let Some(arg) = nth_positional_arg(args, idx) {
                collect_param_idents(&arg.value.node, params, out);
            }
        }
    }
}
