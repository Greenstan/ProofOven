use proofoven_ir::call_schema::resolve_call_args_aead_flex;
use proofoven_syntax::{BinOp, Expr, LambdaBody, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
use super::expr_predicates::{is_full_domain_scalar_exponent_in_env, is_narrowing_binop, is_pure_deterministic_expr, is_zero_expr};
use super::lattice::{FlowKind, FlowVal, Label, join_pc};
use super::scheme_helpers::{callee_path, is_secret_name};
use super::state::{ClosureDef, InfoFlowAnalyzer, PcState, ScopeEnv};

impl InfoFlowAnalyzer {
    pub(super) fn eval_expr_val(&mut self, expr: &Expr, env: &ScopeEnv, pc: PcState<'_>) -> FlowVal {
        let val = match expr {
            Expr::Int(0) => FlowVal::public_const(true),
            Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Str(_)
            | Expr::Bits { .. } | Expr::HexBytes(_) => {
                FlowVal::public_const(is_zero_expr(expr))
            }

            Expr::Ident(name) => {
                let scope = self.module_stack.clone();
                if let Some(existing) = env.get(name) {
                    if let Some(mid) = &existing.mask_id {
                        self.expr_read_masks.insert(mid.clone());
                    }
                    existing.clone()
                } else if let Some((ckey, cty, cexpr, cscope)) =
                    self.resolve_const_def(name, &scope)
                {
                    if self.const_eval_stack.insert(ckey.clone()) {
                        let prev_mod = std::mem::replace(&mut self.module_stack, cscope.clone());
                        let prev_emit = self.emit_effects;
                        self.emit_effects = false;
                        let empty = ScopeEnv::default();
                        let mut cval = self.eval_expr_val(&cexpr, &empty, PcState::PUBLIC);
                        self.emit_effects = prev_emit;
                        self.module_stack = prev_mod;
                        self.const_eval_stack.remove(&ckey);
                        cval.is_known_constant = true;
                        cval.is_known_zero |= is_zero_expr(&cexpr);
                        if let Some(ty) = cty {
                            let mut fvis = BTreeSet::new();
                            if self.is_secret_type_resolved(&ty, &cscope, &mut fvis) {
                                cval = FlowVal::secret(Some(name.clone()));
                                cval.is_known_constant = true;
                            }
                        }
                        cval
                    } else {
                        FlowVal::public_const(false)
                    }
                } else if let Some(fn_key) =
                    self.resolve_user_fn(&Expr::Ident(name.clone()), env, &scope)
                {
                    FlowVal::with_fn_ref(fn_key)
                } else if is_secret_name(name) {
                    if self.emit_effects {
                        self.secret_vars.insert(name.clone());
                    }
                    FlowVal::secret(Some(name.clone()))
                } else {
                    FlowVal::public()
                }
            }

            Expr::Call {
                callee,
                using,
                args,
            } => {
                // Always evaluate `using` expressions under the caller's pc with effects enabled.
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
                    let rv = self.eval_closure_def(None, def, args, env, pc);
                    if using_taint.label() == Label::Secret {
                        FlowVal::join(&rv, &using_taint)
                    } else {
                        rv
                    }
                } else if let Expr::Ident(name) = &callee.node {
                    if env.locally_bound.contains(name) {
                        let callee_val = env.get(name).cloned().unwrap_or_else(FlowVal::public);
                        self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc)
                    } else if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &scope) {
                        let rv = self.eval_user_fn_call(&fn_key, args, env, pc);
                        if using_taint.label() == Label::Secret {
                            FlowVal::join(&rv, &using_taint)
                        } else {
                            rv
                        }
                    } else if self.is_shadowed_by_user_def(&callee.node, env, &scope) {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    } else if self.is_effective_declassify_callee(&callee.node, env, &scope) {
                        self.eval_declassify_call(args, &using_taint, env, pc)
                    } else if let Some((_, fields, sscope)) =
                        self.resolve_struct_def(&callee.node, env, &scope)
                    {
                        self.eval_struct_ctor(&fields, &sscope, args, &using_taint, env, pc)
                    } else if self.is_effective_xor_bytes_callee(&callee.node, env, &scope) {
                        let raw = callee_path(&callee.node);
                        let canon = self.canonicalize_path(&raw, env, &scope);
                        match resolve_call_args_aead_flex(&canon, args) {
                            Ok(resolved) if resolved.len() == 2 => {
                                let mv = self.eval_masked_binary(
                                    resolved[0],
                                    resolved[1],
                                    false,
                                    true,
                                    env,
                                    pc,
                                    &scope,
                                );
                                if using_taint.label() == Label::Secret {
                                    FlowVal::join(&mv, &using_taint)
                                } else {
                                    mv
                                }
                            }
                            _ => {
                                let mut result = using_taint;
                                for a in args {
                                    let av = self.eval_expr_val(&a.value.node, env, pc);
                                    result = FlowVal::join(&result, &av);
                                }
                                result
                            }
                        }
                    } else if self.is_effective_hiding_callee(&callee.node, env, &scope) {
                        self.eval_hiding_call(&callee.node, args, &using_taint, env, pc, &scope)
                    } else {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    }
                } else if let Expr::Field { .. } = &callee.node {
                    let raw = callee_path(&callee.node);
                    let root = raw.split('.').next().unwrap_or(&raw);
                    if raw.is_empty()
                        || (env.locally_bound.contains(root)
                            && !env.trusted_crypto_owners.contains(root))
                    {
                        let callee_val = self.eval_expr_val(&callee.node, env, pc);
                        self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc)
                    } else if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &scope) {
                        let rv = self.eval_user_fn_call(&fn_key, args, env, pc);
                        if using_taint.label() == Label::Secret {
                            FlowVal::join(&rv, &using_taint)
                        } else {
                            rv
                        }
                    } else if self.is_shadowed_by_user_def(&callee.node, env, &scope) {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    } else if let Some((_, fields, sscope)) =
                        self.resolve_struct_def(&callee.node, env, &scope)
                    {
                        self.eval_struct_ctor(&fields, &sscope, args, &using_taint, env, pc)
                    } else if self.is_effective_xor_bytes_callee(&callee.node, env, &scope) {
                        let canon = self.canonicalize_path(&raw, env, &scope);
                        match resolve_call_args_aead_flex(&canon, args) {
                            Ok(resolved) if resolved.len() == 2 => {
                                let mv = self.eval_masked_binary(
                                    resolved[0],
                                    resolved[1],
                                    false,
                                    true,
                                    env,
                                    pc,
                                    &scope,
                                );
                                if using_taint.label() == Label::Secret {
                                    FlowVal::join(&mv, &using_taint)
                                } else {
                                    mv
                                }
                            }
                            _ => {
                                let mut result = using_taint;
                                for a in args {
                                    let av = self.eval_expr_val(&a.value.node, env, pc);
                                    result = FlowVal::join(&result, &av);
                                }
                                result
                            }
                        }
                    } else if self.is_effective_hiding_callee(&callee.node, env, &scope) {
                        self.eval_hiding_call(&callee.node, args, &using_taint, env, pc, &scope)
                    } else {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    }
                } else {
                    // Fallback for `make_lam(sk)()`, `t[0](s)`, `(if c then f else g)(s)`, etc.
                    let callee_val = self.eval_expr_val(&callee.node, env, pc);
                    self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc)
                }
            }

            Expr::Binary { op, lhs, rhs } => {
                let scope = self.module_stack.clone();
                if *op == BinOp::Pow {
                    let lv = self.eval_expr_val(&lhs.node, env, pc);
                    let rv = self.eval_expr_val(&rhs.node, env, pc);
                    if lv.label() != Label::Secret
                        && self.is_verified_pow_generator(&lhs.node, env)
                        && !rv.is_narrowed
                        && is_full_domain_scalar_exponent_in_env(&rhs.node, &rv, env)
                    {
                        FlowVal::public()
                    } else {
                        let mut res = FlowVal::join(&lv, &rv);
                        res.mask_id = None;
                        res.is_verified_generator = false;
                        res
                    }
                } else if *op == BinOp::Mul {
                    let lv = self.eval_expr_val(&lhs.node, env, pc);
                    let rv = self.eval_expr_val(&rhs.node, env, pc);
                    if (lv.label() != Label::Secret
                        && self.is_verified_mul_generator(&lhs.node, env)
                        && !rv.is_narrowed
                        && is_full_domain_scalar_exponent_in_env(&rhs.node, &rv, env))
                        || (rv.label() != Label::Secret
                            && self.is_verified_mul_generator(&rhs.node, env)
                            && !lv.is_narrowed
                            && is_full_domain_scalar_exponent_in_env(&lhs.node, &lv, env))
                    {
                        FlowVal::public()
                    } else {
                        let mut res = FlowVal::join(&lv, &rv);
                        res.is_known_zero = lv.is_known_zero || rv.is_known_zero;
                        res.is_known_constant = lv.is_known_constant && rv.is_known_constant;
                        res.mask_id = None;
                        res.is_verified_generator = false;
                        res
                    }
                } else if *op == BinOp::Xor {
                    let mut res = self.eval_masked_binary(
                        &lhs.node, &rhs.node, false, true, env, pc, &scope,
                    );
                    if is_pure_deterministic_expr(&lhs.node) && lhs.node == rhs.node {
                        res.is_known_zero = true;
                    }
                    res
                } else if matches!(op, BinOp::Add | BinOp::Sub) {
                    let is_sub = *op == BinOp::Sub;
                    let mut res = self.eval_masked_binary(
                        &lhs.node, &rhs.node, true, is_sub, env, pc, &scope,
                    );
                    if is_sub
                        && is_pure_deterministic_expr(&lhs.node)
                        && lhs.node == rhs.node
                    {
                        res.is_known_zero = true;
                    }
                    res
                } else if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                    let l = self.eval_expr_val(&lhs.node, env, pc);
                    let rhs_pc = join_pc(pc, &l, &lhs.node, env);
                    let r = self.eval_expr_val(&rhs.node, env, rhs_pc.as_ref());
                    let mut res = FlowVal::join(&l, &r);
                    res.mask_id = None;
                    res.is_verified_generator = false;
                    res.is_known_zero = false;
                    res.is_known_constant = l.is_known_constant && r.is_known_constant;
                    if res.label() == Label::Secret {
                        res.is_narrowed = true;
                    }
                    res
                } else if is_narrowing_binop(*op) {
                    let l = self.eval_expr_val(&lhs.node, env, pc);
                    let r = self.eval_expr_val(&rhs.node, env, pc);
                    let mut res = FlowVal::join(&l, &r);
                    res.mask_id = None;
                    res.is_verified_generator = false;
                    res.is_known_constant = l.is_known_constant && r.is_known_constant;
                    res.is_known_zero = match op {
                        BinOp::BitAnd => l.is_known_zero || r.is_known_zero,
                        BinOp::Mod => {
                            l.is_known_zero
                                || matches!(&rhs.node, Expr::Int(1))
                                || matches!(&rhs.node, Expr::BigInt(s) if s.trim() == "1")
                        }
                        _ => false,
                    };
                    if res.label() == Label::Secret {
                        res.is_narrowed = true;
                    }
                    res
                } else {
                    let l = self.eval_expr_val(&lhs.node, env, pc);
                    let r = self.eval_expr_val(&rhs.node, env, pc);
                    let mut res = FlowVal::join(&l, &r);
                    res.mask_id = None;
                    res.is_verified_generator = false;
                    res.is_known_constant = l.is_known_constant && r.is_known_constant;
                    res
                }
            }

            Expr::Unary { op, expr: inner } => {
                let mut v = self.eval_expr_val(&inner.node, env, pc);
                v.is_verified_generator = false;
                if matches!(op, UnaryOp::Not | UnaryOp::BitNot) {
                    v.mask_id = None;
                    if v.label() == Label::Secret {
                        v.is_narrowed = true;
                    }
                    v.is_known_zero = false;
                } else if matches!(op, UnaryOp::Inv) {
                    v.mask_id = None;
                }
                v
            }

            Expr::Field { base, field } => {
                let scope = self.module_stack.clone();
                let raw = callee_path(expr);
                let root = raw.split('.').next().unwrap_or(&raw);
                if !raw.is_empty() && !env.locally_bound.contains(root) {
                    if let Some(fn_key) = self.resolve_user_fn(expr, env, &scope) {
                        return FlowVal::with_fn_ref(fn_key).apply_pc(pc.label, pc.origin);
                    }
                }
                let base_val = self.eval_expr_val(&base.node, env, pc);
                match &base_val.kind {
                    FlowKind::Record(fields) => fields
                        .get(field)
                        .cloned()
                        .unwrap_or_else(|| base_val.as_scalar()),
                    FlowKind::Tuple(elems) => {
                        if let Ok(idx) = field.parse::<usize>() {
                            elems.get(idx).cloned().unwrap_or_else(|| base_val.as_scalar())
                        } else {
                            base_val.as_scalar()
                        }
                    }
                    FlowKind::Scalar(..) => {
                        let mut v = base_val.clone();
                        v.mask_id = None;
                        v.is_verified_generator = self.is_verified_pow_generator(expr, env);
                        v
                    }
                }
            }

            Expr::Index { base, index } => {
                let base_val = self.eval_expr_val(&base.node, env, pc);
                let idx_val = self.eval_expr_val(&index.node, env, pc);
                let projected = match (&base_val.kind, &index.node) {
                    (FlowKind::Tuple(elems), Expr::Int(i)) if *i >= 0 => {
                        elems.get(*i as usize).cloned().unwrap_or_else(|| base_val.as_scalar())
                    }
                    (FlowKind::Record(fields), Expr::Str(k)) => {
                        fields.get(k).cloned().unwrap_or_else(|| base_val.as_scalar())
                    }
                    (FlowKind::Record(fields), Expr::Int(i)) => fields
                        .get(&i.to_string())
                        .cloned()
                        .unwrap_or_else(|| base_val.as_scalar()),
                    _ => {
                        let mut v = base_val.as_scalar();
                        if v.label() == Label::Secret {
                            v.is_narrowed = true;
                        }
                        v
                    }
                };
                if idx_val.label() == Label::Secret {
                    let mut joined = FlowVal::join(&projected, &idx_val.as_scalar());
                    joined.is_narrowed = true;
                    joined
                } else {
                    projected
                }
            }

            Expr::Slice {
                base, start, end, ..
            } => {
                let mut acc = self.eval_expr_val(&base.node, env, pc).as_scalar();
                if let Some(s) = start {
                    let sv = self.eval_expr_val(&s.node, env, pc).as_scalar();
                    acc = FlowVal::join(&acc, &sv);
                }
                if let Some(e) = end {
                    let ev = self.eval_expr_val(&e.node, env, pc).as_scalar();
                    acc = FlowVal::join(&acc, &ev);
                }
                acc.mask_id = None;
                acc.is_verified_generator = false;
                if acc.label() == Label::Secret {
                    acc.is_narrowed = true;
                }
                acc
            }

            Expr::Tuple(items) => {
                let elems: Vec<FlowVal> = items
                    .iter()
                    .map(|item| self.eval_expr_val(&item.node, env, pc))
                    .collect();
                let is_const = elems.iter().all(|e| e.is_known_constant);
                let mut t = FlowVal::tuple(elems);
                t.is_known_constant = is_const;
                t
            }

            Expr::List(items) | Expr::Set(items) => {
                let mut result = FlowVal::public();
                let mut all_const = true;
                for item in items {
                    let iv = self.eval_expr_val(&item.node, env, pc);
                    all_const &= iv.is_known_constant;
                    result = FlowVal::join(&result, &iv.as_scalar());
                }
                result.mask_id = None;
                result.is_verified_generator = false;
                result.is_known_constant = all_const;
                result
            }

            Expr::Map(entries) => {
                let mut fields = BTreeMap::new();
                let mut all_static = true;
                let mut all_const = true;
                let mut flat = FlowVal::public();
                for (k, v) in entries {
                    let kv = self.eval_expr_val(&k.node, env, pc);
                    let vv = self.eval_expr_val(&v.node, env, pc);
                    all_const &= kv.is_known_constant && vv.is_known_constant;
                    flat = FlowVal::join(&flat, &FlowVal::join(&kv.as_scalar(), &vv.as_scalar()));
                    if all_static && kv.label() != Label::Secret {
                        match &k.node {
                            Expr::Str(s) => {
                                fields.insert(s.clone(), vv);
                            }
                            Expr::Int(i) => {
                                fields.insert(i.to_string(), vv);
                            }
                            _ => {
                                all_static = false;
                            }
                        }
                    } else {
                        all_static = false;
                    }
                }
                if all_static && !entries.is_empty() {
                    let mut rec = FlowVal::record(fields);
                    rec.is_known_constant = all_const;
                    rec
                } else {
                    flat.mask_id = None;
                    flat.is_verified_generator = false;
                    flat.is_known_constant = all_const;
                    flat
                }
            }

            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                let branch_pc = join_pc(pc, &cond_val, &cond.node, env);
                let base_consumed = self.stmt_consumed_masks.clone();
                let t = self.eval_expr_val(&then_expr.node, env, branch_pc.as_ref());
                let then_consumed = std::mem::replace(&mut self.stmt_consumed_masks, base_consumed);
                let e = self.eval_expr_val(&else_expr.node, env, branch_pc.as_ref());
                self.stmt_consumed_masks.extend(then_consumed);
                FlowVal::join(&t, &e)
            }

            Expr::Range { start, end, .. } => {
                let sv = self.eval_expr_val(&start.node, env, pc);
                let ev = self.eval_expr_val(&end.node, env, pc);
                FlowVal::join(&sv.as_scalar(), &ev.as_scalar())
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
                let iter_val = self.eval_expr_val(&iter.node, env, pc);
                let mut comp_pc = join_pc(pc, &iter_val, &iter.node, env);
                let mut comp_env = env.clone();
                let elem_bind = iter_val
                    .as_scalar()
                    .apply_pc(comp_pc.label, comp_pc.origin.as_deref());
                // Keep `emit_effects` enabled so sinks inside comprehension elem/filter fire!
                self.bind_pattern_val(var, &elem_bind, &mut comp_env, comp_pc.as_ref(), true);
                if let Some(f) = filter {
                    let fv = self.eval_expr_val(&f.node, &comp_env, comp_pc.as_ref());
                    comp_pc = join_pc(comp_pc.as_ref(), &fv, &f.node, &comp_env);
                }
                let ev = self.eval_expr_val(&elem.node, &comp_env, comp_pc.as_ref());
                ev.as_scalar()
            }

            Expr::Lambda { params, body } => {
                let cid = self.intern_closure(ClosureDef {
                    params: params.clone(),
                    body: body.clone(),
                    captured_env: env.clone(),
                    module_scope: self.module_stack.clone(),
                    fixpoint_epoch: if self.in_loop_fixpoint > 0 {
                        self.current_fixpoint_epoch
                    } else {
                        0
                    },
                });
                let mut lam_env = env.clone();
                for p in params {
                    lam_env.set_overwrite(p.name.clone(), FlowVal::public());
                    self.mark_param_metadata(p, &self.module_stack.clone(), &mut lam_env);
                }
                let prev_emit = self.emit_effects;
                let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                let prev_term = self.call_term_pc.take();
                self.emit_effects = false;
                let body_val = match body {
                    LambdaBody::Expr(e) => self.eval_expr_val(&e.node, &lam_env, pc),
                    LambdaBody::Block(stmts) => {
                        let prev_ret = self.return_acc.take();
                        self.visit_stmts("<lambda>", None, stmts, &mut lam_env, pc);
                        self.eval_tail_stmt_return(stmts, &lam_env, pc);
                        let ret = self.return_acc.take().unwrap_or_else(FlowVal::public);
                        self.return_acc = prev_ret;
                        ret
                    }
                };
                self.call_term_pc = prev_term;
                self.stmt_consumed_masks = prev_consumed;
                self.emit_effects = prev_emit;
                let mut res = body_val.with_label_only(
                    body_val.label(),
                    match body_val.label() {
                        Label::Secret => body_val.secret_origin().map(str::to_string),
                        Label::Declassified => body_val.any_origin().map(str::to_string),
                        Label::Public => None,
                    },
                );
                res.closures.insert(cid);
                res
            }

            Expr::Card(inner) | Expr::Prob(inner) => {
                let _ = self.eval_expr_val(&inner.node, env, pc);
                FlowVal::public()
            }

            Expr::Realizes { proto, func } => {
                let _ = self.eval_expr_val(&proto.node, env, pc);
                let _ = self.eval_expr_val(&func.node, env, pc);
                FlowVal::public()
            }

            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                let _ = self.eval_expr_val(&construction.node, env, pc);
                let _ = self.eval_expr_val(&ideal.node, env, pc);
                if let Some(sim) = simulator {
                    let _ = self.eval_expr_val(&sim.node, env, pc);
                }
                FlowVal::public()
            }

            Expr::InlineSample(inner) => {
                let _ = self.eval_expr_val(&inner.node, env, pc);
                FlowVal::secret(None)
            }
        };
        val.apply_pc(pc.label, pc.origin)
    }
}
