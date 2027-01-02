use super::bindings::const_container_key;
use super::checker::FreshnessChecker;
use super::consts::{eval_const_bool, eval_const_int};
use super::prov::ExprProvenance;
use super::sinks::expr_is_multiplicative;
use super::types::{ContainerKey, CtOrigin, MaskOp, NonceEnv};
use crate::lower::collect_pattern_idents;
use proofoven_syntax::{BinOp, Expr, LambdaBody, Span};

impl<'a> FreshnessChecker<'a> {
    pub(super) fn check_expr_prov(
        &mut self,
        expr: &Expr,
        span: Span,
        lhs_names: &[String],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) -> ExprProvenance {
        self.check_expr_inner(expr, span, lhs_names, loop_depth, env, scope, false, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr_inner(
        &mut self,
        expr: &Expr,
        span: Span,
        lhs_names: &[String],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
        suppress_const_add: bool,
        mod_ctx: Option<i64>,
    ) -> ExprProvenance {
        match expr {
            Expr::Call {
                callee,
                using,
                args,
            } => self.check_call_expr(callee, using, args, span, lhs_names, loop_depth, env, scope),
            Expr::Binary { op, lhs, rhs } => {
                // Rev #13: do not pass `lhs_names` into a self-canceling XOR involution
                // so `c1 = (m1 xor r) xor r` never records `c1` as a ciphertext of `r`.
                let is_cancel = matches!(op, BinOp::Xor)
                    && (self
                        .bindings_of_expr(&rhs.node, env)
                        .iter()
                        .any(|b| self.is_direct_xor_involution_of(&lhs.node, *b, env))
                        || self
                            .bindings_of_expr(&lhs.node, env)
                            .iter()
                            .any(|b| self.is_direct_xor_involution_of(&rhs.node, *b, env)));
                let inner_lhs = if is_cancel { &[] } else { lhs_names };
                let suppress_child = matches!(op, BinOp::Xor)
                    || (suppress_const_add
                        && matches!(op, BinOp::Add | BinOp::Sub)
                        && (eval_const_int(&lhs.node, &env.consts).is_some()
                            || eval_const_int(&rhs.node, &env.consts).is_some()));
                let child_mod = match op {
                    BinOp::Mod => eval_const_int(&rhs.node, &env.consts).filter(|&q| q >= 2),
                    BinOp::Add | BinOp::Sub => mod_ctx,
                    _ => None,
                };
                let lprov = self.check_expr_inner(
                    &lhs.node,
                    lhs.span,
                    inner_lhs,
                    loop_depth,
                    env,
                    scope,
                    suppress_child,
                    child_mod,
                );
                let rprov = self.check_expr_inner(
                    &rhs.node,
                    rhs.span,
                    &[],
                    loop_depth,
                    env,
                    scope,
                    suppress_child,
                    None,
                );
                if matches!(op, BinOp::Add | BinOp::Concat) {
                    if let Some(list_prov) = ExprProvenance::concat_lists(&lprov, &rprov) {
                        return list_prov;
                    }
                }
                let is_xor = matches!(op, BinOp::Xor);
                let is_const_add = matches!(op, BinOp::Add | BinOp::Sub)
                    && (eval_const_int(&lhs.node, &env.consts).is_some()
                        || eval_const_int(&rhs.node, &env.consts).is_some());
                let is_add = matches!(op, BinOp::Add | BinOp::Sub)
                    && !expr_is_multiplicative(&lhs.node)
                    && !expr_is_multiplicative(&rhs.node)
                    && !(suppress_const_add && is_const_add);
                if is_xor || is_add {
                    let sink = if is_xor { "xor" } else { "additive mask" };
                    let (mask_op, l_allow_dec, l_orig, r_orig) = match op {
                        BinOp::Xor => (
                            MaskOp::Xor,
                            true,
                            Some(CtOrigin::Xor),
                            Some(CtOrigin::Xor),
                        ),
                        BinOp::Add => {
                            let orig = mod_ctx
                                .filter(|&q| q >= 2)
                                .map(CtOrigin::ModAdd)
                                .unwrap_or(CtOrigin::Add);
                            (MaskOp::Add, true, Some(orig), Some(orig))
                        }
                        _ => {
                            let orig = mod_ctx
                                .filter(|&q| q >= 2)
                                .map(CtOrigin::ModSub)
                                .unwrap_or(CtOrigin::Sub);
                            (MaskOp::Sub, false, None, Some(orig))
                        }
                    };
                    let lbs = if !lprov.bindings.is_empty() {
                        lprov.bindings
                    } else {
                        self.bindings_of_expr(&lhs.node, env)
                    };
                    let rbs = if !rprov.bindings.is_empty() {
                        rprov.bindings
                    } else {
                        self.bindings_of_expr(&rhs.node, env)
                    };
                    for b in lbs {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&rhs.node),
                            None,
                            inner_lhs,
                            span,
                            sink,
                            mask_op,
                            l_allow_dec,
                            l_orig,
                            loop_depth,
                            env,
                            scope,
                        );
                    }
                    for b in rbs {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&lhs.node),
                            None,
                            inner_lhs,
                            span,
                            sink,
                            mask_op,
                            true,
                            r_orig,
                            loop_depth,
                            env,
                            scope,
                        );
                    }
                    return ExprProvenance::default();
                }
                ExprProvenance::from_bindings(self.bindings_of_expr(expr, env))
            }
            Expr::Unary { expr: inner, .. } => {
                self.check_expr_inner(&inner.node, inner.span, lhs_names, loop_depth, env, scope, false, None);
                ExprProvenance::from_bindings(self.bindings_of_expr(expr, env))
            }
            Expr::InlineSample(inner) | Expr::Card(inner) | Expr::Prob(inner) => {
                self.check_expr_inner(&inner.node, inner.span, lhs_names, loop_depth, env, scope, false, None);
                ExprProvenance::default()
            }
            Expr::Tuple(xs) => {
                let mut out = ExprProvenance::default();
                for (i, x) in xs.iter().enumerate() {
                    let p = self.check_expr_prov(&x.node, x.span, &[], loop_depth, env, scope);
                    out.insert_child(ContainerKey::Index(i as i64), &p);
                }
                out
            }
            Expr::List(xs) => {
                let mut out = ExprProvenance::default();
                out.list_len = Some(xs.len());
                for (i, x) in xs.iter().enumerate() {
                    let p = self.check_expr_prov(&x.node, x.span, &[], loop_depth, env, scope);
                    out.insert_child(ContainerKey::Index(i as i64), &p);
                }
                out
            }
            Expr::Set(xs) => {
                for x in xs {
                    self.check_expr_prov(&x.node, x.span, &[], loop_depth, env, scope);
                }
                ExprProvenance::default()
            }
            Expr::Map(entries) => {
                let mut out = ExprProvenance::default();
                for (k, v) in entries {
                    self.check_expr_prov(&k.node, k.span, &[], loop_depth, env, scope);
                    let vp = self.check_expr_prov(&v.node, v.span, &[], loop_depth, env, scope);
                    let key = const_container_key(&k.node, &env.consts);
                    out.insert_child(key, &vp);
                }
                out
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
                self.check_expr_prov(&iter.node, iter.span, &[], loop_depth, env, scope);
                let mut body_env = env.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for v in bound {
                    body_env.bindings.remove(&v);
                    body_env.ct_bindings.remove(&v);
                    body_env.containers.remove(&v);
                    body_env.container_cts.remove(&v);
                    body_env.container_lens.remove(&v);
                    body_env.lambdas.remove(&v);
                }
                self.check_expr_prov(&elem.node, elem.span, &[], loop_depth + 1, &mut body_env, scope);
                if let Some(f) = filter {
                    self.check_expr_prov(&f.node, f.span, &[], loop_depth + 1, &mut body_env, scope);
                }
                env.absorb_uses_from(&body_env);
                ExprProvenance::default()
            }
            Expr::Lambda { params, body } => {
                // Rev #5: standalone escaping lambda may execute multiple times -> `loop_depth + 1`.
                // Direct calls / pipe-lambdas / local closure calls use `check_lambda_invocation`
                // at call-site `loop_depth` so `w6_06` and `EXT-GW5-198` remain clean.
                let mut body_env = env.clone();
                for p in params {
                    body_env.bindings.remove(&p.name);
                    body_env.ct_bindings.remove(&p.name);
                    body_env.containers.remove(&p.name);
                    body_env.container_cts.remove(&p.name);
                    body_env.container_lens.remove(&p.name);
                    body_env.lambdas.remove(&p.name);
                }
                match body {
                    LambdaBody::Expr(e) => {
                        self.check_expr_prov(&e.node, e.span, &[], loop_depth + 1, &mut body_env, scope);
                    }
                    LambdaBody::Block(stmts) => {
                        self.check_stmts(stmts, loop_depth + 1, &mut body_env, scope);
                    }
                }
                env.absorb_uses_from(&body_env);
                ExprProvenance::default()
            }
            Expr::Field { base, field } => {
                let bp = self.check_expr_prov(&base.node, base.span, &[], loop_depth, env, scope);
                let key = super::bindings::field_container_key(field);
                let mut out = bp.project_prefix(&[key]);
                if out.bindings.is_empty() {
                    out.bindings = self.bindings_of_expr(expr, env);
                }
                if out.ct_bindings.is_none() {
                    out.ct_bindings = self.ct_bindings_of_expr(expr, env);
                }
                out
            }
            Expr::Index { base, index } => {
                let bp = self.check_expr_prov(&base.node, base.span, &[], loop_depth, env, scope);
                self.check_expr_prov(&index.node, index.span, &[], loop_depth, env, scope);
                let key = const_container_key(&index.node, &env.consts);
                let mut out = bp.project_prefix(&[key]);
                if out.bindings.is_empty() {
                    out.bindings = self.bindings_of_expr(expr, env);
                }
                if out.ct_bindings.is_none() {
                    out.ct_bindings = self.ct_bindings_of_expr(expr, env);
                }
                out
            }
            Expr::Slice { base, start, end, .. } => {
                self.check_expr_prov(&base.node, base.span, &[], loop_depth, env, scope);
                if let Some(s) = start {
                    self.check_expr_prov(&s.node, s.span, &[], loop_depth, env, scope);
                }
                if let Some(e) = end {
                    self.check_expr_prov(&e.node, e.span, &[], loop_depth, env, scope);
                }
                self.simple_expr_prov(expr, env)
            }
            Expr::Range { start, end, .. } => {
                self.check_expr_prov(&start.node, start.span, &[], loop_depth, env, scope);
                self.check_expr_prov(&end.node, end.span, &[], loop_depth, env, scope);
                ExprProvenance::default()
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.check_expr_prov(&cond.node, cond.span, &[], loop_depth, env, scope);
                match eval_const_bool(&cond.node, &env.consts) {
                    Some(true) => self.check_expr_prov(
                        &then_expr.node,
                        then_expr.span,
                        lhs_names,
                        loop_depth,
                        env,
                        scope,
                    ),
                    Some(false) => self.check_expr_prov(
                        &else_expr.node,
                        else_expr.span,
                        lhs_names,
                        loop_depth,
                        env,
                        scope,
                    ),
                    None => {
                        let mut te = env.clone();
                        let mut tp = self.check_expr_prov(
                            &then_expr.node,
                            then_expr.span,
                            lhs_names,
                            loop_depth,
                            &mut te,
                            scope,
                        );
                        let mut ee = env.clone();
                        let ep = self.check_expr_prov(
                            &else_expr.node,
                            else_expr.span,
                            lhs_names,
                            loop_depth,
                            &mut ee,
                            scope,
                        );
                        env.merge_multi_branches(&[te, ee], &mut self.next_var_version);
                        tp.merge_from(&ep);
                        tp
                    }
                }
            }
            Expr::Realizes { proto, func } => {
                self.check_expr_prov(&proto.node, proto.span, &[], loop_depth, env, scope);
                self.check_expr_prov(&func.node, func.span, &[], loop_depth, env, scope);
                ExprProvenance::default()
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.check_expr_prov(
                    &construction.node,
                    construction.span,
                    &[],
                    loop_depth,
                    env,
                    scope,
                );
                self.check_expr_prov(&ideal.node, ideal.span, &[], loop_depth, env, scope);
                if let Some(s) = simulator {
                    self.check_expr_prov(&s.node, s.span, &[], loop_depth, env, scope);
                }
                ExprProvenance::default()
            }
            _ => self.simple_expr_prov(expr, env),
        }
    }
}
