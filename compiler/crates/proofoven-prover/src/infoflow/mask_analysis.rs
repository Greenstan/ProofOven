use proofoven_syntax::{Expr, LambdaBody, Spanned, Stmt};
use std::collections::BTreeSet;
use super::lattice::FlowVal;
use super::scheme_helpers::{callee_path, is_otp_pad_deriver_path};
use super::state::{ClosureDef, InfoFlowAnalyzer, MAX_SUMMARY_CALL_DEPTH, ScopeEnv};

impl InfoFlowAnalyzer {
    pub(super) fn direct_fresh_mask_id(&self, expr: &Expr, val: &FlowVal, env: &ScopeEnv) -> Option<String> {
        let Expr::Ident(_) = expr else {
            return None;
        };
        let mid = val.mask_id.as_ref()?;
        env.is_mask_active(mid, &self.stmt_consumed_masks)
            .then(|| mid.clone())
    }

    pub(super) fn find_fresh_mask_id(
        &self,
        expr: &Expr,
        val: &FlowVal,
        env: &ScopeEnv,
        scope: &[String],
    ) -> Option<String> {
        if let Some(mid) = &val.mask_id {
            if env.is_mask_active(mid, &self.stmt_consumed_masks) {
                return Some(mid.clone());
            }
        }
        match expr {
            Expr::Unary { expr: inner, .. } => {
                self.find_fresh_mask_id_pure(&inner.node, env, scope)
            }
            Expr::Index { base, .. } | Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.find_fresh_mask_id_pure(&base.node, env, scope)
            }
            Expr::Call { callee, args, .. } => {
                // Only unshadowed trusted hash/PRF/KDF/HMAC calls derive a valid OTP pad
                // from an active fresh mask (never `senc(r, 0)` or `H(0)`).
                let raw = callee_path(&callee.node);
                if raw.is_empty() || self.is_shadowed_by_user_def(&callee.node, env, scope) {
                    return None;
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                if let Some((owner, _)) = canon.rsplit_once('.') {
                    if !self.is_trusted_qualified_owner(owner, env, scope) {
                        return None;
                    }
                }
                if is_otp_pad_deriver_path(&canon, &self.schemes) {
                    args.iter()
                        .find_map(|a| self.find_fresh_mask_id_pure(&a.value.node, env, scope))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn find_fresh_mask_id_pure(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> Option<String> {
        match expr {
            Expr::Ident(name) => {
                let mid = env.get(name)?.mask_id.as_ref()?;
                env.is_mask_active(mid, &self.stmt_consumed_masks)
                    .then(|| mid.clone())
            }
            Expr::Unary { expr: inner, .. } => self.find_fresh_mask_id_pure(&inner.node, env, scope),
            Expr::Index { base, .. } | Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.find_fresh_mask_id_pure(&base.node, env, scope)
            }
            Expr::Call { callee, args, .. } => {
                let raw = callee_path(&callee.node);
                if raw.is_empty() || self.is_shadowed_by_user_def(&callee.node, env, scope) {
                    return None;
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                if let Some((owner, _)) = canon.rsplit_once('.') {
                    if !self.is_trusted_qualified_owner(owner, env, scope) {
                        return None;
                    }
                }
                if is_otp_pad_deriver_path(&canon, &self.schemes) {
                    args.iter()
                        .find_map(|a| self.find_fresh_mask_id_pure(&a.value.node, env, scope))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Recursively checks whether `expr` references the given fresh `mask_id`
    /// directly, via local aliases, through closure bodies/captures, or through
    /// resolved user-defined function bodies.
    pub(super) fn expr_references_mask(
        &self,
        expr: &Expr,
        target_mask: &str,
        env: &ScopeEnv,
        visited_closures: &mut BTreeSet<usize>,
        visited_fns: &mut BTreeSet<String>,
        depth: usize,
    ) -> bool {
        if depth >= MAX_SUMMARY_CALL_DEPTH {
            return true;
        }
        match expr {
            Expr::Ident(name) => {
                if let Some(val) = env.get(name) {
                    let mut ids = BTreeSet::new();
                    val.any_mask_id_in_tree(&mut ids);
                    if ids.contains(target_mask) {
                        return true;
                    }
                }
                false
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => self.expr_references_mask(
                &inner.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_references_mask(
                    &lhs.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &rhs.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::Field { base, .. } => self.expr_references_mask(
                &base.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Expr::Index { base, index } => {
                self.expr_references_mask(
                    &base.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &index.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::Slice { base, start, end, .. } => {
                self.expr_references_mask(
                    &base.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || start.as_ref().is_some_and(|s| {
                    self.expr_references_mask(
                        &s.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                }) || end.as_ref().is_some_and(|e| {
                    self.expr_references_mask(
                        &e.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if using.iter().any(|(_, u)| {
                    self.expr_references_mask(
                        &u.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                }) {
                    return true;
                }
                if args.iter().any(|a| {
                    self.expr_references_mask(
                        &a.value.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                }) {
                    return true;
                }
                if self.expr_references_mask(
                    &callee.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) {
                    return true;
                }
                // Inspect closure definitions bound to callee identifier or field/tuple.
                if let Expr::Ident(name) = &callee.node {
                    if let Some(val) = env.get(name) {
                        for &cid in &val.closures {
                            if visited_closures.insert(cid) {
                                if let Some(cdef) = self.closure_defs.get(cid) {
                                    if self.closure_body_references_mask(
                                        cdef,
                                        target_mask,
                                        visited_closures,
                                        visited_fns,
                                        depth + 1,
                                    ) {
                                        return true;
                                    }
                                }
                            }
                        }
                        for fn_key in &val.fn_refs {
                            if visited_fns.insert(fn_key.clone()) {
                                if let Some(fdef) = self.user_fns.get(fn_key) {
                                    if self.stmts_reference_mask(
                                        &fdef.body,
                                        target_mask,
                                        env,
                                        visited_closures,
                                        visited_fns,
                                        depth + 1,
                                    ) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &self.module_stack) {
                    if visited_fns.insert(fn_key.clone()) {
                        if let Some(fdef) = self.user_fns.get(&fn_key) {
                            if self.stmts_reference_mask(
                                &fdef.body,
                                target_mask,
                                env,
                                visited_closures,
                                visited_fns,
                                depth + 1,
                            ) {
                                return true;
                            }
                        }
                    }
                }
                false
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs.iter().any(|x| {
                self.expr_references_mask(
                    &x.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }),
            Expr::Map(entries) => entries.iter().any(|(k, v)| {
                self.expr_references_mask(
                    &k.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &v.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }),
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.expr_references_mask(
                    &cond.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &then_expr.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &else_expr.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::Range { start, end, .. } => {
                self.expr_references_mask(
                    &start.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &end.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                self.expr_references_mask(
                    &elem.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &iter.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || filter.as_ref().is_some_and(|f| {
                    self.expr_references_mask(
                        &f.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(e) => self.expr_references_mask(
                    &e.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth + 1,
                ),
                LambdaBody::Block(stmts) => self.stmts_reference_mask(
                    stmts,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth + 1,
                ),
            },
            _ => false,
        }
    }

    fn closure_body_references_mask(
        &self,
        def: &ClosureDef,
        target_mask: &str,
        visited_closures: &mut BTreeSet<usize>,
        visited_fns: &mut BTreeSet<String>,
        depth: usize,
    ) -> bool {
        match &def.body {
            LambdaBody::Expr(e) => self.expr_references_mask(
                &e.node,
                target_mask,
                &def.captured_env,
                visited_closures,
                visited_fns,
                depth,
            ),
            LambdaBody::Block(stmts) => self.stmts_reference_mask(
                stmts,
                target_mask,
                &def.captured_env,
                visited_closures,
                visited_fns,
                depth,
            ),
        }
    }

    fn stmts_reference_mask(
        &self,
        stmts: &[Spanned<Stmt>],
        target_mask: &str,
        env: &ScopeEnv,
        visited_closures: &mut BTreeSet<usize>,
        visited_fns: &mut BTreeSet<String>,
        depth: usize,
    ) -> bool {
        if depth >= MAX_SUMMARY_CALL_DEPTH {
            return true;
        }
        stmts.iter().any(|s| match &s.node {
            Stmt::Assign { value, .. }
            | Stmt::Sample { dist: value, .. }
            | Stmt::Recv { source: value, .. }
            | Stmt::Output(value)
            | Stmt::Yield(value)
            | Stmt::StepRound { round: value }
            | Stmt::Expr(value)
            | Stmt::Return(Some(value))
            | Stmt::Break(Some(value)) => self.expr_references_mask(
                &value.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => self.expr_references_mask(
                &cond.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.expr_references_mask(
                    &cond.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.stmts_reference_mask(
                    then_branch,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || else_branch.as_ref().is_some_and(|eb| {
                    self.stmts_reference_mask(
                        eb,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Stmt::Match { scrutinee, arms } => {
                self.expr_references_mask(
                    &scrutinee.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || arms.iter().any(|(_, b)| {
                    self.stmts_reference_mask(
                        b,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Stmt::For { iter, body, .. } => {
                self.expr_references_mask(
                    &iter.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.stmts_reference_mask(
                    body,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Stmt::While { cond, body, .. } => {
                self.expr_references_mask(
                    &cond.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.stmts_reference_mask(
                    body,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Stmt::Loop { body } => self.stmts_reference_mask(
                body,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            _ => false,
        })
    }
}
