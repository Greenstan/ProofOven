use proofoven_syntax::{Expr, LambdaBody};
use std::collections::BTreeSet;
use super::scheme_helpers::{callee_path, collect_pattern_idents};
use super::state::{InfoFlowAnalyzer, ScopeEnv};

impl InfoFlowAnalyzer {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_fn_effects_expr(
        &self,
        expr: &Expr,
        scope: &[String],
        params: &BTreeSet<String>,
        local_vars: &BTreeSet<String>,
        has_sink: &mut bool,
        has_abort: &mut bool,
        has_dynamic_call: &mut bool,
        callees: &mut Vec<String>,
    ) {
        match expr {
            Expr::Call {
                callee,
                using,
                args,
            } => {
                let empty = ScopeEnv::default();
                let resolved_fn = self.resolve_user_fn(&callee.node, &empty, scope);
                let mut callee_is_local = false;
                match &callee.node {
                    Expr::Ident(name) => {
                        if params.contains(name) || local_vars.contains(name) {
                            *has_dynamic_call = true;
                            callee_is_local = true;
                        }
                    }
                    Expr::Field { .. } => {
                        let raw = callee_path(&callee.node);
                        let raw_root = raw.split('.').next().unwrap_or(&raw);
                        let is_local_root = !raw.is_empty()
                            && (params.contains(raw_root) || local_vars.contains(raw_root));
                        callee_is_local = is_local_root;
                        let is_static_user_fn = !is_local_root && resolved_fn.is_some();
                        let is_trusted_ns = if raw.is_empty() || is_local_root {
                            false
                        } else {
                            let canon = self.canonicalize_path(&raw, &empty, scope);
                            canon.rsplit_once('.').is_some_and(|(owner, _)| {
                                self.is_trusted_qualified_owner(owner, &empty, scope)
                            })
                        };
                        if !is_static_user_fn && !is_trusted_ns {
                            *has_dynamic_call = true;
                        }
                    }
                    Expr::Lambda { .. }
                    | Expr::Index { .. }
                    | Expr::Call { .. }
                    | Expr::IfExpr { .. } => {
                        *has_dynamic_call = true;
                    }
                    _ => {}
                }
                if !callee_is_local {
                    if let Some(target) = resolved_fn {
                        callees.push(target);
                    }
                }
                self.scan_fn_effects_expr(
                    &callee.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                for (_, u_expr) in using {
                    self.scan_fn_effects_expr(
                        &u_expr.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                for a in args {
                    self.scan_fn_effects_expr(
                        &a.value.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => {
                self.scan_fn_effects_expr(
                    &inner.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_fn_effects_expr(
                    &lhs.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &rhs.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Field { base, .. } => {
                self.scan_fn_effects_expr(
                    &base.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Index { base, index } => {
                self.scan_fn_effects_expr(
                    &base.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &index.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Slice {
                base, start, end, ..
            } => {
                self.scan_fn_effects_expr(
                    &base.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                if let Some(s) = start {
                    self.scan_fn_effects_expr(
                        &s.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                if let Some(e) = end {
                    self.scan_fn_effects_expr(
                        &e.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Range { start, end, .. } => {
                self.scan_fn_effects_expr(
                    &start.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &end.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_fn_effects_expr(
                        &x.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.scan_fn_effects_expr(
                        &k.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    self.scan_fn_effects_expr(
                        &v.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.scan_fn_effects_expr(
                    &cond.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &then_expr.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &else_expr.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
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
                self.scan_fn_effects_expr(
                    &iter.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                let mut comp_locals = local_vars.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                comp_locals.extend(bound);
                self.scan_fn_effects_expr(
                    &elem.node,
                    scope,
                    params,
                    &comp_locals,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                if let Some(f) = filter {
                    self.scan_fn_effects_expr(
                        &f.node,
                        scope,
                        params,
                        &comp_locals,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Lambda {
                params: lam_params,
                body,
            } => {
                let mut lam_locals = local_vars.clone();
                for p in lam_params {
                    lam_locals.insert(p.name.clone());
                }
                match body {
                    LambdaBody::Expr(e) => {
                        self.scan_fn_effects_expr(
                            &e.node,
                            scope,
                            params,
                            &lam_locals,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                    LambdaBody::Block(stmts) => {
                        self.scan_fn_effects_stmts(
                            stmts,
                            scope,
                            params,
                            &mut lam_locals,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
            }
            Expr::Realizes { proto, func } => {
                self.scan_fn_effects_expr(
                    &proto.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &func.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_fn_effects_expr(
                    &construction.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &ideal.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                if let Some(sim) = simulator {
                    self.scan_fn_effects_expr(
                        &sim.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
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
}
