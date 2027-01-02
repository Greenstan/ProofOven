use proofoven_syntax::{Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};
use super::scheme_helpers::collect_pattern_idents;
use super::state::InfoFlowAnalyzer;

impl InfoFlowAnalyzer {
    // -----------------------------------------------------------------------
    // Call-Graph Fixpoint: `fn_may_sink`, `fn_may_abort`, `fn_has_effects`
    // -----------------------------------------------------------------------

    pub(super) fn compute_fn_effects(&mut self) {
        let keys: Vec<String> = self.user_fns.keys().cloned().collect();
        let mut callees_by_fn: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for key in &keys {
            let def = &self.user_fns[key];
            let param_names: BTreeSet<String> = def.params.iter().map(|p| p.name.clone()).collect();
            let mut local_vars = BTreeSet::new();
            let mut has_sink = false;
            let mut has_abort = false;
            let mut has_dynamic_call = false;
            let mut callees = Vec::new();
            self.scan_fn_effects_stmts(
                &def.body,
                &def.module_scope,
                &param_names,
                &mut local_vars,
                &mut has_sink,
                &mut has_abort,
                &mut has_dynamic_call,
                &mut callees,
            );
            if has_sink || has_dynamic_call {
                self.fn_may_sink.insert(key.clone());
            }
            if has_abort {
                self.fn_may_abort.insert(key.clone());
            }
            if has_sink || has_abort || has_dynamic_call {
                self.fn_has_effects.insert(key.clone());
            }
            callees_by_fn.insert(key.clone(), callees);
        }
        loop {
            let mut changed = false;
            for key in &keys {
                let Some(callees) = callees_by_fn.get(key) else {
                    continue;
                };
                if !self.fn_may_sink.contains(key)
                    && callees.iter().any(|c| self.fn_may_sink.contains(c))
                {
                    self.fn_may_sink.insert(key.clone());
                    changed = true;
                }
                if !self.fn_may_abort.contains(key)
                    && callees.iter().any(|c| self.fn_may_abort.contains(c))
                {
                    self.fn_may_abort.insert(key.clone());
                    changed = true;
                }
                if !self.fn_has_effects.contains(key)
                    && (self.fn_may_sink.contains(key)
                        || self.fn_may_abort.contains(key)
                        || callees.iter().any(|c| self.fn_has_effects.contains(c)))
                {
                    self.fn_has_effects.insert(key.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan_fn_effects_stmts(
        &self,
        stmts: &[Spanned<Stmt>],
        scope: &[String],
        params: &BTreeSet<String>,
        local_vars: &mut BTreeSet<String>,
        has_sink: &mut bool,
        has_abort: &mut bool,
        has_dynamic_call: &mut bool,
        callees: &mut Vec<String>,
    ) {
        for s in stmts {
            match &s.node {
                Stmt::Output(e) => {
                    *has_sink = true;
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
                Stmt::Send { msg, .. } => {
                    *has_sink = true;
                    self.scan_fn_effects_expr(
                        &msg.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Leak(args) => {
                    *has_sink = true;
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
                Stmt::Abort(_) => {
                    *has_abort = true;
                }
                Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                    *has_abort = true;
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
                }
                Stmt::Assign { pattern, value, .. } => {
                    self.scan_fn_effects_expr(
                        &value.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_vars.extend(bound);
                }
                Stmt::Sample { pattern, dist, .. } => {
                    self.scan_fn_effects_expr(
                        &dist.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_vars.extend(bound);
                }
                Stmt::Recv {
                    pattern, source, ..
                } => {
                    self.scan_fn_effects_expr(
                        &source.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_vars.extend(bound);
                }
                Stmt::Yield(value)
                | Stmt::StepRound { round: value }
                | Stmt::Expr(value) => {
                    self.scan_fn_effects_expr(
                        &value.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Print(es) | Stmt::Log(es) => {
                    for e in es {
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
                Stmt::Deliver { msg, .. } => {
                    self.scan_fn_effects_expr(
                        &msg.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Plot { args } => {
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
                Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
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
                Stmt::For { var, iter, body } => {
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
                    let mut loop_locals = local_vars.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(var, &mut bound);
                    loop_locals.extend(bound);
                    self.scan_fn_effects_stmts(
                        body,
                        scope,
                        params,
                        &mut loop_locals,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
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
                    if let Some(ei) = expected_iters {
                        self.scan_fn_effects_expr(
                            &ei.node,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                    self.scan_fn_effects_stmts(
                        body,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Loop { body } => {
                    self.scan_fn_effects_stmts(
                        body,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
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
                    self.scan_fn_effects_stmts(
                        then_branch,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    if let Some(eb) = else_branch {
                        self.scan_fn_effects_stmts(
                            eb,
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
                Stmt::Match { scrutinee, arms } => {
                    self.scan_fn_effects_expr(
                        &scrutinee.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    for (pat, arm_body) in arms {
                        let mut arm_locals = local_vars.clone();
                        let mut bound = Vec::new();
                        collect_pattern_idents(pat, &mut bound);
                        arm_locals.extend(bound);
                        self.scan_fn_effects_stmts(
                            arm_body,
                            scope,
                            params,
                            &mut arm_locals,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::Time { expr, iters, .. } => {
                    self.scan_fn_effects_expr(
                        &expr.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    if let Some(it) = iters {
                        self.scan_fn_effects_expr(
                            &it.node,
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
                Stmt::BigO { target, vary } => {
                    self.scan_fn_effects_expr(
                        &target.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    for (_, v) in vary {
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
                Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue => {}
            }
        }
    }
}
