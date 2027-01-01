use proofoven_syntax::{CallArg, Expr, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};
use super::expr_predicates::is_zero_expr_in_env;
use super::lattice::{FlowVal, Label};
use super::state::{InfoFlowAnalyzer, PcState, ScopeEnv};

impl InfoFlowAnalyzer {
    pub(super) fn eval_declassify_call(
        &mut self,
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let mut origin = None;
        let mut fn_refs = BTreeSet::new();
        let mut closures = BTreeSet::new();
        // Always evaluate ALL arguments under caller's pc with effects enabled
        // BEFORE applying declassification to the return value.
        for a in args {
            let av = self.eval_expr_val(&a.value.node, env, pc);
            let (af, ac, _) = av.collect_collapsed_meta();
            fn_refs.extend(af);
            closures.extend(ac);
            if let Expr::Ident(id) = &a.value.node {
                if origin.is_none() {
                    origin = Some(id.clone());
                }
                if self.emit_effects && !pc.is_secret() {
                    self.declassified_vars.insert(id.clone());
                }
            }
        }
        let mut res = FlowVal::declassified(origin);
        res.fn_refs = fn_refs;
        res.closures = closures;
        if using_taint.label() == Label::Secret {
            FlowVal::join(&res, using_taint)
        } else {
            res
        }
    }

    pub(super) fn eval_hiding_call(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
        scope: &[String],
    ) -> FlowVal {
        // Always evaluate ALL arguments under caller's pc with effects enabled FIRST.
        let mut arg_vals = Vec::with_capacity(args.len());
        let mut joined = using_taint.clone();
        for a in args {
            let av = self.eval_expr_val(&a.value.node, env, pc);
            joined = FlowVal::join(&joined, &av.as_scalar());
            arg_vals.push(av);
        }
        if self.hiding_call_actually_hides(callee, args, &arg_vals, env, scope) {
            if using_taint.label() == Label::Secret {
                using_taint.clone()
            } else {
                FlowVal::public()
            }
        } else {
            joined.mask_id = None;
            joined.is_verified_generator = false;
            joined.is_known_constant = false;
            joined
        }
    }

    pub(super) fn eval_struct_ctor(
        &mut self,
        fields: &[(String, TypeExpr)],
        struct_scope: &[String],
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let mut field_vals = BTreeMap::new();
        let mut pos_idx = 0usize;
        for a in args {
            let av = self.eval_expr_val(&a.value.node, env, pc);
            if let Some(fname) = &a.name {
                field_vals.insert(fname.clone(), av);
            } else if let Some((fname, _)) = fields.get(pos_idx) {
                field_vals.insert(fname.clone(), av);
                pos_idx += 1;
            }
        }
        for (fname, fty) in fields {
            let mut fvis = BTreeSet::new();
            let field_secret = self.is_secret_type_resolved(fty, struct_scope, &mut fvis);
            if let Some(existing) = field_vals.get_mut(fname) {
                if field_secret && existing.label() == Label::Public {
                    *existing = FlowVal::secret(Some(fname.clone()));
                }
            } else if field_secret {
                field_vals.insert(fname.clone(), FlowVal::secret(Some(fname.clone())));
            } else {
                field_vals.insert(fname.clone(), FlowVal::public());
            }
        }
        let rec = FlowVal::record(field_vals);
        if using_taint.label() == Label::Secret {
            FlowVal::join(&rec, using_taint)
        } else {
            rec
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_masked_binary(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        direct_only: bool,
        self_canceling: bool,
        env: &ScopeEnv,
        pc: PcState<'_>,
        scope: &[String],
    ) -> FlowVal {
        let prev_reads = std::mem::take(&mut self.expr_read_masks);
        let lhs_val = self.eval_expr_val(lhs, env, pc);
        let lhs_reads = std::mem::take(&mut self.expr_read_masks);
        let rhs_val = self.eval_expr_val(rhs, env, pc);
        let rhs_reads = std::mem::take(&mut self.expr_read_masks);
        self.expr_read_masks = prev_reads;
        self.expr_read_masks.extend(lhs_reads.iter().cloned());
        self.expr_read_masks.extend(rhs_reads.iter().cloned());

        let lhs_mask = if direct_only {
            self.direct_fresh_mask_id(lhs, &lhs_val, env)
        } else {
            self.find_fresh_mask_id(lhs, &lhs_val, env, scope)
        };
        let rhs_mask = if direct_only {
            self.direct_fresh_mask_id(rhs, &rhs_val, env)
        } else {
            self.find_fresh_mask_id(rhs, &rhs_val, env, scope)
        };

        let lhs_hides = lhs_mask.as_deref().is_some_and(|m| {
            rhs_val.label() == Label::Secret
                && !rhs_val.is_known_zero
                && !is_zero_expr_in_env(rhs, env)
                && !rhs_reads.contains(m)
                && !self.expr_references_mask(
                    rhs,
                    m,
                    env,
                    &mut BTreeSet::new(),
                    &mut BTreeSet::new(),
                    0,
                )
        });
        let rhs_hides = rhs_mask.as_deref().is_some_and(|m| {
            lhs_val.label() == Label::Secret
                && !lhs_val.is_known_zero
                && !is_zero_expr_in_env(lhs, env)
                && !lhs_reads.contains(m)
                && !self.expr_references_mask(
                    lhs,
                    m,
                    env,
                    &mut BTreeSet::new(),
                    &mut BTreeSet::new(),
                    0,
                )
        });

        if lhs_hides || rhs_hides {
            if lhs_hides {
                if let Some(m) = lhs_mask {
                    self.stmt_consumed_masks.insert(m);
                }
            }
            if rhs_hides {
                if let Some(m) = rhs_mask {
                    self.stmt_consumed_masks.insert(m);
                }
            }
            FlowVal::public()
        } else {
            let same_direct_mask = matches!(lhs, Expr::Ident(_))
                && matches!(rhs, Expr::Ident(_))
                && lhs_val.mask_id.is_some()
                && lhs_val.mask_id == rhs_val.mask_id;
            let mut joined = FlowVal::join(&lhs_val, &rhs_val);
            joined.mask_id = None;
            joined.is_verified_generator = false;
            joined.is_known_zero =
                (lhs_val.is_known_zero && rhs_val.is_known_zero)
                    || (self_canceling && same_direct_mask);
            joined.is_known_constant = lhs_val.is_known_constant && rhs_val.is_known_constant;
            joined
        }
    }
}
