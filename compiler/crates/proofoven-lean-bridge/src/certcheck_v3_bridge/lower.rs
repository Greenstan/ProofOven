//! Lexical AST -> `CoreV3` lowerer with type tracking and adversary state threading.

use super::scope::{FnDeclRef, ReductionCostCounters};
use proofoven_certcheck::core_v3::{infer_expr_type, CoreExpr, CoreStmt, CoreType, CoreTypeEnv};
use proofoven_syntax::{BinOp, CallArg, Expr, Pattern, Stmt, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

/// Faithful AST -> `CoreV3` lowerer with lexical scoping, type tracking, adversary
/// state threading, and zero silent drops of unsupported operations.
pub(super) struct CoreV3Lowerer {
    pub(super) stmts: Vec<CoreStmt>,
    pub(super) env_types: CoreTypeEnv,
    pub(super) used_names: BTreeSet<String>,
    pub(super) group_name: String,
    pub(super) adv_state: CoreExpr,
    pub(super) state_counter: usize,
    pub(super) tmp_counter: usize,
    pub(super) cost: ReductionCostCounters,
}

impl CoreV3Lowerer {
    pub(super) fn new(group_name: String) -> Self {
        Self {
            stmts: Vec::new(),
            env_types: CoreTypeEnv::new(),
            used_names: BTreeSet::new(),
            group_name,
            adv_state: CoreExpr::AdvInit,
            state_counter: 0,
            tmp_counter: 0,
            cost: ReductionCostCounters::default(),
        }
    }

    pub(super) fn alloc_name(&mut self, desired: &str) -> String {
        if !desired.is_empty() && !self.used_names.contains(desired) {
            self.used_names.insert(desired.to_string());
            return desired.to_string();
        }
        let base = if desired.is_empty() { "v" } else { desired };
        let mut idx = 1usize;
        loop {
            let cand = format!("{base}_{idx}");
            if !self.used_names.contains(&cand) {
                self.used_names.insert(cand.clone());
                return cand;
            }
            idx += 1;
        }
    }

    fn alloc_state(&mut self) -> String {
        loop {
            self.state_counter += 1;
            let cand = format!("st_{}", self.state_counter);
            if !self.used_names.contains(&cand) {
                self.used_names.insert(cand.clone());
                return cand;
            }
        }
    }

    fn alloc_tmp(&mut self, prefix: &str) -> String {
        loop {
            let cand = format!("__{prefix}_{}", self.tmp_counter);
            self.tmp_counter += 1;
            if !self.used_names.contains(&cand) {
                self.used_names.insert(cand.clone());
                return cand;
            }
        }
    }

    pub(super) fn lower_expr(
        &mut self,
        expr: &Expr,
        scope: &BTreeMap<String, CoreExpr>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> CoreExpr {
        match expr {
            // AUD-V3-01: NEVER fall back to `CoreExpr::Var(name)` on an unbound identifier!
            // That previously let module-level `const sk = 7` be captured by `keygen`'s secret `sk`.
            Expr::Ident(name) => scope.get(name).cloned().unwrap_or_else(|| {
                CoreExpr::WrongOp {
                    tag: format!("unbound_ident:{name}"),
                    args: Vec::new(),
                }
            }),
            Expr::Bool(b) => CoreExpr::BoolLit(*b),
            Expr::Int(n) if *n >= 0 => CoreExpr::NatLit(*n as u64),
            Expr::Int(n) => CoreExpr::WrongOp {
                tag: format!("neg_int:{n}"),
                args: Vec::new(),
            },
            Expr::Field { base, field } => {
                if let Expr::Ident(obj) = &base.node {
                    if obj == &self.group_name && field == "g" {
                        return CoreExpr::GGen;
                    }
                }
                let lowered_base = self.lower_expr(&base.node, scope, ddh_exp_mode, count_ops);
                match field.as_str() {
                    "0" => CoreExpr::Fst(Box::new(lowered_base)),
                    "1" => CoreExpr::Snd(Box::new(lowered_base)),
                    _ => CoreExpr::WrongOp {
                        tag: format!("field:{field}"),
                        args: vec![lowered_base],
                    },
                }
            }
            Expr::Unary { op, expr: inner } => {
                let lowered = self.lower_expr(&inner.node, scope, ddh_exp_mode, count_ops);
                match op {
                    UnaryOp::Inv => {
                        if count_ops {
                            self.cost.group_invs += 1;
                        }
                        CoreExpr::GInv(Box::new(lowered))
                    }
                    other => CoreExpr::WrongOp {
                        tag: format!("unary:{other:?}"),
                        args: vec![lowered],
                    },
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = self.lower_expr(&lhs.node, scope, ddh_exp_mode, count_ops);
                let r = self.lower_expr(&rhs.node, scope, ddh_exp_mode, count_ops);
                match op {
                    BinOp::Pow => {
                        if ddh_exp_mode && matches!(l, CoreExpr::GGen) {
                            CoreExpr::GExp(Box::new(r))
                        } else {
                            if count_ops {
                                self.cost.group_pows += 1;
                            }
                            CoreExpr::GPow(Box::new(l), Box::new(r))
                        }
                    }
                    BinOp::Mul => {
                        let tl = infer_expr_type(&self.env_types, &l);
                        let tr = infer_expr_type(&self.env_types, &r);
                        if tl == Some(CoreType::Scalar) && tr == Some(CoreType::Scalar) {
                            CoreExpr::NatMul(Box::new(l), Box::new(r))
                        } else {
                            if count_ops {
                                self.cost.group_muls += 1;
                            }
                            CoreExpr::GMul(Box::new(l), Box::new(r))
                        }
                    }
                    BinOp::Add => CoreExpr::NatAdd(Box::new(l), Box::new(r)),
                    BinOp::Eq => {
                        let tl = infer_expr_type(&self.env_types, &l);
                        let tr = infer_expr_type(&self.env_types, &r);
                        if tl == Some(CoreType::Group) || tr == Some(CoreType::Group) {
                            CoreExpr::EqGroup(Box::new(l), Box::new(r))
                        } else {
                            CoreExpr::EqBool(Box::new(l), Box::new(r))
                        }
                    }
                    other => CoreExpr::WrongOp {
                        tag: format!("binop:{other:?}"),
                        args: vec![l, r],
                    },
                }
            }
            Expr::Tuple(elems) => {
                if elems.len() == 2 {
                    let a = self.lower_expr(&elems[0].node, scope, ddh_exp_mode, count_ops);
                    let b = self.lower_expr(&elems[1].node, scope, ddh_exp_mode, count_ops);
                    CoreExpr::Pair(Box::new(a), Box::new(b))
                } else {
                    let args = elems
                        .iter()
                        .map(|e| self.lower_expr(&e.node, scope, ddh_exp_mode, count_ops))
                        .collect();
                    CoreExpr::WrongOp {
                        tag: format!("tuple:{}", elems.len()),
                        args,
                    }
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.lower_expr(&cond.node, scope, ddh_exp_mode, count_ops);
                let t = self.lower_expr(&then_expr.node, scope, ddh_exp_mode, count_ops);
                let f = self.lower_expr(&else_expr.node, scope, ddh_exp_mode, count_ops);
                CoreExpr::Ite(Box::new(c), Box::new(t), Box::new(f))
            }
            _ => CoreExpr::WrongOp {
                tag: "unsupported_expr".to_string(),
                args: Vec::new(),
            },
        }
    }

    pub(super) fn bind_pattern(
        &mut self,
        pattern: &Pattern,
        val_expr: CoreExpr,
        scope: &mut BTreeMap<String, CoreExpr>,
    ) -> Result<(), String> {
        match pattern {
            Pattern::Ident(raw) => {
                let var = self.alloc_name(raw);
                if let Some(ty) = infer_expr_type(&self.env_types, &val_expr) {
                    self.env_types.bind(var.clone(), ty);
                }
                self.stmts.push(CoreStmt::LetBind {
                    var: var.clone(),
                    expr: val_expr,
                });
                scope.insert(raw.clone(), CoreExpr::Var(var));
                Ok(())
            }
            Pattern::Tuple(pats) if pats.len() == 2 => {
                let holder = match &val_expr {
                    CoreExpr::Var(v) => CoreExpr::Var(v.clone()),
                    _ => {
                        let tmp = self.alloc_tmp("tuple");
                        if let Some(ty) = infer_expr_type(&self.env_types, &val_expr) {
                            self.env_types.bind(tmp.clone(), ty);
                        }
                        self.stmts.push(CoreStmt::LetBind {
                            var: tmp.clone(),
                            expr: val_expr,
                        });
                        CoreExpr::Var(tmp)
                    }
                };
                self.bind_pattern(&pats[0], CoreExpr::Fst(Box::new(holder.clone())), scope)?;
                self.bind_pattern(&pats[1], CoreExpr::Snd(Box::new(holder)), scope)?;
                Ok(())
            }
            Pattern::Wildcard => Ok(()),
            other => Err(format!("unsupported binding pattern in CoreV3: {other:?}")),
        }
    }

    pub(super) fn lower_sample_dist(&self, dist: &Expr) -> Result<CoreType, String> {
        match dist {
            Expr::Ident(name) if name == "Bool" => Ok(CoreType::Bool),
            Expr::Ident(name) if name == "Scalar" || name == "Z_q" => Ok(CoreType::Scalar),
            Expr::Field { base, field } => {
                if let Expr::Ident(obj) = &base.node {
                    if (obj == &self.group_name || obj == "G") && field == "Scalar" {
                        return Ok(CoreType::Scalar);
                    }
                }
                Err(format!(
                    "unsupported sample distribution field `{field}` in CoreV3"
                ))
            }
            other => Err(format!(
                "unsupported sample distribution in CoreV3: {other:?}"
            )),
        }
    }

    pub(super) fn lower_adv_choose(
        &mut self,
        pattern: &Pattern,
        args: &[CallArg],
        scope: &mut BTreeMap<String, CoreExpr>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> Result<(), String> {
        if args.len() != 1 {
            return Err(format!(
                "A.choose expects 1 argument, found {}",
                args.len()
            ));
        }
        let Pattern::Tuple(pats) = pattern else {
            return Err(format!(
                "A.choose result must bind a 2-tuple `(m0, m1)`, found {pattern:?}"
            ));
        };
        if pats.len() != 2 {
            return Err(format!(
                "A.choose result must bind 2 messages, found {}",
                pats.len()
            ));
        }
        let (Pattern::Ident(m0_raw), Pattern::Ident(m1_raw)) = (&pats[0], &pats[1]) else {
            return Err("A.choose binders must be identifiers".to_string());
        };
        let arg = self.lower_expr(&args[0].value.node, scope, ddh_exp_mode, count_ops);
        let m0 = self.alloc_name(m0_raw);
        let m1 = self.alloc_name(m1_raw);
        let st_out = self.alloc_state();
        let st_in = self.adv_state.clone();
        self.stmts.push(CoreStmt::AdvChoose {
            m0: m0.clone(),
            m1: m1.clone(),
            st_out: st_out.clone(),
            st_in,
            arg,
        });
        self.adv_state = CoreExpr::Var(st_out.clone());
        self.env_types.bind(m0.clone(), CoreType::Group);
        self.env_types.bind(m1.clone(), CoreType::Group);
        self.env_types.bind(st_out, CoreType::State);
        scope.insert(m0_raw.clone(), CoreExpr::Var(m0));
        scope.insert(m1_raw.clone(), CoreExpr::Var(m1));
        if count_ops {
            self.cost.choose_calls += 1;
        }
        Ok(())
    }

    pub(super) fn lower_adv_guess(
        &mut self,
        pattern: &Pattern,
        args: &[CallArg],
        scope: &mut BTreeMap<String, CoreExpr>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> Result<(), String> {
        let Pattern::Ident(out_raw) = pattern else {
            return Err(format!(
                "A.guess result must bind an identifier, found {pattern:?}"
            ));
        };
        let (c1, c2) = if args.len() == 2 {
            let e1 = self.lower_expr(&args[0].value.node, scope, ddh_exp_mode, count_ops);
            let e2 = self.lower_expr(&args[1].value.node, scope, ddh_exp_mode, count_ops);
            (e1, e2)
        } else if args.len() == 1 {
            match &args[0].value.node {
                Expr::Tuple(elems) if elems.len() == 2 => {
                    let e1 = self.lower_expr(&elems[0].node, scope, ddh_exp_mode, count_ops);
                    let e2 = self.lower_expr(&elems[1].node, scope, ddh_exp_mode, count_ops);
                    (e1, e2)
                }
                other => {
                    let lowered = self.lower_expr(other, scope, ddh_exp_mode, count_ops);
                    match lowered {
                        CoreExpr::Pair(a, b) => (*a, *b),
                        non_pair => (
                            CoreExpr::Fst(Box::new(non_pair.clone())),
                            CoreExpr::Snd(Box::new(non_pair)),
                        ),
                    }
                }
            }
        } else {
            return Err(format!(
                "A.guess expects 1 ciphertext pair or 2 group elements, found {} args",
                args.len()
            ));
        };

        let out = self.alloc_name(out_raw);
        let st_out = self.alloc_state();
        let st_in = self.adv_state.clone();
        self.stmts.push(CoreStmt::AdvGuess {
            out: out.clone(),
            st_out: st_out.clone(),
            st_in,
            c1,
            c2,
        });
        self.adv_state = CoreExpr::Var(st_out.clone());
        self.env_types.bind(out.clone(), CoreType::Bool);
        self.env_types.bind(st_out, CoreType::State);
        scope.insert(out_raw.clone(), CoreExpr::Var(out));
        if count_ops {
            self.cost.guess_calls += 1;
        }
        Ok(())
    }

    pub(super) fn inline_pure_fn(
        &mut self,
        fn_ref: FnDeclRef<'_>,
        arg_exprs: Vec<CoreExpr>,
        adv_param: Option<&str>,
        ddh_exp_mode: bool,
        count_ops: bool,
    ) -> Result<CoreExpr, String> {
        if fn_ref.params.len() != arg_exprs.len() {
            return Err(format!(
                "arity mismatch when inlining function: expected {} args, got {}",
                fn_ref.params.len(),
                arg_exprs.len()
            ));
        }
        let mut child_scope: BTreeMap<String, CoreExpr> = BTreeMap::new();
        for (param, arg) in fn_ref.params.iter().zip(arg_exprs) {
            child_scope.insert(param.name.clone(), arg);
        }

        let mut ret_val: Option<CoreExpr> = None;
        for sp in fn_ref.body {
            if ret_val.is_some() {
                return Err("unreachable statement after return in inlined function".to_string());
            }
            match &sp.node {
                Stmt::Sample { pattern, dist, .. } => {
                    let Pattern::Ident(raw) = pattern else {
                        return Err(format!(
                            "sample pattern must be an identifier, found {pattern:?}"
                        ));
                    };
                    let ty = self.lower_sample_dist(&dist.node)?;
                    let var = self.alloc_name(raw);
                    match ty {
                        CoreType::Scalar => {
                            self.stmts.push(CoreStmt::SampleScalar { var: var.clone() });
                            self.env_types.bind(var.clone(), CoreType::Scalar);
                        }
                        CoreType::Bool => {
                            self.stmts.push(CoreStmt::SampleBool { var: var.clone() });
                            self.env_types.bind(var.clone(), CoreType::Bool);
                        }
                        other => return Err(format!("unsupported sample type: {other:?}")),
                    }
                    child_scope.insert(raw.clone(), CoreExpr::Var(var));
                }
                Stmt::Assign { pattern, value, .. } => {
                    let expr =
                        self.lower_expr(&value.node, &child_scope, ddh_exp_mode, count_ops);
                    self.bind_pattern(pattern, expr, &mut child_scope)?;
                }
                Stmt::Recv {
                    pattern, source, ..
                } => {
                    let Some(adv) = adv_param else {
                        return Err(format!(
                            "unexpected recv inside scheme method: {:?}",
                            source.node
                        ));
                    };
                    let Expr::Call { callee, args, .. } = &source.node else {
                        return Err(format!(
                            "unsupported recv source in reduction: {:?}",
                            source.node
                        ));
                    };
                    let Expr::Field { base, field } = &callee.node else {
                        return Err(format!(
                            "unsupported recv callee in reduction: {:?}",
                            callee.node
                        ));
                    };
                    let Expr::Ident(obj) = &base.node else {
                        return Err("unsupported recv receiver in reduction".to_string());
                    };
                    if obj != adv {
                        return Err(format!(
                            "unexpected oracle/object `{obj}.{field}` inside reduction (expected adversary `{adv}`)"
                        ));
                    }
                    match field.as_str() {
                        "choose" => {
                            self.lower_adv_choose(
                                pattern,
                                args,
                                &mut child_scope,
                                ddh_exp_mode,
                                count_ops,
                            )?;
                        }
                        "guess" => {
                            self.lower_adv_guess(
                                pattern,
                                args,
                                &mut child_scope,
                                ddh_exp_mode,
                                count_ops,
                            )?;
                        }
                        other => {
                            return Err(format!(
                                "unsupported adversary method `{adv}.{other}` in CoreV3"
                            ));
                        }
                    }
                }
                Stmt::Return(Some(expr)) => {
                    ret_val = Some(self.lower_expr(
                        &expr.node,
                        &child_scope,
                        ddh_exp_mode,
                        count_ops,
                    ));
                }
                Stmt::Return(None) => {
                    return Err("bare `return` without value in inlined function".to_string());
                }
                other => {
                    return Err(format!(
                        "unsupported statement inside inlined function: {other:?}"
                    ));
                }
            }
        }
        ret_val.ok_or_else(|| "inlined function did not end with a `return`".to_string())
    }
}
