use super::assign::{EvalLhsStep, LhsStep, assign_nested_path_checked, extract_nested_lhs_path};
use super::builtins_override::sample_range_or_value;
use super::ops_cmp::{eval_eq_expr, eval_order_expr};
use super::session::EvalSession;
use super::type_check::coerce_and_check_type;
use super::types::ControlFlow;
use super::value_helpers::is_sample_descriptor;
use crate::stdlib::dist;
use crate::value::{PartyView, Value};
use proofoven_syntax::{BinOp, CallArg, Expr, Pattern, Spanned, Stmt};
use std::collections::BTreeMap;

impl EvalSession {
    pub fn eval_block_cf(&mut self, stmts: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        match stmts {
            [] => Ok(Value::Unit),
            [only] => self.eval_stmt_cf(&only.node),
            many => self.eval_block_multi(many),
        }
    }

    #[inline(never)]
    fn eval_block_multi(&mut self, stmts: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        let mut last = Value::Unit;
        for st in stmts {
            last = self.eval_stmt_cf(&st.node)?;
        }
        Ok(last)
    }

    fn take_pinned_coin(&mut self) -> Option<Value> {
        let party = self.current_party.clone()?;
        let round = self.current_round;
        let label = self.current_sample_label.clone();
        if let Some(label) = label {
            if let Some(q) = self
                .coin_pins
                .get_mut(&(format!("{party}:{label}"), round))
            {
                if let Some(v) = q.pop_front() {
                    return Some(v);
                }
            }
        }
        if let Some(q) = self.coin_pins.get_mut(&(party.clone(), round)) {
            if let Some(v) = q.pop_front() {
                return Some(v);
            }
        }
        // Pins with an omitted round default to 0; allow them to match the next draw.
        if let Some(q) = self.coin_pins.get_mut(&(party, 0)) {
            if round != 0 {
                if let Some(v) = q.front().cloned() {
                    q.pop_front();
                    return Some(v);
                }
            }
        }
        None
    }

    #[inline(never)]
    pub(super) fn eval_sample(&mut self, dist_expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        // Check replay buffer first (for property counterexample shrinking)
        if let Some(replay) = self.sample_replay.as_mut() {
            if let Some(val) = replay.pop_front() {
                return Ok(val);
            }
        }
        if let Some(pinned) = self.take_pinned_coin() {
            if let Some(log) = self.sample_log.as_mut() {
                log.push(pinned.clone());
            }
            if let Some(party) = self.current_party.clone() {
                let pv = self
                    .party_views
                    .entry(party.clone())
                    .or_insert_with(|| PartyView::new(party));
                pv.coins.push((format!("r{}", self.current_round), pinned.to_display_string()));
            }
            return Ok(pinned);
        }
        let spec = self.eval_expr_cf(dist_expr)?;
        // EVL-29 + EVL-07: If `dist_expr` is a call expression (like `enc.encrypt_batch(...)`,
        // `bernoulli(0.5)`, `cbd(2)`, `discrete_gauss(s)`, `laplace(b)`, `choose(...)`), it
        // either returns a samplable domain/distribution descriptor (`uniform(...)`, `Z(23)`,
        // `GF(...)`, `Bits(n)`, `Set(...)`) which we sample from, or it already produced the
        // sampled outcome directly.
        let val = if matches!(&dist_expr.node, Expr::Call { .. }) && !is_sample_descriptor(&spec) {
            spec
        } else {
            if !is_sample_descriptor(&spec) {
                return Err(ControlFlow::Error(format!(
                    "cannot sample from {} value `{}`: expected a distribution or domain descriptor (e.g. `uniform(...)`, `Z(n)`, `Bits(n)`)",
                    spec.type_name(),
                    spec.to_display_string()
                )));
            }
            sample_range_or_value(&spec, self).map_err(ControlFlow::Error)?
        };
        if let Some(log) = self.sample_log.as_mut() {
            log.push(val.clone());
        }
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.coins.push((format!("r{}", self.current_round), val.to_display_string()));
        }
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_assign(
        &mut self,
        pattern: &Pattern,
        ty: Option<&proofoven_syntax::TypeExpr>,
        value: &Spanned<Expr>,
    ) -> Result<Value, ControlFlow> {
        let raw_val = self.eval_expr_cf(value)?;
        let val = coerce_and_check_type(raw_val, ty, self).map_err(ControlFlow::Error)?;
        if let Some((root_name, steps)) = extract_nested_lhs_path(pattern, value) {
            let mut eval_steps = Vec::with_capacity(steps.len());
            for step in steps {
                match step {
                    LhsStep::Index(idx_expr) => {
                        let iv = self.eval_expr_cf(idx_expr)?;
                        eval_steps.push(EvalLhsStep::Index(iv));
                    }
                    LhsStep::Field(f) => {
                        eval_steps.push(EvalLhsStep::Field(f.to_string()));
                    }
                }
            }
            let mut root_val = self
                .lookup_var(&root_name)
                .ok_or_else(|| ControlFlow::Error(format!("undefined variable: {root_name}")))?;
            assign_nested_path_checked(&mut root_val, &eval_steps, val.clone(), self)
                .map_err(ControlFlow::Error)?;
            self.set_var(root_name, root_val);
        } else {
            self.bind_pattern_assign(pattern, val.clone())?;
        }
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_recv(
        &mut self,
        pattern: &Pattern,
        source: &Spanned<Expr>,
        from_recv: bool,
    ) -> Result<Value, ControlFlow> {
        let val = if from_recv {
            if let Some(queued) = self.try_recv_from_channel(source) {
                self.record_trace("recv", queued.to_display_string());
                queued
            } else {
                let evaled = self.eval_expr_cf(source)?;
                if let Value::Str(ref ch) = evaled {
                    if let Some(queued) = self.try_recv_from_channel_name(ch) {
                        self.record_trace("recv", queued.to_display_string());
                        queued
                    } else {
                        evaled
                    }
                } else {
                    evaled
                }
            }
        } else {
            self.eval_expr_cf(source)?
        };
        self.bind_pattern_assign(pattern, val.clone())?;
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_return(&mut self, expr: Option<&Spanned<Expr>>) -> Result<Value, ControlFlow> {
        let v = match expr {
            Some(e) => self.eval_expr_cf(e)?,
            None => Value::Unit,
        };
        Err(ControlFlow::Return(v))
    }

    #[inline(never)]
    fn eval_stmt_break(&mut self, expr: Option<&Spanned<Expr>>) -> Result<Value, ControlFlow> {
        let v = match expr {
            Some(e) => Some(self.eval_expr_cf(e)?),
            None => None,
        };
        Err(ControlFlow::Break(v))
    }

    #[inline(never)]
    pub fn eval_stmt_cf(&mut self, stmt: &Stmt) -> Result<Value, ControlFlow> {
        self.tick()?;
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                self.eval_stmt_assign(pattern, ty.as_ref(), value)
            }
            Stmt::Sample { pattern, dist, .. } => self.eval_stmt_sample(pattern, dist),
            Stmt::Recv {
                pattern,
                source,
                from_recv,
                ..
            } => self.eval_stmt_recv(pattern, source, *from_recv),
            Stmt::Verify { cond, abort_msg } => self.eval_stmt_verify(cond, abort_msg.as_deref()),
            Stmt::Assert { cond, msg } => self.eval_stmt_assert(cond, msg.as_deref()),
            Stmt::Print(exprs) => self.eval_stmt_print(exprs),
            Stmt::Log(exprs) => self.eval_stmt_log(exprs),
            Stmt::Output(expr) => self.eval_stmt_output(expr),
            Stmt::Deliver { party, msg } => self.eval_stmt_deliver(party, msg),
            Stmt::Leak(args) => self.eval_stmt_leak(args),
            Stmt::Send { msg, to } => self.eval_stmt_send(msg, to),
            Stmt::Yield(expr) => self.eval_stmt_yield(expr),
            Stmt::Return(expr) => self.eval_stmt_return(expr.as_ref()),
            Stmt::Abort(msg) => self.eval_stmt_abort(msg.as_deref()),
            Stmt::Break(expr) => self.eval_stmt_break(expr.as_ref()),
            Stmt::Continue => Err(ControlFlow::Continue),
            Stmt::For { var, iter, body } => self.eval_stmt_for(var, iter, body),
            Stmt::While { cond, body, .. } => self.eval_stmt_while(cond, body),
            Stmt::Loop { body } => self.eval_stmt_loop(body),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => self.eval_stmt_if(cond, then_branch, else_branch.as_deref()),
            Stmt::Match { scrutinee, arms } => self.eval_stmt_match(scrutinee, arms),
            Stmt::StepRound { round } => self.eval_stmt_step_round(round),
            Stmt::Time { .. } => Err(ControlFlow::Error(
                "`time(...)` is only valid inside a `bench` block".to_string(),
            )),
            Stmt::BigO { .. } => Err(ControlFlow::Error(
                "`bigo(...)` is only valid inside a `bench` block".to_string(),
            )),
            Stmt::Plot { .. } => Err(ControlFlow::Error(
                "`plot(...)` is only valid inside a `bench` block".to_string(),
            )),
            Stmt::Expr(e) => self.eval_expr_cf(e),
        }
    }

    #[inline(never)]
    fn eval_stmt_sample(&mut self, pattern: &Pattern, dist_expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let prev_label = self.current_sample_label.take();
        if let Pattern::Ident(name) = pattern {
            self.current_sample_label = Some(name.clone());
        }
        let val = self.eval_sample(dist_expr);
        self.current_sample_label = prev_label;
        let val = val?;
        self.bind_pattern_assign(pattern, val.clone())?;
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_verify(&mut self, cond: &Spanned<Expr>, abort_msg: Option<&str>) -> Result<Value, ControlFlow> {
        let ok = self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)?;
        if !ok {
            let msg = abort_msg.unwrap_or("verification_failed").to_string();
            if let Some(party) = self.current_party.clone() {
                let pv = self
                    .party_views
                    .entry(party.clone())
                    .or_insert_with(|| PartyView::new(party));
                pv.aborted = Some(msg.clone());
            }
            self.record_trace("abort", msg.clone());
            return Err(ControlFlow::Abort(msg));
        }
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_assert(&mut self, cond: &Spanned<Expr>, msg: Option<&str>) -> Result<Value, ControlFlow> {
        // EVL-17: Evaluate comparison operands strictly ONCE so side-effecting calls or RNG draws
        // in `assert(lhs <op> rhs)` are never executed a second time on failure.
        let (ok, detail) = if let Expr::Binary { op, lhs, rhs } = &cond.node {
            let op_str = match op {
                BinOp::Eq => Some("=="),
                BinOp::Ne => Some("!="),
                BinOp::Lt => Some("<"),
                BinOp::Le => Some("<="),
                BinOp::Gt => Some(">"),
                BinOp::Ge => Some(">="),
                _ => None,
            };
            if let Some(op_s) = op_str {
                let lv = self.eval_expr_cf(lhs)?;
                let rv = self.eval_expr_cf(rhs)?;
                let stat_operands = dist::statistical_interval(&lv).is_some()
                    || dist::statistical_interval(&rv).is_some();
                let cmp_ok = match op {
                    BinOp::Eq | BinOp::Ne if !stat_operands => {
                        eval_eq_expr(*op, &lv, &rv, &lhs.node, &rhs.node)?
                            .as_bool()
                            .map_err(ControlFlow::Error)?
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        eval_order_expr(*op, &lv, &rv, &lhs.node, &rhs.node)?
                            .as_bool()
                            .map_err(ControlFlow::Error)?
                    }
                    _ => unreachable!(),
                };
                if cmp_ok {
                    (true, None)
                } else {
                    (
                        false,
                        Some(format!(
                            "left: {} {op_s} right: {}",
                            lv.to_display_string(),
                            rv.to_display_string()
                        )),
                    )
                }
            } else {
                let ok = self
                    .eval_expr_cf(cond)?
                    .as_bool()
                    .map_err(ControlFlow::Error)?;
                (ok, None)
            }
        } else {
            let ok = self
                .eval_expr_cf(cond)?
                .as_bool()
                .map_err(ControlFlow::Error)?;
            (ok, None)
        };
        if !ok {
            let base = match msg {
                Some(m) if !m.is_empty() => format!("assertion failed: {m}"),
                _ => "assertion failed".to_string(),
            };
            return Err(ControlFlow::Error(match detail {
                Some(d) => format!("{base} ({d})"),
                None => base,
            }));
        }
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_print(&mut self, exprs: &[Spanned<Expr>]) -> Result<Value, ControlFlow> {
        let mut parts = Vec::with_capacity(exprs.len());
        for e in exprs {
            let v = self.eval_expr_cf(e)?;
            parts.push(match v {
                Value::Str(s) => s,
                other => other.to_display_string(),
            });
        }
        self.prints.push(parts.join(" "));
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_log(&mut self, exprs: &[Spanned<Expr>]) -> Result<Value, ControlFlow> {
        if self.suppress_logs {
            return Ok(Value::Unit);
        }
        let mut parts = Vec::with_capacity(exprs.len());
        for e in exprs {
            let v = self.eval_expr_cf(e)?;
            parts.push(match v {
                Value::Str(s) => s,
                other => other.to_display_string(),
            });
        }
        let line = parts.join(" ");
        self.logs.push(line.clone());
        self.record_trace("log", line);
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_output(&mut self, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(expr)?;
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.outputs.push(v.to_display_string());
        }
        self.record_trace("output", v.to_display_string());
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_deliver(&mut self, party: &str, msg: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(msg)?;
        if let Some(delivered) = self.active_func_delivered.as_mut() {
            delivered
                .entry(party.to_string())
                .or_default()
                .push(v.clone());
        }
        let pv = self
            .party_views
            .entry(party.to_string())
            .or_insert_with(|| PartyView::new(party));
        pv.outputs.push(v.to_display_string());
        pv.received.push((self.current_round, "F".to_string(), v.to_display_string()));
        self.record_trace("deliver", format!("-> {party}: {v}"));
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_leak(&mut self, args: &[CallArg]) -> Result<Value, ControlFlow> {
        let mut parts = Vec::new();
        let mut leak_map = BTreeMap::new();
        let mut leak_pos = Vec::new();
        for a in args {
            let v = self.eval_expr_cf(&a.value)?;
            if let Some(n) = &a.name {
                parts.push(format!("{n}={v}"));
                leak_map.insert(n.clone(), v);
            } else {
                parts.push(v.to_display_string());
                leak_pos.push(v);
            }
        }
        if let Some(leak_log) = self.active_func_leakage.as_mut() {
            let entry = if !leak_map.is_empty() && leak_pos.is_empty() {
                Value::Map(leak_map)
            } else if leak_map.is_empty() && leak_pos.len() == 1 {
                leak_pos.into_iter().next().unwrap_or(Value::Unit)
            } else if leak_map.is_empty() {
                Value::Tuple(leak_pos)
            } else {
                for (i, pv) in leak_pos.into_iter().enumerate() {
                    leak_map.insert(format!("_{i}"), pv);
                }
                Value::Map(leak_map)
            };
            leak_log.push(entry);
        }
        self.record_trace("leak", parts.join(", "));
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_send(&mut self, msg: &Spanned<Expr>, to: &str) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(msg)?;
        let from = self.current_party.clone().unwrap_or_else(|| "?".to_string());
        self.intercept_and_deliver_message("msg", &from, to, v.clone())?;
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_yield(&mut self, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(expr)?;
        if let Some(ys) = self.active_yields.as_mut() {
            ys.push(v.clone());
        }
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_abort(&mut self, msg: Option<&str>) -> Result<Value, ControlFlow> {
        let m = msg.unwrap_or("abort").to_string();
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.aborted = Some(m.clone());
        }
        Err(ControlFlow::Abort(m))
    }
}
