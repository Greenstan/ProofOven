use super::builtins_override::value_len_extended;
use super::free_vars::{collect_lambda_free_vars, is_static_global_binding};
use super::inverse::is_inverse_value;
use super::ops_bits::{eval_unary_bitnot, eval_unary_neg};
use super::ops_div_inv::eval_unary_inv;
use super::session::EvalSession;
use super::types::ControlFlow;
use crate::stdlib::{
    self, bigint_to_value, dist, make_array_domain, parse_raw_bigint, set_dedup, value_to_f64,
};
use crate::value::Value;
use proofoven_syntax::{Expr, LambdaBody, Param, Pattern, Spanned, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

impl EvalSession {
    #[inline(never)]
    pub fn eval_expr_cf(&mut self, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        self.tick()?;
        match &expr.node {
            Expr::Int(n) => Ok(Value::Int(*n)),
            Expr::BigInt(raw) => self.eval_expr_bigint(raw),
            Expr::Float(x) => Ok(Value::Float(*x)),
            Expr::Bool(b) => Ok(Value::Bool(*b)),
            Expr::Str(s) => Ok(Value::Str(s.clone())),
            Expr::Bits { raw, width } => self.eval_expr_bits(raw, *width),
            Expr::HexBytes(bs) => Ok(Value::Bytes(bs.clone())),
            Expr::Ident(name) => self.eval_expr_ident(name),
            Expr::Unary { op, expr } => self.eval_expr_unary(*op, expr),
            Expr::Binary { op, lhs, rhs } => self.eval_binary(*op, lhs, rhs),
            Expr::Call { callee, using, args } => self.eval_call(callee, using, args),
            Expr::Field { base, field } => self.eval_expr_field(base, field),
            Expr::Index { base, index } => self.eval_expr_index(base, index),
            Expr::Slice {
                base,
                start,
                end,
                inclusive,
            } => self.eval_expr_slice(base, start.as_deref(), end.as_deref(), *inclusive),
            Expr::Range { start, end, inclusive } => self.eval_expr_range(start, end, *inclusive),
            Expr::Tuple(xs) => self.eval_expr_seq(xs, false),
            Expr::List(xs) => self.eval_expr_seq(xs, true),
            Expr::Set(xs) => self.eval_expr_set(xs),
            Expr::Map(pairs) => self.eval_expr_map(pairs),
            Expr::ListComp { elem, var, iter, filter } => self.eval_expr_comp(elem, var, iter, filter.as_deref(), false),
            Expr::SetComp { elem, var, iter, filter } => self.eval_expr_comp(elem, var, iter, filter.as_deref(), true),
            Expr::Lambda { params, body } => self.eval_expr_lambda(params, body),
            Expr::InlineSample(inner) => self.eval_sample(inner),
            Expr::Card(inner) => self.eval_expr_card(inner),
            Expr::IfExpr { cond, then_expr, else_expr } => self.eval_expr_if(cond, then_expr, else_expr),
            Expr::Prob(event) => self.eval_expr_prob(event),
            Expr::Realizes { proto, func } => self.eval_expr_realizes(proto, func),
            Expr::Indiff { construction, ideal, simulator } => {
                self.eval_expr_indiff(construction, ideal, simulator.as_deref())
            }
        }
    }

    #[inline(never)]
    fn eval_expr_bigint(&self, raw: &str) -> Result<Value, ControlFlow> {
        let b = parse_raw_bigint(raw).map_err(ControlFlow::Error)?;
        Ok(bigint_to_value(b))
    }

    #[inline(never)]
    fn eval_expr_ident(&self, name: &str) -> Result<Value, ControlFlow> {
        self.lookup_var(name)
            .ok_or_else(|| ControlFlow::Error(format!("undefined identifier: {name}")))
    }

    #[cold]
    #[inline(never)]
    fn eval_expr_realizes(
        &mut self,
        _proto: &Spanned<Expr>,
        _func: &Spanned<Expr>,
    ) -> Result<Value, ControlFlow> {
        Err(ControlFlow::Error(
            "`realizes` is proof-only and has no runtime truth value".to_string(),
        ))
    }

    #[cold]
    #[inline(never)]
    fn eval_expr_indiff(
        &mut self,
        _construction: &Spanned<Expr>,
        _ideal: &Spanned<Expr>,
        _simulator: Option<&Spanned<Expr>>,
    ) -> Result<Value, ControlFlow> {
        Err(ControlFlow::Error(
            "`indiff` is proof-only and has no runtime truth value".to_string(),
        ))
    }

    #[inline(never)]
    fn eval_expr_field(&mut self, base: &Spanned<Expr>, field: &str) -> Result<Value, ControlFlow> {
        let bv = self.eval_expr_cf(base)?;
        self.eval_field(bv, field)
    }

    #[inline(never)]
    fn eval_expr_bits(&mut self, raw: &str, width: Option<usize>) -> Result<Value, ControlFlow> {
        let b = parse_raw_bigint(raw).map_err(ControlFlow::Error)?;
        match width {
            Some(0) => Err(ControlFlow::Error(
                "Bits(n) literal width must be positive".to_string(),
            )),
            Some(w) => Value::new_bits_from_bigint(w, &b).map_err(ControlFlow::Error),
            None => Ok(bigint_to_value(b)),
        }
    }

    #[inline(never)]
    fn eval_expr_unary(&mut self, op: UnaryOp, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        if op == UnaryOp::Inv {
            let v = match self.eval_expr_cf(expr) {
                Ok(v) => v,
                Err(ControlFlow::Error(msg))
                    if matches!(&expr.node, Expr::Ident(_) | Expr::Field { .. })
                        && (msg.starts_with("undefined identifier:")
                            || msg.starts_with("undefined function:")
                            || msg.starts_with("field '")) =>
                {
                    return Err(ControlFlow::Error(format!(
                        "E_INVERSE_NOT_FOUND: unknown inverse target ({msg})"
                    )));
                }
                Err(e) => return Err(e),
            };
            return self.eval_inverse_value(v);
        }
        let v = self.eval_expr_cf(expr)?;
        match op {
            UnaryOp::Neg => eval_unary_neg(v),
            UnaryOp::BitNot => eval_unary_bitnot(v),
            UnaryOp::Not => Ok(Value::Bool(!v.as_bool().map_err(ControlFlow::Error)?)),
            UnaryOp::Inv => unreachable!(),
        }
    }

    pub(crate) fn eval_inverse_value(&mut self, v: Value) -> Result<Value, ControlFlow> {
        if matches!(v, Value::BuiltinFn(_) | Value::Closure { .. }) || is_inverse_value(&v) {
            self.invert_function_value(v, None)
                .map_err(ControlFlow::Error)
        } else {
            eval_unary_inv(&v)
        }
    }

    #[inline(never)]
    fn eval_expr_index(&mut self, base: &Spanned<Expr>, index: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let bv = self.eval_expr_cf(base)?;
        let iv = self.eval_expr_cf(index)?;
        if stdlib::is_domain(&bv) {
            let len_raw = iv.as_i128().map_err(ControlFlow::Error)?;
            let len = dist::checked_domain_len(len_raw, "ArrayDomain")
                .map_err(ControlFlow::Error)?;
            return Ok(make_array_domain(bv, len));
        }
        self.eval_index(&bv, &iv)
    }

    #[inline(never)]
    fn eval_expr_slice(
        &mut self,
        base: &Spanned<Expr>,
        start: Option<&Spanned<Expr>>,
        end: Option<&Spanned<Expr>>,
        inclusive: bool,
    ) -> Result<Value, ControlFlow> {
        let bv = self.eval_expr_cf(base)?;
        let s = match start {
            Some(e) => Some(self.eval_expr_cf(e)?.as_i128().map_err(ControlFlow::Error)?),
            None => None,
        };
        let e = match end {
            Some(e) => Some(self.eval_expr_cf(e)?.as_i128().map_err(ControlFlow::Error)?),
            None => None,
        };
        self.eval_slice(&bv, s, e, inclusive)
    }

    #[inline(never)]
    fn eval_expr_range(&mut self, start: &Spanned<Expr>, end: &Spanned<Expr>, inclusive: bool) -> Result<Value, ControlFlow> {
        let s = self.eval_expr_cf(start)?.as_i128().map_err(ControlFlow::Error)?;
        let e = self.eval_expr_cf(end)?.as_i128().map_err(ControlFlow::Error)?;
        Value::new_range(s, e, inclusive, 1).map_err(ControlFlow::Error)
    }

    #[inline(never)]
    fn eval_expr_seq(&mut self, xs: &[Spanned<Expr>], is_list: bool) -> Result<Value, ControlFlow> {
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            out.push(self.eval_expr_cf(x)?);
        }
        Ok(if is_list { Value::List(out) } else { Value::Tuple(out) })
    }

    #[inline(never)]
    fn eval_expr_set(&mut self, xs: &[Spanned<Expr>]) -> Result<Value, ControlFlow> {
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            out.push(self.eval_expr_cf(x)?);
        }
        Ok(Value::Set(set_dedup(out)))
    }

    #[inline(never)]
    fn eval_expr_map(&mut self, pairs: &[(Spanned<Expr>, Spanned<Expr>)]) -> Result<Value, ControlFlow> {
        let mut m = BTreeMap::new();
        for (k, v) in pairs {
            let kv = match &k.node {
                Expr::Ident(s) => {
                    // Bare identifier keys are record-style literal names unless a
                    // variable of that name is in scope, in which case its value is the key.
                    if let Some(bound) = self.lookup_var(s) {
                        match bound {
                            Value::Str(st) => st,
                            other => other.to_display_string(),
                        }
                    } else {
                        s.clone()
                    }
                }
                _ => match self.eval_expr_cf(k)? {
                    Value::Str(s) => s,
                    other => other.to_display_string(),
                },
            };
            let vv = self.eval_expr_cf(v)?;
            m.insert(kv, vv);
        }
        Ok(Value::Map(m))
    }

    #[inline(never)]
    fn eval_expr_comp(&mut self, elem: &Spanned<Expr>, var: &Pattern, iter: &Spanned<Expr>, filter: Option<&Spanned<Expr>>, is_set: bool) -> Result<Value, ControlFlow> {
        let mut it = self.eval_iterable_lazy(iter)?;
        if filter.is_none() {
            if let Some(len) = it.range_count() {
                if len > dist::MAX_RANGE_MATERIALIZE as u128 {
                    return Err(ControlFlow::Error(format!(
                        "range length {len} exceeds materialization limit ({})",
                        dist::MAX_RANGE_MATERIALIZE
                    )));
                }
            }
        }
        let mut out = Vec::new();
        while let Some(item) = it.next_value() {
            self.tick()?;
            self.push_scope();
            self.bind_pattern_local(var, item)?;
            let keep = match filter {
                Some(f) => self.eval_expr_cf(f)?.as_bool().map_err(ControlFlow::Error)?,
                None => true,
            };
            if keep {
                if out.len() >= dist::MAX_RANGE_MATERIALIZE {
                    self.pop_scope();
                    return Err(ControlFlow::Error(format!(
                        "range/list materialization exceeded limit ({})",
                        dist::MAX_RANGE_MATERIALIZE
                    )));
                }
                let val = self.eval_expr_cf(elem)?;
                out.push(val);
            }
            self.pop_scope();
        }
        Ok(if is_set { Value::Set(set_dedup(out)) } else { Value::List(out) })
    }

    #[inline(never)]
    fn eval_expr_lambda(&mut self, params: &[Param], body: &LambdaBody) -> Result<Value, ControlFlow> {
        let base = self.frame_bases.last().copied().unwrap_or(0);
        let mut free_vars = BTreeSet::new();
        collect_lambda_free_vars(body, params, &mut free_vars);
        let mut captured = BTreeMap::new();
        for scope in &self.scopes[base..] {
            for (k, v) in scope {
                if !free_vars.contains(k) {
                    continue;
                }
                if base == 0 && is_static_global_binding(v) {
                    continue;
                }
                captured.insert(k.clone(), v.clone());
            }
        }
        Ok(Value::Closure {
            params: params.to_vec(),
            body: body.clone(),
            captured,
        })
    }

    #[inline(never)]
    fn eval_expr_card(&mut self, inner: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(inner)?;
        let n = value_len_extended(&v).map_err(ControlFlow::Error)?;
        Ok(Value::Int(n as i128))
    }

    #[inline(never)]
    fn eval_expr_if(&mut self, cond: &Spanned<Expr>, then_expr: &Spanned<Expr>, else_expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        if self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)? {
            self.eval_expr_cf(then_expr)
        } else {
            self.eval_expr_cf(else_expr)
        }
    }

    #[inline(never)]
    fn eval_expr_prob(&mut self, event: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        // Deterministic literal events stay exact Float values for backwards compatibility.
        if let Expr::Bool(b) = &event.node {
            return Ok(Value::Float(if *b { 1.0 } else { 0.0 }));
        }
        // `Pr[bernoulli(p)]` (including aliases like `f = bernoulli; Pr[f(p)]`) is an exact
        // Bernoulli(p) event; never collapse it to 0 because p < 1/trials.
        if let Expr::Call { callee, using, args } = &event.node
            && using.is_empty()
            && matches!(&callee.node, Expr::Ident(name) if name == "bernoulli"
                || matches!(self.lookup_var(name), Some(Value::BuiltinFn(b)) if b == "bernoulli"))
            && let Some(arg) = args.first()
        {
            let pv = self.eval_expr_cf(&arg.value)?;
            let p = value_to_f64(&pv).map_err(ControlFlow::Error)?;
            if !p.is_finite() || !(0.0..=1.0).contains(&p) {
                return Err(ControlFlow::Error(format!(
                    "bernoulli(p) requires 0 <= p <= 1, got {p}"
                )));
            }
            return Ok(dist::make_statistical_value(
                "probability",
                p,
                p,
                p,
                1.0,
                0,
                true,
                true,
                "exact Bernoulli parameter",
                "exact probability from the declared Bernoulli distribution (no Monte Carlo sampling needed)",
            ));
        }
        let trials = self.opts.default_property_trials.unwrap_or(1_000);
        if trials == 0 {
            return Err(ControlFlow::Error(
                "Pr[...] trial count must be > 0 (set exec.property_trials or default 1000)"
                    .to_string(),
            ));
        }
        let mut hits = 0usize;
        for _ in 0..trials {
            self.push_scope();
            let evaluated = self.eval_expr_cf(event);
            self.pop_scope();
            let ok = match evaluated? {
                Value::Bool(b) => b,
                other => {
                    return Err(ControlFlow::Error(format!(
                        "Pr[...] event must evaluate to Bool, got {} ({})",
                        other.to_display_string(),
                        other.type_name()
                    )));
                }
            };
            if ok {
                hits += 1;
            }
        }
        let confidence = 0.95;
        let estimate = hits as f64 / trials as f64;
        let (lower, upper) = dist::wilson_interval(hits, trials, confidence);
        let sufficient = hits > 0;
        let message = if hits == 0 {
            format!(
                "insufficient samples: 0/{trials} hits; {:.0}% Wilson CI [{lower:.6}, {upper:.6}] only upper-bounds the event (increase trials or use an exact small-domain event)",
                confidence * 100.0
            )
        } else {
            format!(
                "Wilson {:.0}% CI [{lower:.6}, {upper:.6}] from {hits}/{trials} hits",
                confidence * 100.0
            )
        };
        Ok(dist::make_statistical_value(
            "probability",
            estimate,
            lower,
            upper,
            confidence,
            trials,
            sufficient,
            false,
            "Wilson score interval",
            &message,
        ))
    }

    fn bind_pattern_local(&mut self, pat: &Pattern, val: Value) -> Result<(), ControlFlow> {
        match pat {
            Pattern::Ident(name) => {
                if name != "_" {
                    self.define_local(name.clone(), val);
                }
                Ok(())
            }
            Pattern::Wildcard => Ok(()),
            Pattern::Tuple(pats) => {
                let items = match val {
                    Value::Tuple(xs) | Value::List(xs) => xs,
                    other => {
                        return Err(ControlFlow::Error(format!(
                            "cannot destructure {} into tuple pattern",
                            other.type_name()
                        )))
                    }
                };
                for (p, it) in pats.iter().zip(items.into_iter()) {
                    self.bind_pattern_local(p, it)?;
                }
                Ok(())
            }
            _ => self.bind_pattern_assign(pat, val),
        }
    }
}
