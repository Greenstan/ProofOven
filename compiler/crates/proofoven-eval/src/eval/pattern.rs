use super::assign::{
    EvalLhsStep, assign_map_field, assign_nested_path_checked, assign_struct_field_checked,
};
use super::builtins_override::checked_seq_index;
use super::session::EvalSession;
use super::types::{ControlFlow, LazyIter};
use super::value_helpers::is_enum_variant;
use crate::stdlib::{dist, math, values_equal, values_equal_with_literal};
use crate::value::Value;
use proofoven_ir::names::{QualifiedName, display_from_any_internal};
use proofoven_syntax::{Expr, Pattern, PlaceStep, Spanned, Stmt};

impl EvalSession {
    #[inline(never)]
    pub(super) fn eval_stmt_for(&mut self, var: &Pattern, iter: &Spanned<Expr>, body: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        let mut it = self.eval_iterable_lazy(iter)?;
        let mut last = Value::Unit;
        while let Some(item) = it.next_value() {
            self.tick()?;
            self.bind_pattern_assign(var, item)?;
            match self.eval_block_cf(body) {
                Ok(v) => last = v,
                Err(ControlFlow::Continue) => continue,
                Err(ControlFlow::Break(v)) => return Ok(v.unwrap_or(Value::Unit)),
                Err(other) => return Err(other),
            }
        }
        Ok(last)
    }

    #[inline(never)]
    pub(super) fn eval_stmt_while(&mut self, cond: &Spanned<Expr>, body: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        let mut last = Value::Unit;
        while self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)? {
            self.tick()?;
            match self.eval_block_cf(body) {
                Ok(v) => last = v,
                Err(ControlFlow::Continue) => continue,
                Err(ControlFlow::Break(v)) => return Ok(v.unwrap_or(Value::Unit)),
                Err(other) => return Err(other),
            }
        }
        Ok(last)
    }

    #[inline(never)]
    pub(super) fn eval_stmt_loop(&mut self, body: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        loop {
            self.tick()?;
            match self.eval_block_cf(body) {
                Ok(_) => {}
                Err(ControlFlow::Continue) => continue,
                Err(ControlFlow::Break(v)) => return Ok(v.unwrap_or(Value::Unit)),
                Err(other) => return Err(other),
            }
        }
    }

    #[inline(never)]
    pub(super) fn eval_stmt_if(&mut self, cond: &Spanned<Expr>, then_branch: &[Spanned<Stmt>], else_branch: Option<&[Spanned<Stmt>]>) -> Result<Value, ControlFlow> {
        if self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)? {
            self.eval_block_cf(then_branch)
        } else if let Some(eb) = else_branch {
            self.eval_block_cf(eb)
        } else {
            Ok(Value::Unit)
        }
    }

    #[inline(never)]
    fn find_match_arm(
        &mut self,
        scrutinee: &Spanned<Expr>,
        arms: &[(Pattern, Vec<Spanned<Stmt>>)],
    ) -> Result<(usize, Vec<(String, Value)>), ControlFlow> {
        let val = self.eval_expr_cf(scrutinee)?;
        for (idx, (pat, _body)) in arms.iter().enumerate() {
            let mut bindings = Vec::new();
            if self.match_pattern(pat, &val, &mut bindings)? {
                return Ok((idx, bindings));
            }
        }
        Err(ControlFlow::Error(format!("non-exhaustive match on {val}")))
    }

    #[inline(never)]
    pub(super) fn eval_stmt_match(&mut self, scrutinee: &Spanned<Expr>, arms: &[(Pattern, Vec<Spanned<Stmt>>)]) -> Result<Value, ControlFlow> {
        let (arm_idx, bindings) = self.find_match_arm(scrutinee, arms)?;
        let body = &arms[arm_idx].1;
        // DS:EXT-GW5-214: Always push a uniform match-arm scope regardless of bindings.
        self.push_scope();
        for (k, v) in bindings {
            self.define_local(k, v);
        }
        let res = self.eval_block_cf(body);
        self.pop_scope();
        res
    }

    #[inline(never)]
    pub(super) fn eval_stmt_step_round(&mut self, round: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let r = self.eval_expr_cf(round)?.as_i128().map_err(ControlFlow::Error)? as u64;
        self.current_round = r;
        self.record_trace("step_round", format!("round {r}"));
        Ok(Value::Int(r as i128))
    }

    pub(super) fn eval_iterable_lazy(&mut self, expr: &Spanned<Expr>) -> Result<LazyIter, ControlFlow> {
        let v = self.eval_expr_cf(expr)?;
        if let Value::Range {
            start,
            end,
            inclusive,
            step,
        } = v
        {
            return Ok(LazyIter::range_step(start, end, inclusive, step));
        }
        if dist::is_range_value(&v) {
            let (start, end, inclusive, reversed) =
                dist::range_bounds(&v).map_err(ControlFlow::Error)?;
            return Ok(LazyIter::range(start, end, inclusive, reversed));
        }
        let items = match v {
            Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => xs,
            Value::Bytes(bs) => bs.into_iter().map(Value::Byte).collect(),
            Value::Matrix {
                rows, cols, data, ..
            } => {
                let mut out = Vec::with_capacity(rows);
                for r in 0..rows {
                    out.push(Value::List(data[r * cols..(r + 1) * cols].to_vec()));
                }
                out
            }
            Value::Str(s) => s.chars().map(|c| Value::Str(c.to_string())).collect(),
            other => {
                return Err(ControlFlow::Error(format!(
                    "value of type {} is not iterable",
                    other.type_name()
                )))
            }
        };
        Ok(LazyIter::Items(items.into_iter()))
    }

    #[allow(dead_code)]
    fn eval_iterable(&mut self, expr: &Spanned<Expr>) -> Result<Vec<Value>, ControlFlow> {
        let mut it = self.eval_iterable_lazy(expr)?;
        if let Some(len) = it.range_count() {
            if len > dist::MAX_RANGE_MATERIALIZE as u128 {
                return Err(ControlFlow::Error(format!(
                    "range length {len} exceeds materialization limit ({})",
                    dist::MAX_RANGE_MATERIALIZE
                )));
            }
        }
        let mut out = Vec::new();
        while let Some(v) = it.next_value() {
            if out.len() >= dist::MAX_RANGE_MATERIALIZE {
                return Err(ControlFlow::Error(format!(
                    "range length exceeds materialization limit ({})",
                    dist::MAX_RANGE_MATERIALIZE
                )));
            }
            out.push(v);
        }
        Ok(out)
    }

    pub(super) fn bind_pattern_assign(&mut self, pat: &Pattern, val: Value) -> Result<(), ControlFlow> {
        match pat {
            Pattern::Ident(name) => {
                if name != "_" {
                    self.set_var(name.clone(), val);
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
                if items.len() != pats.len() {
                    return Err(ControlFlow::Error(format!(
                        "tuple destructuring length mismatch: expected {}, got {}",
                        pats.len(),
                        items.len()
                    )));
                }
                for (p, item) in pats.iter().zip(items.into_iter()) {
                    self.bind_pattern_assign(p, item)?;
                }
                Ok(())
            }
            Pattern::Index { base, index } => {
                let iv = self.eval_expr_cf(index)?;
                let mut container = self
                    .lookup_var(base)
                    .ok_or_else(|| ControlFlow::Error(format!("undefined variable: {base}")))?;
                match &mut container {
                    Value::Struct { name, .. } => {
                        return Err(ControlFlow::Error(format!(
                            "cannot index-assign into Struct '{name}' (use field assignment '.field = ...')"
                        )));
                    }
                    Value::Map(m) => {
                        let k = match iv {
                            Value::Str(s) => s,
                            other => other.to_display_string(),
                        };
                        m.insert(k, val);
                    }
                    Value::List(xs) => {
                        let idx = iv.as_i128().map_err(ControlFlow::Error)?;
                        let i = checked_seq_index(xs.len(), idx).map_err(ControlFlow::Error)?;
                        if i < xs.len() {
                            xs[i] = val;
                        } else if i == xs.len() {
                            // Supports sequential array construction like AES expand_key_128: `w[i] = ...`
                            xs.push(val);
                        } else {
                            return Err(ControlFlow::Error(format!(
                                "list index {idx} out of bounds (len {})",
                                xs.len()
                            )));
                        }
                    }
                    Value::Bytes(bs) => {
                        let idx = iv.as_i128().map_err(ControlFlow::Error)?;
                        let i = checked_seq_index(bs.len(), idx).map_err(ControlFlow::Error)?;
                        let b = val.as_u8().map_err(ControlFlow::Error)?;
                        if i < bs.len() {
                            bs[i] = b;
                        } else if i == bs.len() {
                            bs.push(b);
                        } else {
                            return Err(ControlFlow::Error(format!("bytes index {idx} out of bounds")));
                        }
                    }
                    Value::Matrix {
                        field,
                        rows,
                        cols,
                        data,
                    } => {
                        let idx = iv.as_i128().map_err(ControlFlow::Error)?;
                        let i = checked_seq_index(*rows, idx).map_err(ControlFlow::Error)?;
                        if i >= *rows {
                            return Err(ControlFlow::Error(format!(
                                "matrix row index {idx} out of bounds (rows {})",
                                *rows
                            )));
                        }
                        let new_row = match val {
                            Value::List(xs) if xs.len() == *cols => xs,
                            Value::Bytes(bs) if bs.len() == *cols => {
                                bs.into_iter().map(Value::Byte).collect()
                            }
                            other => {
                                return Err(ControlFlow::Error(format!(
                                    "matrix row assignment expects list of length {}, got {}",
                                    *cols,
                                    other.type_name()
                                )))
                            }
                        };
                        for (c, cell) in new_row.into_iter().enumerate() {
                            let v = match field {
                                Some(fd) => math::coerce_into_field_desc(fd, &cell)
                                    .map_err(ControlFlow::Error)?,
                                None => cell,
                            };
                            data[i * *cols + c] = v;
                        }
                    }
                    other => {
                        return Err(ControlFlow::Error(format!(
                            "cannot index-assign into {}",
                            other.type_name()
                        )))
                    }
                }
                self.set_var(base.clone(), container);
                Ok(())
            }
            Pattern::Field { base, field } => {
                let mut obj = self
                    .lookup_var(base)
                    .ok_or_else(|| ControlFlow::Error(format!("undefined variable: {base}")))?;
                match &mut obj {
                    Value::Struct { name, fields } => {
                        assign_struct_field_checked(name, fields, field, val, self)
                            .map_err(ControlFlow::Error)?;
                    }
                    Value::Map(m) => {
                        assign_map_field(m, field, val, &self.structs)
                            .map_err(ControlFlow::Error)?;
                    }
                    other => {
                        return Err(ControlFlow::Error(format!(
                            "cannot field-assign on {}",
                            other.type_name()
                        )))
                    }
                }
                self.set_var(base.clone(), obj);
                Ok(())
            }
            Pattern::Place { root, steps } => {
                if steps.is_empty() {
                    self.set_var(root.clone(), val);
                    return Ok(());
                }
                let mut eval_steps = Vec::with_capacity(steps.len());
                for step in steps {
                    match step {
                        PlaceStep::Index(idx_expr) => {
                            let iv = self.eval_expr_cf(idx_expr)?;
                            eval_steps.push(EvalLhsStep::Index(iv));
                        }
                        PlaceStep::Field(f) => {
                            eval_steps.push(EvalLhsStep::Field(f.clone()));
                        }
                    }
                }
                let mut root_val = self
                    .lookup_var(root)
                    .ok_or_else(|| ControlFlow::Error(format!("undefined variable: {root}")))?;
                assign_nested_path_checked(&mut root_val, &eval_steps, val, self)
                    .map_err(ControlFlow::Error)?;
                self.set_var(root.clone(), root_val);
                Ok(())
            }
            _ => Err(ControlFlow::Error(format!(
                "unsupported assignment pattern: {pat:?}"
            ))),
        }
    }

    fn resolve_dotted_var(&self, path: &str) -> Option<Value> {
        if let Some(v) = self.lookup_var(path) {
            return Some(v);
        }
        let mut parts = path.split('.');
        let head = parts.next()?;
        let mut cur = self.lookup_var(head)?;
        for seg in parts {
            cur = match cur {
                Value::Map(m) => m.get(seg)?.clone(),
                _ => return None,
            };
        }
        Some(cur)
    }

    fn is_declared_variant_for_enum(&self, enum_name: &str, ident: &str) -> bool {
        self.enums.iter().any(|(ek, variants)| {
            let matches_enum = ek == enum_name
                || QualifiedName::parse_internal(ek).is_some_and(|q| q.member == enum_name);
            matches_enum && variants.iter().any(|v| v == ident)
        })
    }

    fn is_any_declared_enum_variant(&self, ident: &str) -> bool {
        self.enums
            .values()
            .any(|variants| variants.iter().any(|v| v == ident))
    }

    fn match_pattern(
        &mut self,
        pat: &Pattern,
        val: &Value,
        bindings: &mut Vec<(String, Value)>,
    ) -> Result<bool, ControlFlow> {
        match pat {
            Pattern::Wildcard => Ok(true),
            Pattern::Ident(name) => {
                // If ident matches an existing nullary enum variant, compare equality!
                if let Some(existing) = self.lookup_var(name) {
                    if is_enum_variant(&existing) {
                        return Ok(values_equal(&existing, val));
                    }
                }
                if let Value::Map(m) = val {
                    if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant") {
                        let enum_name = m.get("__enum").and_then(|v| v.as_str().ok()).unwrap_or("");
                        let variant_name =
                            m.get("__name").and_then(|v| v.as_str().ok()).unwrap_or("");
                        if self.is_declared_variant_for_enum(enum_name, name) {
                            let no_payload = match m.get("args") {
                                Some(Value::List(xs)) => xs.is_empty(),
                                _ => true,
                            };
                            return Ok(no_payload && variant_name == name);
                        }
                        if self.is_any_declared_enum_variant(name) {
                            return Ok(false);
                        }
                    }
                }
                // DS:EXT-GW5-204: Unqualified nullary enum patterns must NOT act as
                // catch-all variable bindings even when the scrutinee is not a Variant.
                if self.enum_nullary_variants.contains(name) {
                    return Ok(false);
                }
                if name != "_" {
                    bindings.push((name.clone(), val.clone()));
                }
                Ok(true)
            }
            Pattern::Literal(lit_expr) => {
                let lit = self.eval_expr_cf(lit_expr)?;
                Ok(values_equal_with_literal(&lit, val).unwrap_or(false))
            }
            Pattern::Tuple(pats) => {
                let Value::Tuple(xs) = val else {
                    return Ok(false);
                };
                if xs.len() != pats.len() {
                    return Ok(false);
                }
                for (p, x) in pats.iter().zip(xs.iter()) {
                    if !self.match_pattern(p, x, bindings)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Field { base, field } => {
                if let Some(Value::Map(enum_map)) = self.resolve_dotted_var(base) {
                    if let Some(variant) = enum_map.get(field) {
                        return Ok(values_equal(variant, val));
                    }
                }
                Ok(false)
            }
            Pattern::Constructor { name, args } => {
                let Value::Map(m) = val else {
                    return Ok(false);
                };
                let is_var = matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant");
                if !is_var {
                    return Ok(false);
                }
                let vname = m.get("__name").and_then(|v| v.as_str().ok()).unwrap_or("");
                let venum = m.get("__enum").and_then(|v| v.as_str().ok()).unwrap_or("");
                let full_match = if let Some((epath, vn)) = name.rsplit_once('.') {
                    let ename = epath.rsplit('.').next().unwrap_or(epath);
                    vn == vname
                        && (venum.is_empty()
                            || venum == ename
                            || display_from_any_internal(venum) == ename)
                } else {
                    vname == name
                };
                if !full_match {
                    return Ok(false);
                }
                let Some(Value::List(vargs)) = m.get("args") else {
                    return Ok(args.is_empty());
                };
                if vargs.len() != args.len() {
                    return Ok(false);
                }
                for (p, a) in args.iter().zip(vargs.iter()) {
                    if !self.match_pattern(p, a, bindings)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Index { .. } | Pattern::Place { .. } => Ok(false),
        }
    }
}
