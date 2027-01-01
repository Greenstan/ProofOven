use super::session::EvalSession;
use super::types::{ControlFlow, MAX_TREE_CALL_DEPTH};
use super::value_helpers::coerce_for_type_expr;
use crate::stdlib::{set_dedup, values_equal};
use crate::value::Value;
use proofoven_ir::names::display_from_any_internal;
use proofoven_syntax::{BinOp, Expr, Param, Stmt, UnaryOp};
use std::collections::BTreeMap;

impl EvalSession {
    pub(super) fn exec_sbox(&mut self, name: &str, pos_args: &[Value]) -> Result<Value, String> {
        if self.call_depth >= MAX_TREE_CALL_DEPTH {
            return Err(format!(
                "maximum recursion depth exceeded ({MAX_TREE_CALL_DEPTH}) in sbox '{name}'"
            ));
        }
        let def = self
            .sboxes
            .get(name)
            .cloned()
            .ok_or_else(|| format!("undefined sbox: {name}"))?;
        if pos_args.len() != 1 {
            return Err(format!(
                "sbox {name} expects exactly 1 argument, got {}",
                pos_args.len()
            ));
        }
        let raw_x = &pos_args[0];
        let x = coerce_for_type_expr(raw_x.clone(), def.param.ty.as_ref(), self)?;
        if let Some(tbl) = &def.table {
            let idx = x.as_i128()? as usize;
            let val = tbl
                .get(idx)
                .copied()
                .ok_or_else(|| format!("sbox {name} index {idx} out of bounds"))?;
            return coerce_for_type_expr(Value::Int(val), def.ret.as_ref(), self);
        }
        self.call_depth += 1;
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }
        self.define_local(def.param.name.clone(), x);
        for (bname, bexpr) in &def.where_binds {
            let bv = self
                .eval_expr_cf(bexpr)
                .map_err(|e| e.into_error_string())?;
            self.define_local(bname.clone(), bv);
        }
        let res = self.eval_block_cf(&def.body);
        self.pop_frame();
        self.call_depth -= 1;
        match res {
            Ok(v) | Err(ControlFlow::Return(v)) => {
                coerce_for_type_expr(v, def.ret.as_ref(), self)
            }
            Err(other) => Err(other.into_error_string()),
        }
    }

    pub(super) fn exec_struct_ctor(
        &mut self,
        name: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let fields = self
            .structs
            .get(name)
            .cloned()
            .unwrap_or_default();
        let display_name = display_from_any_internal(name);
        let mut m = BTreeMap::new();
        m.insert("__type".to_string(), Value::Str("Struct".to_string()));
        m.insert("__name".to_string(), Value::Str(display_name.clone()));
        if name != display_name {
            m.insert("__struct_key".to_string(), Value::Str(name.to_string()));
        }
        if pos_args.len() == 1 && named_args.is_empty() {
            if let Value::Map(inner) = &pos_args[0] {
                for (k, v) in inner {
                    if !k.starts_with("__") {
                        m.insert(k.clone(), v.clone());
                    }
                }
                return Ok(Value::Map(m));
            }
        }
        for (i, fname) in fields.iter().enumerate() {
            if let Some(v) = pos_args.get(i) {
                m.insert(fname.clone(), v.clone());
            } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == fname) {
                m.insert(fname.clone(), v.clone());
            }
        }
        for (k, v) in named_args {
            m.entry(k.clone()).or_insert_with(|| v.clone());
        }
        Ok(Value::Map(m))
    }

    pub(super) fn exec_zk_tx(
        &mut self,
        name: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let def = self
            .zk_txs
            .get(name)
            .cloned()
            .ok_or_else(|| format!("undefined zk_tx: {name}"))?;
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }
        let all_params: Vec<Param> = def
            .public_params
            .iter()
            .chain(def.private_params.iter())
            .cloned()
            .collect();
        if let Err(e) = self.bind_params(&all_params, pos_args, named_args) {
            self.pop_frame();
            return Err(e);
        }
        let persisted_state = self.zk_tx_states.get(name).cloned();
        let eval_res = (|| -> Result<(bool, BTreeMap<String, Value>), String> {
            let mut advanced_state = persisted_state.unwrap_or_default();
            for (sname, sexpr) in &def.state {
                if let Some(v) = advanced_state.get(sname).cloned() {
                    self.define_local(sname.clone(), v);
                } else if self.lookup_var(sname).is_none() {
                    let v = self
                        .eval_expr_cf(sexpr)
                        .map_err(|e| e.into_error_string())?;
                    self.define_local(sname.clone(), v.clone());
                    advanced_state.insert(sname.clone(), v);
                }
            }
            for req in &def.requires {
                let Stmt::Expr(expr) = &req.node else {
                    return Err(format!(
                        "zk_tx `{name}` require constraint must be a Bool expression, not a statement"
                    ));
                };
                match self
                    .eval_expr_cf(expr)
                    .map_err(|e| e.into_error_string())?
                {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Ok((false, advanced_state)),
                    other => {
                        return Err(format!(
                            "zk_tx `{name}` require constraint must evaluate to Bool, got {} ({})",
                            other.to_display_string(),
                            other.type_name()
                        ));
                    }
                }
                // Persistent-state convention for nullifier-style guards:
                // `not (<elem> in <state_set>)` consumes `<elem>` into the set on success.
                if let Expr::Unary {
                    op: UnaryOp::Not,
                    expr: inner,
                } = &expr.node
                {
                    if let Expr::Binary {
                        op: BinOp::In,
                        lhs,
                        rhs,
                    } = &inner.node
                    {
                        if let Expr::Ident(set_name) = &rhs.node {
                            if def.state.iter().any(|(sn, _)| sn == set_name) {
                                if let Some(Value::Set(mut items)) =
                                    advanced_state.get(set_name).cloned()
                                {
                                    if let Ok(elem) = self.eval_expr_cf(lhs) {
                                        if !items.iter().any(|x| values_equal(x, &elem)) {
                                            items.push(elem);
                                        }
                                        let new_set = Value::Set(set_dedup(items));
                                        self.define_local(set_name.clone(), new_set.clone());
                                        advanced_state.insert(set_name.clone(), new_set);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok((true, advanced_state))
        })();
        self.pop_frame();
        match eval_res {
            Ok((ok, state)) => {
                if ok {
                    self.zk_tx_states.insert(name.to_string(), state);
                }
                Ok(Value::Bool(ok))
            }
            Err(e) => Err(e),
        }
    }
}
