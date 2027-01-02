use super::builtins_override::try_call_builtin_override;
use super::free_vars::stmts_contain_yield;
use super::functionality_helpers::collapse_delivered_map;
use super::session::EvalSession;
use super::type_check::coerce_and_check_type;
use super::types::{ControlFlow, MAX_TREE_CALL_DEPTH};
use super::value_helpers::{coerce_for_type_expr, make_enum_variant};
use crate::stdlib::self;
use crate::value::Value;
use proofoven_ir::names::display_from_any_internal;
use proofoven_syntax::Param;
use std::collections::{BTreeMap, BTreeSet};

impl EvalSession {
    #[inline(never)]
    pub fn invoke_value(
        &mut self,
        callee: &Value,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        // DS:EXT-GW5-211: Propagate call-site `using` overrides into direct user-function,
        // closure, sbox, inverse, and builtin calls uniformly (protocols curry their own `using`).
        let is_protocol_target = matches!(callee, Value::ProtocolRef(_))
            || matches!(
                callee,
                Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "BoundProtocol")
            );
        if !using_vals.is_empty() && !is_protocol_target {
            let mut umap = BTreeMap::new();
            for (k, v) in using_vals {
                umap.insert(k, v);
            }
            self.using_stack.push(umap);
            let res = self.invoke_value(callee, pos_args, named_args, Vec::new());
            self.using_stack.pop();
            return res;
        }
        match callee {
            Value::Struct { name, .. } => Err(format!("struct '{name}' is not callable")),
            Value::Range { .. } => Err("value of type Range is not callable".to_string()),
            Value::Closure {
                params,
                body,
                captured,
            } => self.invoke_closure(params, body, captured, &pos_args, &named_args),
            Value::Inverse {
                target,
                wrt,
                remap,
                display,
            } => self.invoke_inverse_value(target, wrt, remap, display, pos_args, named_args),
            Value::ProtocolRef(pname) => {
                self.invoke_protocol_ref(pname, pos_args, named_args, using_vals)
            }
            Value::Map(m) => self.invoke_map_value(m, pos_args, named_args, using_vals),
            Value::BuiltinFn(name) => {
                if let Some(target) = name.strip_prefix("inv:") {
                    let raw = target
                        .strip_prefix("fn:")
                        .or_else(|| target.strip_prefix("sbox:"))
                        .unwrap_or(target);
                    let display = display_from_any_internal(raw);
                    return Err(format!(
                        "function inversion ({display}^-1) is not yet supported until Phase 11 Step 5"
                    ));
                }
                if let Some(fname) = name.strip_prefix("fn:") {
                    return self.exec_user_fn(fname, &pos_args, &named_args);
                }
                if let Some(sname) = name.strip_prefix("sbox:") {
                    return self.exec_sbox(sname, &pos_args);
                }
                if let Some(stname) = name.strip_prefix("struct:") {
                    return self.exec_struct_ctor(stname, &pos_args, &named_args);
                }
                if let Some(vpath) = name.strip_prefix("ctor:") {
                    let (ename, vname) = vpath.split_once('.').unwrap_or(("", vpath));
                    return Ok(make_enum_variant(ename, vname, pos_args));
                }
                if let Some(tname) = name.strip_prefix("tag:") {
                    return Ok(make_enum_variant("Msg", tname, pos_args));
                }
                if let Some(zname) = name.strip_prefix("zktx:") {
                    return self.exec_zk_tx(zname, &pos_args, &named_args);
                }
                if let Some(fkey) = name.strip_prefix("func_init:") {
                    return self.init_functionality_instance(fkey, &pos_args, &named_args);
                }
                if let Some(fkey) = name.strip_prefix("func_direct_input:") {
                    let id = self.get_or_create_default_func_instance(fkey)?;
                    return self.exec_functionality_input(id, &pos_args, &named_args);
                }
                if let Some(id_s) = name.strip_prefix("func_inst_input:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    return self.exec_functionality_input(id, &pos_args, &named_args);
                }
                if let Some(id_s) = name.strip_prefix("func_inst_state:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    return Ok(Value::Map(inst.state.clone()));
                }
                if let Some(id_s) = name.strip_prefix("func_inst_leakage:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    return Ok(Value::List(inst.leakage.clone()));
                }
                if let Some(id_s) = name.strip_prefix("func_inst_delivered:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    return Ok(Value::Map(collapse_delivered_map(&inst.delivered)));
                }
                if let Some(id_s) = name.strip_prefix("func_inst_snapshot:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    let mut snap = BTreeMap::new();
                    snap.insert("state".to_string(), Value::Map(inst.state.clone()));
                    snap.insert("leakage".to_string(), Value::List(inst.leakage.clone()));
                    snap.insert(
                        "delivered".to_string(),
                        Value::Map(collapse_delivered_map(&inst.delivered)),
                    );
                    return Ok(Value::Map(snap));
                }
                if let Some(res) = try_call_builtin_override(name, &pos_args, &named_args, self) {
                    return res;
                }
                let out = stdlib::call_builtin(name, &pos_args, &named_args, self)?;
                if let Some(oracle_name) = name.strip_prefix("RO:") {
                    if self.stub_returns_byte.contains(oracle_name) {
                        if let Value::Bytes(bs) = out {
                            let b = bs.first().copied().unwrap_or(0);
                            return Ok(Value::Byte(b));
                        }
                    }
                }
                Ok(out)
            }
            other => Err(format!("value of type {} is not callable", other.type_name())),
        }
    }

    pub(super) fn bind_params(
        &mut self,
        params: &[Param],
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<(), String> {
        // CHK-02: Strict call binding — reject extra positional args, unknown named args,
        // duplicate args, and missing required args (params with explicit defaults stay optional).
        if pos_args.len() > params.len() {
            return Err(format!(
                "too many positional arguments: expected at most {}, got {}",
                params.len(),
                pos_args.len()
            ));
        }
        let mut seen_named: BTreeSet<&str> = BTreeSet::new();
        for (k, _) in named_args {
            if !params.iter().any(|p| p.name == *k) {
                return Err(format!("unknown named argument '{k}'"));
            }
            if !seen_named.insert(k.as_str()) {
                return Err(format!("duplicate named argument '{k}'"));
            }
        }
        for (i, p) in params.iter().enumerate() {
            let pos_v = pos_args.get(i);
            let named_v = named_args.iter().find(|(k, _)| k == &p.name).map(|(_, v)| v);
            if pos_v.is_some() && named_v.is_some() {
                return Err(format!("duplicate argument for parameter '{}'", p.name));
            }
            let raw = if let Some(v) = pos_v {
                v.clone()
            } else if let Some(v) = named_v {
                v.clone()
            } else if let Some(default_expr) = &p.default {
                self.eval_expr_cf(default_expr)
                    .map_err(|e| e.into_error_string())?
            } else {
                let required_count = params.iter().filter(|q| q.default.is_none()).count();
                return Err(format!(
                    "missing required argument '{}' (expected {} required argument(s), got {})",
                    p.name,
                    required_count,
                    pos_args.len() + named_args.len()
                ));
            };
            let coerced = coerce_and_check_type(raw, p.ty.as_ref(), self)?;
            self.define_local(p.name.clone(), coerced);
        }
        Ok(())
    }

    #[inline(never)]
    pub(crate) fn exec_user_fn(
        &mut self,
        name: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        // VM-compiled functions receive a full positional argument list. If omitted
        // trailing parameters all have defaults, use the tree-walker so defaults are
        // evaluated with the normal binding semantics.
        let omitted_defaults = self.fns.get(name).is_some_and(|def| {
            def.params.len() > pos_args.len()
                && def
                    .params
                    .iter()
                    .skip(pos_args.len())
                    .all(|p| p.default.is_some())
        });
        if self.vm_enabled && named_args.is_empty() && !omitted_defaults {
            let overridden = !self.using_stack.is_empty()
                && self.using_stack.iter().rev().any(|u| u.contains_key(name));
            if !overridden {
                if self.vm_dirty {
                    self.ensure_vm_compiled();
                }
                if let Some(&fn_id) = self.vm_fn_ids.get(name) {
                    let is_compiled = self
                        .vm_chunks
                        .get(fn_id)
                        .and_then(|c| c.as_ref())
                        .is_some();
                    if is_compiled {
                        return crate::vm::exec_vm(self, fn_id, pos_args);
                    }
                    if self.fns.contains_key(name) {
                        if self.opts.vm_strict {
                            return Err(format!(
                                "VM strict mode: function '{name}' cannot be compiled to VM bytecode (unsupported construct or closure/default environment); tree-walker fallback is disabled"
                            ));
                        }
                        if self.vm_fallback_reported.insert(name.to_string()) {
                            self.record_trace(
                                "vm_fallback",
                                format!(
                                    "function '{name}' fell back to AST tree-walker (VM bytecode compiler does not support its constructs)"
                                ),
                            );
                        }
                    }
                }
            }
        }
        // EVL-01: Guard tree-walker recursion depth against OS stack overflow.
        if self.call_depth >= MAX_TREE_CALL_DEPTH {
            return Err(format!(
                "maximum recursion depth exceeded ({MAX_TREE_CALL_DEPTH}) in '{name}'"
            ));
        }
        let def = Box::new(
            self.fns
                .get(name)
                .cloned()
                .ok_or_else(|| format!("undefined function: {name}"))?,
        );
        let has_yield = stmts_contain_yield(&def.body);
        let prev_yields = self.active_yields.take();
        if has_yield {
            self.active_yields = Some(Vec::new());
        }
        self.call_depth += 1;
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }
        if let Err(e) = self.bind_params(&def.params, pos_args, named_args) {
            self.pop_frame();
            self.call_depth -= 1;
            self.active_yields = prev_yields;
            return Err(e);
        }
        let res = self.eval_block_cf(&def.body);
        self.pop_frame();
        self.call_depth -= 1;
        let collected = self.active_yields.take();
        self.active_yields = prev_yields;
        match res {
            Ok(v) | Err(ControlFlow::Return(v)) => {
                let out = if let Some(ys) = collected {
                    Value::List(ys)
                } else {
                    v
                };
                coerce_for_type_expr(out, def.ret.as_ref(), self)
            }
            Err(other) => Err(other.into_error_string()),
        }
    }
}
