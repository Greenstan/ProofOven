use super::functionality_helpers::{collapse_delivered_map, make_functionality_instance_value, match_func_pattern};
use super::session::EvalSession;
use super::types::{ControlFlow, FunctionalityInstance};
use super::value_helpers::coerce_for_type_expr;
use crate::value::Value;
use proofoven_syntax::{Expr, ProtoStmt, Spanned, Stmt};
use std::collections::BTreeMap;

impl EvalSession {
    // -----------------------------------------------------------------------
    // PRO-13: Executable TopDecl::Functionality runtime
    // -----------------------------------------------------------------------

    pub(super) fn register_func_deliver_tags(&mut self, stmts: &[Spanned<Stmt>]) {
        for st in stmts {
            match &st.node {
                Stmt::Deliver { msg, .. } => {
                    if let Expr::Call { callee, .. } = &msg.node {
                        if let Expr::Ident(cname) = &callee.node {
                            if self.lookup_var(cname).is_none() {
                                self.define_local(
                                    cname.clone(),
                                    Value::BuiltinFn(format!("tag:{cname}")),
                                );
                            }
                        }
                    }
                }
                Stmt::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.register_func_deliver_tags(then_branch);
                    if let Some(eb) = else_branch {
                        self.register_func_deliver_tags(eb);
                    }
                }
                Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                    self.register_func_deliver_tags(body);
                }
                Stmt::Match { arms, .. } => {
                    for (_, arm_body) in arms {
                        self.register_func_deliver_tags(arm_body);
                    }
                }
                _ => {}
            }
        }
    }

    fn create_functionality_instance_id(
        &mut self,
        fkey: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<u64, String> {
        let def = self
            .functionalities
            .get(fkey)
            .cloned()
            .ok_or_else(|| format!("undefined functionality: {fkey}"))?;

        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }

        let init_res = (|| -> Result<FunctionalityInstance, String> {
            let mut param_map = BTreeMap::new();
            for (i, p) in def.params.iter().enumerate() {
                let val_opt = if let Some(v) = pos_args.get(i) {
                    Some(v.clone())
                } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == &p.name) {
                    Some(v.clone())
                } else if let Some(d) = &p.default {
                    Some(self.eval_expr_cf(d).map_err(|e| e.into_error_string())?)
                } else if p.is_secparam {
                    Some(Value::Int(128))
                } else {
                    None
                };
                if let Some(v) = val_opt {
                    let coerced = coerce_for_type_expr(v, p.ty.as_ref(), self)?;
                    self.define_local(p.name.clone(), coerced.clone());
                    param_map.insert(p.name.clone(), coerced);
                }
            }
            for (k, v) in named_args {
                if !k.contains('.') && !param_map.contains_key(k) {
                    self.define_local(k.clone(), v.clone());
                    param_map.insert(k.clone(), v.clone());
                }
            }

            let mut state_map = BTreeMap::new();
            for (sname, sexpr) in &def.state {
                let v = self
                    .eval_expr_cf(sexpr)
                    .map_err(|e| e.into_error_string())?;
                self.define_local(sname.clone(), v.clone());
                state_map.insert(sname.clone(), v);
            }
            for ps in &def.body {
                if let ProtoStmt::State(inits) = &ps.node {
                    for (sname, sexpr) in inits {
                        let v = self
                            .eval_expr_cf(sexpr)
                            .map_err(|e| e.into_error_string())?;
                        self.define_local(sname.clone(), v.clone());
                        state_map.insert(sname.clone(), v);
                    }
                }
            }

            Ok(FunctionalityInstance {
                def_key: fkey.to_string(),
                state: state_map,
                leakage: Vec::new(),
                delivered: BTreeMap::new(),
                params: param_map,
            })
        })();

        self.pop_frame();
        let inst = init_res?;
        let id = self.next_func_instance_id;
        self.next_func_instance_id += 1;
        self.func_instances.insert(id, inst);
        Ok(id)
    }

    pub(super) fn init_functionality_instance(
        &mut self,
        fkey: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let display_name = self
            .functionalities
            .get(fkey)
            .map(|d| d.display_name.clone())
            .ok_or_else(|| format!("undefined functionality: {fkey}"))?;
        let id = self.create_functionality_instance_id(fkey, pos_args, named_args)?;
        Ok(make_functionality_instance_value(&display_name, fkey, id))
    }

    pub(super) fn get_or_create_default_func_instance(&mut self, fkey: &str) -> Result<u64, String> {
        if let Some(&id) = self.default_func_instances.get(fkey) {
            if self.func_instances.contains_key(&id) {
                return Ok(id);
            }
        }
        let id = self.create_functionality_instance_id(fkey, &[], &[])?;
        self.default_func_instances.insert(fkey.to_string(), id);
        Ok(id)
    }

    pub(super) fn exec_functionality_input(
        &mut self,
        inst_id: u64,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let party = if let Some(v) = pos_args.first() {
            match v {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            }
        } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == "party") {
            match v {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            }
        } else {
            return Err("functionality.input(party, msg) expects 2 arguments".to_string());
        };
        let msg = if let Some(v) = pos_args.get(1) {
            v.clone()
        } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == "msg") {
            v.clone()
        } else {
            return Err("functionality.input(party, msg) expects 2 arguments".to_string());
        };

        let (step_matched, step_delivered, step_leakage, state_snap, all_delivered, all_leakage) =
            self.dispatch_functionality_input(inst_id, &party, msg)?;

        let mut step_out_vals: Vec<Value> = Vec::new();
        for outs in step_delivered.values() {
            step_out_vals.extend(outs.iter().cloned());
        }
        let step_output = match step_out_vals.len() {
            0 => Value::Unit,
            1 => step_out_vals.into_iter().next().unwrap(),
            _ => Value::List(step_out_vals),
        };

        let mut res = BTreeMap::new();
        res.insert("matched".to_string(), Value::Bool(step_matched));
        res.insert("output".to_string(), step_output);
        res.insert(
            "delivered".to_string(),
            Value::Map(collapse_delivered_map(&step_delivered)),
        );
        res.insert(
            "all_delivered".to_string(),
            Value::Map(collapse_delivered_map(&all_delivered)),
        );
        res.insert("leakage".to_string(), Value::List(step_leakage));
        res.insert("leakage_log".to_string(), Value::List(all_leakage));
        res.insert("state".to_string(), Value::Map(state_snap));
        Ok(Value::Map(res))
    }

    pub(super) fn dispatch_functionality_input(
        &mut self,
        inst_id: u64,
        party: &str,
        msg: Value,
    ) -> Result<
        (
            bool,
            BTreeMap<String, Vec<Value>>,
            Vec<Value>,
            BTreeMap<String, Value>,
            BTreeMap<String, Vec<Value>>,
            Vec<Value>,
        ),
        String,
    > {
        let mut inst = self
            .func_instances
            .get(&inst_id)
            .cloned()
            .ok_or_else(|| format!("unknown functionality instance {inst_id}"))?;
        let def = self
            .functionalities
            .get(&inst.def_key)
            .cloned()
            .ok_or_else(|| format!("undefined functionality: {}", inst.def_key))?;

        let state_keys: Vec<String> = inst.state.keys().cloned().collect();
        let mut matched = false;
        let mut step_delivered: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        let mut step_leakage: Vec<Value> = Vec::new();

        for ps in &def.body {
            let ProtoStmt::OnHandler {
                trigger,
                args,
                guard,
                body,
            } = &ps.node
            else {
                continue;
            };
            if trigger != "input" && trigger != "recv" {
                continue;
            }
            let mut bindings = BTreeMap::new();
            if args.is_empty() {
                continue;
            }
            // Match party specifier (`args[0]`)
            let party_ok = match &args[0].node {
                Expr::Ident(p) if p == "_" => true,
                Expr::Ident(p) if p == party => true,
                Expr::Str(p) if p == party => true,
                Expr::Ident(p)
                    if !def.parties.iter().any(|dp| dp == p)
                        && p.chars().next().is_some_and(|c| c.is_lowercase()) =>
                {
                    bindings.insert(p.clone(), Value::Str(party.to_string()));
                    true
                }
                _ => false,
            };
            if !party_ok {
                continue;
            }
            // Match message pattern (`args[1]`, if present)
            if let Some(pat_expr) = args.get(1) {
                if !match_func_pattern(&pat_expr.node, &msg, &mut bindings) {
                    continue;
                }
            }

            // Evaluate guard and body in an isolated frame containing env + params + state + bindings
            self.push_frame();
            if let Some(env) = &def.env {
                for (k, v) in env {
                    self.define_local(k.clone(), v.clone());
                }
            }
            for (k, v) in &inst.params {
                self.define_local(k.clone(), v.clone());
            }
            for (k, v) in &inst.state {
                self.define_local(k.clone(), v.clone());
            }
            for (k, v) in &bindings {
                self.define_local(k.clone(), v.clone());
            }

            if let Some(g) = guard {
                let g_res = self
                    .eval_expr_cf(g)
                    .and_then(|v| v.as_bool().map_err(ControlFlow::Error));
                match g_res {
                    Ok(true) => {}
                    Ok(false) => {
                        self.pop_frame();
                        continue;
                    }
                    Err(cf) => {
                        self.pop_frame();
                        return Err(cf.into_error_string());
                    }
                }
            }

            let prev_leak = self.active_func_leakage.replace(Vec::new());
            let prev_deliv = self.active_func_delivered.replace(BTreeMap::new());
            let prev_party = self.current_party.replace(party.to_string());

            let exec_res = self.eval_block_cf(body);

            self.current_party = prev_party;
            let got_leak = self
                .active_func_leakage
                .take()
                .unwrap_or_default();
            let got_deliv = self
                .active_func_delivered
                .take()
                .unwrap_or_default();
            self.active_func_leakage = prev_leak;
            self.active_func_delivered = prev_deliv;

            // Sync updated state variables back before popping frame
            if exec_res.is_ok() {
                if let Some(frame) = self.scopes.last() {
                    for sk in &state_keys {
                        if let Some(val) = frame.get(sk) {
                            inst.state.insert(sk.clone(), val.clone());
                        }
                    }
                }
            }
            self.pop_frame();

            if let Err(cf) = exec_res {
                return Err(cf.into_error_string());
            }

            matched = true;
            step_leakage = got_leak;
            step_delivered = got_deliv;
            inst.leakage.extend(step_leakage.iter().cloned());
            for (q, outs) in &step_delivered {
                inst.delivered
                    .entry(q.clone())
                    .or_default()
                    .extend(outs.iter().cloned());
            }
            break;
        }

        let state_snap = inst.state.clone();
        let all_delivered = inst.delivered.clone();
        let all_leakage = inst.leakage.clone();
        self.func_instances.insert(inst_id, inst);
        Ok((
            matched,
            step_delivered,
            step_leakage,
            state_snap,
            all_delivered,
            all_leakage,
        ))
    }

    pub(super) fn exec_functionality_call(
        &mut self,
        fkey: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let config_named: Vec<(String, Value)> = named_args
            .iter()
            .filter(|(k, _)| !k.contains('.'))
            .cloned()
            .collect();
        let id = self.create_functionality_instance_id(fkey, &pos_args, &config_named)?;
        self.exec_functionality_instance_named_inputs(id, named_args)
    }
}
