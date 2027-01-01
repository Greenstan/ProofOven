use super::rewrite_stmts::{rewrite_expr, rewrite_proto_stmts, rewrite_stmts};
use super::session::EvalSession;
use super::value_helpers::make_enum_variant;
use crate::value::{PartyView, Value};
use proofoven_syntax::{Expr, ProtoStmt, Spanned};
use std::collections::{BTreeMap, BTreeSet, HashSet};

pub(super) fn make_functionality_value(name: &str, key: &str, parties: &[String]) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Functionality".to_string()));
    m.insert("__name".to_string(), Value::Str(name.to_string()));
    m.insert("__key".to_string(), Value::Str(key.to_string()));
    m.insert(
        "init".to_string(),
        Value::BuiltinFn(format!("func_init:{key}")),
    );
    m.insert(
        "input".to_string(),
        Value::BuiltinFn(format!("func_direct_input:{key}")),
    );
    m.insert(
        "parties".to_string(),
        Value::List(parties.iter().map(|p| Value::Str(p.clone())).collect()),
    );
    Value::Map(m)
}

pub(super) fn make_functionality_instance_value(name: &str, key: &str, id: u64) -> Value {
    let mut m = BTreeMap::new();
    m.insert(
        "__type".to_string(),
        Value::Str("FunctionalityInstance".to_string()),
    );
    m.insert("__name".to_string(), Value::Str(name.to_string()));
    m.insert("__key".to_string(), Value::Str(key.to_string()));
    m.insert("__id".to_string(), Value::Int(id as i128));
    m.insert(
        "input".to_string(),
        Value::BuiltinFn(format!("func_inst_input:{id}")),
    );
    m.insert(
        "state".to_string(),
        Value::BuiltinFn(format!("func_inst_state:{id}")),
    );
    m.insert(
        "leakage".to_string(),
        Value::BuiltinFn(format!("func_inst_leakage:{id}")),
    );
    m.insert(
        "leakage_log".to_string(),
        Value::BuiltinFn(format!("func_inst_leakage:{id}")),
    );
    m.insert(
        "delivered".to_string(),
        Value::BuiltinFn(format!("func_inst_delivered:{id}")),
    );
    m.insert(
        "snapshot".to_string(),
        Value::BuiltinFn(format!("func_inst_snapshot:{id}")),
    );
    Value::Map(m)
}

pub(super) fn collapse_delivered_map(delivered: &BTreeMap<String, Vec<Value>>) -> BTreeMap<String, Value> {
    let mut out = BTreeMap::new();
    for (party, vals) in delivered {
        let v = match vals.len() {
            0 => Value::Unit,
            1 => vals[0].clone(),
            _ => Value::List(vals.clone()),
        };
        out.insert(party.clone(), v);
    }
    out
}

pub(super) fn match_func_pattern(pat: &Expr, val: &Value, bindings: &mut BTreeMap<String, Value>) -> bool {
    match pat {
        Expr::Call { callee, args, .. } => {
            let Expr::Ident(cname) = &callee.node else {
                return false;
            };
            let Value::Map(m) = val else {
                return false;
            };
            let is_var = matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant");
            let name_ok = matches!(m.get("__name"), Some(Value::Str(n)) if n == cname);
            if !is_var || !name_ok {
                return false;
            }
            let Some(Value::List(vargs)) = m.get("args") else {
                return false;
            };
            if vargs.len() != args.len() {
                return false;
            }
            for (pa, va) in args.iter().zip(vargs.iter()) {
                if !match_func_pattern(&pa.value.node, va, bindings) {
                    return false;
                }
            }
            true
        }
        Expr::Tuple(pats) => {
            let elems = match val {
                Value::Tuple(xs) | Value::List(xs) => xs,
                _ => return false,
            };
            if elems.len() != pats.len() {
                return false;
            }
            for (p, v) in pats.iter().zip(elems.iter()) {
                if !match_func_pattern(&p.node, v, bindings) {
                    return false;
                }
            }
            true
        }
        Expr::Ident(name) => {
            if name == "_" {
                return true;
            }
            if let Value::Map(m) = val {
                if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant")
                    && matches!(m.get("__name"), Some(Value::Str(n)) if n == name)
                    && matches!(m.get("args"), Some(Value::List(xs)) if xs.is_empty())
                {
                    return true;
                }
            }
            bindings.insert(name.clone(), val.clone());
            true
        }
        Expr::Int(n) => matches!(val, Value::Int(v) if v == n),
        Expr::Str(s) => matches!(val, Value::Str(v) if v == s),
        Expr::Bool(b) => matches!(val, Value::Bool(v) if v == b),
        _ => false,
    }
}

fn find_handler_ctor_arity(
    body: &[Spanned<ProtoStmt>],
    party: &str,
    ctor_name: &str,
) -> Option<usize> {
    for ps in body {
        if let ProtoStmt::OnHandler { trigger, args, .. } = &ps.node {
            if trigger != "input" && trigger != "recv" {
                continue;
            }
            let party_matches = match args.first().map(|a| &a.node) {
                Some(Expr::Ident(p)) => p == party || p == "_",
                Some(Expr::Str(p)) => p == party,
                _ => false,
            };
            if !party_matches {
                continue;
            }
            if let Some(pat) = args.get(1) {
                match &pat.node {
                    Expr::Call {
                        callee,
                        args: pargs,
                        ..
                    } => {
                        if matches!(&callee.node, Expr::Ident(c) if c == ctor_name) {
                            return Some(pargs.len());
                        }
                    }
                    Expr::Ident(c) if c == ctor_name => {
                        return Some(0);
                    }
                    _ => {}
                }
            }
        }
    }
    None
}

fn build_func_input_msg(input_name: &str, val: Value, ctor_arity: Option<usize>) -> Value {
    match ctor_arity {
        Some(0) => make_enum_variant("Msg", input_name, Vec::new()),
        Some(1) => make_enum_variant("Msg", input_name, vec![val]),
        Some(n) => match val {
            Value::Tuple(xs) if xs.len() == n => make_enum_variant("Msg", input_name, xs),
            other => make_enum_variant("Msg", input_name, vec![other]),
        },
        None => val,
    }
}

fn collect_func_pattern_vars(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Call { args, .. } => {
            for a in args {
                collect_func_pattern_vars(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) => {
            for x in xs {
                collect_func_pattern_vars(&x.node, out);
            }
        }
        Expr::Ident(name) if name != "_" => {
            out.insert(name.clone());
        }
        _ => {}
    }
}

pub(super) fn rewrite_func_proto_stmts(
    stmts: &mut [Spanned<ProtoStmt>],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for ps in stmts {
        match &mut ps.node {
            ProtoStmt::State(inits) => {
                for (name, expr) in inits {
                    rewrite_expr(expr, siblings, shadowed);
                    shadowed.insert(name.clone());
                }
            }
            ProtoStmt::OnHandler {
                args, guard, body, ..
            } => {
                let mut inner = shadowed.clone();
                for a in args.iter().skip(1) {
                    collect_func_pattern_vars(&a.node, &mut inner);
                }
                if let Some(g) = guard {
                    rewrite_expr(g, siblings, &inner);
                }
                rewrite_stmts(body, siblings, &mut inner);
            }
            _ => {
                let mut single = [ps.clone()];
                rewrite_proto_stmts(&mut single, siblings, shadowed);
                *ps = single.into_iter().next().unwrap();
            }
        }
    }
}

impl EvalSession {
    pub(super) fn exec_functionality_instance_named_inputs(
        &mut self,
        inst_id: u64,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let inst_meta = self
            .func_instances
            .get(&inst_id)
            .cloned()
            .ok_or_else(|| format!("unknown functionality instance {inst_id}"))?;
        let def = self
            .functionalities
            .get(&inst_meta.def_key)
            .cloned()
            .ok_or_else(|| format!("undefined functionality: {}", inst_meta.def_key))?;

        let prev_views = std::mem::take(&mut self.party_views);
        for p in &def.parties {
            self.party_views
                .entry(p.clone())
                .or_insert_with(|| PartyView::new(p));
        }

        let dispatch_res = (|| -> Result<(), String> {
            for (k, v) in &named_args {
                let Some((party, input_name)) = k.split_once('.') else {
                    continue;
                };
                let pv = self
                    .party_views
                    .entry(party.to_string())
                    .or_insert_with(|| PartyView::new(party));
                pv.inputs.insert(input_name.to_string(), v.to_display_string());

                let ctor_arity = find_handler_ctor_arity(&def.body, party, input_name);
                let is_round_batch = input_name == "RoundUpdate" && matches!(v, Value::List(_));

                if is_round_batch {
                    if let Value::List(items) = v {
                        for elem in items {
                            let msg = build_func_input_msg(input_name, elem.clone(), ctor_arity);
                            self.dispatch_functionality_input(inst_id, party, msg)?;
                        }
                    }
                } else {
                    let msg = build_func_input_msg(input_name, v.clone(), ctor_arity);
                    self.dispatch_functionality_input(inst_id, party, msg)?;
                }
            }
            Ok(())
        })();

        let local_views = std::mem::replace(&mut self.party_views, prev_views);
        for (p, pv) in &local_views {
            self.party_views.insert(p.clone(), pv.clone());
        }
        dispatch_res?;

        let final_inst = self
            .func_instances
            .get(&inst_id)
            .cloned()
            .ok_or_else(|| format!("unknown functionality instance {inst_id}"))?;

        let collapsed_delivered = collapse_delivered_map(&final_inst.delivered);
        let mut res = BTreeMap::new();
        res.insert("aborted".to_string(), Value::Unit);
        let mut views_map = BTreeMap::new();
        let mut all_parties: BTreeSet<String> = def.parties.iter().cloned().collect();
        for p in local_views.keys() {
            all_parties.insert(p.clone());
        }
        for p in final_inst.delivered.keys() {
            all_parties.insert(p.clone());
        }
        for party in all_parties {
            let pv = local_views
                .get(&party)
                .cloned()
                .unwrap_or_else(|| PartyView::new(&party));
            let mut pmap = BTreeMap::new();
            let out_val = collapsed_delivered
                .get(&party)
                .cloned()
                .unwrap_or(Value::Unit);
            pmap.insert("output".to_string(), out_val);
            pmap.insert("view".to_string(), Value::PartyViewVal(pv.clone()));
            res.insert(party.clone(), Value::Map(pmap));
            views_map.insert(party, Value::PartyViewVal(pv));
        }
        res.insert("views".to_string(), Value::Map(views_map));
        res.insert("delivered".to_string(), Value::Map(collapsed_delivered));
        res.insert("leakage".to_string(), Value::List(final_inst.leakage));
        res.insert("state".to_string(), Value::Map(final_inst.state));
        Ok(Value::Map(res))
    }
}
