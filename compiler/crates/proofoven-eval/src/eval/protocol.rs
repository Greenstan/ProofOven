use super::session::EvalSession;
use super::types::ControlFlow;
use crate::stdlib::{self, crypto};
use crate::value::{PartyView, Value};
use proofoven_syntax::{ProtoStmt, Spanned, Stmt};
use std::collections::BTreeMap;

impl EvalSession {
    #[inline(never)]
    pub(super) fn exec_protocol(
        &mut self,
        name: &str,
        bound_params: &BTreeMap<String, Value>,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, ControlFlow> {
        let def = self
            .protocols
            .get(name)
            .cloned()
            .ok_or_else(|| ControlFlow::Error(format!("undefined protocol: {name}")))?;

        let mut named_args = named_args;
        if !self.opts.input_overrides.is_empty() || self.opts.gen_override.is_some() {
            let saved_overrides = std::mem::take(&mut self.opts.input_overrides);
            let saved_gen = self.opts.gen_override.take();
            let mut override_vals = BTreeMap::new();
            for (k, expr_src) in &saved_overrides {
                let v = self
                    .eval_override_expr(k, expr_src)
                    .map_err(ControlFlow::Error)?;
                override_vals.insert(k.clone(), v);
            }
            if let Some(ref gen_name) = saved_gen {
                let gen_callee = self.lookup_var(gen_name).ok_or_else(|| {
                    ControlFlow::Error(format!("gen_override function '{gen_name}' not found"))
                })?;
                let mut r_idx: i128 = 1;
                for (k, v) in named_args.iter_mut() {
                    if k.contains('.') && !override_vals.contains_key(k) {
                        let gv = self
                            .invoke_value(&gen_callee, vec![Value::Int(r_idx)], Vec::new(), Vec::new())
                            .map_err(ControlFlow::Error)?;
                        *v = gv;
                        r_idx += 1;
                    }
                }
            }
            for (k, v) in named_args.iter_mut() {
                if let Some(ov) = override_vals.remove(k) {
                    *v = ov;
                }
            }
            for (k, ov) in override_vals {
                named_args.push((k, ov));
            }
            self.opts.input_overrides = saved_overrides;
            self.opts.gen_override = saved_gen;
        }

        let prev_round = self.current_round;
        let prev_party = self.current_party.take();
        let prev_views = std::mem::take(&mut self.party_views);
        let prev_channel_queues = std::mem::take(&mut self.channel_queues);
        let prev_named_queues = std::mem::take(&mut self.named_channel_queues);
        let prev_channel_ids = std::mem::take(&mut self.channel_queue_ids);
        let prev_named_ids = std::mem::take(&mut self.named_channel_queue_ids);
        let prev_consumed = std::mem::take(&mut self.consumed_channel_msgs);

        // Build `using` override map from caller overrides first; protocol-declared
        // oracles are evaluated (with their ROM tag) after parameters are bound.
        let mut umap = BTreeMap::new();
        for (k, v) in using_vals {
            umap.insert(k, v);
        }
        self.using_stack.push(umap);
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }

        // Bind protocol parameters strictly from positional, named, or default values.
        let mut param_named: Vec<(String, Value)> = Vec::new();
        for (k, v) in bound_params {
            param_named.push((k.clone(), v.clone()));
        }
        for (k, v) in &named_args {
            if !k.contains('.') && !param_named.iter().any(|(n, _)| n == k) {
                param_named.push((k.clone(), v.clone()));
            }
        }
        if let Err(e) = self.bind_params(&def.params, &pos_args, &param_named) {
            self.pop_frame();
            self.using_stack.pop();
            self.party_views = prev_views;
            self.channel_queues = prev_channel_queues;
            self.named_channel_queues = prev_named_queues;
            self.channel_queue_ids = prev_channel_ids;
            self.named_channel_queue_ids = prev_named_ids;
            self.consumed_channel_msgs = prev_consumed;
            self.current_round = prev_round;
            self.current_party = prev_party;
            return Err(ControlFlow::Error(e));
        }
        for p in &def.params {
            if let Some(v) = self.lookup_var(&p.name) {
                // If param is an EC group (like `G = Ristretto255`), bind `g = G.G` and `Z_q = G.Scalar`
                if let Some(curve) = crypto::is_curve_namespace(&v) {
                    self.define_local("g".to_string(), crypto::curve_generator(curve));
                    self.define_local(
                        "Z_q".to_string(),
                        stdlib::make_domain("Z_q", Some(crypto::ec_order_for_curve(curve))),
                    );
                }
            }
        }

        // Bind dotted party inputs (e.g., `P.sk = sk`, `S.InitSet = s_set`, `L.RoundUpdate = l_upd`)
        let mut round_arrays: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        for (k, v) in &named_args {
            if let Some((party, var)) = k.split_once('.') {
                let pv = self
                    .party_views
                    .entry(party.to_string())
                    .or_insert_with(|| PartyView::new(party));
                pv.inputs.insert(var.to_string(), v.to_display_string());
                self.define_local(var.to_string(), v.clone());
                if var == "RoundUpdate" {
                    if let Value::List(xs) = v {
                        round_arrays.insert("X_r".to_string(), xs.clone());
                    }
                }
                if var == "msg" {
                    if let Value::List(xs) = v {
                        round_arrays.insert("msg_r".to_string(), xs.clone());
                    }
                }
            } else if !def.params.iter().any(|p| p.name == *k) {
                self.define_local(k.clone(), v.clone());
            }
        }

        // Evaluate protocol-declared oracles with their declared ROM/QROM tags.
        for (oname, oexpr) in &def.oracles {
            let already_overridden = self
                .using_stack
                .last()
                .is_some_and(|u| u.contains_key(oname));
            if already_overridden {
                continue;
            }
            let ov = self.eval_expr_cf(oexpr)?;
            let ov = match ov {
                Value::BuiltinFn(tag) if tag.starts_with("RO:") => Value::BuiltinFn(tag),
                Value::Str(tag) => Value::BuiltinFn(format!("RO:{tag}")),
                other => other,
            };
            if let Some(u) = self.using_stack.last_mut() {
                u.insert(oname.clone(), ov);
            }
        }

        // Legacy threshold-ElGamal fixtures declare `enc = ElGamal.ThresholdExp(...)`
        // but omit explicit `pk`/`sk_s`/`sk_l` party inputs; derive a consistent
        // shared key only for protocols that actually construct ThresholdExp.
        let uses_threshold_elgamal = format!("{:?}", def.body).contains("ThresholdExp");
        if uses_threshold_elgamal {
            let local_has = |scopes: &[BTreeMap<String, Value>], name: &str| {
                scopes.last().is_some_and(|frame| frame.contains_key(name))
            };
            if !local_has(&self.scopes, "sk_s") {
                self.define_local("sk_s".to_string(), Value::Int(1));
            }
            if !local_has(&self.scopes, "sk_l") {
                self.define_local("sk_l".to_string(), Value::Int(1));
            }
            if !local_has(&self.scopes, "pk") {
                let g = self
                    .lookup_var("g")
                    .unwrap_or_else(|| crypto::curve_generator("Ristretto255"));
                let sk_sum = match (self.lookup_var("sk_s"), self.lookup_var("sk_l")) {
                    (Some(a), Some(b)) => {
                        let va = crate::stdlib::value_to_bigint(&a).unwrap_or_else(|_| 1.into());
                        let vb = crate::stdlib::value_to_bigint(&b).unwrap_or_else(|_| 1.into());
                        va + vb
                    }
                    _ => 2.into(),
                };
                let pk = crypto::ec_scalar_mul(&g, &sk_sum).unwrap_or(g);
                self.define_local("pk".to_string(), pk);
            }
        }

        let mut party_outputs: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        let exec_res = self.exec_proto_stmts(&def.body, &round_arrays, &mut party_outputs);

        let local_views = std::mem::replace(&mut self.party_views, prev_views);
        self.channel_queues = prev_channel_queues;
        self.named_channel_queues = prev_named_queues;
        self.channel_queue_ids = prev_channel_ids;
        self.named_channel_queue_ids = prev_named_ids;
        self.consumed_channel_msgs = prev_consumed;
        // Merge views into session party_views so caller can inspect them too!
        for (p, pv) in &local_views {
            self.party_views.insert(p.clone(), pv.clone());
        }
        self.pop_frame();
        self.using_stack.pop();
        self.current_round = prev_round;
        self.current_party = prev_party;

        if let Err(cf) = exec_res {
            match cf {
                ControlFlow::Abort(msg) => {
                    let mut res = BTreeMap::new();
                    res.insert("aborted".to_string(), Value::Str(msg));
                    let mut views_map = BTreeMap::new();
                    for (p, pv) in local_views {
                        views_map.insert(p, Value::PartyViewVal(pv));
                    }
                    res.insert("views".to_string(), Value::Map(views_map));
                    return Ok(Value::Map(res));
                }
                other => return Err(other),
            }
        }

        // Build result map exposing `res.<Party>.output` AND `res.views.<Party>`
        let mut res = BTreeMap::new();
        res.insert("aborted".to_string(), Value::Unit);
        let mut views_map = BTreeMap::new();
        for (party, pv) in local_views {
            let mut pmap = BTreeMap::new();
            let out_val = match party_outputs.get(&party) {
                Some(outs) if outs.len() == 1 => outs[0].clone(),
                Some(outs) => Value::List(outs.clone()),
                None => Value::Unit,
            };
            pmap.insert("output".to_string(), out_val);
            pmap.insert("view".to_string(), Value::PartyViewVal(pv.clone()));
            res.insert(party.clone(), Value::Map(pmap));
            views_map.insert(party, Value::PartyViewVal(pv));
        }
        res.insert("views".to_string(), Value::Map(views_map));
        for (party, outs) in &party_outputs {
            if !res.contains_key(party) {
                let mut pmap = BTreeMap::new();
                let out_val = match outs.len() {
                    0 => Value::Unit,
                    1 => outs[0].clone(),
                    _ => Value::List(outs.clone()),
                };
                pmap.insert("output".to_string(), out_val);
                res.insert(party.clone(), Value::Map(pmap));
            }
        }
        Ok(Value::Map(res))
    }

    fn exec_proto_stmts(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        round_arrays: &BTreeMap<String, Vec<Value>>,
        party_outputs: &mut BTreeMap<String, Vec<Value>>,
    ) -> Result<(), ControlFlow> {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(inits) => {
                    for (name, expr) in inits {
                        let v = self.eval_expr_cf(expr)?;
                        self.define_local(name.clone(), v);
                    }
                }
                ProtoStmt::ManualRound { round_num, body } => {
                    self.current_round = *round_num;
                    self.record_trace("round", format!("round {round_num}"));
                    self.deliver_pending_attack_deliveries()?;
                    self.exec_proto_stmts(body, round_arrays, party_outputs)?;
                }
                ProtoStmt::LoopRound { var, range, body } => {
                    let mut it = self.eval_iterable_lazy(range)?;
                    // When caller passed a shorter round array (e.g., 2 RoundUpdates for delta=4), cap to actual supplied rounds
                    let cap = round_arrays
                        .values()
                        .filter(|xs| !xs.is_empty())
                        .map(|xs| xs.len())
                        .min();
                    let mut idx = 0usize;
                    while let Some(item) = it.next_value() {
                        if cap.is_some_and(|c| idx >= c) {
                            break;
                        }
                        self.tick()?;
                        self.define_local(var.clone(), item.clone());
                        let rnum = item.as_i128().unwrap_or((idx + 1) as i128) as u64;
                        self.current_round = rnum;
                        for (alias, xs) in round_arrays {
                            if let Some(elem) = xs.get(idx) {
                                self.define_local(alias.clone(), elem.clone());
                            }
                        }
                        self.record_trace("round", format!("round {var}={rnum}"));
                        self.deliver_pending_attack_deliveries()?;
                        self.exec_proto_stmts(body, round_arrays, party_outputs)?;
                        idx += 1;
                    }
                }
                ProtoStmt::Phase { name, body } => {
                    self.record_trace("phase", name.clone());
                    self.exec_proto_stmts(body, round_arrays, party_outputs)?;
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.current_party = Some(party.clone());
                    self.party_views
                        .entry(party.clone())
                        .or_insert_with(|| PartyView::new(party));
                    for st in body {
                        match &st.node {
                            Stmt::Output(e) => {
                                let v = self.eval_expr_cf(e)?;
                                if let Some(pv) = self.party_views.get_mut(party) {
                                    pv.outputs.push(v.to_display_string());
                                }
                                party_outputs.entry(party.clone()).or_default().push(v.clone());
                                self.record_trace("output", v.to_display_string());
                            }
                            other => {
                                self.eval_stmt_cf(other)?;
                            }
                        }
                    }
                    // Capture state snapshot for party
                    let snap = self.scopes.last().map(|s| {
                        s.iter()
                            .filter(|(k, _)| !k.starts_with("__"))
                            .map(|(k, v)| (k.clone(), v.to_display_string()))
                            .collect::<BTreeMap<_, _>>()
                    });
                    if let (Some(snap), Some(pv)) = (snap, self.party_views.get_mut(party)) {
                        pv.state_snapshots.push((self.current_round, snap));
                    }
                    self.current_party = None;
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    let v = self.eval_expr_cf(msg)?;
                    self.intercept_and_deliver_message("msg", from, to, v)?;
                }
                ProtoStmt::OnHandler { .. } => {}
                ProtoStmt::Stmt(st) => {
                    if let Stmt::Output(e) = st {
                        let v = self.eval_expr_cf(e)?;
                        if let Some(party) = self.current_party.clone() {
                            if let Some(pv) = self.party_views.get_mut(&party) {
                                pv.outputs.push(v.to_display_string());
                            }
                        }
                        party_outputs
                            .entry(
                                self.current_party
                                    .clone()
                                    .unwrap_or_else(|| "_protocol".to_string()),
                            )
                            .or_default()
                            .push(v.clone());
                        self.record_trace("output", v.to_display_string());
                    } else {
                        self.eval_stmt_cf(st)?;
                    }
                }
            }
        }
        Ok(())
    }
}
