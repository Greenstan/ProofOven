use super::functionality_helpers::match_func_pattern;
use super::session::EvalSession;
use super::types::ControlFlow;
use crate::stdlib::{self, crypto};
use crate::value::{PartyView, Value};
use proofoven_syntax::{Expr, Pattern, ProtoStmt, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

const MAX_ON_HANDLER_DEPTH: usize = 32;

#[derive(Clone)]
struct ProtoOnHandler {
    trigger: String,
    args: Vec<Spanned<Expr>>,
    guard: Option<Spanned<Expr>>,
    body: Vec<Spanned<Stmt>>,
}

struct ProtoExecCtx<'a> {
    round_arrays: &'a BTreeMap<String, Vec<Value>>,
    active_round_arrays: BTreeSet<String>,
    party_outputs: BTreeMap<String, Vec<Value>>,
    party_locals: BTreeMap<String, BTreeMap<String, Value>>,
    party_initial_inputs: BTreeMap<String, BTreeSet<String>>,
    proto_state_vars: BTreeSet<String>,
    loop_round_vars: BTreeSet<String>,
    on_handlers: Vec<ProtoOnHandler>,
    handler_depth: usize,
}

fn pattern_binds_key(pat: &Pattern, key: &str) -> bool {
    match pat {
        Pattern::Ident(n) => n == key,
        Pattern::Tuple(ps) => ps.iter().any(|p| pattern_binds_key(p, key)),
        _ => false,
    }
}

fn expr_mentions_key(expr: &Expr, key: &str) -> bool {
    match expr {
        Expr::Ident(n) => n == key,
        Expr::Unary { expr: e, .. } | Expr::Card(e) => expr_mentions_key(&e.node, key),
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_key(&lhs.node, key) || expr_mentions_key(&rhs.node, key)
        }
        Expr::Call { callee, using, args } => {
            expr_mentions_key(&callee.node, key)
                || using.iter().any(|(_, v)| expr_mentions_key(&v.node, key))
                || args.iter().any(|a| expr_mentions_key(&a.value.node, key))
        }
        Expr::Field { base, .. } => expr_mentions_key(&base.node, key),
        Expr::Index { base, index } => {
            expr_mentions_key(&base.node, key) || expr_mentions_key(&index.node, key)
        }
        Expr::Slice { base, start, end, .. } => {
            expr_mentions_key(&base.node, key)
                || start.as_ref().is_some_and(|e| expr_mentions_key(&e.node, key))
                || end.as_ref().is_some_and(|e| expr_mentions_key(&e.node, key))
        }
        Expr::Range { start, end, .. } => {
            expr_mentions_key(&start.node, key) || expr_mentions_key(&end.node, key)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_mentions_key(&x.node, key))
        }
        Expr::Map(pairs) => pairs
            .iter()
            .any(|(k, v)| expr_mentions_key(&k.node, key) || expr_mentions_key(&v.node, key)),
        Expr::ListComp { elem, var, iter, filter }
        | Expr::SetComp { elem, var, iter, filter } => {
            expr_mentions_key(&iter.node, key)
                || (!pattern_binds_key(var, key)
                    && (expr_mentions_key(&elem.node, key)
                        || filter.as_ref().is_some_and(|f| expr_mentions_key(&f.node, key))))
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_mentions_key(&cond.node, key)
                || expr_mentions_key(&then_expr.node, key)
                || expr_mentions_key(&else_expr.node, key)
        }
        _ => false,
    }
}

fn stmt_mentions_key(stmt: &Stmt, key: &str) -> bool {
    match stmt {
        Stmt::Assign { value, .. } => expr_mentions_key(&value.node, key),
        Stmt::Sample { dist, .. } => expr_mentions_key(&dist.node, key),
        Stmt::Recv { source, .. } => expr_mentions_key(&source.node, key),
        Stmt::For { iter, body, .. } => {
            expr_mentions_key(&iter.node, key)
                || body.iter().any(|s| stmt_mentions_key(&s.node, key))
        }
        Stmt::While { cond, body, .. } => {
            expr_mentions_key(&cond.node, key)
                || body.iter().any(|s| stmt_mentions_key(&s.node, key))
        }
        Stmt::Loop { body } => body.iter().any(|s| stmt_mentions_key(&s.node, key)),
        Stmt::If { cond, then_branch, else_branch } => {
            expr_mentions_key(&cond.node, key)
                || then_branch.iter().any(|s| stmt_mentions_key(&s.node, key))
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| eb.iter().any(|s| stmt_mentions_key(&s.node, key)))
        }
        Stmt::Match { scrutinee, arms } => {
            expr_mentions_key(&scrutinee.node, key)
                || arms
                    .iter()
                    .any(|(_, b)| b.iter().any(|s| stmt_mentions_key(&s.node, key)))
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => expr_mentions_key(&cond.node, key),
        Stmt::Print(es) | Stmt::Log(es) => es.iter().any(|e| expr_mentions_key(&e.node, key)),
        Stmt::Output(e) | Stmt::Deliver { msg: e, .. } | Stmt::Send { msg: e, .. }
        | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            expr_mentions_key(&e.node, key)
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => expr_mentions_key(&e.node, key),
        Stmt::Leak(args) => args.iter().any(|a| expr_mentions_key(&a.value.node, key)),
        _ => false,
    }
}

fn proto_stmts_mention_key(stmts: &[Spanned<ProtoStmt>], key: &str) -> bool {
    stmts.iter().any(|ps| match &ps.node {
        ProtoStmt::State(inits) => inits.iter().any(|(_, e)| expr_mentions_key(&e.node, key)),
        ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
            proto_stmts_mention_key(body, key)
        }
        ProtoStmt::LoopRound { range, body, .. } => {
            expr_mentions_key(&range.node, key) || proto_stmts_mention_key(body, key)
        }
        ProtoStmt::PartyBlock { body, .. } => body.iter().any(|s| stmt_mentions_key(&s.node, key)),
        ProtoStmt::SendArrow { msg, .. } => expr_mentions_key(&msg.node, key),
        ProtoStmt::OnHandler { guard, body, .. } => {
            guard.as_ref().is_some_and(|g| expr_mentions_key(&g.node, key))
                || body.iter().any(|s| stmt_mentions_key(&s.node, key))
        }
        ProtoStmt::Stmt(st) => stmt_mentions_key(st, key),
    })
}

fn collect_proto_on_handlers(stmts: &[Spanned<ProtoStmt>], out: &mut Vec<ProtoOnHandler>) {
    for ps in stmts {
        match &ps.node {
            ProtoStmt::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => out.push(ProtoOnHandler {
                trigger: trigger.clone(),
                args: args.clone(),
                guard: guard.clone(),
                body: body.clone(),
            }),
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_on_handlers(body, out),
            _ => {}
        }
    }
}

fn is_reserved_protocol_result_key(name: &str) -> bool {
    matches!(name, "aborted" | "views" | "parties")
}

fn bind_sent_expr_into_party(
    msg_expr: &Expr,
    delivered: &Value,
    to_party: &str,
    ctx: &mut ProtoExecCtx<'_>,
) {
    let pinned = ctx.party_initial_inputs.get(to_party);
    let proto_state_vars = &ctx.proto_state_vars;
    let loop_round_vars = &ctx.loop_round_vars;
    let round_arrays = ctx.round_arrays;
    let dest = ctx.party_locals.entry(to_party.to_string()).or_default();
    let can_bind = |name: &str| {
        name != "_"
            && !proto_state_vars.contains(name)
            && !loop_round_vars.contains(name)
            && !round_arrays.contains_key(name)
            && !pinned.is_some_and(|s| s.contains(name))
    };
    match (msg_expr, delivered) {
        (Expr::Ident(name), val) => {
            if can_bind(name) {
                dest.insert(name.clone(), val.clone());
            }
        }
        (Expr::Tuple(elems), Value::Tuple(vals)) if elems.len() == vals.len() => {
            for (e, v) in elems.iter().zip(vals.iter()) {
                if let Expr::Ident(name) = &e.node {
                    if can_bind(name) {
                        dest.insert(name.clone(), v.clone());
                    }
                }
            }
        }
        _ => {}
    }
}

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

        // Validate per-party RoundUpdate/msg list arrays before mutating session frame state.
        let mut round_arrays: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        let mut round_array_owners: BTreeMap<String, String> = BTreeMap::new();
        for (k, v) in &named_args {
            if let Some((party, var)) = k.split_once('.') {
                let alias = match (var, v) {
                    ("RoundUpdate", Value::List(xs)) => Some(("X_r", xs)),
                    ("msg", Value::List(xs)) => Some(("msg_r", xs)),
                    _ => None,
                };
                if let Some((alias, xs)) = alias {
                    if let Some(prev_party) = round_array_owners.get(alias) {
                        if prev_party != party {
                            return Err(ControlFlow::Error(format!(
                                "conflicting '{var}' round arrays from parties '{prev_party}' and '{party}'"
                            )));
                        }
                    }
                    round_array_owners.insert(alias.to_string(), party.to_string());
                    round_arrays.insert(alias.to_string(), xs.clone());
                }
            }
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

        // Bind dotted party inputs into isolated per-party scopes (DEEP-EVAL-10 / DS:EXT-GW5-162).
        let mut party_locals: BTreeMap<String, BTreeMap<String, Value>> = BTreeMap::new();
        let mut party_initial_inputs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (k, v) in &named_args {
            if let Some((party, var)) = k.split_once('.') {
                let pv = self
                    .party_views
                    .entry(party.to_string())
                    .or_insert_with(|| PartyView::new(party));
                pv.inputs.insert(var.to_string(), v.to_display_string());
                party_locals
                    .entry(party.to_string())
                    .or_default()
                    .insert(var.to_string(), v.clone());
                party_initial_inputs
                    .entry(party.to_string())
                    .or_default()
                    .insert(var.to_string());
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

        // EV-02: Removed legacy ThresholdExp Debug-string fabrication hack; protocols
        // must explicitly declare `sk_s`, `sk_l`, and `pk` in their state or inputs.
        let mut on_handlers = Vec::new();
        collect_proto_on_handlers(&def.body, &mut on_handlers);
        let mut pctx = ProtoExecCtx {
            round_arrays: &round_arrays,
            active_round_arrays: BTreeSet::new(),
            party_outputs: BTreeMap::new(),
            party_locals,
            party_initial_inputs,
            proto_state_vars: BTreeSet::new(),
            loop_round_vars: BTreeSet::new(),
            on_handlers,
            handler_depth: 0,
        };
        let exec_res = self.exec_proto_stmts(&def.body, &mut pctx);
        let party_outputs = pctx.party_outputs;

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
                    res.insert("parties".to_string(), Value::Map(BTreeMap::new()));
                    return Ok(Value::Map(res));
                }
                other => return Err(other),
            }
        }

        // AUD-PROTO-01: Keep `aborted`, `views`, and `parties` reserved so party names
        // can never collide with metadata fields while preserving `res.<Party>` access.
        let mut res = BTreeMap::new();
        res.insert("aborted".to_string(), Value::Unit);
        let mut views_map = BTreeMap::new();
        let mut parties_map = BTreeMap::new();
        for (party, pv) in local_views {
            let mut pmap = BTreeMap::new();
            let out_val = match party_outputs.get(&party) {
                Some(outs) if outs.len() == 1 => outs[0].clone(),
                Some(outs) => Value::List(outs.clone()),
                None => Value::Unit,
            };
            pmap.insert("output".to_string(), out_val);
            pmap.insert("view".to_string(), Value::PartyViewVal(pv.clone()));
            let pval = Value::Map(pmap);
            parties_map.insert(party.clone(), pval.clone());
            if !is_reserved_protocol_result_key(&party) {
                res.insert(party.clone(), pval);
            }
            views_map.insert(party, Value::PartyViewVal(pv));
        }
        res.insert("views".to_string(), Value::Map(views_map));
        for (party, outs) in &party_outputs {
            if !parties_map.contains_key(party) {
                let mut pmap = BTreeMap::new();
                let out_val = match outs.len() {
                    0 => Value::Unit,
                    1 => outs[0].clone(),
                    _ => Value::List(outs.clone()),
                };
                pmap.insert("output".to_string(), out_val);
                let pval = Value::Map(pmap);
                parties_map.insert(party.clone(), pval.clone());
                if !is_reserved_protocol_result_key(party) {
                    res.insert(party.clone(), pval);
                }
            }
        }
        res.insert("parties".to_string(), Value::Map(parties_map));
        Ok(Value::Map(res))
    }

    fn load_party_locals_into_scope(&mut self, party: &str, ctx: &ProtoExecCtx<'_>) {
        if let Some(pl) = ctx.party_locals.get(party) {
            for (k, v) in pl {
                if !ctx.loop_round_vars.contains(k) && !ctx.active_round_arrays.contains(k) {
                    self.define_local(k.clone(), v.clone());
                }
            }
        }
    }

    fn snapshot_protected_frame_vars(&self, ctx: &ProtoExecCtx<'_>) -> Vec<(String, Option<Value>)> {
        let Some(frame) = self.scopes.last() else {
            return Vec::new();
        };
        let mut snap = Vec::new();
        for k in ctx.loop_round_vars.iter().chain(ctx.active_round_arrays.iter()) {
            snap.push((k.clone(), frame.get(k).cloned()));
        }
        snap
    }

    fn restore_protected_frame_vars(&mut self, proto_idx: usize, snap: Vec<(String, Option<Value>)>) {
        if let Some(frame) = self.scopes.get_mut(proto_idx) {
            for (k, val) in snap {
                match val {
                    Some(v) => {
                        frame.insert(k, v);
                    }
                    None => {
                        frame.remove(&k);
                    }
                }
            }
        }
    }

    fn dispatch_proto_on_handlers(
        &mut self,
        from: &str,
        to: &str,
        val: &Value,
        ctx: &mut ProtoExecCtx<'_>,
    ) -> Result<(), ControlFlow> {
        if ctx.on_handlers.is_empty() || ctx.handler_depth >= MAX_ON_HANDLER_DEPTH {
            return Ok(());
        }
        let handlers = ctx.on_handlers.clone();
        for h in &handlers {
            if !matches!(h.trigger.as_str(), "msg" | "recv" | "input") {
                continue;
            }
            let mut bindings = BTreeMap::new();
            let matches_party = match h.args.first().map(|a| &a.node) {
                Some(Expr::Ident(p)) if p == to || p == "_" => true,
                Some(Expr::Str(p)) if p == to => true,
                None => true,
                _ => false,
            };
            if !matches_party {
                continue;
            }
            if let Some(pat) = h.args.get(1) {
                if !match_func_pattern(&pat.node, val, &mut bindings) {
                    continue;
                }
            }
            if let Some(from_pat) = h.args.get(2) {
                match &from_pat.node {
                    Expr::Ident(p) if p == from || p == "_" => {}
                    Expr::Str(p) if p == from => {}
                    _ => continue,
                }
            }
            let bound_keys: BTreeSet<String> = bindings.keys().cloned().collect();
            ctx.handler_depth += 1;
            let prev_party = self.current_party.replace(to.to_string());
            let proto_idx = self.scopes.len().saturating_sub(1);
            let protected_snap = self.snapshot_protected_frame_vars(ctx);
            self.push_scope();
            self.load_party_locals_into_scope(to, ctx);
            for (k, v) in bindings {
                self.define_local(k, v);
            }
            let guard_ok = match &h.guard {
                Some(g) => self.eval_expr_cf(g).and_then(|v| v.as_bool().map_err(ControlFlow::Error)),
                None => Ok(true),
            };
            let run_res = match guard_ok {
                Ok(true) => {
                    let mut r = Ok(());
                    for st in &h.body {
                        match &st.node {
                            Stmt::Output(e) => match self.eval_expr_cf(e) {
                                Ok(v) => {
                                    if let Some(pv) = self.party_views.get_mut(to) {
                                        pv.outputs.push(v.to_display_string());
                                    }
                                    ctx.party_outputs.entry(to.to_string()).or_default().push(v.clone());
                                    self.record_trace("output", v.to_display_string());
                                }
                                Err(e) => {
                                    r = Err(e);
                                    break;
                                }
                            },
                            other => {
                                if let Err(e) = self.eval_stmt_cf(other) {
                                    r = Err(e);
                                    break;
                                }
                            }
                        }
                    }
                    r
                }
                Ok(false) => Ok(()),
                Err(e) => Err(e),
            };
            if let Some(scope) = self.scopes.last() {
                let pinned = ctx.party_initial_inputs.get(to);
                let dst = ctx.party_locals.entry(to.to_string()).or_default();
                for (k, v) in scope {
                    if !ctx.proto_state_vars.contains(k)
                        && !ctx.loop_round_vars.contains(k)
                        && !ctx.round_arrays.contains_key(k)
                        && !bound_keys.contains(k)
                        && !pinned.is_some_and(|s| s.contains(k))
                    {
                        dst.insert(k.clone(), v.clone());
                    }
                }
            }
            self.pop_scope();
            self.restore_protected_frame_vars(proto_idx, protected_snap);
            self.current_party = prev_party;
            ctx.handler_depth -= 1;
            run_res?;
        }
        Ok(())
    }

    fn exec_proto_stmts(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        ctx: &mut ProtoExecCtx<'_>,
    ) -> Result<(), ControlFlow> {
        for ps in stmts {
            self.tick()?;
            match &ps.node {
                ProtoStmt::State(inits) => {
                    for (name, expr) in inits {
                        let v = self.eval_expr_cf(expr)?;
                        ctx.proto_state_vars.insert(name.clone());
                        self.define_local(name.clone(), v);
                    }
                }
                ProtoStmt::ManualRound { round_num, body } => {
                    self.current_round = *round_num;
                    self.record_trace("round", format!("round {round_num}"));
                    self.deliver_pending_attack_deliveries()?;
                    self.exec_proto_stmts(body, ctx)?;
                }
                ProtoStmt::LoopRound { var, range, body } => {
                    let mut it = self.eval_iterable_lazy(range)?;
                    // Only bind and cap by round arrays actually referenced in this loop body.
                    let loop_aliases: Vec<String> = ctx
                        .round_arrays
                        .keys()
                        .filter(|alias| proto_stmts_mention_key(body, alias))
                        .cloned()
                        .collect();
                    let cap = loop_aliases
                        .iter()
                        .filter_map(|alias| ctx.round_arrays.get(alias))
                        .filter(|xs| !xs.is_empty())
                        .map(|xs| xs.len())
                        .min();
                    let prev_round = self.current_round;
                    let proto_idx = self.scopes.len().saturating_sub(1);
                    let mut saved_frame: Vec<(String, Option<Value>)> =
                        Vec::with_capacity(1 + loop_aliases.len());
                    if let Some(frame) = self.scopes.get(proto_idx) {
                        saved_frame.push((var.clone(), frame.get(var).cloned()));
                        for alias in &loop_aliases {
                            saved_frame.push((alias.clone(), frame.get(alias).cloned()));
                        }
                    }
                    let inserted_var = ctx.loop_round_vars.insert(var.clone());
                    let mut inserted_aliases = Vec::new();
                    for alias in &loop_aliases {
                        if ctx.active_round_arrays.insert(alias.clone()) {
                            inserted_aliases.push(alias.clone());
                        }
                    }
                    let mut idx = 0usize;
                    let mut loop_res = Ok(());
                    while let Some(item) = it.next_value() {
                        if cap.is_some_and(|c| idx >= c) {
                            break;
                        }
                        if let Err(e) = self.tick() {
                            loop_res = Err(e);
                            break;
                        }
                        let rnum_i = item.as_i128().unwrap_or((idx + 1) as i128);
                        let rnum = match u64::try_from(rnum_i) {
                            Ok(r) => r,
                            Err(_) => {
                                loop_res = Err(ControlFlow::Error(format!(
                                    "protocol round number {rnum_i} is out of range (must be 0..={})",
                                    u64::MAX
                                )));
                                break;
                            }
                        };
                        self.define_local(var.clone(), item.clone());
                        self.current_round = rnum;
                        for alias in &loop_aliases {
                            if let Some(elem) = ctx.round_arrays.get(alias).and_then(|xs| xs.get(idx)) {
                                self.define_local(alias.clone(), elem.clone());
                            }
                        }
                        self.record_trace("round", format!("round {var}={rnum}"));
                        if let Err(e) = self.deliver_pending_attack_deliveries() {
                            loop_res = Err(e);
                            break;
                        }
                        if let Err(e) = self.exec_proto_stmts(body, ctx) {
                            loop_res = Err(e);
                            break;
                        }
                        idx += 1;
                    }
                    if inserted_var {
                        ctx.loop_round_vars.remove(var);
                    }
                    for alias in inserted_aliases {
                        ctx.active_round_arrays.remove(&alias);
                    }
                    self.restore_protected_frame_vars(proto_idx, saved_frame);
                    self.current_round = prev_round;
                    loop_res?;
                }
                ProtoStmt::Phase { name, body } => {
                    self.record_trace("phase", name.clone());
                    self.exec_proto_stmts(body, ctx)?;
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.current_party = Some(party.clone());
                    self.party_views
                        .entry(party.clone())
                        .or_insert_with(|| PartyView::new(party));
                    let proto_idx = self.scopes.len().saturating_sub(1);
                    let protected_snap = self.snapshot_protected_frame_vars(ctx);
                    self.push_scope();
                    self.load_party_locals_into_scope(party, ctx);
                    let mut block_res = Ok(());
                    for st in body {
                        match &st.node {
                            Stmt::Output(e) => match self.eval_expr_cf(e) {
                                Ok(v) => {
                                    if let Some(pv) = self.party_views.get_mut(party) {
                                        pv.outputs.push(v.to_display_string());
                                    }
                                    ctx.party_outputs
                                        .entry(party.clone())
                                        .or_default()
                                        .push(v.clone());
                                    self.record_trace("output", v.to_display_string());
                                }
                                Err(e) => {
                                    block_res = Err(e);
                                    break;
                                }
                            },
                            other => {
                                if let Err(e) = self.eval_stmt_cf(other) {
                                    block_res = Err(e);
                                    break;
                                }
                            }
                        }
                    }
                    // Save updated party-local bindings back into this party's isolated map.
                    let snap = self.scopes.last().map(|s| {
                        let dst = ctx.party_locals.entry(party.clone()).or_default();
                        for (k, v) in s {
                            if !ctx.proto_state_vars.contains(k)
                                && !ctx.loop_round_vars.contains(k)
                                && !ctx.round_arrays.contains_key(k)
                            {
                                dst.insert(k.clone(), v.clone());
                            }
                        }
                        dst.iter()
                            .filter(|(k, _)| !k.starts_with("__"))
                            .map(|(k, v)| (k.clone(), v.to_display_string()))
                            .collect::<BTreeMap<_, _>>()
                    });
                    self.pop_scope();
                    self.restore_protected_frame_vars(proto_idx, protected_snap);
                    if let (Some(snap), Some(pv)) = (snap, self.party_views.get_mut(party)) {
                        pv.state_snapshots.push((self.current_round, snap));
                    }
                    self.current_party = None;
                    block_res?;
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    let prev_party = self.current_party.replace(from.clone());
                    self.push_scope();
                    self.load_party_locals_into_scope(from, ctx);
                    let eval_res = self.eval_expr_cf(msg);
                    self.pop_scope();
                    self.current_party = prev_party;
                    let v = eval_res?;
                    let before_len = self
                        .channel_queues
                        .get(&(from.clone(), to.clone()))
                        .map_or(0, |q| q.len());
                    self.intercept_and_deliver_message("msg", from, to, v)?;
                    let delivered_val = self
                        .channel_queues
                        .get(&(from.clone(), to.clone()))
                        .and_then(|q| {
                            if q.len() > before_len {
                                q.back().cloned()
                            } else {
                                None
                            }
                        });
                    if let Some(dval) = delivered_val {
                        bind_sent_expr_into_party(&msg.node, &dval, to, ctx);
                        self.dispatch_proto_on_handlers(from, to, &dval, ctx)?;
                    }
                }
                ProtoStmt::OnHandler { .. } => {
                    // Already registered up front before executing protocol body.
                }
                ProtoStmt::Stmt(st) => {
                    if let Stmt::Output(e) = st {
                        let v = self.eval_expr_cf(e)?;
                        if let Some(party) = self.current_party.clone() {
                            if let Some(pv) = self.party_views.get_mut(&party) {
                                pv.outputs.push(v.to_display_string());
                            }
                        }
                        ctx.party_outputs
                            .entry(
                                self.current_party
                                    .clone()
                                    .unwrap_or_else(|| "_protocol".to_string()),
                            )
                            .or_default()
                            .push(v.clone());
                        self.record_trace("output", v.to_display_string());
                    } else {
                        if let Stmt::Assign {
                            pattern: Pattern::Ident(name),
                            ..
                        } = st
                        {
                            if self.current_party.is_none() {
                                ctx.proto_state_vars.insert(name.clone());
                            }
                        }
                        self.eval_stmt_cf(st)?;
                    }
                }
            }
        }
        Ok(())
    }
}
