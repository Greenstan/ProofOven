use super::session::EvalSession;
use super::types::ScenarioDef;
use super::value_helpers::make_bound_protocol;
use crate::stdlib::dist;
use crate::value::{EvalOptions, Value};
use proofoven_syntax::{Expr, InputBindKind};
use std::collections::BTreeMap;

const MAX_GEN_LIST_LEN: usize = 100_000;

impl EvalSession {
    pub fn run_scenario(&mut self, sc: &ScenarioDef) -> Result<Value, String> {
        let explicit_seed = self.opts.seed_explicit || self.opts.seed != EvalOptions::default().seed;
        let seed = if self.opts.random_inputs {
            match sc.seed {
                Some(sc_s) => sc_s ^ self.opts.seed.wrapping_mul(0x9E37_79B9_7F4A_7C15),
                None => self.opts.seed,
            }
        } else if explicit_seed {
            self.opts.seed
        } else {
            sc.seed.unwrap_or(self.opts.seed)
        };
        let mut s = self.fork_with_seed(seed);
        if !explicit_seed && sc.seed.is_some() && !self.opts.random_inputs {
            s.opts.seed_bytes = None;
            s.reset_for_trial(seed);
        }
        if sc.inputs.len() > dist::MAX_RANGE_MATERIALIZE {
            return Err(format!(
                "scenario '{}' input count {} exceeds limit ({})",
                sc.name,
                sc.inputs.len(),
                dist::MAX_RANGE_MATERIALIZE
            ));
        }
        s.coin_pins.clear();
        s.active_attacks = sc.attacks.clone();
        s.pending_attack_deliveries.clear();
        let raw_overrides = std::mem::take(&mut s.opts.input_overrides);
        let gen_override = s.opts.gen_override.take();
        let random_inputs = s.opts.random_inputs;

        let mut override_vals = BTreeMap::new();
        for (k, expr_src) in &raw_overrides {
            let v = s.eval_override_expr(k, expr_src)?;
            override_vals.insert(k.clone(), v);
        }

        let gen_callee = match gen_override {
            Some(ref gen_name) => Some(
                s.lookup_var(gen_name)
                    .ok_or_else(|| format!("gen_override function '{gen_name}' not found"))?,
            ),
            None => None,
        };

        // Bind exact / random / generator inputs with CLI overrides applied.
        let mut party_inputs: Vec<(String, Value)> = Vec::new();
        let mut grouped: BTreeMap<String, BTreeMap<String, Value>> = BTreeMap::new();
        let mut party_env: BTreeMap<String, BTreeMap<String, Value>> = BTreeMap::new();
        for (bind_idx, bind) in sc.inputs.iter().enumerate() {
            let key = bind.node.target.join(".");
            if let InputBindKind::Coins { label, round, value } = &bind.node.kind {
                let val = s.eval_expr(value)?;
                let party = bind.node.target.first().cloned().unwrap_or_default();
                let rd = match round {
                    Some(r) => {
                        let ri = s
                            .eval_expr(r)?
                            .as_i128()
                            .map_err(|e| format!("invalid coins round for {key}: {e}"))?;
                        u64::try_from(ri).map_err(|_| {
                            format!(
                                "invalid coins round for {key}: {ri} (must be in 0..={})",
                                u64::MAX
                            )
                        })?
                    }
                    None => s.current_round,
                };
                s.coin_pins
                    .entry((party.clone(), rd))
                    .or_default()
                    .push_back(val.clone());
                if !label.is_empty() {
                    s.coin_pins
                        .entry((format!("{party}:{label}"), rd))
                        .or_default()
                        .push_back(val);
                }
                continue;
            }
            let leaf = bind.node.target.last().cloned().unwrap_or_default();
            let party = bind.node.target.first().cloned();
            if let Some(ov) = override_vals.remove(&key) {
                if bind.node.target.len() >= 2 {
                    party_env
                        .entry(bind.node.target[0].clone())
                        .or_default()
                        .insert(leaf, ov.clone());
                }
                party_inputs.push((key, ov));
                continue;
            }

            let is_range = matches!(
                bind.node.index.as_ref().map(|i| &i.node),
                Some(Expr::Range { .. })
            );
            let indices: Option<Vec<Value>> = match &bind.node.index {
                Some(idx_expr) => {
                    let iv = s.eval_expr(idx_expr)?;
                    if let Value::Range {
                        start,
                        end,
                        inclusive: inc,
                        step,
                    } = iv
                    {
                        let count = Value::range_len(start, end, inc, step);
                        if count > dist::MAX_RANGE_MATERIALIZE as u128 {
                            return Err(format!(
                                "range length {count} exceeds materialization limit ({})",
                                dist::MAX_RANGE_MATERIALIZE
                            ));
                        }
                        let mut it = s
                            .eval_iterable_lazy(idx_expr)
                            .map_err(|e| e.into_error_string())?;
                        let mut out = Vec::with_capacity(count as usize);
                        while let Some(v) = it.next_value() {
                            s.tick().map_err(|e| e.into_error_string())?;
                            out.push(v);
                        }
                        Some(out)
                    } else if dist::is_range_value(&iv) {
                        let (start, end, inc, _rev) = dist::range_bounds(&iv)?;
                        let count = dist::range_len(start, end, inc);
                        if count > dist::MAX_RANGE_MATERIALIZE as u128 {
                            return Err(format!(
                                "range length {count} exceeds materialization limit ({})",
                                dist::MAX_RANGE_MATERIALIZE
                            ));
                        }
                        let mut it = s
                            .eval_iterable_lazy(idx_expr)
                            .map_err(|e| e.into_error_string())?;
                        let mut out = Vec::with_capacity(count as usize);
                        while let Some(v) = it.next_value() {
                            s.tick().map_err(|e| e.into_error_string())?;
                            out.push(v);
                        }
                        Some(out)
                    } else {
                        Some(vec![iv])
                    }
                }
                None => None,
            };

            let mut values: Vec<Value> = Vec::new();
            if let Some(ref gfn) = gen_callee {
                let gv =
                    s.eval_gen_override_for_bind(gfn, bind.node.index.as_ref(), bind_idx as i128 + 1)?;
                if is_range {
                    match gv {
                        Value::List(xs) => {
                            if xs.len() > MAX_GEN_LIST_LEN {
                                return Err(format!(
                                    "scenario '{}': gen_override returned list of length {} exceeding limit ({MAX_GEN_LIST_LEN})",
                                    sc.name,
                                    xs.len()
                                ));
                            }
                            values = xs;
                        }
                        other => {
                            let n = indices.as_ref().map(|v| v.len()).unwrap_or(1);
                            values = vec![other; n];
                        }
                    }
                } else {
                    values.push(gv);
                }
            } else {
                match &bind.node.kind {
                    InputBindKind::Exact(e) => {
                        let bits_width = match &e.node {
                            Expr::Bits { width: Some(w), .. } => Some(*w),
                            _ => None,
                        };
                        if is_range {
                            for idxv in indices.as_deref().unwrap_or(&[]) {
                                s.tick().map_err(|e| e.into_error_string())?;
                                s.push_scope();
                                s.define_local("r".to_string(), idxv.clone());
                                let ev = s.eval_expr(e);
                                s.pop_scope();
                                let ev = ev?;
                                values.push(if random_inputs {
                                    s.randomize_like_with_width(&ev, bits_width)
                                } else {
                                    ev
                                });
                            }
                        } else {
                            let exact_val = if let Some(idxv) = indices.as_ref().and_then(|v| v.first()) {
                                s.push_scope();
                                s.define_local("r".to_string(), idxv.clone());
                                let ev = s.eval_expr(e);
                                s.pop_scope();
                                ev?
                            } else {
                                s.eval_expr(e)?
                            };
                            values.push(if random_inputs {
                                s.randomize_like_with_width(&exact_val, bits_width)
                            } else {
                                exact_val
                            });
                        }
                    }
                    InputBindKind::Random { dist: d, constraint } => {
                        let count = if is_range {
                            indices.as_ref().map(|v| v.len()).unwrap_or(1)
                        } else {
                            1
                        };
                        for idx_i in 0..count {
                            let idxv = indices.as_ref().and_then(|v| v.get(idx_i)).cloned();
                            let mut attempts = 0usize;
                            loop {
                                s.tick().map_err(|e| e.into_error_string())?;
                                attempts += 1;
                                if attempts > 10_000 {
                                    return Err(format!(
                                        "scenario '{}': rejection sampling timed out for {key}",
                                        sc.name
                                    ));
                                }
                                let cand =
                                    s.eval_sample(d).map_err(|e| e.into_error_string())?;
                                let ok = match constraint {
                                    Some(c) => {
                                        s.push_scope();
                                        let mut pv_maps = party_env.clone();
                                        if let Some(ref p) = party {
                                            if bind.node.target.len() >= 2 {
                                                pv_maps
                                                    .entry(p.clone())
                                                    .or_default()
                                                    .insert(leaf.clone(), cand.clone());
                                            }
                                        }
                                        for (p, map) in &pv_maps {
                                            s.define_local(p.clone(), Value::Map(map.clone()));
                                        }
                                        s.define_local(leaf.clone(), cand.clone());
                                        if let Some(ref idxv) = idxv {
                                            s.define_local("r".to_string(), idxv.clone());
                                        }
                                        let res = s.eval_expr(c);
                                        s.pop_scope();
                                        let cv = res.map_err(|e| {
                                            format!(
                                                "scenario '{}' `where` constraint for {key} failed: {e}",
                                                sc.name
                                            )
                                        })?;
                                        cv.as_bool().map_err(|_| {
                                            format!(
                                                "scenario '{}' `where` constraint for {key} must evaluate to Bool",
                                                sc.name
                                            )
                                        })?
                                    }
                                    None => true,
                                };
                                if ok {
                                    values.push(cand);
                                    break;
                                }
                            }
                        }
                    }
                    InputBindKind::Generator(g) => {
                        if is_range {
                            let gv = s.eval_generator_for_bind(bind.node.index.as_ref(), g)?;
                            match gv {
                                Value::List(xs) => {
                                    if xs.len() > MAX_GEN_LIST_LEN {
                                        return Err(format!(
                                            "scenario '{}': generator returned list of length {} exceeding limit ({MAX_GEN_LIST_LEN})",
                                            sc.name,
                                            xs.len()
                                        ));
                                    }
                                    values = xs;
                                }
                                other => values.push(other),
                            }
                        } else if bind.node.index.is_some() {
                            values.push(s.eval_generator_for_bind(bind.node.index.as_ref(), g)?);
                        } else {
                            values.push(s.eval_generator_for_bind(None, g)?);
                        }
                    }
                    InputBindKind::Coins { .. } => unreachable!(),
                }
            }

            if let Some(_idx_expr) = &bind.node.index {
                if is_range {
                    if leaf == "RoundUpdate" || leaf == "msg" {
                        let val = Value::List(values);
                        if let Some(ref p) = party {
                            if bind.node.target.len() >= 2 {
                                party_env
                                    .entry(p.clone())
                                    .or_default()
                                    .insert(leaf.clone(), val.clone());
                            }
                        }
                        party_inputs.push((key, val));
                    } else {
                        let map = grouped.entry(key.clone()).or_default();
                        let idxs = indices.unwrap_or_default();
                        for (i, idxv) in idxs.into_iter().enumerate() {
                            if let Some(v) = values.get(i) {
                                let ik = match &idxv {
                                    Value::Int(n) => n.to_string(),
                                    Value::Str(st) => st.clone(),
                                    other => other.to_display_string(),
                                };
                                map.insert(ik, v.clone());
                            }
                        }
                        if let (Some(p), Some(v)) = (&party, values.last()) {
                            if bind.node.target.len() >= 2 {
                                // Keep the individual candidate available to later constraints.
                                let mut pv_maps = party_env.clone();
                                pv_maps.entry(p.clone()).or_default().insert(leaf.clone(), v.clone());
                                party_env = pv_maps;
                            }
                        }
                    }
                } else {
                    let idxv = indices.and_then(|v| v.into_iter().next());
                    let val = values.into_iter().next().unwrap_or(Value::Unit);
                    let ik = idxv
                        .map(|v| match v {
                            Value::Int(n) => n.to_string(),
                            Value::Str(st) => st,
                            other => other.to_display_string(),
                        })
                        .unwrap_or_else(|| "0".to_string());
                    grouped.entry(key.clone()).or_default().insert(ik, val.clone());
                    if let (Some(p), true) = (&party, bind.node.target.len() >= 2) {
                        party_env
                            .entry(p.clone())
                            .or_default()
                            .insert(leaf.clone(), val);
                    }
                }
            } else {
                let val = values.into_iter().next().unwrap_or(Value::Unit);
                if let (Some(p), true) = (&party, bind.node.target.len() >= 2) {
                    party_env
                        .entry(p.clone())
                        .or_default()
                        .insert(leaf.clone(), val.clone());
                }
                party_inputs.push((key, val));
            }
        }
        for (key, map) in grouped {
            let leaf = key.rsplit('.').next().unwrap_or("");
            let val = if leaf == "RoundUpdate" || leaf == "msg" {
                let mut numeric: Option<Vec<(i128, Value)>> = Some(Vec::new());
                for (k, v) in &map {
                    if let Ok(n) = k.parse::<i128>() {
                        if let Some(vec) = numeric.as_mut() {
                            vec.push((n, v.clone()));
                        }
                    } else {
                        numeric = None;
                        break;
                    }
                }
                if let Some(mut vec) = numeric {
                    vec.sort_by_key(|(n, _)| *n);
                    Value::List(vec.into_iter().map(|(_, v)| v).collect())
                } else {
                    Value::Map(map)
                }
            } else {
                Value::Map(map)
            };
            if let Some((party, leaf)) = key.split_once('.') {
                party_env
                    .entry(party.to_string())
                    .or_default()
                    .insert(leaf.to_string(), val.clone());
            }
            party_inputs.push((key, val));
        }
        for (k, ov) in override_vals {
            party_inputs.push((k, ov));
        }
        let target_val = match &sc.target.node {
            Expr::Call { callee, using, args } if args.is_empty() => {
                let cv = s.eval_expr(callee)?;
                if let Value::ProtocolRef(pname) = cv {
                    let mut bound_using = BTreeMap::new();
                    for (k, vexpr) in using {
                        bound_using.insert(k.clone(), s.eval_expr(vexpr)?);
                    }
                    make_bound_protocol(&pname, BTreeMap::new(), bound_using)
                } else {
                    s.eval_expr(&sc.target)?
                }
            }
            _ => s.eval_expr(&sc.target)?,
        };
        let res = s.invoke_value(&target_val, Vec::new(), party_inputs, Vec::new())?;
        for st in &sc.steps {
            s.eval_stmt_cf(&st.node)
                .map_err(|e| format!("scenario '{}' step failed: {}", sc.name, e.into_error_string()))?;
        }
        for exp in &sc.expects {
            match &exp.node {
                Expr::Ident(name) if name == "no_abort" => {
                    if let Value::Map(m) = &res {
                        if let Some(Value::Str(msg)) = m.get("aborted") {
                            return Err(format!(
                                "scenario '{}' expect `no_abort` failed: aborted with `{msg}`",
                                sc.name
                            ));
                        }
                    }
                    for (party, pv) in &s.party_views {
                        if let Some(msg) = &pv.aborted {
                            return Err(format!(
                                "scenario '{}' expect `no_abort` failed: party `{party}` aborted with `{msg}`",
                                sc.name
                            ));
                        }
                    }
                }
                Expr::Ident(name) if name == "no_nonce_reuse" => {
                    let mut seen: BTreeMap<String, String> = BTreeMap::new();
                    for (party, pv) in &s.party_views {
                        for (_label, coin) in &pv.coins {
                            if coin.is_empty() {
                                continue;
                            }
                            if let Some(prev_party) = seen.insert(coin.clone(), party.clone()) {
                                return Err(format!(
                                    "scenario '{}' expect `no_nonce_reuse` failed: coin `{coin}` reused by {prev_party} and {party}",
                                    sc.name
                                ));
                            }
                        }
                    }
                }
                Expr::Call { callee, args, .. }
                    if matches!(&callee.node, Expr::Ident(n) if n == "abort_on_replay") =>
                {
                    let party = args
                        .iter()
                        .find(|a| a.name.is_none())
                        .and_then(|a| match &a.value.node {
                            Expr::Ident(p) => Some(p.clone()),
                            Expr::Str(p) => Some(p.clone()),
                            _ => None,
                        })
                        .or_else(|| {
                            args.iter().find_map(|a| match (&a.name, &a.value.node) {
                                (Some(n), Expr::Ident(p)) if n == "party" => Some(p.clone()),
                                _ => None,
                            })
                        })
                        .ok_or_else(|| {
                            format!(
                                "scenario '{}': abort_on_replay expects a party name",
                                sc.name
                            )
                        })?;
                    let round = args
                        .iter()
                        .find(|a| a.name.as_deref() == Some("round"))
                        .map(|a| {
                            let ri = s
                                .eval_expr(&a.value)?
                                .as_i128()
                                .map_err(|e| format!("scenario '{}': invalid abort_on_replay round: {e}", sc.name))?;
                            u64::try_from(ri).map_err(|_| {
                                format!(
                                    "scenario '{}': abort_on_replay round {ri} out of range (must be in 0..={})",
                                    sc.name,
                                    u64::MAX
                                )
                            })
                        })
                        .transpose()?;
                    let aborted_party = s
                        .party_views
                        .get(&party)
                        .and_then(|pv| pv.aborted.clone());
                    let aborted_round = s.trace.iter().rev().find_map(|ev| {
                        if ev.kind == "abort"
                            && ev.party.as_deref() == Some(party.as_str())
                            && round.is_none_or(|r| ev.round == r)
                        {
                            Some(ev.round)
                        } else {
                            None
                        }
                    });
                    let matched = if round.is_some() {
                        aborted_round.is_some()
                    } else {
                        aborted_party.is_some() || aborted_round.is_some()
                    };
                    if !matched {
                        let want = round.map(|r| format!(" at round {r}")).unwrap_or_default();
                        return Err(format!(
                            "scenario '{}' expect `abort_on_replay({party}{want})` failed: no abort recorded",
                            sc.name
                        ));
                    }
                }
                _ => {
                    let value = s
                        .eval_expr(exp)
                        .map_err(|e| format!("scenario '{}' expect failed: {e}", sc.name))?;
                    match value {
                        Value::Bool(true) => {}
                        Value::Bool(false) => {
                            return Err(format!(
                                "scenario '{}' expect predicate evaluated to false",
                                sc.name
                            ));
                        }
                        other => {
                            return Err(format!(
                                "scenario '{}' expect predicate must evaluate to Bool, got {} ({})",
                                sc.name,
                                other.to_display_string(),
                                other.type_name()
                            ));
                        }
                    }
                }
            }
        }
        self.op_count += s.op_count;
        self.party_views.extend(s.party_views);
        self.trace.extend(s.trace);
        Ok(res)
    }
}
