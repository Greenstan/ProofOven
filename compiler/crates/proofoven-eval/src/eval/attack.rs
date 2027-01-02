use super::session::EvalSession;
use super::types::{AttackMessage, ControlFlow};
use crate::stdlib::values_equal;
use crate::value::{PartyView, Value};
use proofoven_syntax::{Expr, Spanned};

impl EvalSession {
    // -----------------------------------------------------------------------
    // PRO-09: Scenario attack interception / corruption execution
    // -----------------------------------------------------------------------

    fn attack_party_arg(&self, expr: &Spanned<Expr>) -> Option<String> {
        match &expr.node {
            Expr::Ident(s) | Expr::Str(s) => Some(s.clone()),
            _ => None,
        }
    }

    fn attack_round_arg(&mut self, expr: &Spanned<Expr>) -> Result<Option<u64>, ControlFlow> {
        if let Expr::Int(n) = expr.node {
            return Ok(Some(n.max(0) as u64));
        }
        match self.eval_expr_cf(expr) {
            Ok(v) => Ok(v.as_i128().ok().map(|n| n.max(0) as u64)),
            Err(_) => Ok(None),
        }
    }

    fn matching_attack_handler(
        &mut self,
        trigger: &str,
        from: &str,
        to: &str,
        round: u64,
    ) -> Result<Option<(String, Option<String>, Vec<proofoven_syntax::AttackAction>)>, ControlFlow> {
        let attacks = self.active_attacks.clone();
        for atk in &attacks {
            for h in &atk.node.handlers {
                if h.trigger != trigger {
                    continue;
                }
                let mut matches = true;
                for arg in &h.args {
                    match arg.name.as_deref() {
                        Some("from") => {
                            if let Some(want) = self.attack_party_arg(&arg.value) {
                                if want != from {
                                    matches = false;
                                    break;
                                }
                            }
                        }
                        Some("to") => {
                            if let Some(want) = self.attack_party_arg(&arg.value) {
                                if want != to {
                                    matches = false;
                                    break;
                                }
                            }
                        }
                        Some("round") => {
                            if let Some(want) = self.attack_round_arg(&arg.value)? {
                                if want != round {
                                    matches = false;
                                    break;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if matches {
                    return Ok(Some((atk.node.name.clone(), h.capture.clone(), h.body.clone())));
                }
            }
        }
        Ok(None)
    }

    fn deliver_protocol_message(
        &mut self,
        msg: &AttackMessage,
        trace_kind: &str,
    ) -> Result<(), ControlFlow> {
        self.push_channel_msg(&msg.from, &msg.to, msg.value.clone());
        let from_pv = self
            .party_views
            .entry(msg.from.clone())
            .or_insert_with(|| PartyView::new(msg.from.clone()));
        from_pv
            .sent
            .push((self.current_round, msg.to.clone(), msg.value.to_display_string()));
        let to_pv = self
            .party_views
            .entry(msg.to.clone())
            .or_insert_with(|| PartyView::new(msg.to.clone()));
        to_pv
            .received
            .push((self.current_round, msg.from.clone(), msg.value.to_display_string()));
        self.record_trace(
            trace_kind,
            format!("{} -> {}: {}", msg.from, msg.to, msg.value),
        );
        Ok(())
    }

    pub(super) fn deliver_pending_attack_deliveries(&mut self) -> Result<(), ControlFlow> {
        let round = self.current_round;
        let Some(msgs) = self.pending_attack_deliveries.remove(&round) else {
            return Ok(());
        };
        for msg in msgs {
            self.record_trace(
                "attack_inject",
                format!(
                    "injected replay from {} to {} at round {}",
                    msg.from, msg.to, round
                ),
            );
            self.deliver_protocol_message(&msg, "inject")?;
        }
        Ok(())
    }

    pub(super) fn intercept_and_deliver_message(
        &mut self,
        trigger: &str,
        from: &str,
        to: &str,
        value: Value,
    ) -> Result<(), ControlFlow> {
        let orig = AttackMessage {
            from: from.to_string(),
            to: to.to_string(),
            value: value.clone(),
        };
        let Some((attack_name, capture, actions)) =
            self.matching_attack_handler(trigger, from, to, self.current_round)?
        else {
            return self.deliver_protocol_message(&orig, "send");
        };
        self.record_trace(
            "attack_intercept",
            format!(
                "attack `{attack_name}` intercepted {from} -> {to}: {value}"
            ),
        );
        self.push_scope();
        if let Some(cap) = capture.as_ref() {
            self.define_local(cap.clone(), value.clone());
        }
        let mut deliveries: Vec<AttackMessage> = Vec::new();
        let mut action_err: Option<ControlFlow> = None;
        for action in &actions {
            let res: Result<(), ControlFlow> = match action {
                proofoven_syntax::AttackAction::Forward { value: expr } => {
                    self.eval_expr_cf(expr).map(|v| {
                        deliveries.push(AttackMessage {
                            from: orig.from.clone(),
                            to: orig.to.clone(),
                            value: v,
                        });
                    })
                }
                proofoven_syntax::AttackAction::Drop { value: expr } => {
                    let drop_val = self.eval_expr_cf(expr).ok();
                    deliveries.retain(|m| {
                        if m.from != orig.from || m.to != orig.to {
                            return true;
                        }
                        match &drop_val {
                            Some(dv) => {
                                !values_equal(&m.value, dv)
                                    && !values_equal(&m.value, &orig.value)
                            }
                            None => !values_equal(&m.value, &orig.value),
                        }
                    });
                    Ok(())
                }
                proofoven_syntax::AttackAction::Inject { value: expr, args } => {
                    (|| -> Result<(), ControlFlow> {
                        let injected_val = self.eval_expr_cf(expr)?;
                        let mut target_to: Option<String> = None;
                        let mut target_round: u64 = self.current_round;
                        let mut target_from: Option<String> = None;
                        for arg in args {
                            match arg.name.as_deref() {
                                Some("to") | Some("into") => {
                                    if let Some(p) = self.attack_party_arg(&arg.value) {
                                        target_to = Some(p);
                                    } else if let Ok(v) = self.eval_expr_cf(&arg.value) {
                                        target_to = Some(v.to_display_string());
                                    }
                                }
                                Some("round") => {
                                    if let Some(r) = self.attack_round_arg(&arg.value)? {
                                        target_round = r;
                                    }
                                }
                                Some("from") => {
                                    target_from = self.attack_party_arg(&arg.value);
                                }
                                None => {
                                    if let Some(p) = self.attack_party_arg(&arg.value) {
                                        target_to.get_or_insert(p);
                                    }
                                }
                                _ => {}
                            }
                        }
                        let Some(to_party) = target_to else {
                            return Err(ControlFlow::Error(format!(
                                "attack `{attack_name}` inject missing target `to = <party>`"
                            )));
                        };
                        let msg = AttackMessage {
                            from: target_from.unwrap_or_else(|| orig.from.clone()),
                            to: to_party,
                            value: injected_val,
                        };
                        if target_round <= self.current_round {
                            deliveries.push(msg);
                        } else {
                            let pending_total: usize = self
                                .pending_attack_deliveries
                                .values()
                                .map(Vec::len)
                                .sum();
                            if pending_total >= 10_000 {
                                return Err(ControlFlow::Error(format!(
                                    "attack `{attack_name}` exceeded pending delivery limit (10000)"
                                )));
                            }
                            self.pending_attack_deliveries
                                .entry(target_round)
                                .or_default()
                                .push(msg);
                        }
                        Ok(())
                    })()
                }
                proofoven_syntax::AttackAction::Stmt(st) => {
                    self.eval_stmt_cf(&st.node).map(|_| ())
                }
            };
            if let Err(e) = res {
                action_err = Some(e);
                break;
            }
        }
        self.pop_scope();
        if let Some(e) = action_err {
            return Err(e);
        }
        for msg in deliveries {
            self.deliver_protocol_message(&msg, "send")?;
        }
        Ok(())
    }

    // -----------------------------------------------------------------------
    // PRO-15: Explicit FIFO channel queues for send / recv
    // -----------------------------------------------------------------------

    fn push_channel_msg(&mut self, from: &str, to: &str, val: Value) {
        let msg_id = self.next_channel_msg_id;
        self.next_channel_msg_id += 1;
        self.channel_queues
            .entry((from.to_string(), to.to_string()))
            .or_default()
            .push_back(val.clone());
        self.channel_queue_ids
            .entry((from.to_string(), to.to_string()))
            .or_default()
            .push_back(msg_id);
        self.named_channel_queues
            .entry(to.to_string())
            .or_default()
            .push_back(val);
        self.named_channel_queue_ids
            .entry(to.to_string())
            .or_default()
            .push_back(msg_id);
    }

    fn pop_channel_pair(&mut self, from: &str, to: &str) -> Option<Value> {
        let key = (from.to_string(), to.to_string());
        let vals = self.channel_queues.get_mut(&key)?;
        let ids = self.channel_queue_ids.get_mut(&key)?;
        while let (Some(v), Some(id)) = (vals.pop_front(), ids.pop_front()) {
            if self.consumed_channel_msgs.insert(id) {
                return Some(v);
            }
        }
        None
    }

    fn pop_named_channel(&mut self, channel: &str) -> Option<Value> {
        let vals = self.named_channel_queues.get_mut(channel)?;
        let ids = self.named_channel_queue_ids.get_mut(channel)?;
        while let (Some(v), Some(id)) = (vals.pop_front(), ids.pop_front()) {
            if self.consumed_channel_msgs.insert(id) {
                return Some(v);
            }
        }
        None
    }

    pub(super) fn try_recv_from_channel_name(&mut self, name: &str) -> Option<Value> {
        if let Some(cur_party) = self.current_party.clone() {
            if let Some(v) = self.pop_channel_pair(name, &cur_party) {
                return Some(v);
            }
        }
        self.pop_named_channel(name)
    }

    pub(super) fn try_recv_from_channel(&mut self, source: &Spanned<Expr>) -> Option<Value> {
        match &source.node {
            Expr::Ident(name) => self.try_recv_from_channel_name(name),
            Expr::Str(name) => self.try_recv_from_channel_name(name),
            Expr::Tuple(elems) if elems.is_empty() => {
                let cur_party = self.current_party.clone()?;
                self.pop_named_channel(&cur_party)
            }
            Expr::Tuple(elems) if elems.len() == 2 => {
                let from = match &elems[0].node {
                    Expr::Ident(s) | Expr::Str(s) => s.as_str(),
                    _ => return None,
                };
                let to = match &elems[1].node {
                    Expr::Ident(s) | Expr::Str(s) => s.as_str(),
                    _ => return None,
                };
                self.pop_channel_pair(from, to)
            }
            _ => None,
        }
    }
}
