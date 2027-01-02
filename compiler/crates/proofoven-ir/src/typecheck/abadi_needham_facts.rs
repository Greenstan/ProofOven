use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::lower::{collect_expr_idents, collect_pattern_idents, expr_contains_verify_call};

use super::abadi_needham_classify::{SchemeKindTable, expr_contains_integrity_call, is_integrity_call};

pub(super) fn is_session_key_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "k_ab"
            | "k_ba"
            | "session_key"
            | "sk_sess"
            | "sess_key"
            | "k_sess"
            | "k_session"
            | "shared_key"
            | "key_ab"
            | "k_share"
    ) || low.starts_with("session_key")
        || low.starts_with("sk_sess")
        || low.starts_with("k_sess")
        || low.ends_with("_session_key")
        || low.ends_with("_sess_key")
}

pub(super) fn is_auth_nonce_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "nonce" | "n_a" | "n_b" | "na" | "nb" | "n_s" | "n_c" | "chal" | "challenge" | "fresh"
    ) || low.starts_with("nonce_")
        || low.starts_with("chal_")
        || low.ends_with("_nonce")
}

fn is_timestamp_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "ts" | "timestamp" | "epoch" | "time" | "t_now" | "t_exp" | "expiry" | "seq" | "seq_no"
    ) || low.starts_with("ts_")
        || low.starts_with("timestamp_")
        || low.starts_with("epoch_")
        || low.ends_with("_ts")
        || low.ends_with("_timestamp")
        || low.ends_with("_epoch")
}

pub(super) fn is_freshness_ident(name: &str, sampled_vars: &BTreeSet<String>) -> bool {
    if is_session_key_ident(name) {
        return false;
    }
    if is_timestamp_ident(name) || is_auth_nonce_ident(name) {
        return true;
    }
    if sampled_vars.contains(name) {
        let low = name.to_lowercase();
        let looks_like_key = low == "k"
            || low == "sk"
            || low.starts_with("k_")
            || low.starts_with("sk_")
            || low.ends_with("_key");
        return !looks_like_key;
    }
    false
}

pub(super) fn is_party_identity_ident(name: &str, parties: &BTreeSet<String>) -> bool {
    if parties.contains(name) {
        return true;
    }
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "alice"
            | "bob"
            | "charlie"
            | "server"
            | "client"
            | "initiator"
            | "responder"
            | "sender"
            | "receiver"
            | "verifier"
            | "prover"
            | "kdc"
            | "ca"
            | "ttp"
            | "id"
            | "identity"
            | "party"
            | "peer"
            | "pid"
            | "sid"
    ) || low.starts_with("id_")
        || low.starts_with("pk_")
        || low.starts_with("vk_")
        || low.starts_with("cert_")
        || low.starts_with("party_")
        || low.starts_with("peer_")
        || low.ends_with("_id")
        || low.ends_with("_pk")
        || low.ends_with("_vk")
        || low.ends_with("_cert")
}

#[derive(Default)]
pub(super) struct AnProtoFacts {
    pub(super) parties: BTreeSet<String>,
    pub(super) round_count: usize,
    pub(super) has_loop_round: bool,
    pub(super) send_count: usize,
    pub(super) sampled_vars: BTreeSet<String>,
    pub(super) var_defs: BTreeMap<String, Vec<Spanned<Expr>>>,
    pub(super) sent_exprs: Vec<Spanned<Expr>>,
    pub(super) has_integrity_protection: bool,
    /// Identifier sets of arguments passed to resolved integrity calls (AEAD/MAC/Sig/KDF/ZKP).
    pub(super) integrity_calls: Vec<BTreeSet<String>>,
    /// Variables assigned from an expression that directly contains an integrity call.
    pub(super) integrity_assigned_vars: BTreeSet<String>,
    pub(super) schemes: SchemeKindTable,
}

impl AnProtoFacts {
    pub(super) fn is_multi_round(&self) -> bool {
        self.round_count >= 2 || self.has_loop_round || self.send_count >= 2
    }

    pub(super) fn collect_proto(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (name, e) in fields {
                        self.var_defs.entry(name.clone()).or_default().push(e.clone());
                        if expr_contains_integrity_call(&e.node, &self.schemes) {
                            self.integrity_assigned_vars.insert(name.clone());
                        }
                        self.scan_expr_for_integrity(&e.node);
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.round_count += 1;
                    self.collect_proto(body);
                }
                ProtoStmt::LoopRound { body, .. } => {
                    self.has_loop_round = true;
                    self.collect_proto(body);
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.parties.insert(party.clone());
                    self.collect_stmts(body);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    self.collect_stmts(body);
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    self.parties.insert(from.clone());
                    self.parties.insert(to.clone());
                    self.send_count += 1;
                    self.sent_exprs.push(msg.clone());
                    self.scan_expr_for_integrity(&msg.node);
                }
                ProtoStmt::Stmt(s) => self.collect_stmt(s),
            }
        }
    }

    fn collect_stmts(&mut self, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            self.collect_stmt(&s.node);
        }
    }

    fn collect_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                if let Pattern::Ident(name) = pattern {
                    if matches!(&value.node, Expr::InlineSample(_)) {
                        self.sampled_vars.insert(name.clone());
                    }
                    self.var_defs.entry(name.clone()).or_default().push(value.clone());
                }
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                if expr_contains_integrity_call(&value.node, &self.schemes) {
                    for name in bound {
                        self.integrity_assigned_vars.insert(name);
                    }
                }
                self.scan_expr_for_integrity(&value.node);
            }
            Stmt::Sample { pattern, dist, .. } => {
                let mut names = Vec::new();
                collect_pattern_idents(pattern, &mut names);
                for n in names {
                    self.sampled_vars.insert(n);
                }
                self.scan_expr_for_integrity(&dist.node);
            }
            Stmt::Send { to: party, msg } | Stmt::Deliver { party, msg } => {
                self.parties.insert(party.clone());
                self.send_count += 1;
                self.sent_exprs.push(msg.clone());
                self.scan_expr_for_integrity(&msg.node);
            }
            Stmt::Verify { cond, .. } => {
                if expr_contains_verify_call(&cond.node)
                    && expr_contains_integrity_call(&cond.node, &self.schemes)
                {
                    self.has_integrity_protection = true;
                }
                self.scan_expr_for_integrity(&cond.node);
            }
            Stmt::Assert { cond, .. } => self.scan_expr_for_integrity(&cond.node),
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.scan_expr_for_integrity(&e.node);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.scan_expr_for_integrity(&e.node);
            }
            Stmt::For { iter, body, .. } => {
                self.scan_expr_for_integrity(&iter.node);
                self.collect_stmts(body);
            }
            Stmt::While { cond, body, .. } => {
                self.scan_expr_for_integrity(&cond.node);
                self.collect_stmts(body);
            }
            Stmt::Loop { body } => self.collect_stmts(body),
            Stmt::If { cond, then_branch, else_branch } => {
                self.scan_expr_for_integrity(&cond.node);
                self.collect_stmts(then_branch);
                if let Some(eb) = else_branch {
                    self.collect_stmts(eb);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.scan_expr_for_integrity(&scrutinee.node);
                for (_, body) in arms {
                    self.collect_stmts(body);
                }
            }
            _ => {}
        }
    }

    pub(super) fn finish_integrity(&mut self, schemes: &SchemeKindTable) {
        // Compute the set of variables whose values can reach a sent message.
        let mut sent_vars = BTreeSet::new();
        for e in &self.sent_exprs {
            collect_expr_idents(&e.node, &mut sent_vars);
        }
        let mut changed = true;
        while changed {
            changed = false;
            let snapshot: Vec<String> = sent_vars.iter().cloned().collect();
            for v in snapshot {
                if let Some(defs) = self.var_defs.get(&v) {
                    for def in defs {
                        let mut ids = BTreeSet::new();
                        collect_expr_idents(&def.node, &mut ids);
                        for id in ids {
                            if sent_vars.insert(id) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        let sent_directly_protected = self
            .sent_exprs
            .iter()
            .any(|e| expr_contains_integrity_call(&e.node, schemes));
        let assigned_protected = self
            .integrity_assigned_vars
            .iter()
            .any(|v| sent_vars.contains(v));
        let companion_protected = self.integrity_calls.iter().any(|arg_ids| {
            arg_ids
                .iter()
                .any(|id| sent_vars.contains(id) || self.integrity_assigned_vars.contains(id))
        });
        self.has_integrity_protection =
            sent_directly_protected || assigned_protected || companion_protected;
    }

    fn scan_expr_for_integrity(&mut self, expr: &Expr) {
        match expr {
            // Bare identifiers/fields are NOT integrity protection; only resolved calls are.
            Expr::Ident(_) => {}
            Expr::Field { base, .. } => {
                self.scan_expr_for_integrity(&base.node);
            }
            Expr::Call { callee, using, args } => {
                if is_integrity_call(&callee.node, &self.schemes) {
                    let mut arg_ids = BTreeSet::new();
                    collect_expr_idents(&callee.node, &mut arg_ids);
                    for (_, e) in using {
                        collect_expr_idents(&e.node, &mut arg_ids);
                    }
                    for a in args {
                        collect_expr_idents(&a.value.node, &mut arg_ids);
                    }
                    self.integrity_calls.push(arg_ids);
                }
                self.scan_expr_for_integrity(&callee.node);
                for (_, e) in using {
                    self.scan_expr_for_integrity(&e.node);
                }
                for a in args {
                    self.scan_expr_for_integrity(&a.value.node);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::InlineSample(expr)
            | Expr::Card(expr)
            | Expr::Prob(expr) => self.scan_expr_for_integrity(&expr.node),
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr_for_integrity(&lhs.node);
                self.scan_expr_for_integrity(&rhs.node);
            }
            Expr::Index { base, index } => {
                self.scan_expr_for_integrity(&base.node);
                self.scan_expr_for_integrity(&index.node);
            }
            Expr::Slice { base, start, end, .. } => {
                self.scan_expr_for_integrity(&base.node);
                if let Some(s) = start {
                    self.scan_expr_for_integrity(&s.node);
                }
                if let Some(e) = end {
                    self.scan_expr_for_integrity(&e.node);
                }
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr_for_integrity(&x.node);
                }
            }
            Expr::Map(xs) => {
                for (k, v) in xs {
                    self.scan_expr_for_integrity(&k.node);
                    self.scan_expr_for_integrity(&v.node);
                }
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.scan_expr_for_integrity(&cond.node);
                self.scan_expr_for_integrity(&then_expr.node);
                self.scan_expr_for_integrity(&else_expr.node);
            }
            Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
                self.scan_expr_for_integrity(&e.node);
            }
            Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
                for s in stmts {
                    self.collect_stmt(&s.node);
                }
            }
            _ => {}
        }
    }
}

