use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::TypedIr;
use proofoven_syntax::{Expr, ProtoStmt, Spanned, Stmt, TopDecl};

use crate::infoflow::{check_infoflow, is_secret_name};

use super::helpers_ast::{
    is_public_coin_challenge,
    collect_direct_wire_idents,
    collect_input_pattern_vars,
    collect_pattern_idents,
    collect_expr_idents,
};

/// Party-ownership and information-flow secret tracking built from `SourceFile` + `TypedIr`.
/// Replaces string blocklists with real AST/IR ownership & `infoflow` analysis.
#[derive(Debug, Default)]
pub(super) struct SecretOwnershipContext {
    /// All protocol/functionality party names declared in the file.
    pub(super) all_parties: BTreeSet<String>,
    /// Variables sent directly in clear over protocol network arrows (`P -> Q: msg` / `send`).
    pub(super) public_transcript_vars: BTreeSet<String>,
    /// Private state, inputs, and sampled coins owned by each party.
    party_secrets: BTreeMap<String, BTreeSet<String>>,
    /// Protocol-level `state:` variables and secret parameters.
    protocol_state_secrets: BTreeSet<String>,
    /// Functionality-level `state:` variables (ideal internal state).
    functionality_state_secrets: BTreeSet<String>,
    /// Explicit `zk_tx` `private:` parameters and private witnesses from `TypedIr`.
    private_secrets: BTreeSet<String>,
    /// Non-declassified secret variables reported by `infoflow::check_infoflow`.
    infoflow_secrets: BTreeSet<String>,
    /// Variables whose cardinality `|v|` is explicitly and unconditionally leaked at top level
    /// of an `OnHandler` in the named functionality (`func_name -> {var}`).
    leaked_card_vars_by_func: BTreeMap<String, BTreeSet<String>>,
}

impl SecretOwnershipContext {
    pub(super) fn is_card_leaked_for(&self, func_name: Option<&str>, var: &str) -> bool {
        func_name
            .and_then(|f| self.leaked_card_vars_by_func.get(f))
            .is_some_and(|set| set.contains(var))
    }

    pub(super) fn build(ir: &TypedIr, all_decls: &[&Spanned<TopDecl>]) -> Self {
        let mut ctx = Self::default();

        // 1. Seed from `infoflow::check_infoflow` (real dataflow taint pass).
        let infoflow_rep = check_infoflow(&ir.ast, ir);
        let declassified: BTreeSet<String> = infoflow_rep.declassified_vars.into_iter().collect();
        for sv in infoflow_rep.secret_vars {
            if !declassified.contains(&sv) {
                ctx.infoflow_secrets.insert(sv);
            }
        }

        // 2. Seed from `TypedIr` ZkTx private witnesses.
        for zk in &ir.zktx_items {
            for wit in &zk.private_witnesses {
                ctx.private_secrets.insert(wit.clone());
            }
        }

        // 3. First pass: collect all parties and public wire transcript messages from protocols.
        for decl in all_decls {
            match &decl.node {
                TopDecl::Functionality {
                    name,
                    parties,
                    state,
                    body,
                    ..
                } => {
                    for p in parties {
                        ctx.all_parties.insert(p.clone());
                    }
                    for (k, _) in state {
                        ctx.functionality_state_secrets.insert(k.clone());
                    }
                    ctx.collect_functionality_inputs(name, body);
                }
                TopDecl::Protocol { params, body, .. } => {
                    for p in params {
                        if is_secret_name(&p.name) {
                            ctx.protocol_state_secrets.insert(p.name.clone());
                        }
                    }
                    ctx.collect_protocol_wires_and_parties(body);
                }
                TopDecl::ZkTx { private_params, .. } => {
                    for p in private_params {
                        ctx.private_secrets.insert(p.name.clone());
                    }
                }
                _ => {}
            }
        }

        // 4. Second pass: collect per-party private state, sampled coins, and assignments
        //    (excluding public wire transcript variables).
        for decl in all_decls {
            if let TopDecl::Protocol { body, .. } = &decl.node {
                ctx.collect_protocol_secrets(body);
            }
        }

        // Remove any variable explicitly sent directly on the wire from state/infoflow secrets.
        for pub_v in &ctx.public_transcript_vars {
            ctx.protocol_state_secrets.remove(pub_v);
            ctx.infoflow_secrets.remove(pub_v);
            for vars in ctx.party_secrets.values_mut() {
                vars.remove(pub_v);
            }
        }

        ctx
    }

    /// Only allow direct unconditional `|v|` (unwrapping only `Tuple` and named `CallArg`).
    /// Never recurse into `Binary`, `Unary`, `Call`, `Prob`, `IfExpr`, `InlineSample`, `List`, or `Set`.
    fn collect_direct_leaked_card_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
        match expr {
            Expr::Card(inner) => {
                if let Expr::Ident(v) = &inner.node {
                    out.insert(v.clone());
                }
            }
            Expr::Tuple(xs) => {
                for x in xs {
                    Self::collect_direct_leaked_card_vars_expr(&x.node, out);
                }
            }
            _ => {}
        }
    }

    /// Only inspect top-level unconditional `Stmt::Leak` statements; do not descend into
    /// `If` / `For` / `While` / `Loop` / `Match` branches.
    fn collect_unconditional_leaked_card_vars_stmts(
        stmts: &[Spanned<Stmt>],
        out: &mut BTreeSet<String>,
    ) {
        for st in stmts {
            if let Stmt::Leak(args) = &st.node {
                for a in args {
                    Self::collect_direct_leaked_card_vars_expr(&a.value.node, out);
                }
            }
        }
    }

    fn collect_functionality_inputs(&mut self, func_name: &str, body: &[Spanned<ProtoStmt>]) {
        for ps in body {
            match &ps.node {
                ProtoStmt::OnHandler {
                    trigger,
                    args,
                    guard,
                    body: handler_body,
                    ..
                } => {
                    if trigger == "input" && args.len() >= 2 {
                        if let Expr::Ident(party) = &args[0].node {
                            self.all_parties.insert(party.clone());
                            let mut input_vars = Vec::new();
                            collect_input_pattern_vars(&args[1].node, &mut input_vars);
                            let entry = self.party_secrets.entry(party.clone()).or_default();
                            for v in input_vars {
                                entry.insert(v);
                            }
                        }
                    }
                    let guard_is_false = guard
                        .as_ref()
                        .is_some_and(|g| matches!(g.node, Expr::Bool(false)));
                    if !guard_is_false {
                        let entry = self
                            .leaked_card_vars_by_func
                            .entry(func_name.to_string())
                            .or_default();
                        Self::collect_unconditional_leaked_card_vars_stmts(handler_body, entry);
                    }
                }
                ProtoStmt::ManualRound { body: sub, .. }
                | ProtoStmt::LoopRound { body: sub, .. }
                | ProtoStmt::Phase { body: sub, .. } => {
                    self.collect_functionality_inputs(func_name, sub);
                }
                ProtoStmt::Stmt(st) => {
                    let entry = self
                        .leaked_card_vars_by_func
                        .entry(func_name.to_string())
                        .or_default();
                    Self::collect_unconditional_leaked_card_vars_stmts(
                        std::slice::from_ref(&Spanned::new(st.clone(), ps.span)),
                        entry,
                    );
                }
                _ => {}
            }
        }
    }

    fn collect_protocol_wires_and_parties(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.collect_protocol_wires_and_parties(body);
                }
                ProtoStmt::LoopRound { var, body, .. } => {
                    self.public_transcript_vars.insert(var.clone());
                    self.collect_protocol_wires_and_parties(body);
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.all_parties.insert(party.clone());
                    self.collect_sent_vars_from_stmts(body);
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    self.all_parties.insert(from.clone());
                    self.all_parties.insert(to.clone());
                    collect_direct_wire_idents(&msg.node, &mut self.public_transcript_vars);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    self.collect_sent_vars_from_stmts(body);
                }
                ProtoStmt::Stmt(s) => {
                    self.collect_sent_vars_from_stmt(s);
                }
                ProtoStmt::State(_) => {}
            }
        }
    }

    fn collect_sent_vars_from_stmts(&mut self, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            self.collect_sent_vars_from_stmt(&s.node);
        }
    }

    fn collect_sent_vars_from_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Send { msg, .. } => {
                collect_direct_wire_idents(&msg.node, &mut self.public_transcript_vars);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.collect_sent_vars_from_stmts(then_branch);
                if let Some(eb) = else_branch {
                    self.collect_sent_vars_from_stmts(eb);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                self.collect_sent_vars_from_stmts(body);
            }
            Stmt::Match { arms, .. } => {
                for (_, arm_body) in arms {
                    self.collect_sent_vars_from_stmts(arm_body);
                }
            }
            _ => {}
        }
    }

    fn collect_protocol_secrets(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (k, _) in entries {
                        self.protocol_state_secrets.insert(k.clone());
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.collect_protocol_secrets(body);
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.collect_party_stmt_secrets(party, body);
                }
                ProtoStmt::OnHandler { .. }
                | ProtoStmt::SendArrow { .. }
                | ProtoStmt::Stmt(_) => {}
            }
        }
    }

    fn collect_party_stmt_secrets(&mut self, party: &str, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            match &s.node {
                Stmt::Sample { pattern, .. } => {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    let entry = self.party_secrets.entry(party.to_string()).or_default();
                    for var in bound {
                        if !is_public_coin_challenge(party, &var)
                            && !self.public_transcript_vars.contains(&var)
                        {
                            entry.insert(var);
                        }
                    }
                }
                Stmt::Assign { pattern, value, .. } => {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    let entry = self.party_secrets.entry(party.to_string()).or_default();
                    for var in bound {
                        if !self.public_transcript_vars.contains(&var) {
                            entry.insert(var);
                        }
                    }
                    // Also record any secret-named identifiers referenced inside this party's block
                    // (e.g. `sk_s` in `S:` or `sk_l` in `L:`).
                    let mut referenced = BTreeSet::new();
                    collect_expr_idents(&value.node, &mut referenced);
                    for id in referenced {
                        if is_secret_name(&id) && !self.public_transcript_vars.contains(&id) {
                            entry.insert(id);
                        }
                    }
                }
                Stmt::Output(expr) | Stmt::Expr(expr) | Stmt::Return(Some(expr)) => {
                    let mut referenced = BTreeSet::new();
                    collect_expr_idents(&expr.node, &mut referenced);
                    let entry = self.party_secrets.entry(party.to_string()).or_default();
                    for id in referenced {
                        if is_secret_name(&id) && !self.public_transcript_vars.contains(&id) {
                            entry.insert(id);
                        }
                    }
                }
                Stmt::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.collect_party_stmt_secrets(party, then_branch);
                    if let Some(eb) = else_branch {
                        self.collect_party_stmt_secrets(party, eb);
                    }
                }
                Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                    self.collect_party_stmt_secrets(party, body);
                }
                Stmt::Match { arms, .. } => {
                    for (_, arm_body) in arms {
                        self.collect_party_stmt_secrets(party, arm_body);
                    }
                }
                _ => {}
            }
        }
    }

    /// Compute the set of secret variables belonging to honest parties (not in `corrupted_parties`),
    /// plus protocol/functionality private state and non-declassified infoflow secrets.
    pub(super) fn honest_secrets_for(&self, corrupted_parties: &BTreeSet<String>) -> BTreeSet<String> {
        let mut honest = BTreeSet::new();
        for (party, vars) in &self.party_secrets {
            if !corrupted_parties.contains(party) {
                honest.extend(vars.iter().cloned());
            }
        }

        let mut corrupted_only = BTreeSet::new();
        for cp in corrupted_parties {
            if let Some(vars) = self.party_secrets.get(cp) {
                for v in vars {
                    if !honest.contains(v) {
                        corrupted_only.insert(v.clone());
                    }
                }
            }
        }

        honest.extend(self.protocol_state_secrets.iter().cloned());
        honest.extend(self.functionality_state_secrets.iter().cloned());
        honest.extend(self.private_secrets.iter().cloned());
        for iv in &self.infoflow_secrets {
            if !corrupted_only.contains(iv) {
                honest.insert(iv.clone());
            }
        }
        for pub_v in &self.public_transcript_vars {
            honest.remove(pub_v);
        }
        honest
    }

    pub(super) fn honest_parties_for(&self, corrupted_parties: &BTreeSet<String>) -> BTreeSet<String> {
        self.all_parties
            .iter()
            .filter(|p| !corrupted_parties.contains(*p))
            .cloned()
            .collect()
    }

    pub(super) fn is_corrupted_owned(&self, ident: &str, corrupted_parties: &BTreeSet<String>) -> bool {
        let in_corrupted = corrupted_parties.iter().any(|cp| {
            self.party_secrets
                .get(cp)
                .is_some_and(|vars| vars.contains(ident))
        });
        let in_honest = self.party_secrets.iter().any(|(p, vars)| {
            !corrupted_parties.contains(p) && vars.contains(ident)
        });
        in_corrupted && !in_honest
    }
}

