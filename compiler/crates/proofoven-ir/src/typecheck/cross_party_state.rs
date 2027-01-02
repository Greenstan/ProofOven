use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_pattern_idents, format_expr};

use super::cross_party_walk::{check_cross_party_proto_stmts, check_cross_party_stmts, collect_proto_state_fields};

pub(super) struct CrossPartyState {
    pub(super) protocol_name: String,
    pub(super) global_names: BTreeSet<String>,
    pub(super) shared_vars: BTreeSet<String>,
    /// Variables visible to each party (bound locally by that party or received over a wire).
    pub(super) party_visible: BTreeMap<String, BTreeSet<String>>,
    /// Canonical wire expressions received by each party (e.g. `g ^ a` from `L -> S: g^a`),
    /// allowing the receiver to reference the exact transmitted expression without exposing `a`.
    pub(super) party_visible_exprs: BTreeMap<String, BTreeSet<String>>,
    /// Variables bound inside a party block (maps var -> (owner_party, def_span)).
    pub(super) party_private_defs: BTreeMap<String, (String, Span)>,
    /// Tuple arity of variables bound within each party (`None` when unknown / non-literal).
    pub(super) party_tuple_arities: BTreeMap<(String, String), Option<usize>>,
    /// FIFO wire tuple-arity queue on a directed edge `(from, to)`.
    pub(super) wire_queues: BTreeMap<(String, String), VecDeque<(Option<usize>, Span)>>,
    /// FIFO wire tuple-arity queue for messages sent to receiver `to` from any sender.
    pub(super) wire_queues_to: BTreeMap<String, VecDeque<(String, Option<usize>, Span)>>,
    /// Deduplicate cross-party read diagnostics per (reader_party, var).
    pub(super) reported_reads: BTreeSet<(String, String)>,
}

impl CrossPartyState {
    pub(super) fn push_wire_msg(&mut self, from: &str, to: &str, arity: Option<usize>, span: Span) {
        self.wire_queues
            .entry((from.to_string(), to.to_string()))
            .or_default()
            .push_back((arity, span));
        self.wire_queues_to
            .entry(to.to_string())
            .or_default()
            .push_back((from.to_string(), arity, span));
    }

    pub(super) fn pop_wire_msg(
        &mut self,
        receiver: &str,
        sender: Option<&str>,
    ) -> Option<(String, Option<usize>, Span)> {
        if let Some(src) = sender {
            if let Some(q) = self.wire_queues.get_mut(&(src.to_string(), receiver.to_string())) {
                if let Some((arity, sp)) = q.pop_front() {
                    if let Some(to_q) = self.wire_queues_to.get_mut(receiver) {
                        if let Some(pos) = to_q.iter().position(|(s, _, _)| s == src) {
                            to_q.remove(pos);
                        }
                    }
                    return Some((src.to_string(), arity, sp));
                }
            }
            return None;
        }
        let (from_party, arity, sp) = self.wire_queues_to.get_mut(receiver)?.pop_front()?;
        if let Some(q) = self.wire_queues.get_mut(&(from_party.clone(), receiver.to_string())) {
            q.pop_front();
        }
        Some((from_party, arity, sp))
    }
}

pub(super) fn collect_transmitted_expr_forms(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_transmitted_expr_forms(&x.node, out);
            }
        }
        Expr::Ident(_) => {}
        other => {
            out.insert(format_expr(other));
        }
    }
}

pub(super) fn check_party_expr_reads(
    party: &str,
    expr: &Expr,
    span: Span,
    state: &mut CrossPartyState,
    lexical_shadow: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // If this entire sub-expression was transmitted verbatim to `party` (e.g. `L -> S: g^a`),
    // allow referencing that wire value without exposing its internal secret components.
    if !matches!(expr, Expr::Ident(_)) {
        if let Some(exprs) = state.party_visible_exprs.get(party) {
            if !exprs.is_empty() && exprs.contains(&format_expr(expr)) {
                return;
            }
        }
    }
    match expr {
        Expr::Ident(name) => {
            state.check_party_read(party, name, span, lexical_shadow, diags);
        }
        Expr::Call { callee, using, args } => {
            check_party_expr_reads(party, &callee.node, callee.span, state, lexical_shadow, diags);
            for (_, e) in using {
                check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
            }
            for a in args {
                check_party_expr_reads(party, &a.value.node, a.value.span, state, lexical_shadow, diags);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_party_expr_reads(party, &lhs.node, lhs.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &rhs.node, rhs.span, state, lexical_shadow, diags);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_party_expr_reads(party, &inner.node, inner.span, state, lexical_shadow, diags);
        }
        Expr::Field { base, .. } => {
            check_party_expr_reads(party, &base.node, base.span, state, lexical_shadow, diags);
        }
        Expr::Index { base, index } => {
            check_party_expr_reads(party, &base.node, base.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &index.node, index.span, state, lexical_shadow, diags);
        }
        Expr::Slice { base, start, end, .. } => {
            check_party_expr_reads(party, &base.node, base.span, state, lexical_shadow, diags);
            if let Some(s) = start {
                check_party_expr_reads(party, &s.node, s.span, state, lexical_shadow, diags);
            }
            if let Some(e) = end {
                check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_party_expr_reads(party, &x.node, x.span, state, lexical_shadow, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                check_party_expr_reads(party, &k.node, k.span, state, lexical_shadow, diags);
                check_party_expr_reads(party, &v.node, v.span, state, lexical_shadow, diags);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &then_expr.node, then_expr.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &else_expr.node, else_expr.span, state, lexical_shadow, diags);
        }
        Expr::Range { start, end, .. } => {
            check_party_expr_reads(party, &start.node, start.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &end.node, end.span, state, lexical_shadow, diags);
        }
        Expr::ListComp { elem, var, iter, filter }
        | Expr::SetComp { elem, var, iter, filter } => {
            check_party_expr_reads(party, &iter.node, iter.span, state, lexical_shadow, diags);
            let mut inner_shadow = lexical_shadow.clone();
            let mut bound = Vec::new();
            collect_pattern_idents(var, &mut bound);
            inner_shadow.extend(bound);
            check_party_expr_reads(party, &elem.node, elem.span, state, &inner_shadow, diags);
            if let Some(f) = filter {
                check_party_expr_reads(party, &f.node, f.span, state, &inner_shadow, diags);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner_shadow = lexical_shadow.clone();
            for p in params {
                inner_shadow.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_party_expr_reads(party, &e.node, e.span, state, &inner_shadow, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_cross_party_stmts(party, stmts, state, &mut inner_shadow, diags);
                }
            }
        }
        Expr::Realizes { proto, func } => {
            check_party_expr_reads(party, &proto.node, proto.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &func.node, func.span, state, lexical_shadow, diags);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            check_party_expr_reads(party, &construction.node, construction.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &ideal.node, ideal.span, state, lexical_shadow, diags);
            if let Some(sim) = simulator {
                check_party_expr_reads(party, &sim.node, sim.span, state, lexical_shadow, diags);
            }
        }
        Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Str(_) | Expr::Bits { .. } | Expr::HexBytes(_) => {}
    }
}

impl CrossPartyState {
    pub(super) fn record_party_def(&mut self, party: &str, var: String, span: Span) {
        self.party_visible
            .entry(party.to_string())
            .or_default()
            .insert(var.clone());
        if !self.shared_vars.contains(&var) {
            self.party_private_defs
                .entry(var)
                .or_insert_with(|| (party.to_string(), span));
        }
    }

    fn check_party_read(
        &mut self,
        party: &str,
        var: &str,
        span: Span,
        lexical_shadow: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        if lexical_shadow.contains(var) {
            return;
        }
        if self
            .party_visible
            .get(party)
            .is_some_and(|set| set.contains(var))
        {
            return;
        }
        if let Some((owner, _)) = self.party_private_defs.get(var) {
            if owner != party
                && self
                    .reported_reads
                    .insert((party.to_string(), var.to_string()))
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_CROSS_PARTY_READ",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "protocol '{}': party '{}' reads variable '{}' which is private to party '{}' and was never transmitted to '{}'",
                            self.protocol_name, party, var, owner, party
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Transmit '{var}' explicitly with `{owner} -> {party}: {var}` (or move shared setup such as pre-shared keys out of `{owner}:` into protocol-level setup/state)."
                    )),
                );
            }
            return;
        }
        if self.global_names.contains(var) || self.shared_vars.contains(var) {
            return;
        }
    }
}

pub(super) fn collect_transmitted_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_transmitted_idents(&x.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_transmitted_idents(&k.node, out);
                collect_transmitted_idents(&v.node, out);
            }
        }
        // Container projections (`pair.0`, `s.pub_field`, `arr[0]`, `arr[0..2]`) expose
        // only the exact projected path recorded in `party_visible_exprs`, never the
        // whole root container. Calls (`Wrap(sk)`, `HKDF(sk, salt)`, `H(sk)`, ...)
        // never expose argument identifiers regardless of callee name or casing.
        Expr::Field { .. }
        | Expr::Index { .. }
        | Expr::Slice { .. }
        | Expr::Call { .. } => {}
        _ => {}
    }
}

pub(super) fn expr_wire_arity(
    expr: &Expr,
    sender: &str,
    tuple_arities: &BTreeMap<(String, String), Option<usize>>,
) -> Option<usize> {
    match expr {
        Expr::Tuple(xs) => Some(xs.len()),
        Expr::Ident(id) => tuple_arities
            .get(&(sender.to_string(), id.clone()))
            .copied()
            .flatten(),
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::List(_)
        | Expr::Set(_)
        | Expr::Map(_)
        | Expr::Range { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. } => Some(1),
        _ => None,
    }
}

pub(super) fn check_cross_party_and_wire_arity(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut global_names: BTreeSet<String> = BTreeSet::new();
    for decl in decls {
        match &decl.node {
            TopDecl::Const { name, .. }
            | TopDecl::Fn { name, .. }
            | TopDecl::Algebra { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Scheme { name, .. }
            | TopDecl::Assumption { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. }
            | TopDecl::Reduction { name, .. } => {
                global_names.insert(name.clone());
            }
            TopDecl::Module { name, params, .. } => {
                global_names.insert(name.clone());
                for p in params {
                    global_names.insert(p.name.clone());
                }
            }
            TopDecl::Import(items) => {
                for it in items {
                    if let Some(alias) = &it.alias {
                        global_names.insert(alias.clone());
                    } else if !it.group.is_empty() {
                        for g in &it.group {
                            global_names.insert(g.clone());
                        }
                    } else if let Some(last) = it.path.last() {
                        global_names.insert(last.clone());
                    }
                }
            }
            TopDecl::Stmt(Stmt::Assign { pattern, .. } | Stmt::Sample { pattern, .. }) => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                global_names.extend(bound);
            }
            _ => {}
        }
    }

    for decl in decls {
        let TopDecl::Protocol { name, params, parties, body, .. } = &decl.node else {
            continue;
        };
        let mut shared_vars: BTreeSet<String> = BTreeSet::new();
        for p in params {
            shared_vars.insert(p.name.clone());
        }
        for p in parties {
            shared_vars.insert(p.clone());
        }
        // Pre-collect protocol-level `state:` fields so they are visible across all rounds.
        collect_proto_state_fields(body, &mut shared_vars);

        let mut state = CrossPartyState {
            protocol_name: name.clone(),
            global_names: global_names.clone(),
            shared_vars,
            party_visible: BTreeMap::new(),
            party_visible_exprs: BTreeMap::new(),
            party_private_defs: BTreeMap::new(),
            party_tuple_arities: BTreeMap::new(),
            wire_queues: BTreeMap::new(),
            wire_queues_to: BTreeMap::new(),
            reported_reads: BTreeSet::new(),
        };

        check_cross_party_proto_stmts(body, &mut state, diags);
    }
}

