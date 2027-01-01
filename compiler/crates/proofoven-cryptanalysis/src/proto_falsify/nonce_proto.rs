use crate::witness::{AccessModel, AttackGoal};
use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{BinOp, Expr, InputBind, InputBindKind, ProtoStmt, Span, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_helpers::{
    collect_expr_idents,
    collect_pattern_idents,
    format_expr_compact,
    make_heuristic_witness,
};
use super::driver::ProtoFalsifyResult;
use super::nonce_algebra::{expr_contains_product_of_two_vars, expr_has_additive_term};
use super::nonce_slots::{proto_loop_var_only_in_reusable_key_slots, record_any_sampled_value};
use super::replay::collect_proto_idents_and_samples;

pub(super) fn detect_nonce_reuse_in_scenario(
    scenario_name: &str,
    inputs: &[Spanned<InputBind>],
    fallback_span: Span,
    out: &mut ProtoFalsifyResult,
) {
    let mut seen: BTreeMap<(String, String, String), Span> = BTreeMap::new();
    for inp in inputs {
        if let InputBindKind::Coins { label, value, .. } = &inp.node.kind {
            let target_str = inp.node.target.join(".");
            let val_str = format_expr_compact(&value.node);
            let key = (target_str.clone(), label.clone(), val_str.clone());
            if let Some(prev_span) = seen.get(&key) {
                let summary = format!(
                    "Pinned duplicate coins `{target_str}.coins(\"{label}\") = {val_str}` across rounds in scenario `{scenario_name}` (previous at line {}).",
                    prev_span.line
                );
                let trace = vec![
                    format!("Duplicate `coins(\"{label}\")` with identical value {val_str}"),
                    format!("First occurrence line {}, duplicate line {}", prev_span.line, inp.span.line),
                ];
                out.witnesses.push(make_heuristic_witness(
                    "NONCE-REUSE",
                    "NonceReuse",
                    scenario_name,
                    if inp.span.line > 0 { inp.span } else { fallback_span },
                    summary,
                    trace,
                    AttackGoal::KeyRecovery,
                    AccessModel::PassiveTranscript,
                    vec!["Use distinct coins/nonces for each round or derive them per-session.".to_string()],
                ));
            } else {
                seen.insert(key, inp.span);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NonceUseKind {
    Commitment,
    AdditiveResponse,
}

#[derive(Clone)]
struct VarNonceEvent {
    party: Option<String>,
    var: String,
    round: Option<u64>,
    span: Span,
    kind: NonceUseKind,
}

fn record_nonce_events_stmt(
    stmt: &Stmt,
    span: Span,
    party: Option<&str>,
    round: Option<u64>,
    sampled: &mut BTreeMap<String, Option<u64>>,
    out: &mut Vec<VarNonceEvent>,
) {
    match stmt {
        Stmt::Sample { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                sampled.insert(n, round);
            }
        }
        Stmt::Assign { pattern, value, .. } => {
            if matches!(value.node, Expr::InlineSample(_)) {
                let mut names = Vec::new();
                collect_pattern_idents(pattern, &mut names);
                for n in names {
                    sampled.insert(n, round);
                }
            }
            let mut lhs_names = Vec::new();
            collect_pattern_idents(pattern, &mut lhs_names);
            let mut rhs_idents = BTreeSet::new();
            collect_expr_idents(&value.node, &mut rhs_idents);
            for var in rhs_idents {
                if lhs_names.iter().any(|l| l == &var) {
                    continue;
                }
                let Some(def_round) = sampled.get(&var).copied() else {
                    continue;
                };
                // Only cross-round reuse (manual rounds) or reuse within explicit
                // repeated rounds is meaningful here; a freshly sampled value in
                // the same round used once is legitimate.
                let kind = if matches!(
                    &value.node,
                    Expr::Binary { op: BinOp::Pow, rhs, .. }
                        if matches!(&rhs.node, Expr::Ident(s) if s == &var)
                ) {
                    Some(NonceUseKind::Commitment)
                } else if expr_has_additive_term(&value.node, &var)
                    && expr_contains_product_of_two_vars(&value.node)
                {
                    Some(NonceUseKind::AdditiveResponse)
                } else {
                    None
                };
                if let Some(kind) = kind {
                    let _ = def_round;
                    out.push(VarNonceEvent {
                        party: party.map(str::to_string),
                        var,
                        round,
                        span,
                        kind,
                    });
                }
            }
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                record_nonce_events_stmt(&s.node, s.span, party, round, sampled, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    record_nonce_events_stmt(&s.node, s.span, party, round, sampled, out);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                record_nonce_events_stmt(&s.node, s.span, party, round, sampled, out);
            }
        }
        _ => {}
    }
}

fn collect_var_events(
    body: &[Spanned<ProtoStmt>],
    current_party: Option<&str>,
    current_round: Option<u64>,
    sampled_by_party: &mut BTreeMap<Option<String>, BTreeMap<String, Option<u64>>>,
    out: &mut Vec<VarNonceEvent>,
) {
    for item in body {
        match &item.node {
            ProtoStmt::ManualRound { round_num, body } => {
                collect_var_events(body, current_party, Some(*round_num), sampled_by_party, out);
            }
            ProtoStmt::LoopRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                collect_var_events(body, current_party, current_round, sampled_by_party, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                let sampled = sampled_by_party
                    .entry(Some(party.clone()))
                    .or_default();
                for s in body {
                    record_nonce_events_stmt(
                        &s.node,
                        s.span,
                        Some(party.as_str()),
                        current_round,
                        sampled,
                        out,
                    );
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                let sampled = sampled_by_party
                    .entry(current_party.map(str::to_string))
                    .or_default();
                for s in body {
                    record_nonce_events_stmt(
                        &s.node,
                        s.span,
                        current_party,
                        current_round,
                        sampled,
                        out,
                    );
                }
            }
            ProtoStmt::Stmt(s) => {
                let sampled = sampled_by_party
                    .entry(current_party.map(str::to_string))
                    .or_default();
                record_nonce_events_stmt(s, item.span, current_party, current_round, sampled, out);
            }
            _ => {}
        }
    }
}

pub(super) fn detect_nonce_reuse_in_proto(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    fallback_span: Span,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    out: &mut ProtoFalsifyResult,
) {
    let mut var_events: Vec<VarNonceEvent> = Vec::new();
    let mut sampled_by_party: BTreeMap<Option<String>, BTreeMap<String, Option<u64>>> =
        BTreeMap::new();
    collect_var_events(body, None, None, &mut sampled_by_party, &mut var_events);

    // Protocol-level sampled values used inside loop rounds (hoisted).
    let mut outer_samples: BTreeMap<String, Span> = BTreeMap::new();
    collect_top_level_samples(body, &mut outer_samples);
    for item in body {
        if let ProtoStmt::LoopRound { body: lb, .. } = &item.node {
            let mut used = BTreeSet::new();
            let mut resampled_names = BTreeSet::new();
            collect_proto_idents_and_samples(lb, &mut used, &mut resampled_names);
            for (n, sp) in &outer_samples {
                if used.contains(n) && !resampled_names.contains(n) {
                    if proto_loop_var_only_in_reusable_key_slots(n, lb, key_param_slots, schemes) {
                        continue;
                    }
                    let summary = format!(
                        "Sampled value `{n}` in protocol `{proto_name}` is defined outside the round loop (line {}) and reused across iterations.",
                        sp.line
                    );
                    out.witnesses.push(make_heuristic_witness(
                        "NONCE-REUSE",
                        "NonceReuse",
                        proto_name,
                        if item.span.line > 0 { item.span } else { fallback_span },
                        summary,
                        vec![format!("`{n}` sampled outside LoopRound and referenced inside without resampling")],
                        AttackGoal::KeyRecovery,
                        AccessModel::PassiveTranscript,
                        vec!["Sample fresh randomness inside each loop iteration.".to_string()],
                    ));
                }
            }
        }
    }

    let mut by_var: BTreeMap<(Option<String>, String), Vec<VarNonceEvent>> = BTreeMap::new();
    for ev in var_events {
        by_var
            .entry((ev.party.clone(), ev.var.clone()))
            .or_default()
            .push(ev);
    }
    for ((party, var), evs) in by_var {
        let distinct_commit: BTreeSet<usize> = evs
            .iter()
            .filter(|e| e.kind == NonceUseKind::Commitment)
            .map(|e| e.span.line)
            .collect();
        let distinct_resp: BTreeSet<usize> = evs
            .iter()
            .filter(|e| e.kind == NonceUseKind::AdditiveResponse)
            .map(|e| e.span.line)
            .collect();
        let reused = distinct_commit.len() >= 2 || distinct_resp.len() >= 2;
        if !reused {
            continue;
        }
        let rounds: Vec<String> = evs
            .iter()
            .filter_map(|e| e.round.map(|r| format!("round {r}")))
            .collect();
        let party_note = party
            .as_deref()
            .map(|p| format!(" (party `{p}`)"))
            .unwrap_or_default();
        let summary = format!(
            "Sampled value `{var}`{party_note} in protocol `{proto_name}` is reused across multiple operations/rounds ({} commitment use(s), {} response use(s)).",
            distinct_commit.len(),
            distinct_resp.len()
        );
        let trace = vec![format!(
            "Structural cross-round dataflow: `{var}` used at lines {:?} across {:?}",
            evs.iter().map(|e| e.span.line).collect::<Vec<_>>(),
            rounds
        )];
        out.witnesses.push(make_heuristic_witness(
            "NONCE-REUSE",
            "NonceReuse",
            proto_name,
            evs[1].span,
            summary,
            trace,
            AttackGoal::KeyRecovery,
            AccessModel::PassiveTranscript,
            vec!["Sample fresh ephemeral randomness inside each signing/commitment round.".to_string()],
        ));
    }
}

fn collect_top_level_samples(body: &[Spanned<ProtoStmt>], out: &mut BTreeMap<String, Span>) {
    for item in body {
        match &item.node {
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    record_any_sampled_value(&s.node, s.span, out);
                }
            }
            ProtoStmt::Stmt(s) => record_any_sampled_value(s, item.span, out),
            ProtoStmt::State(_)
            | ProtoStmt::ManualRound { .. }
            | ProtoStmt::LoopRound { .. }
            | ProtoStmt::Phase { .. }
            | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

