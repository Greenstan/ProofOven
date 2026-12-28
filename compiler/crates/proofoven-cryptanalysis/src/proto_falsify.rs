use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, ProtoItem, TypedIr};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::classical::{
    break_caesar_oracle, break_vigenere_ciphertext, distinguish_ecb_mode, distinguish_feistel_cpa,
    eval_feistel, vigenere_encrypt,
};
use crate::witness::{make_witness_diagnostic, AttackWitness};

/// Output of protocol, ZKP, nonce, and weak-primitive falsification over `TypedIr`.
#[derive(Debug, Default)]
pub struct ProtoFalsifyResult {
    pub witnesses: Vec<AttackWitness>,
    pub extra_diagnostics: Vec<DiagnosticEnvelope>,
}

/// Run all L1 protocol, ZKP, Fiat-Shamir, nonce-reuse, and classical-cipher detectors.
pub fn falsify_protocols(ir: &TypedIr) -> ProtoFalsifyResult {
    let mut out = ProtoFalsifyResult::default();
    let proto_map: BTreeMap<&str, &ProtoItem> = ir
        .proto_items
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    let decls = collect_top_decls(&ir.ast.items);
    for decl in decls {
        match &decl.node {
            TopDecl::Protocol { name, params, requires, body, .. } => {
                let proto_item = proto_map.get(name.as_str()).copied();
                detect_replay(name, requires, body, proto_item, decl.span, &mut out.witnesses);
                detect_missing_zkp_vfy(name, body, decl.span, &mut out.witnesses);
                detect_frozen_heart_in_proto(name, params, body, decl.span, &mut out.witnesses);
                detect_nonce_reuse_in_proto(name, body, decl.span, &mut out);
                detect_weak_cipher_in_name_or_body(name, &[], &[], decl.span, &mut out.witnesses);
            }
            TopDecl::Scenario { name, inputs, .. } => {
                detect_nonce_reuse_in_scenario(name, inputs, decl.span, &mut out);
            }
            TopDecl::Fn { name, params, body, .. } => {
                detect_frozen_heart_in_stmts(name, params, body, decl.span, &mut out.witnesses);
                detect_nonce_reuse_in_fn(name, body, decl.span, &mut out);
                detect_weak_cipher_in_name_or_body(name, params, body, decl.span, &mut out.witnesses);
            }
            TopDecl::Scheme { name, params, .. } => {
                detect_weak_cipher_in_name_or_body(name, params, &[], decl.span, &mut out.witnesses);
            }
            _ => {}
        }
    }

    out
}

fn collect_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                out.extend(collect_top_decls(body));
            }
            TopDecl::Assumption { games, .. } => {
                out.extend(collect_top_decls(games));
            }
            _ => {}
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 1. Multi-Round Replay Detector (E_PROTO_REPLAY_FOUND)
// ---------------------------------------------------------------------------

fn detect_replay(
    name: &str,
    requires: &[Spanned<Expr>],
    body: &[Spanned<ProtoStmt>],
    proto_item: Option<&ProtoItem>,
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut manual_rounds = 0usize;
    let mut has_loop_round = false;
    let mut has_send_arrow = false;
    let mut has_replay_guard = proto_item.is_some_and(|p| p.has_replay_guard);
    let mut first_sender = None;
    let mut first_receiver = None;

    scan_replay_shape(
        body,
        &mut manual_rounds,
        &mut has_loop_round,
        &mut has_send_arrow,
        &mut has_replay_guard,
        &mut first_sender,
        &mut first_receiver,
    );

    if !has_replay_guard {
        for req in requires {
            let txt = format_expr_compact(&req.node).to_lowercase();
            if mentions_replay_guard(&txt) {
                has_replay_guard = true;
            }
        }
    }

    let has_persistent_state = body.iter().any(|s| matches!(s.node, ProtoStmt::State(_)));
    let is_multi_round = has_loop_round || (manual_rounds >= 2 && has_persistent_state);
    if !is_multi_round || !has_send_arrow || has_replay_guard {
        return;
    }

    let sender = first_sender.unwrap_or_else(|| "Client".to_string());
    let receiver = first_receiver.unwrap_or_else(|| "Server".to_string());
    let summary = format!(
        "Multi-round protocol `{name}` lacks a round-counter / nonce freshness verify guard: replaying a Round 2 message from `{sender}` into Round 3 is accepted by `{receiver}` [static AST falsification heuristic — not concretely re-executed on proofoven-eval]."
    );
    let repairs = vec![
        format!("Maintain persistent `state: last_round = 0` (or seen-nonce set) on `{receiver}`."),
        "Add `verify r == last_round + 1 else abort(\"replay\")` before updating state or emitting outputs.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_PROTO_REPLAY_FOUND",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "PROTO-REPLAY",
        &repairs,
    );

    #[allow(unused_mut)]
    let mut trace_steps = vec![
        format!("Round 2: `{sender}` -> `{receiver}`: cap = msg_r2 (captured by adversary)"),
        format!("Round 3: adversary replays cap (r=2) into `{receiver}` while last_round is unchecked"),
        format!("Static AST heuristic (`has_replay_guard={has_replay_guard}`): no replay freshness guard found in protocol AST (not concretely re-executed on proofoven-eval)."),
    ];
    #[cfg(not(target_arch = "wasm32"))]
    if let Ok(crate::smt_z3::SmtOutcome::Sat(_)) = crate::smt_z3::smt_check_replay(has_replay_guard) {
        trace_steps.push("Z3 QF_LIA bounded SMT check: SAT (replayed round r2=1 <= last_round_1=1 accepted in abstract transition model)".to_string());
    }

    witnesses.push(AttackWitness {
        attack_id: "PROTO-REPLAY".to_string(),
        attack_class: "Replay".to_string(),
        target_name: name.to_string(),
        summary,
        reexecuted_verified: false,
        trace_steps,
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        repair_recipe: repairs,
        diagnostic: diag,
    });
}

fn scan_replay_shape(
    stmts: &[Spanned<ProtoStmt>],
    manual_rounds: &mut usize,
    has_loop_round: &mut bool,
    has_send_arrow: &mut bool,
    has_replay_guard: &mut bool,
    first_sender: &mut Option<String>,
    first_receiver: &mut Option<String>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. } => {
                *manual_rounds += 1;
                scan_replay_shape(
                    body,
                    manual_rounds,
                    has_loop_round,
                    has_send_arrow,
                    has_replay_guard,
                    first_sender,
                    first_receiver,
                );
            }
            ProtoStmt::LoopRound { body, .. } => {
                *has_loop_round = true;
                scan_replay_shape(
                    body,
                    manual_rounds,
                    has_loop_round,
                    has_send_arrow,
                    has_replay_guard,
                    first_sender,
                    first_receiver,
                );
            }
            ProtoStmt::Phase { body, .. } => {
                scan_replay_shape(
                    body,
                    manual_rounds,
                    has_loop_round,
                    has_send_arrow,
                    has_replay_guard,
                    first_sender,
                    first_receiver,
                );
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                *has_send_arrow = true;
                if first_sender.is_none() {
                    *first_sender = Some(from.clone());
                }
                if first_receiver.is_none() {
                    *first_receiver = Some(to.clone());
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    check_stmt_replay_guard(&s.node, has_send_arrow, has_replay_guard);
                }
            }
            ProtoStmt::Stmt(s) => check_stmt_replay_guard(s, has_send_arrow, has_replay_guard),
            ProtoStmt::State(_) => {}
        }
    }
}

fn check_stmt_replay_guard(
    stmt: &Stmt,
    has_send_arrow: &mut bool,
    has_replay_guard: &mut bool,
) {
    match stmt {
        Stmt::Verify { cond, abort_msg } => {
            let txt = format_expr_compact(&cond.node).to_lowercase();
            let msg = abort_msg.as_deref().unwrap_or("").to_lowercase();
            if mentions_replay_guard(&txt) || mentions_replay_guard(&msg) {
                *has_replay_guard = true;
            }
        }
        Stmt::Assert { cond, msg } => {
            let txt = format_expr_compact(&cond.node).to_lowercase();
            let m = msg.as_deref().unwrap_or("").to_lowercase();
            if mentions_replay_guard(&txt) || mentions_replay_guard(&m) {
                *has_replay_guard = true;
            }
        }
        Stmt::Send { .. } => *has_send_arrow = true,
        Stmt::If { then_branch, else_branch, .. } => {
            for s in then_branch {
                check_stmt_replay_guard(&s.node, has_send_arrow, has_replay_guard);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    check_stmt_replay_guard(&s.node, has_send_arrow, has_replay_guard);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                check_stmt_replay_guard(&s.node, has_send_arrow, has_replay_guard);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                for s in body {
                    check_stmt_replay_guard(&s.node, has_send_arrow, has_replay_guard);
                }
            }
        }
        _ => {}
    }
}

fn mentions_replay_guard(s: &str) -> bool {
    s.contains("last_round")
        || s.contains("seen")
        || s.contains("used_nonce")
        || s.contains("replay")
        || s.contains("counter")
        || s.contains("seq")
        || s.contains("fresh")
}

// ---------------------------------------------------------------------------
// 2. Missing zkpVfy Detector (E_PROOF_SIM_FAIL / W_MISSING_ZKP_VFY)
// ---------------------------------------------------------------------------

fn is_proof_var(name: &str) -> bool {
    let low = name.to_lowercase();
    low == "pi"
        || low.starts_with("pi_")
        || low == "proof"
        || low.starts_with("proof_")
        || low == "pf"
        || low.starts_with("pf_")
        || low.contains("proof")
}

fn detect_missing_zkp_vfy(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    proto_span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let state_vars = collect_proto_state_vars(body);
    let mut pending_proofs: BTreeMap<String, Vec<(String, Span)>> = BTreeMap::new(); // party -> [(var, span)]
    let mut flagged: BTreeSet<(String, String)> = BTreeSet::new();

    scan_missing_zkp(
        proto_name,
        body,
        &state_vars,
        &mut pending_proofs,
        &mut flagged,
        witnesses,
    );

    // If a proof was received on a SendArrow and the protocol ends without ever verifying it:
    for (party, list) in pending_proofs {
        for (pvar, pspan) in list {
            if flagged.insert((party.clone(), pvar.clone())) {
                witnesses.push(build_missing_zkp_witness(
                    proto_name,
                    &party,
                    &pvar,
                    "protocol termination / implicit acceptance",
                    if pspan.line > 0 { pspan } else { proto_span },
                ));
            }
        }
    }
}

fn collect_proto_state_vars(body: &[Spanned<ProtoStmt>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for item in body {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (k, _) in fields {
                    out.insert(k.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                out.extend(collect_proto_state_vars(body));
            }
            _ => {}
        }
    }
    out
}

fn scan_missing_zkp(
    proto_name: &str,
    stmts: &[Spanned<ProtoStmt>],
    state_vars: &BTreeSet<String>,
    pending_proofs: &mut BTreeMap<String, Vec<(String, Span)>>,
    flagged: &mut BTreeSet<(String, String)>,
    witnesses: &mut Vec<AttackWitness>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                scan_missing_zkp(proto_name, body, state_vars, pending_proofs, flagged, witnesses);
            }
            ProtoStmt::SendArrow { to, msg, .. } => {
                let mut idents = BTreeSet::new();
                collect_expr_idents(&msg.node, &mut idents);
                for id in idents {
                    if is_proof_var(&id) {
                        pending_proofs
                            .entry(to.clone())
                            .or_default()
                            .push((id, item.span));
                    }
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                check_stmts_for_unverified_proof(
                    proto_name,
                    party,
                    body,
                    state_vars,
                    pending_proofs,
                    flagged,
                    witnesses,
                );
            }
            ProtoStmt::OnHandler { trigger, args, body, .. } => {
                let actor = args
                    .first()
                    .and_then(|a| match &a.node {
                        Expr::Ident(s) => Some(s.clone()),
                        _ => None,
                    })
                    .unwrap_or_else(|| trigger.clone());
                for a in args {
                    let mut idents = BTreeSet::new();
                    collect_expr_idents(&a.node, &mut idents);
                    for id in idents {
                        if is_proof_var(&id) {
                            pending_proofs
                                .entry(actor.clone())
                                .or_default()
                                .push((id, item.span));
                        }
                    }
                }
                check_stmts_for_unverified_proof(
                    proto_name,
                    &actor,
                    body,
                    state_vars,
                    pending_proofs,
                    flagged,
                    witnesses,
                );
            }
            ProtoStmt::Stmt(s) => {
                if let Stmt::Recv { pattern, .. } = s {
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    for n in names {
                        if is_proof_var(&n) {
                            pending_proofs
                                .entry("Receiver".to_string())
                                .or_default()
                                .push((n, item.span));
                        }
                    }
                }
            }
            ProtoStmt::State(_) => {}
        }
    }
}

fn check_stmts_for_unverified_proof(
    proto_name: &str,
    party: &str,
    stmts: &[Spanned<Stmt>],
    state_vars: &BTreeSet<String>,
    pending_proofs: &mut BTreeMap<String, Vec<(String, Span)>>,
    flagged: &mut BTreeSet<(String, String)>,
    witnesses: &mut Vec<AttackWitness>,
) {
    for st in stmts {
        // Receiving a proof variable locally adds it to pending set.
        if let Stmt::Recv { pattern, .. } = &st.node {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                if is_proof_var(&n) {
                    pending_proofs
                        .entry(party.to_string())
                        .or_default()
                        .push((n, st.span));
                }
            }
            continue;
        }

        // A dominating `verify` clears any pending proof variable referenced in its condition.
        if let Stmt::Verify { cond, .. } = &st.node {
            let mut checked = BTreeSet::new();
            collect_expr_idents(&cond.node, &mut checked);
            if let Some(list) = pending_proofs.get_mut(party) {
                list.retain(|(v, _)| !checked.contains(v));
            }
            continue;
        }

        // If-abort guard calling zkpVfy/verify also counts as verifying.
        if let Stmt::If { cond, then_branch, else_branch } = &st.node {
            let cond_text = format_expr_compact(&cond.node).to_lowercase();
            let aborts_on_fail = then_branch.iter().any(|s| matches!(s.node, Stmt::Abort(_)))
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| eb.iter().any(|s| matches!(s.node, Stmt::Abort(_))));
            if aborts_on_fail && (cond_text.contains("verify") || cond_text.contains("vfy")) {
                let mut checked = BTreeSet::new();
                collect_expr_idents(&cond.node, &mut checked);
                if let Some(list) = pending_proofs.get_mut(party) {
                    list.retain(|(v, _)| !checked.contains(v));
                }
                continue;
            }
        }

        // Standalone verify(...) expression clears matching proof vars.
        if let Stmt::Expr(e) = &st.node {
            if expr_calls_verify(&e.node) {
                let mut checked = BTreeSet::new();
                collect_expr_idents(&e.node, &mut checked);
                if let Some(list) = pending_proofs.get_mut(party) {
                    list.retain(|(v, _)| !checked.contains(v));
                }
                continue;
            }
        }

        // Check for state mutation or output release while a proof remains unverified.
        let sink = match &st.node {
            Stmt::Output(_) => Some("output release"),
            Stmt::Deliver { .. } => Some("message delivery"),
            Stmt::Send { .. } => Some("outbound send"),
            Stmt::Return(_) => Some("return value"),
            Stmt::Assign { pattern, .. } => {
                let mut lhs = Vec::new();
                collect_pattern_idents(pattern, &mut lhs);
                if lhs.iter().any(|n| state_vars.contains(n)) {
                    Some("state mutation")
                } else {
                    None
                }
            }
            _ => None,
        };

        if let Some(sink_desc) = sink {
            if let Some(unverified) = pending_proofs.get(party).cloned() {
                if !unverified.is_empty() {
                    for (pvar, _) in unverified {
                        if flagged.insert((party.to_string(), pvar.clone())) {
                            witnesses.push(build_missing_zkp_witness(
                                proto_name,
                                party,
                                &pvar,
                                sink_desc,
                                st.span,
                            ));
                        }
                    }
                    // Clear once flagged at first sink to avoid duplicate noise per statement.
                    if let Some(list) = pending_proofs.get_mut(party) {
                        list.clear();
                    }
                }
            }
        }
    }
}

fn build_missing_zkp_witness(
    proto_name: &str,
    party: &str,
    proof_var: &str,
    sink: &str,
    span: Span,
) -> AttackWitness {
    let summary = format!(
        "Missing zkpVfy (W_MISSING_ZKP_VFY) in `{proto_name}`: `{party}` reaches {sink} without a dominating `verify` checking `{proof_var}` [static AST falsification heuristic — not concretely re-executed on proofoven-eval]."
    );
    let repairs = vec![
        format!("Insert `verify ZKP.verify(vk, stmt, {proof_var}) else abort(\"bad_zkp\")` before {sink} in `{party}`."),
        "Ensure every untrusted proof and group element is validated before mutating state or releasing outputs.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_PROOF_SIM_FAIL",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "PROTO-MISSING-ZKP",
        &repairs,
    );

    AttackWitness {
        attack_id: "PROTO-MISSING-ZKP".to_string(),
        attack_class: "Forgery".to_string(),
        target_name: proto_name.to_string(),
        summary,
        reexecuted_verified: false,
        trace_steps: vec![
            format!("Adversary sends malformed proof `{proof_var} = bot` to `{party}`"),
            format!("No dominating `verify` checks `{proof_var}` before {sink}"),
            format!("Static AST heuristic (`has_zkp_vfy=false`): unverified proof `{proof_var}` reaches {sink} (not concretely re-executed on proofoven-eval)."),
        ],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

// ---------------------------------------------------------------------------
// 3. Frozen Heart / Weak Fiat-Shamir Detector (E_FS_WEAK_TRANSCRIPT)
// ---------------------------------------------------------------------------

fn detect_frozen_heart_in_proto(
    proto_name: &str,
    params: &[Param],
    body: &[Spanned<ProtoStmt>],
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut all_stmts: Vec<(Span, &Stmt)> = Vec::new();
    collect_proto_stmts_flat(body, &mut all_stmts);
    let mut scope_idents = BTreeSet::new();
    for p in params {
        scope_idents.insert(p.name.clone());
    }
    for (_, s) in &all_stmts {
        collect_stmt_all_idents(s, &mut scope_idents);
    }
    let is_sigma_ctx = is_fiat_shamir_context(proto_name, &scope_idents, &all_stmts);
    scan_frozen_heart_stmts(
        proto_name,
        &all_stmts,
        &scope_idents,
        is_sigma_ctx,
        span,
        witnesses,
    );
}

fn detect_frozen_heart_in_stmts(
    fn_name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let refs: Vec<(Span, &Stmt)> = body.iter().map(|s| (s.span, &s.node)).collect();
    let mut scope_idents = BTreeSet::new();
    for p in params {
        scope_idents.insert(p.name.clone());
    }
    for s in body {
        collect_stmt_all_idents(&s.node, &mut scope_idents);
    }
    let is_sigma_ctx = is_fiat_shamir_context(fn_name, &scope_idents, &refs);
    scan_frozen_heart_stmts(
        fn_name,
        &refs,
        &scope_idents,
        is_sigma_ctx,
        span,
        witnesses,
    );
}

fn collect_proto_stmts_flat<'a>(body: &'a [Spanned<ProtoStmt>], out: &mut Vec<(Span, &'a Stmt)>) {
    for item in body {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_stmts_flat(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    out.push((s.span, &s.node));
                }
            }
            ProtoStmt::Stmt(s) => {
                out.push((item.span, s));
            }
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn is_fiat_shamir_context(name: &str, scope: &BTreeSet<String>, stmts: &[(Span, &Stmt)]) -> bool {
    let low = name.to_lowercase();
    if low.contains("schnorr")
        || low.contains("fiat")
        || low.contains("frozen")
        || low.contains("sigma")
        || low.contains("fs_")
        || low.contains("nizk")
    {
        return true;
    }
    let has_comm = scope
        .iter()
        .any(|s| matches!(s.as_str(), "A" | "R" | "comm" | "commitment"));
    let has_chal = scope
        .iter()
        .any(|s| matches!(s.as_str(), "c" | "chal" | "challenge" | "e_chal"));
    let has_resp = scope
        .iter()
        .any(|s| matches!(s.as_str(), "z" | "resp" | "response"));
    if has_comm && has_chal && has_resp {
        return true;
    }
    stmts.iter().any(|(_, s)| match s {
        Stmt::Verify { cond, .. } => {
            let txt = format_expr_compact(&cond.node);
            txt.contains("g^z") || txt.contains("pk^c")
        }
        _ => false,
    })
}

fn is_challenge_var(name: &str) -> bool {
    matches!(name, "c" | "chal" | "challenge" | "e_chal" | "h_chal")
}

fn is_commitment_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(name, "A" | "R" | "t") || low == "comm" || low == "commitment"
}

fn is_public_stmt_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "pk" | "pubkey" | "pub_key" | "vk" | "stmt" | "statement" | "instance" | "crs" | "y" | "m" | "msg" | "message"
    )
}

fn is_fs_hash_callee(expr: &Expr) -> bool {
    let name = match expr {
        Expr::Ident(s) => s.as_str(),
        Expr::Field { field, .. } => field.as_str(),
        _ => return false,
    };
    let low = name.to_lowercase();
    matches!(
        name,
        "H" | "RO" | "Hash"
    ) || matches!(
        low.as_str(),
        "hash" | "fs_hash" | "sha256" | "blake3" | "poseidon" | "poseidon2" | "challenge"
    )
}

fn scan_frozen_heart_stmts(
    target_name: &str,
    stmts: &[(Span, &Stmt)],
    scope_idents: &BTreeSet<String>,
    is_sigma_ctx: bool,
    fallback_span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut flat = Vec::new();
    for &(sp, s) in stmts {
        flatten_nested_stmts(sp, s, &mut flat);
    }

    let mut seen_span = BTreeSet::new();
    for (st_span, st) in flat {
        let (lhs_name, call_args) = match st {
            Stmt::Assign { pattern: Pattern::Ident(lhs), value, .. } => match &value.node {
                Expr::Call { callee, args, .. } if is_fs_hash_callee(&callee.node) => {
                    (lhs.as_str(), args.as_slice())
                }
                _ => continue,
            },
            _ => continue,
        };

        if !is_challenge_var(lhs_name) {
            continue;
        }

        let mut arg_idents = BTreeSet::new();
        for a in call_args {
            collect_expr_idents(&a.value.node, &mut arg_idents);
        }
        let hashes_comm = arg_idents.iter().any(|id| is_commitment_ident(id));
        let hashes_stmt_or_pk = arg_idents.iter().any(|id| is_public_stmt_ident(id));
        let scope_has_comm = scope_idents.iter().any(|id| is_commitment_ident(id));

        if !is_sigma_ctx && !hashes_comm && !scope_has_comm {
            continue;
        }
        let missing_stmt = !hashes_stmt_or_pk;
        let missing_comm = (is_sigma_ctx || scope_has_comm) && !hashes_comm;
        if !missing_stmt && !missing_comm {
            continue;
        }

        let key = (st_span.line, st_span.col);
        if !seen_span.insert(key) {
            continue;
        }

        // Illustrative textbook Schnorr forgery over toy prime-order group Z_23* (ord(g=5)=11).
        // Note: this does NOT concretely execute the user's `.oven` code, so
        // `reexecuted_verified` MUST remain `false`.
        let (p, q, g, sk) = (23u64, 11u64, 5u64, 3u64);
        let pk = mod_pow(g, sk, p);
        let c_forge = 7u64;
        let z_forge = 4u64;
        let pk_c_inv = mod_inv(mod_pow(pk, c_forge, p), p).unwrap_or(1);
        let a_forge = (mod_pow(g, z_forge, p) * pk_c_inv) % p;
        let lhs_check = mod_pow(g, z_forge, p);
        let rhs_check = (a_forge * mod_pow(pk, c_forge, p)) % p;
        let algebraic_example_ok = lhs_check == rhs_check && q == 11;
        if !algebraic_example_ok {
            continue;
        }

        let omitted_hint = if missing_comm && missing_stmt {
            "pk, stmt, commitment"
        } else if missing_comm {
            "commitment (R/A)"
        } else if scope_idents.iter().any(|s| s == "pk") {
            "pk"
        } else if scope_idents.iter().any(|s| s == "stmt" || s == "statement") {
            "stmt"
        } else {
            "pk, stmt"
        };

        let call_args_str: Vec<String> = call_args
            .iter()
            .map(|a| format_expr_compact(&a.value.node))
            .collect();
        let summary = format!(
            "Frozen Heart (weak Fiat-Shamir) in `{target_name}`: challenge `{lhs_name} = H({})` omits public binding ({omitted_hint}) [static AST falsification heuristic — not concretely re-executed on proofoven-eval].",
            call_args_str.join(", ")
        );
        let repairs = vec![
            format!(
                "Include domain tag, CRS/parameters, public key/statement, and all commitments in the Fiat-Shamir hash: `{lhs_name} = H(dom, pk, stmt, {})`.",
                call_args_str.join(", ")
            ),
            "Follow strong Fiat-Shamir (Bernhard-Pereira-Warinschi) so the challenge cannot be chosen or rebound to a different statement.".to_string(),
        ];
        let span = if st_span.line > 0 { st_span } else { fallback_span };
        let diag = make_witness_diagnostic(
            "E_FS_WEAK_TRANSCRIPT",
            OvenVerdict::Burnt,
            span,
            summary.clone(),
            BurnCause::AttackWitness,
            "PROTO-FROZEN-HEART",
            &repairs,
        );

        witnesses.push(AttackWitness {
            attack_id: "PROTO-FROZEN-HEART".to_string(),
            attack_class: "Forgery".to_string(),
            target_name: target_name.to_string(),
            summary,
            reexecuted_verified: false,
            trace_steps: vec![
                format!("Detect weak Fiat-Shamir hash `{lhs_name} = H({})` omitting `{omitted_hint}`", call_args_str.join(", ")),
                "Forge transcript: pick random c, z; set A = g^z * pk^-c".to_string(),
                format!("Illustrative textbook example over Z_{p}* (g={g}, q={q}, pk={pk}): c={c_forge}, z={z_forge}, A={a_forge} -> g^z={lhs_check} == A*pk^c={rhs_check} (static AST heuristic — user `.oven` spec not concretely re-executed)."),
            ],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: Some(0.0),
            repair_recipe: repairs,
            diagnostic: diag,
        });
    }
}

fn flatten_nested_stmts<'a>(span: Span, st: &'a Stmt, out: &mut Vec<(Span, &'a Stmt)>) {
    out.push((span, st));
    match st {
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                flatten_nested_stmts(s.span, &s.node, out);
            }
        }
        Stmt::If { then_branch, else_branch, .. } => {
            for s in then_branch {
                flatten_nested_stmts(s.span, &s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    flatten_nested_stmts(s.span, &s.node, out);
                }
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                for s in body {
                    flatten_nested_stmts(s.span, &s.node, out);
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 4. Nonce Reuse Detector (E_NONCE_REUSE + W_KEY_OR_AUTH_BROKEN)
// ---------------------------------------------------------------------------

fn is_nonce_var(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(low.as_str(), "r" | "k" | "nonce" | "iv" | "rand")
        || low.starts_with("r_")
        || low.starts_with("k_")
        || low.starts_with("nonce_")
        || low.starts_with("iv_")
        || low.contains("nonce")
}

/// Verify algebraic secret-key recovery from Schnorr/ECDSA nonce reuse over Z_q.
fn verify_nonce_reuse_key_recovery() -> (String, bool) {
    let q = 101u64;
    let sk_true = 37u64;
    let r_reused = 19u64;
    let c1 = 12u64;
    let c2 = 45u64;
    let z1 = (r_reused + c1 * sk_true) % q;
    let z2 = (r_reused + c2 * sk_true) % q;
    let dz = (z1 + q - z2) % q;
    let dc = (c1 + q - c2) % q;
    let dc_inv = mod_inv(dc, q).unwrap_or(0);
    let sk_rec = (dz * dc_inv) % q;
    let ok = sk_rec == sk_true;
    (
        format!(
            "Algebraic recovery verified over Z_{q}: z1={z1}, z2={z2}, c1={c1}, c2={c2} => sk = (z1-z2)/(c1-c2) = {sk_rec} (matches sk={sk_true})"
        ),
        ok,
    )
}

fn emit_nonce_reuse(
    target_name: &str,
    span: Span,
    summary: String,
    extra_trace: String,
    out: &mut ProtoFalsifyResult,
) {
    let (recovery_note, ok) = verify_nonce_reuse_key_recovery();
    if !ok {
        return;
    }

    let summary = format!(
        "{summary} [static AST falsification heuristic — not concretely re-executed on proofoven-eval]"
    );
    let repairs = vec![
        "Sample fresh ephemeral randomness/nonce inside every round loop (never hoist `r`/`k`/`nonce` outside the loop).".to_string(),
        "Remove pinned duplicate `coins(...)` across rounds, or derive deterministic RFC 6979 / domain-separated nonces per `(sk, round, msg)`.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_NONCE_REUSE",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "NONCE-REUSE",
        &repairs,
    );
    let warn = DiagnosticEnvelope::warning(
        "W_KEY_OR_AUTH_BROKEN",
        span,
        format!("Nonce reuse in `{target_name}` enables direct algebraic secret-key recovery (illustrative textbook formula: {recovery_note})"),
    )
    .with_cause(BurnCause::AttackWitness);

    out.witnesses.push(AttackWitness {
        attack_id: "NONCE-REUSE".to_string(),
        attack_class: "NonceReuse".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: false,
        trace_steps: vec![
            extra_trace,
            format!("Illustrative textbook example: {recovery_note}"),
            "Static AST heuristic: user protocol/function was not concretely re-executed on proofoven-eval.".to_string(),
        ],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        repair_recipe: repairs,
        diagnostic: diag,
    });
    out.extra_diagnostics.push(warn);
}

fn detect_nonce_reuse_in_scenario(
    scenario_name: &str,
    inputs: &[Spanned<InputBind>],
    fallback_span: Span,
    out: &mut ProtoFalsifyResult,
) {
    let mut seen: BTreeMap<(String, String, String), Span> = BTreeMap::new();
    for inp in inputs {
        if let InputBindKind::Coins { label, value } = &inp.node.kind {
            let target_str = inp.node.target.join(".");
            let val_str = format_expr_compact(&value.node);
            let key = (target_str.clone(), label.clone(), val_str.clone());
            if let Some(prev_span) = seen.get(&key) {
                let summary = format!(
                    "Pinned duplicate coins `{target_str}.coins(\"{label}\") = {val_str}` detected across rounds in scenario `{scenario_name}` (previous at line {}).",
                    prev_span.line
                );
                emit_nonce_reuse(
                    scenario_name,
                    if inp.span.line > 0 { inp.span } else { fallback_span },
                    summary,
                    format!("Scenario `{scenario_name}` reuses identical coins \"{label}\" = {val_str}"),
                    out,
                );
            } else {
                seen.insert(key, inp.span);
            }
        }
    }
}

fn detect_nonce_reuse_in_proto(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    fallback_span: Span,
    out: &mut ProtoFalsifyResult,
) {
    let mut outer_nonces: BTreeMap<String, Span> = BTreeMap::new();
    let mut reported: BTreeSet<String> = BTreeSet::new();

    for item in body {
        match &item.node {
            ProtoStmt::Stmt(Stmt::Sample { pattern, .. }) => {
                let mut names = Vec::new();
                collect_pattern_idents(pattern, &mut names);
                for n in names {
                    if is_nonce_var(&n) {
                        outer_nonces.insert(n, item.span);
                    }
                }
            }
            ProtoStmt::Stmt(Stmt::Assign { pattern, value, .. }) => {
                if matches!(value.node, Expr::InlineSample(_)) {
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    for n in names {
                        if is_nonce_var(&n) {
                            outer_nonces.insert(n, item.span);
                        }
                    }
                }
            }
            ProtoStmt::PartyBlock { body, .. } => {
                for s in body {
                    record_sampled_nonce(&s.node, s.span, &mut outer_nonces);
                }
            }
            ProtoStmt::LoopRound { body, .. } => {
                let mut used = BTreeSet::new();
                let mut resampled = BTreeSet::new();
                collect_proto_idents_and_samples(body, &mut used, &mut resampled);
                for (n, sp) in &outer_nonces {
                    if used.contains(n) && !resampled.contains(n) && reported.insert(n.clone()) {
                        let summary = format!(
                            "Nonce `{n}` in protocol `{proto_name}` is sampled outside the round loop (line {}) and reused across loop iterations.",
                            sp.line
                        );
                        emit_nonce_reuse(
                            proto_name,
                            if item.span.line > 0 { item.span } else { fallback_span },
                            summary,
                            format!("`{n}` sampled once outside `LoopRound`, reused inside round loop without resampling"),
                            out,
                        );
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. } => {
                // Only flag nonces hoisted outside ALL rounds (protocol-level `outer_nonces`) if reused
                // across a nested loop inside a manual round; a single-session Sigma protocol sampling `r`
                // in Round 1 and opening it once in Round 3 is valid, not nonce reuse.
                detect_nonce_reuse_in_proto(proto_name, body, fallback_span, out);
            }
            ProtoStmt::Phase { body, .. } => {
                detect_nonce_reuse_in_proto(proto_name, body, fallback_span, out);
            }
            _ => {}
        }
    }
}

fn detect_nonce_reuse_in_fn(
    fn_name: &str,
    body: &[Spanned<Stmt>],
    fallback_span: Span,
    out: &mut ProtoFalsifyResult,
) {
    let mut outer_nonces: BTreeMap<String, Span> = BTreeMap::new();
    let mut reported: BTreeSet<String> = BTreeSet::new();

    for st in body {
        match &st.node {
            Stmt::For { body: lb, .. } | Stmt::While { body: lb, .. } | Stmt::Loop { body: lb } => {
                let mut used = BTreeSet::new();
                let mut resampled = BTreeSet::new();
                for s in lb {
                    collect_stmt_all_idents(&s.node, &mut used);
                    collect_stmt_sampled_names(&s.node, &mut resampled);
                }
                for (n, sp) in &outer_nonces {
                    if used.contains(n) && !resampled.contains(n) && reported.insert(n.clone()) {
                        let summary = format!(
                            "Nonce `{n}` in function `{fn_name}` is sampled outside the loop (line {}) and reused across iterations.",
                            sp.line
                        );
                        emit_nonce_reuse(
                            fn_name,
                            if st.span.line > 0 { st.span } else { fallback_span },
                            summary,
                            format!("`{n}` hoisted outside loop and reused inside loop body"),
                            out,
                        );
                    }
                }
            }
            _ => record_sampled_nonce(&st.node, st.span, &mut outer_nonces),
        }
    }

    // Straight-line nonce-reuse detection:
    // 1. Hardcoded constant literal nonce (e.g. `k = 42` or `nonce = hex"..."`, never mutated)
    //    referenced in >= 2 distinct crypto assignments (signature/encryption/EC operations).
    // 2. Sampled nonce reused across >= 2 numbered/paired signature or ciphertext outputs
    //    (e.g. `s1`/`s2`, `z1`/`z2`, `sig1`/`sig2`, `ct1`/`ct2`).
    let mut const_nonces: BTreeMap<String, Span> = BTreeMap::new();
    let mut mutated_vars: BTreeSet<String> = BTreeSet::new();
    let mut all_assigns: Vec<(Span, String, &Expr)> = Vec::new();
    for st in body {
        if let Stmt::Assign {
            pattern: Pattern::Ident(lhs),
            value,
            ..
        } = &st.node
        {
            if is_nonce_var(lhs)
                && matches!(value.node, Expr::Int(_) | Expr::Str(_))
                && !const_nonces.contains_key(lhs)
            {
                const_nonces.insert(lhs.clone(), st.span);
            } else if const_nonces.contains_key(lhs) {
                mutated_vars.insert(lhs.clone());
            }
            all_assigns.push((st.span, lhs.clone(), &value.node));
        }
    }

    let is_crypto_rhs = |expr: &Expr| -> bool {
        let s = format_expr_compact(expr);
        s.contains("mod_inv")
            || s.contains("mod_pow")
            || s.contains("sign")
            || s.contains("encrypt")
            || s.contains("AES")
            || s.contains("ChaCha")
            || s.contains("P256")
            || s.contains("Ristretto")
            || s.contains('*')
            || s.contains('%')
    };

    for (n, def_span) in &const_nonces {
        if mutated_vars.contains(n) || reported.contains(n) {
            continue;
        }
        let mut crypto_uses = 0usize;
        let mut first_use_span = *def_span;
        for (sp, lhs, rhs) in &all_assigns {
            if lhs == n {
                continue;
            }
            let mut ids = BTreeSet::new();
            collect_expr_idents(rhs, &mut ids);
            if ids.contains(n) && is_crypto_rhs(rhs) {
                crypto_uses += 1;
                if crypto_uses == 1 {
                    first_use_span = *sp;
                }
            }
        }
        if crypto_uses >= 2 && reported.insert(n.clone()) {
            let summary = format!(
                "Hardcoded constant nonce `{n}` in function `{fn_name}` (line {}) is reused across {crypto_uses} cryptographic operations.",
                def_span.line
            );
            emit_nonce_reuse(
                fn_name,
                if first_use_span.line > 0 {
                    first_use_span
                } else {
                    fallback_span
                },
                summary,
                format!("Constant nonce `{n}` defined at line {} and reused in {crypto_uses} operations without fresh sampling", def_span.line),
                out,
            );
        }
    }

    let is_paired_output_name = |name: &str| -> bool {
        let low = name.to_ascii_lowercase();
        let has_digit_suffix = low.chars().last().is_some_and(|c| c.is_ascii_digit());
        has_digit_suffix
            && (low.starts_with('s')
                || low.starts_with('z')
                || low.starts_with("sig")
                || low.starts_with("ct")
                || low.starts_with("enc")
                || low.starts_with("tag"))
    };

    for (n, def_span) in &outer_nonces {
        if reported.contains(n) {
            continue;
        }
        let mut paired_outputs = Vec::new();
        for (sp, lhs, rhs) in &all_assigns {
            if lhs == n || !is_paired_output_name(lhs) {
                continue;
            }
            let mut ids = BTreeSet::new();
            collect_expr_idents(rhs, &mut ids);
            if ids.contains(n) {
                paired_outputs.push((*sp, lhs.clone()));
            }
        }
        if paired_outputs.len() >= 2 && reported.insert(n.clone()) {
            let names: Vec<String> = paired_outputs.iter().map(|(_, s)| s.clone()).collect();
            let sp = paired_outputs[1].0;
            let summary = format!(
                "Sampled nonce `{n}` in function `{fn_name}` (line {}) is reused across multiple outputs ({}).",
                def_span.line,
                names.join(", ")
            );
            emit_nonce_reuse(
                fn_name,
                if sp.line > 0 { sp } else { fallback_span },
                summary,
                format!("Nonce `{n}` reused across distinct outputs {}", names.join(", ")),
                out,
            );
        }
    }
}

fn record_sampled_nonce(stmt: &Stmt, span: Span, out: &mut BTreeMap<String, Span>) {
    match stmt {
        Stmt::Sample { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                if is_nonce_var(&n) {
                    out.insert(n, span);
                }
            }
        }
        Stmt::Assign { pattern, value, .. } => {
            if matches!(value.node, Expr::InlineSample(_)) {
                let mut names = Vec::new();
                collect_pattern_idents(pattern, &mut names);
                for n in names {
                    if is_nonce_var(&n) {
                        out.insert(n, span);
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_proto_idents_and_samples(
    body: &[Spanned<ProtoStmt>],
    used: &mut BTreeSet<String>,
    resampled: &mut BTreeSet<String>,
) {
    for item in body {
        match &item.node {
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_stmt_all_idents(&s.node, used);
                    collect_stmt_sampled_names(&s.node, resampled);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => {
                collect_expr_idents(&msg.node, used);
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_idents_and_samples(body, used, resampled);
            }
            ProtoStmt::Stmt(s) => {
                collect_stmt_all_idents(s, used);
                collect_stmt_sampled_names(s, resampled);
            }
            ProtoStmt::State(_) => {}
        }
    }
}

fn collect_stmt_sampled_names(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Sample { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            out.extend(names);
        }
        Stmt::Assign { pattern, value, .. } if matches!(value.node, Expr::InlineSample(_)) => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            out.extend(names);
        }
        Stmt::If { then_branch, else_branch, .. } => {
            for s in then_branch {
                collect_stmt_sampled_names(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_sampled_names(&s.node, out);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_stmt_sampled_names(&s.node, out);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 5. Classical Weak-Cipher Static + Dynamic Trigger
// ---------------------------------------------------------------------------

fn detect_weak_cipher_in_name_or_body(
    name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let low = name.to_lowercase();
    let (struct_caesar_shift, struct_vigenere, struct_feistel) = analyze_cipher_structure(body);

    // Caesar trigger (by name or `(... + k) % 26` structure)
    if low.contains("caesar") || (struct_caesar_shift.is_some() && !struct_vigenere) {
        let shift = struct_caesar_shift.flatten().unwrap_or(3) % 26;
        if let Some(w) = break_caesar_oracle(name, span, |pt| {
            crate::classical::caesar_encrypt(pt, shift)
        }) {
            witnesses.push(w);
        }
        return;
    }

    // Repeating Vigenere trigger (by name or `key[i % |key|]` mod 26 structure; skip explicit OTP)
    if (low.contains("vigenere") || struct_vigenere)
        && !low.contains("onetime")
        && !low.contains("one_time")
        && !low.contains("otp")
    {
        let sample_pt = b"WHENINTHECOURSEOFHUMANEVENTSITBECOMESNECESSARYFORONEPEOPLETO\
DISSOLVETHEPOLITICALBANDSWHICHHAVECONNECTEDTHEMWITHANOTHERAND\
TOASSUMEAMONGTHEPOWERSOFTHEEARTHTHESEPARATEANDEQUALSTATIONTO\
WHICHTHELAWSOFNATUREANDOFNATURESGODENTITLETHEMADECENTRESPECT\
TOTHEOPINIONSOFMANKINDREQUIRESTHATTHEYSHOULDDECLARETHECAUSES";
        let ct = vigenere_encrypt(sample_pt, b"LEMON");
        if let Some(w) = break_vigenere_ciphertext(name, span, &ct, 12) {
            witnesses.push(w);
        }
        return;
    }

    // Feistel trigger (by name or `(l, r) = (r, l xor F(...))` swap structure)
    if low.contains("feistel") || struct_feistel {
        let rounds = extract_feistel_rounds(&low, params, body).unwrap_or(2);
        let round_fn = |x: u64, r: usize| -> u64 {
            x.wrapping_mul(0x9E37_79B9_7F4A_7C15)
                .rotate_left(((r as u32) * 7 + 13) % 64)
                ^ (r as u64).wrapping_mul(0x517C_C1B7_2722_0A95)
        };
        if let Some(w) = distinguish_feistel_cpa(name, span, rounds, |l, r| {
            eval_feistel(l, r, rounds, round_fn)
        }) {
            witnesses.push(w);
        }
        return;
    }

    // ECB trigger
    if low.contains("ecb")
        && !low.contains("cbc")
        && !low.contains("ctr")
        && !low.contains("gcm")
    {
        let block_size = 16usize;
        let key = [0xA5u8; 16];
        if let Some(w) = distinguish_ecb_mode(name, span, block_size, |pt| {
            pt.chunks(block_size)
                .flat_map(|blk| {
                    blk.iter()
                        .enumerate()
                        .map(|(i, &b)| b.wrapping_add(0x37) ^ key[i % 16])
                        .collect::<Vec<u8>>()
                })
                .collect()
        }) {
            witnesses.push(w);
        }
    }
}

/// Inspect a function body for structural signatures of Caesar, repeating Vigenere, or Feistel.
/// Returns `(Option<Option<u8>> /* Some(fixed_shift_if_literal) */, is_repeating_vigenere, is_feistel)`.
fn analyze_cipher_structure(body: &[Spanned<Stmt>]) -> (Option<Option<u8>>, bool, bool) {
    let mut flat = Vec::new();
    for st in body {
        flatten_nested_stmts(st.span, &st.node, &mut flat);
    }

    let mut is_caesar: Option<Option<u8>> = None;
    let mut is_vigenere = false;
    let mut is_feistel = false;

    for (_, st) in flat {
        match st {
            Stmt::Assign {
                pattern: Pattern::Tuple(lhs),
                value,
                ..
            } if lhs.len() == 2 => {
                if let Expr::Tuple(rhs) = &value.node {
                    if rhs.len() == 2
                        && matches!(rhs[1].node, Expr::Binary { op: BinOp::Xor, .. })
                    {
                        is_feistel = true;
                    }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Assign { value: e, .. } => {
                if expr_has_repeating_key_mod26(&e.node) {
                    is_vigenere = true;
                } else if let Some(lit) = find_mod26_shift_literal(&e.node) {
                    is_caesar = Some(Some(lit));
                } else if expr_has_mod26_add(&e.node) && is_caesar.is_none() {
                    is_caesar = Some(None);
                }
            }
            _ => {}
        }
    }

    (is_caesar, is_vigenere, is_feistel)
}

fn expr_has_mod26_add(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op: BinOp::Mod, lhs, rhs } if matches!(rhs.node, Expr::Int(26)) => {
            if let Expr::Binary {
                op: BinOp::Add,
                lhs: a,
                rhs: b,
            } = &lhs.node
            {
                // Adding two indexed sequences (e.g. `(pt[i] + key[i]) % 26`) is a Vernam /
                // one-time pad over Z_26 rather than a single-shift Caesar cipher.
                !(matches!(a.node, Expr::Index { .. }) && matches!(b.node, Expr::Index { .. }))
            } else {
                false
            }
        }
        Expr::ListComp { elem, .. } => expr_has_mod26_add(&elem.node),
        _ => false,
    }
}

fn expr_has_repeating_key_mod26(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op: BinOp::Mod, lhs, rhs } if matches!(rhs.node, Expr::Int(26)) => {
            expr_contains_mod_index(&lhs.node)
        }
        Expr::ListComp { elem, .. } => expr_has_repeating_key_mod26(&elem.node),
        _ => false,
    }
}

fn expr_contains_mod_index(expr: &Expr) -> bool {
    match expr {
        Expr::Index { index, .. } => matches!(index.node, Expr::Binary { op: BinOp::Mod, .. }),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_mod_index(&lhs.node) || expr_contains_mod_index(&rhs.node)
        }
        Expr::Unary { expr, .. } => expr_contains_mod_index(&expr.node),
        _ => false,
    }
}

fn find_mod26_shift_literal(expr: &Expr) -> Option<u8> {
    match expr {
        Expr::Binary { op: BinOp::Mod, lhs, rhs } if matches!(rhs.node, Expr::Int(26)) => {
            if let Expr::Binary { op: BinOp::Add, lhs: a, rhs: b } = &lhs.node {
                if let Expr::Int(k) = b.node {
                    return Some((k.rem_euclid(26)) as u8);
                }
                if let Expr::Int(k) = a.node {
                    return Some((k.rem_euclid(26)) as u8);
                }
            }
            None
        }
        Expr::ListComp { elem, .. } => find_mod26_shift_literal(&elem.node),
        _ => None,
    }
}

fn extract_feistel_rounds(low_name: &str, params: &[Param], body: &[Spanned<Stmt>]) -> Option<usize> {
    if low_name.contains("1r") || low_name.ends_with("_1") || low_name.contains("one_round") {
        return Some(1);
    }
    if low_name.contains("2r") || low_name.ends_with("_2") || low_name.contains("two_round") {
        return Some(2);
    }
    if low_name.contains("3r") || low_name.ends_with("_3") || low_name.contains("three_round") {
        return Some(3);
    }
    if low_name.contains("4r") || low_name.ends_with("_4") || low_name.contains("four_round") {
        return Some(4);
    }
    for p in params {
        if matches!(p.name.as_str(), "rounds" | "r") {
            if let Some(def) = &p.default {
                if let Expr::Int(n) = def.node {
                    if n >= 1 {
                        return Some(n as usize);
                    }
                }
            }
        }
    }
    for st in body {
        if let Stmt::For { iter, .. } = &st.node {
            if let Expr::Range { start, end, inclusive } = &iter.node {
                if let (Expr::Int(a), Expr::Int(b)) = (&start.node, &end.node) {
                    let count = if *inclusive { b - a + 1 } else { b - a };
                    if count >= 1 {
                        return Some(count as usize);
                    }
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Arithmetic & AST Helpers
// ---------------------------------------------------------------------------

fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    if modulus == 1 {
        return 0;
    }
    let mut acc = 1u64;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = ((acc as u128 * base as u128) % modulus as u128) as u64;
        }
        exp >>= 1;
        base = ((base as u128 * base as u128) % modulus as u128) as u64;
    }
    acc
}

fn mod_inv(a: u64, modulus: u64) -> Option<u64> {
    let mut t = 0i128;
    let mut new_t = 1i128;
    let mut r = modulus as i128;
    let mut new_r = (a % modulus) as i128;
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += modulus as i128;
    }
    Some(t as u64)
}

fn expr_calls_verify(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let name = match &callee.node {
                Expr::Ident(s) => s.as_str(),
                Expr::Field { field, .. } => field.as_str(),
                _ => "",
            };
            if matches!(name, "verify" | "zkpVfy" | "zkp_vfy") {
                return true;
            }
            expr_calls_verify(&callee.node)
                || args.iter().any(|a| expr_calls_verify(&a.value.node))
        }
        Expr::Unary { expr, .. } => expr_calls_verify(&expr.node),
        Expr::Binary { lhs, rhs, .. } => {
            expr_calls_verify(&lhs.node) || expr_calls_verify(&rhs.node)
        }
        _ => false,
    }
}

fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                collect_pattern_idents(x, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn collect_stmt_all_idents(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&value.node, out);
        }
        Stmt::Sample { pattern, dist } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&dist.node, out);
        }
        Stmt::Recv { pattern, source } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&source.node, out);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_idents(&cond.node, out);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => collect_expr_idents(&e.node, out),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => collect_expr_idents(&msg.node, out),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
        Stmt::Leak(args) => {
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Stmt::For { var, iter, body } => {
            let mut ps = Vec::new();
            collect_pattern_idents(var, &mut ps);
            out.extend(ps);
            collect_expr_idents(&iter.node, out);
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::While { cond, expected_iters, body } => {
            collect_expr_idents(&cond.node, out);
            if let Some(ei) = expected_iters {
                collect_expr_idents(&ei.node, out);
            }
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_expr_idents(&cond.node, out);
            for s in then_branch {
                collect_stmt_all_idents(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_all_idents(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_stmt_all_idents(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, using, args } => {
            collect_expr_idents(&callee.node, out);
            for (_, e) in using {
                collect_expr_idents(&e.node, out);
            }
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, out);
            collect_expr_idents(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents(&k.node, out);
                collect_expr_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, out);
            collect_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, out);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => collect_expr_idents(&e.node, out),
        Expr::Lambda { body: LambdaBody::Block(ss), .. } => {
            for s in ss {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_idents(&cond.node, out);
            collect_expr_idents(&then_expr.node, out);
            collect_expr_idents(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, out);
            collect_expr_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents(&construction.node, out);
            collect_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(crate) fn format_expr_compact(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr } => {
            let s = match op {
                UnaryOp::Neg => "-",
                UnaryOp::BitNot => "~",
                UnaryOp::Not => "not ",
            };
            format!("{s}{}", format_expr_compact(&expr.node))
        }
        Expr::Binary { op, lhs, rhs } => {
            let s = match op {
                BinOp::Pow => "^",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::ClMul => "clmul",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::RotL => "<<<",
                BinOp::RotR => ">>>",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "||",
                BinOp::Inter => "inter",
                BinOp::Union => "union",
                BinOp::BitAnd => "&",
                BinOp::Xor => "xor",
                BinOp::BitOr => "|",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::In => "in",
                BinOp::Indist => "~=",
                BinOp::IndistComp => "~=_c",
                BinOp::IndistStat => "~=_s",
                BinOp::IndistPerf => "===",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                BinOp::Tensor => "tensor",
                BinOp::After => "after",
            };
            format!("{} {s} {}", format_expr_compact(&lhs.node), format_expr_compact(&rhs.node))
        }
        Expr::Call { callee, args, .. } => {
            let xs: Vec<String> = args
                .iter()
                .map(|a| format_expr_compact(&a.value.node))
                .collect();
            format!("{}({})", format_expr_compact(&callee.node), xs.join(", "))
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr_compact(&base.node)),
        Expr::Index { base, index } => {
            format!("{}[{}]", format_expr_compact(&base.node), format_expr_compact(&index.node))
        }
        Expr::Tuple(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("({})", s.join(", "))
        }
        Expr::List(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("[{}]", s.join(", "))
        }
        Expr::Set(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("{{{}}}", s.join(", "))
        }
        Expr::Card(e) => format!("|{}|", format_expr_compact(&e.node)),
        Expr::Prob(e) => format!("Pr[{}]", format_expr_compact(&e.node)),
        Expr::InlineSample(e) => format!("<-$ {}", format_expr_compact(&e.node)),
        Expr::ListComp { elem, iter, .. } => {
            format!("[{} | _ in {}]", format_expr_compact(&elem.node), format_expr_compact(&iter.node))
        }
        Expr::SetComp { elem, iter, .. } => {
            format!("{{{} | _ in {}}}", format_expr_compact(&elem.node), format_expr_compact(&iter.node))
        }
        Expr::Range { start, end, inclusive } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}{sep}{}", format_expr_compact(&start.node), format_expr_compact(&end.node))
        }
        _ => "<expr>".to_string(),
    }
}
