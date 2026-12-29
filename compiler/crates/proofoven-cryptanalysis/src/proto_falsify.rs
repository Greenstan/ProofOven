use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_eval::{EvalOptions, EvalSession, Value};
use proofoven_ir::schemes::{canonical_method_role, SchemeInfo, SchemeKind};
use proofoven_ir::type_canon::{
    canonicalize_type, eval_const_u64, types_compatible, CanonType, ModSpec, TypeAliasTable,
};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, ProtoItem, TypedIr};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::witness::{make_witness_diagnostic, AccessModel, AttackGoal, AttackWitness};

/// Output of protocol, ZKP, nonce, and weak-primitive falsification over `TypedIr`.
#[derive(Debug, Default)]
pub struct ProtoFalsifyResult {
    pub witnesses: Vec<AttackWitness>,
    pub extra_diagnostics: Vec<DiagnosticEnvelope>,
}

/// Candidate `.oven` function to probe through `proofoven-eval`.
struct CandidateFn<'a> {
    /// Bare method name used in diagnostics / claim-scope matching.
    name: &'a str,
    /// Canonical qualified display name (`<Mod>.<Scheme>.<member>`) used for eval dispatch.
    dispatch_name: String,
    params: &'a [Param],
    ret: Option<&'a TypeExpr>,
    span: Span,
    param_canons: Vec<CanonType>,
    scheme: Option<SchemeCandidate>,
}

#[derive(Clone, Debug)]
struct SchemeCandidate {
    qualified_name: String,
    kind: Option<SchemeKind>,
    method_roles: BTreeMap<String, String>,
    keygen_dispatch: Option<String>,
    keygen_ret: Option<CanonType>,
    roles_key: Option<String>,
    roles_msg: Option<String>,
}

impl CandidateFn<'_> {
    fn method_role(&self) -> Option<&str> {
        let sc = self.scheme.as_ref()?;
        sc.method_roles.get(self.name).map(String::as_str)
    }

    fn scheme_note(&self) -> String {
        match &self.scheme {
            Some(sc) => {
                let kind = sc
                    .kind
                    .map(|k| format!(", kind {k:?}"))
                    .unwrap_or_default();
                format!(" (scheme `{}`{kind})", sc.qualified_name)
            }
            None => String::new(),
        }
    }
}

fn scheme_kind_from_ast(kinds: &[String], bounds: &[String]) -> Option<SchemeKind> {
    for raw in kinds.iter().chain(bounds.iter()) {
        let head = raw
            .split(['(', '[', '<'])
            .next()
            .unwrap_or(raw)
            .trim();
        let leaf = head.rsplit('.').next().unwrap_or(head).trim();
        let kind = match leaf.to_ascii_lowercase().as_str() {
            "symenc" | "ske" => Some(SchemeKind::SymEnc),
            "pke" => Some(SchemeKind::PKE),
            "kem" => Some(SchemeKind::KEM),
            "sig" | "signature" => Some(SchemeKind::Sig),
            "mac" => Some(SchemeKind::MAC),
            "hash" => Some(SchemeKind::Hash),
            "codec" => Some(SchemeKind::Codec),
            "blockcipher" | "prp" => Some(SchemeKind::BlockCipher),
            _ => None,
        };
        if kind.is_some() {
            return kind;
        }
    }
    None
}

fn collect_all_type_aliases(items: &[Spanned<TopDecl>], aliases: &mut TypeAliasTable) {
    for item in items {
        match &item.node {
            TopDecl::TypeAlias { name, target: Some(ty), .. } => {
                aliases.insert(name.clone(), ty.clone());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_all_type_aliases(body, aliases),
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_candidate_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    module_path: &[String],
    scheme: Option<&SchemeCandidate>,
    scheme_infos: &BTreeMap<String, &SchemeInfo>,
    aliases: &TypeAliasTable,
    out: &mut Vec<CandidateFn<'a>>,
    seen: &mut BTreeSet<String>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                let mut mp = module_path.to_vec();
                mp.push(name.clone());
                collect_candidate_fns(body, &mp, scheme, scheme_infos, aliases, out, seen);
            }
            TopDecl::Scheme {
                name, kinds, bounds, body, ..
            } => {
                let qualified_name = if module_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_path.join("."))
                };
                let info = scheme_infos.get(&qualified_name).copied();
                let kind = info
                    .and_then(|i| i.effective_kind.or_else(|| i.declared_kinds.first().copied()))
                    .or_else(|| scheme_kind_from_ast(kinds, bounds));
                let mut method_roles = BTreeMap::new();
                if let Some(info) = info {
                    for m in &info.methods {
                        if let Some(role) = &m.role_key {
                            method_roles.insert(m.name.clone(), role.clone());
                        }
                    }
                }
                for member in body {
                    if let TopDecl::Fn { name: mname, .. } = &member.node {
                        if let Some(role) = canonical_method_role(mname) {
                            method_roles
                                .entry(mname.clone())
                                .or_insert_with(|| role.to_string());
                        }
                    }
                }
                let keygen_method = info.and_then(|i| {
                    i.methods
                        .iter()
                        .find(|m| {
                            m.role_key.as_deref() == Some("keygen")
                                || matches!(m.name.as_str(), "keygen" | "gen")
                        })
                        .map(|m| (m.name.clone(), m.canon_ret.clone()))
                });
                let keygen_dispatch = keygen_method
                    .as_ref()
                    .map(|(name, _)| format!("{qualified_name}.{name}"));
                let keygen_ret = keygen_method.map(|(_, ret)| ret);
                let sc = SchemeCandidate {
                    qualified_name: qualified_name.clone(),
                    kind,
                    method_roles,
                    keygen_dispatch,
                    keygen_ret,
                    roles_key: info.and_then(|i| i.roles.as_ref()).and_then(|r| r.key.clone()),
                    roles_msg: info.and_then(|i| i.roles.as_ref()).and_then(|r| r.msg.clone()),
                };
                collect_candidate_fns(
                    body,
                    module_path,
                    Some(&sc),
                    scheme_infos,
                    aliases,
                    out,
                    seen,
                );
            }
            TopDecl::Fn {
                name, params, ret, ..
            } => {
                let dispatch_name = if let Some(sc) = scheme {
                    format!("{}.{}", sc.qualified_name, name)
                } else if module_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{}", module_path.join("."), name)
                };
                if !seen.insert(dispatch_name.clone()) {
                    continue;
                }
                let param_canons: Vec<CanonType> = params
                    .iter()
                    .map(|p| {
                        p.ty.as_ref()
                            .map(|t| canonicalize_type(t, aliases))
                            .unwrap_or(CanonType::Any)
                    })
                    .collect();
                let _ = ret;
                out.push(CandidateFn {
                    name: name.as_str(),
                    dispatch_name,
                    params: params.as_slice(),
                    ret: ret.as_ref(),
                    span: item.span,
                    param_canons,
                    scheme: scheme.cloned(),
                });
            }
            _ => {}
        }
    }
}

/// Run all L1 protocol, ZKP, Fiat-Shamir, nonce-reuse, and evaluator-backed cipher detectors.
pub fn falsify_protocols(ir: &TypedIr) -> ProtoFalsifyResult {
    let mut out = ProtoFalsifyResult::default();
    let proto_map: BTreeMap<&str, &ProtoItem> = ir
        .proto_items
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    let decls = collect_top_decls(&ir.ast.items);
    let mut fn_candidates: Vec<CandidateFn<'_>> = Vec::new();
    let mut seen_fns: BTreeSet<String> = BTreeSet::new();
    let scheme_infos: BTreeMap<String, &SchemeInfo> = ir
        .schemes
        .iter()
        .map(|s| (s.qualified_name.clone(), s))
        .collect();
    let mut aliases = TypeAliasTable::new();
    collect_all_type_aliases(&ir.ast.items, &mut aliases);
    collect_candidate_fns(
        &ir.ast.items,
        &[],
        None,
        &scheme_infos,
        &aliases,
        &mut fn_candidates,
        &mut seen_fns,
    );

    for decl in decls {
        match &decl.node {
            TopDecl::Protocol { name, params, requires, body, .. } => {
                let proto_item = proto_map.get(name.as_str()).copied();
                detect_replay(name, requires, body, proto_item, decl.span, &mut out.witnesses);
                detect_missing_zkp_vfy(name, body, decl.span, &mut out.witnesses);
                detect_frozen_heart_in_proto(name, params, body, decl.span, &mut out.witnesses);
                detect_nonce_reuse_in_proto(name, body, decl.span, &mut out);
            }
            TopDecl::Scenario { name, inputs, .. } => {
                detect_nonce_reuse_in_scenario(name, inputs, decl.span, &mut out);
            }
            TopDecl::Fn { name, params, ret, body, .. } => {
                let _ = (ret,);
                detect_frozen_heart_in_stmts(name, params, body, decl.span, &mut out.witnesses);
                detect_nonce_reuse_in_fn(name, body, decl.span, &mut out);
            }
            _ => {}
        }
    }

    if !fn_candidates.is_empty() {
        analyze_cipher_functions_via_eval(
            ir,
            &fn_candidates,
            &mut out.witnesses,
            &mut out.extra_diagnostics,
        );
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
        claimed_bound: None,
        goal: Some(AttackGoal::SoundnessBreak),
        access_model: Some(AccessModel::ActiveProtocol),
        queries: None,
        data_bytes: None,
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
// 2. Missing zkpVfy / missing ZKP witness detector (E_ZK_WITNESS_MISSING / W_MISSING_ZKP_VFY)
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
        "E_ZK_WITNESS_MISSING",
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
        claimed_bound: None,
        goal: Some(AttackGoal::SoundnessBreak),
        access_model: Some(AccessModel::ActiveProtocol),
        queries: None,
        data_bytes: None,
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
            claimed_bound: None,
            goal: Some(AttackGoal::Forgery),
            access_model: Some(AccessModel::ActiveProtocol),
            queries: None,
            data_bytes: None,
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
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::PassiveTranscript),
        queries: Some(2),
        data_bytes: None,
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
        if let InputBindKind::Coins { label, value, .. } = &inp.node.kind {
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
// 5. Evaluator-Backed Cipher Cryptanalysis Engine (Kerckhoffs-Honest)
// ---------------------------------------------------------------------------
//
// Zero name-based triggers: every `.oven` function is judged strictly by
// executing it in `proofoven-eval` and independently verifying every recovered
// key or distinguisher on fresh inputs (`reexecuted_verified: true`).

const CA_EVAL_SEED: u64 = 0x5052_4F4F_4643_4131;
const CA_EVAL_MAX_STEPS: usize = 200_000;
const CA_DISCOVERY_MAX_STEPS: usize = 1_000;
const CA_FEISTEL_INT_FN: &str = "__ca_splitmix64_f";
const CA_FEISTEL_RO_NAME: &str = "__ca_feistel_prf";
const CA_FEISTEL_INT_SRC: &str = r#"
fn __ca_splitmix64_f(x, k = 0):
  z = (x + k * 0x9e3779b97f4a7c15 + 0x517cc1b727220a95) & 0xffffffffffffffff
  z = ((z xor (z >> 30)) * 0xbf58476d1ce4e5b9) & 0xffffffffffffffff
  z = ((z xor (z >> 27)) * 0x94d049bb133111eb) & 0xffffffffffffffff
  return (z xor (z >> 31)) & 0xffffffffffffffff
"#;

const FEISTEL_RKEYS_U64: [u64; 8] = [
    0x0123_4567_89AB_CDEF,
    0xFEDC_BA98_7654_3210,
    0x0F1E_2D3C_4B5A_6978,
    0x89AB_CDEF_0123_4567,
    0xA5A5_5A5A_3C3C_C3C3,
    0x1357_9BDF_2468_ACE0,
    0xDEAD_BEEF_CAFE_BABE,
    0x3141_5926_5358_9793,
];

enum ProbeOutcome {
    Witness(AttackWitness),
    DecryptHelper,
    NoMatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FeistelRep {
    Int,
    Bytes8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FeistelShape {
    LRF,
    FBlockKeys,
    BlockFKeys,
    BlockKeysF,
    LRFKeys,
    FLRKeys,
    BlockKeys,
    KeysBlock,
    LRKeys,
    LR,
    BlockOnly,
}

#[derive(Debug, Clone)]
struct FeistelCandidate {
    /// Bare display name used in witness text / claim scoping.
    name: String,
    /// Canonical qualified dispatch name used for proofoven-eval calls.
    dispatch_name: String,
    /// Scheme provenance for witness naming (`scheme `Qualified``).
    scheme_note: String,
    span: Span,
    shape: FeistelShape,
    rep: FeistelRep,
    rkey_len: usize,
}

#[derive(Debug, Clone, Copy)]
struct EcbMode {
    use_bytes: bool,
    swapped: bool,
}

fn filter_ast_for_fallback(items: &[Spanned<TopDecl>]) -> Vec<Spanned<TopDecl>> {
    let mut kept = Vec::new();
    for item in items {
        match &item.node {
            TopDecl::Stmt(_) => {}
            TopDecl::Import(imps) => {
                let std_only: Vec<ImportItem> = imps
                    .iter()
                    .filter(|im| im.path.first().map(|s| s.as_str()) == Some("std"))
                    .cloned()
                    .collect();
                if !std_only.is_empty() {
                    kept.push(Spanned::new(TopDecl::Import(std_only), item.span));
                }
            }
            TopDecl::Module {
                attrs,
                name,
                params,
                body,
            } => {
                kept.push(Spanned::new(
                    TopDecl::Module {
                        attrs: attrs.clone(),
                        name: name.clone(),
                        params: params.clone(),
                        body: filter_ast_for_fallback(body),
                    },
                    item.span,
                ));
            }
            TopDecl::Scheme {
                attrs,
                name,
                params,
                kinds,
                bounds,
                body,
            } => {
                kept.push(Spanned::new(
                    TopDecl::Scheme {
                        attrs: attrs.clone(),
                        name: name.clone(),
                        params: params.clone(),
                        kinds: kinds.clone(),
                        bounds: bounds.clone(),
                        body: filter_ast_for_fallback(body),
                    },
                    item.span,
                ));
            }
            _ => kept.push(item.clone()),
        }
    }
    kept
}

fn build_eval_session(ast: &SourceFile) -> EvalSession {
    let make_session = || {
        let opts = EvalOptions {
            seed: CA_EVAL_SEED,
            max_steps: CA_EVAL_MAX_STEPS,
            allow_io: false,
            ..EvalOptions::default()
        };
        let mut s = EvalSession::new(opts);
        s.suppress_logs = true;
        s
    };

    let mut session = make_session();
    if session.load_file(ast).is_err() {
        // Fallback: load all declarations while skipping failing top-level statements / non-std imports.
        session = make_session();
        let filtered = SourceFile {
            source: ast.source.clone(),
            items: filter_ast_for_fallback(&ast.items),
        };
        let _ = session.load_file(&filtered);
    }

    // Register deterministic 64-bit nonlinear round function for Feistel probing.
    if let Ok(helper_ast) = proofoven_syntax::parse(CA_FEISTEL_INT_SRC) {
        let _ = session.load_file(&helper_ast);
    }
    session
        .stub_output_bytes
        .insert(CA_FEISTEL_RO_NAME.to_string(), 8);
    session
}

fn call_fn_bounded(session: &mut EvalSession, name: &str, args: Vec<Value>) -> Option<Value> {
    call_fn_with_budget(session, name, args, CA_EVAL_MAX_STEPS)
}

fn call_fn_with_budget(
    session: &mut EvalSession,
    name: &str,
    args: Vec<Value>,
    max_steps: usize,
) -> Option<Value> {
    let prev_max = session.opts.max_steps;
    session.opts.max_steps = max_steps;
    session.reset_step_budget();
    let res = session.call_fn(name, args);
    session.opts.max_steps = prev_max;
    if session.scopes.len() > 1 {
        session.scopes.truncate(1);
        session.frame_bases.clear();
        session.frame_bases.push(0);
    }
    res.ok()
}

fn analyze_cipher_functions_via_eval(
    ir: &TypedIr,
    candidates: &[CandidateFn<'_>],
    witnesses: &mut Vec<AttackWitness>,
    extra_diagnostics: &mut Vec<DiagnosticEnvelope>,
) {
    let mut session = build_eval_session(&ir.ast);
    let mut feistel_survivors: Vec<FeistelCandidate> = Vec::new();
    let mut ecb_broken: Vec<(String, EcbMode)> = Vec::new();
    let lambda_bits = find_lambda_bits(&ir.ast.items).unwrap_or(128);

    for cand in candidates {
        if cand.name == CA_FEISTEL_INT_FN {
            continue;
        }
        // Scheme dispatch is gated by declared kind + method role, never by method name
        // heuristics. Bare top-level/module functions retain their existing behavior.
        // A scheme `decrypt` method is excluded from one-sided cipher probes (it is an
        // inverse helper), but is still collected by the Feistel probe so 3-round
        // enc/dec pairs can be checked for the pairwise Luby-Rackoff CCA distinguisher.
        let is_scheme_decrypt =
            cand.scheme.is_some() && matches!(cand.method_role(), Some("decrypt"));
        if let Some(sc) = &cand.scheme {
            if let Some(kind) = sc.kind
                && !matches!(kind, SchemeKind::SymEnc | SchemeKind::BlockCipher)
            {
                continue;
            }
            if matches!(
                cand.method_role(),
                Some(
                    "keygen"
                        | "encapsulate"
                        | "decapsulate"
                        | "sign"
                        | "verify"
                        | "tag"
                        | "hash"
                        | "encode"
                        | "decode"
                )
            ) {
                continue;
            }
        }
        if !session.has_callable(&cand.dispatch_name) {
            continue;
        }

        if !is_scheme_decrypt {
            // 1. Repeating-key polyalphabetic / Vigenere (`BRK-20`, 1-query CPA + exact key recovery)
            match probe_vigenere_eval(&mut session, cand) {
                ProbeOutcome::Witness(mut w) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                ProbeOutcome::DecryptHelper => continue,
                ProbeOutcome::NoMatch => {}
            }

            // 2. Caesar / monoalphabetic shift (`BRK-19`, KPA + exhaustive key recovery)
            match probe_caesar_eval(&mut session, cand) {
                ProbeOutcome::Witness(mut w) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                ProbeOutcome::DecryptHelper => continue,
                ProbeOutcome::NoMatch => {}
            }
        }

        // 3. Feistel 1-round & 2-round CPA (`BRK-21`), collecting survivors for 3-round CCA
        match probe_feistel_cpa_eval(&mut session, cand) {
            FeistelCpaOutcome::Broken(mut w) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            FeistelCpaOutcome::Survivor(fc) => {
                feistel_survivors.push(fc);
                continue;
            }
            FeistelCpaOutcome::NotFeistel => {}
        }
        if is_scheme_decrypt {
            continue;
        }

        // 4. Generic bounded brute force (`BRK-22`) + type-derived keyspace warnings.
        if let Some(w) = probe_bounded_bruteforce_eval(
            &mut session,
            cand,
            witnesses,
            extra_diagnostics,
            lambda_bits,
        ) {
            let mut w = w;
            tag_scheme_witness(cand, &mut w);
            witnesses.push(w);
            continue;
        }

        // 5. Structural linear / affine / XOR-key known-plaintext recovery (`BRK-23`).
        if let Some(mut w) = probe_structural_linear_eval(&mut session, cand) {
            tag_scheme_witness(cand, &mut w);
            witnesses.push(w);
            continue;
        }

        // 6. Monoalphabetic substitution table recovery (`BRK-24`).
        if let Some(mut w) = probe_substitution_eval(&mut session, cand) {
            tag_scheme_witness(cand, &mut w);
            witnesses.push(w);
            continue;
        }

        // 7. ECB mode (`BRK-ECB`, 1-query 32-byte CPA distinguisher)
        if let Some((mut w, mode)) = probe_ecb_eval(&mut session, cand, &ecb_broken) {
            ecb_broken.push((cand.dispatch_name.clone(), mode));
            tag_scheme_witness(cand, &mut w);
            witnesses.push(w);
        }
    }

    // 8. Pairwise 3-round Feistel Luby-Rackoff CCA distinguisher (`BRK-21-CCA`, 3 queries)
    if feistel_survivors.len() >= 2 {
        probe_feistel_cca_pairs_eval(&mut session, &feistel_survivors, witnesses);
    }
}

// ---------------------------------------------------------------------------
// 5a. Value Conversion Helpers
// ---------------------------------------------------------------------------

fn value_to_z26_vec(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                let n = match x {
                    Value::Int(i) => *i,
                    Value::Byte(b) => *b as i128,
                    Value::ModInt { val, .. } => val.to_i128()?,
                    _ => return None,
                };
                if !(0..26).contains(&n) {
                    return None;
                }
                out.push(n as u8);
            }
            Some(out)
        }
        _ => None,
    }
}

fn value_to_ascii_z26_vec(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::Str(s) => {
            if s.is_empty() || !s.bytes().all(|b| b.is_ascii_alphabetic()) {
                return None;
            }
            Some(
                s.bytes()
                    .map(|b| b.to_ascii_uppercase() - b'A')
                    .collect(),
            )
        }
        Value::Bytes(bs) => {
            if bs.is_empty() || !bs.iter().all(|b| b.is_ascii_alphabetic()) {
                return None;
            }
            Some(
                bs.iter()
                    .map(|b| b.to_ascii_uppercase() - b'A')
                    .collect(),
            )
        }
        _ => None,
    }
}

fn z26_list_val(xs: &[u8]) -> Value {
    Value::List(xs.iter().map(|&b| Value::Int(b as i128)).collect())
}

fn z26_to_upper_string(xs: &[u8]) -> String {
    xs.iter().map(|&b| (b'A' + (b % 26)) as char).collect()
}

fn uniform_z26_shift(pt: &[u8], ct: &[u8]) -> Option<u8> {
    if pt.is_empty() || pt.len() != ct.len() {
        return None;
    }
    let s = (ct[0] + 26 - (pt[0] % 26)) % 26;
    if pt
        .iter()
        .zip(ct.iter())
        .all(|(&p, &c)| (p + s) % 26 == c)
    {
        Some(s)
    } else {
        None
    }
}

fn value_to_byte_vec(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::Bytes(bs) => Some(bs.clone()),
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                match x {
                    Value::Byte(b) => out.push(*b),
                    Value::Int(n) if (0..=255).contains(n) => out.push(*n as u8),
                    _ => return None,
                }
            }
            Some(out)
        }
        _ => None,
    }
}

fn value_to_u64(v: &Value) -> Option<u64> {
    match v {
        Value::Int(n) if *n >= 0 && *n <= u64::MAX as i128 => Some(*n as u64),
        Value::Byte(b) => Some(*b as u64),
        Value::GfElem { val, .. } => Some(*val),
        Value::BigInt(b) => b.to_u64(),
        Value::Bytes(bs) if !bs.is_empty() && bs.len() <= 8 => {
            let mut buf = [0u8; 8];
            let offset = 8 - bs.len();
            buf[offset..].copy_from_slice(bs);
            Some(u64::from_be_bytes(buf))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// 5b. Repeating-Key Polyalphabetic / Vigenere (`BRK-20`)
// ---------------------------------------------------------------------------

fn probe_vigenere_eval(session: &mut EvalSession, cand: &CandidateFn<'_>) -> ProbeOutcome {
    const KEY: [u8; 5] = [11, 4, 12, 14, 13]; // "LEMON"
    const M0: [u8; 20] = [0; 20];
    const M1: [u8; 20] = [
        3, 17, 9, 24, 1, 14, 7, 22, 5, 19, 11, 0, 25, 8, 16, 4, 13, 21, 6, 10,
    ];
    const M_FRESH: [u8; 10] = [7, 4, 11, 11, 14, 22, 14, 17, 11, 3]; // "HELLOWORLD"

    if cand.params.len() == 2 {
        // Mode 1: Z_26 integer lists — try `(pt, key)` then `(key, pt)`.
        for swapped in [false, true] {
            let call_z26 = |sess: &mut EvalSession, pt: &[u8], k: &[u8]| -> Option<Vec<u8>> {
                let args = if swapped {
                    vec![z26_list_val(k), z26_list_val(pt)]
                } else {
                    vec![z26_list_val(pt), z26_list_val(k)]
                };
                let val = call_fn_bounded(sess, &cand.dispatch_name, args)?;
                value_to_z26_vec(&val)
            };

            let outcome = check_vigenere_two_arg(
                session,
                cand,
                &KEY,
                &M0,
                &M1,
                &M_FRESH,
                "Z_26 list",
                call_z26,
            );
            if !matches!(outcome, ProbeOutcome::NoMatch) {
                return outcome;
            }
        }

        // Mode 2: ASCII `Str` or `Bytes` (e.g. `poly_shift_encrypt("AAAA...", "LEMON")`).
        for use_bytes in [false, true] {
            for swapped in [false, true] {
                let make_val = |xs: &[u8]| -> Value {
                    let s = z26_to_upper_string(xs);
                    if use_bytes {
                        Value::Bytes(s.into_bytes())
                    } else {
                        Value::Str(s)
                    }
                };
                let call_ascii = |sess: &mut EvalSession, pt: &[u8], k: &[u8]| -> Option<Vec<u8>> {
                    let args = if swapped {
                        vec![make_val(k), make_val(pt)]
                    } else {
                        vec![make_val(pt), make_val(k)]
                    };
                    let val = call_fn_bounded(sess, &cand.dispatch_name, args)?;
                    value_to_ascii_z26_vec(&val)
                };
                let label = if use_bytes { "ASCII Bytes" } else { "ASCII Str" };
                let outcome = check_vigenere_two_arg(
                    session,
                    cand,
                    &KEY,
                    &M0,
                    &M1,
                    &M_FRESH,
                    label,
                    call_ascii,
                );
                if !matches!(outcome, ProbeOutcome::NoMatch) {
                    return outcome;
                }
            }
        }
    } else if cand.params.len() == 1 {
        // 1-arg fixed repeating-key polyalphabetic function `f(pt)` over Z_26.
        const M0_24: [u8; 24] = [0; 24];
        const M0_B: [u8; 24] = [5; 24];
        const M1_24: [u8; 24] = [
            3, 17, 9, 24, 1, 14, 7, 22, 5, 19, 11, 0, 25, 8, 16, 4, 13, 21, 6, 10, 2, 15, 23, 12,
        ];
        if let Some(val0) = call_fn_bounded(session, &cand.dispatch_name, vec![z26_list_val(&M0_24)]) {
            if let Some(ct0) = value_to_z26_vec(&val0) {
                if ct0.len() == 24 {
                    if let Some(period) = (2..=6).find(|&p| {
                        (0..24 - p).all(|i| ct0[i] == ct0[i + p])
                            && ct0[..p].iter().any(|&x| x != ct0[0])
                    }) {
                        let ct1 = call_fn_bounded(session, &cand.dispatch_name, vec![z26_list_val(&M1_24)])
                            .and_then(|v| value_to_z26_vec(&v));
                        let ct_b = call_fn_bounded(session, &cand.dispatch_name, vec![z26_list_val(&M0_B)])
                            .and_then(|v| value_to_z26_vec(&v));
                        if let (Some(ct1), Some(ct_b)) = (ct1, ct_b) {
                            let m1_not_periodic = ct1.len() == 24
                                && ct1 != M1_24
                                && ct1 != ct0
                                && (0..24 - period).any(|i| ct1[i] != ct1[i + period]);
                            let mb_periodic = ct_b.len() == 24
                                && ct_b != ct0
                                && (0..24 - period).all(|i| ct_b[i] == ct_b[i + period]);
                            if m1_not_periodic && mb_periodic {
                                let additive = (0..24).all(|i| ct_b[i] == (5 + ct0[i]) % 26);
                                let key_str = z26_to_upper_string(&ct0[..period]);
                                let summary = format!(
                                    "Repeating-key polyalphabetic cipher `{}` broken by 1-query CPA distinguisher via proofoven-eval (period={period}, key=\"{key_str}\").",
                                    cand.name
                                );
                                let repairs = vigenere_repairs();
                                let diag = make_witness_diagnostic(
                                    "E_CA_ATTACK_VERIFIED",
                                    OvenVerdict::Burnt,
                                    cand.span,
                                    summary.clone(),
                                    BurnCause::AttackWitness,
                                    "BRK-20",
                                    &repairs,
                                );
                                return ProbeOutcome::Witness(AttackWitness {
                                    attack_id: "BRK-20".to_string(),
                                    attack_class: if additive {
                                        "KeyRecovery".to_string()
                                    } else {
                                        "Distinguisher".to_string()
                                    },
                                    target_name: cand.name.to_string(),
                                    summary,
                                    reexecuted_verified: true,
                                    trace_steps: vec![
                                        format!("Execute `{}([0; 24])` in proofoven-eval -> exact period {period} output", cand.name),
                                        format!("Execute control query `{}(m1)` -> non-periodic output (1-query CPA Adv = 1.0)", cand.name),
                                        format!("Re-execute fresh query `{}([5; 24])` -> period {period} preserved -> VERIFIED", cand.name),
                                    ],
                                    recovered_secret: if additive { Some(key_str) } else { None },
                                    observed_advantage: Some(1.0),
                                    claimed_bound: None,
                                    goal: Some(if additive {
                                        AttackGoal::KeyRecovery
                                    } else {
                                        AttackGoal::Distinguisher
                                    }),
                                    access_model: Some(AccessModel::ChosenPlaintext),
                                    queries: Some(1),
                                    data_bytes: Some(24),
                                    repair_recipe: repairs,
                                    diagnostic: diag,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    ProbeOutcome::NoMatch
}

#[allow(clippy::too_many_arguments)]
fn check_vigenere_two_arg<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    key: &[u8; 5],
    m0: &[u8; 20],
    m1: &[u8; 20],
    m_fresh: &[u8; 10],
    mode_label: &str,
    call: F,
) -> ProbeOutcome
where
    F: Fn(&mut EvalSession, &[u8], &[u8]) -> Option<Vec<u8>>,
{
    let Some(ct0) = call(session, m0, key) else {
        return ProbeOutcome::NoMatch;
    };
    if ct0.len() != 20 {
        return ProbeOutcome::NoMatch;
    }
    let exact_period_5 = (0..15).all(|i| ct0[i] == ct0[i + 5]);
    let non_constant = ct0[..5].iter().any(|&x| x != ct0[0]);
    if !exact_period_5 || !non_constant {
        return ProbeOutcome::NoMatch;
    }

    let Some(ct1) = call(session, m1, key) else {
        return ProbeOutcome::NoMatch;
    };
    if ct1.len() != 20 || ct1 == m1 || ct1 == ct0 {
        return ProbeOutcome::NoMatch;
    }
    let m1_not_period_5 = (0..15).any(|i| ct1[i] != ct1[i + 5]);
    if !m1_not_period_5 {
        return ProbeOutcome::NoMatch;
    }

    // Filter out subtraction-inverse decryption helpers `(ct - k) % 26`.
    let is_neg_key = (0..5).all(|i| ct0[i] == (26 - key[i]) % 26);
    if is_neg_key {
        let add_ct: Vec<u8> = m_fresh
            .iter()
            .enumerate()
            .map(|(i, &p)| (p + key[i % 5]) % 26)
            .collect();
        if call(session, &add_ct, key).as_deref() == Some(m_fresh.as_slice()) {
            return ProbeOutcome::DecryptHelper;
        }
    }

    let k_hat = &ct0[..5];
    let key_str = z26_to_upper_string(k_hat);

    // Exact additive key recovery: `k_hat == key`.
    if k_hat == key {
        let Some(ct_fresh) = call(session, m_fresh, key) else {
            return ProbeOutcome::NoMatch;
        };
        let Some(ct_fresh_hat) = call(session, m_fresh, k_hat) else {
            return ProbeOutcome::NoMatch;
        };
        if ct_fresh.len() != m_fresh.len() || ct_fresh == m_fresh || ct_fresh_hat != ct_fresh {
            return ProbeOutcome::NoMatch;
        }

        let summary = format!(
            "Repeating-key Vigenere cipher `{}` broken via proofoven-eval 1-query CPA distinguisher + exact key recovery: recovered key \"{key_str}\" ({mode_label}, Adv = 1.0).",
            cand.name
        );
        let repairs = vigenere_repairs();
        let diag = make_witness_diagnostic(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            cand.span,
            summary.clone(),
            BurnCause::AttackWitness,
            "BRK-20",
            &repairs,
        );
        return ProbeOutcome::Witness(AttackWitness {
            attack_id: "BRK-20".to_string(),
            attack_class: "KeyRecovery".to_string(),
            target_name: cand.name.to_string(),
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!("Execute `{}(m0=[0;20], k={key:?})` in proofoven-eval ({mode_label}) -> exact period-5 ciphertext ct0[0..5]={k_hat:?}", cand.name),
                format!("Execute control query `{}(m1, k)` -> non-periodic ciphertext (1-query IND-CPA Adv = 1.0)", cand.name),
                format!("Recover key k_hat = ct0[0..5] = \"{key_str}\" == k"),
                format!("Re-execute fresh plaintext `{}(m_fresh, k_hat) == {}(m_fresh, k)` != m_fresh -> VERIFIED", cand.name, cand.name),
            ],
            recovered_secret: Some(key_str),
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: Some(AttackGoal::KeyRecovery),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(1),
            data_bytes: Some(20),
            repair_recipe: repairs,
            diagnostic: diag,
        });
    }

    // Non-additive repeating period-5 polyalphabetic cipher: still a verified 1-query CPA distinguisher.
    const M0_B: [u8; 20] = [5; 20];
    let Some(ct0_b) = call(session, &M0_B, key) else {
        return ProbeOutcome::NoMatch;
    };
    if ct0_b.len() != 20
        || ct0_b == ct0
        || !(0..15).all(|i| ct0_b[i] == ct0_b[i + 5])
        || !ct0_b[..5].iter().any(|&x| x != ct0_b[0])
    {
        return ProbeOutcome::NoMatch;
    }

    let summary = format!(
        "Repeating-key polyalphabetic cipher `{}` broken via proofoven-eval 1-query CPA distinguisher: constant plaintext leaks exact period 5 ({mode_label}, Adv = 1.0).",
        cand.name
    );
    let repairs = vigenere_repairs();
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-20",
        &repairs,
    );
    ProbeOutcome::Witness(AttackWitness {
        attack_id: "BRK-20".to_string(),
        attack_class: "Distinguisher".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Execute `{}(m0=[0;20], k)` in proofoven-eval ({mode_label}) -> exact period-5 ciphertext", cand.name),
            format!("Execute control query `{}(m1, k)` -> non-periodic ciphertext (1-query IND-CPA Adv = 1.0)", cand.name),
            format!("Re-execute fresh constant query `{}([5;20], k)` -> exact period-5 ciphertext != ct0 -> VERIFIED", cand.name),
        ],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::Distinguisher),
        access_model: Some(AccessModel::ChosenPlaintext),
        queries: Some(1),
        data_bytes: Some(20),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

fn vigenere_repairs() -> Vec<String> {
    vec![
        "Do not reuse keys across positions (`|key|` must be >= `|pt|` with fresh uniform randomness for one-time-pad secrecy).".to_string(),
        "Replace with a modern AEAD cipher (e.g., ChaCha20-Poly1305 or AES-256-GCM) with unique nonces.".to_string(),
    ]
}

// ---------------------------------------------------------------------------
// 5c. Caesar / Monoalphabetic Shift (`BRK-19`)
// ---------------------------------------------------------------------------

fn probe_caesar_eval(session: &mut EvalSession, cand: &CandidateFn<'_>) -> ProbeOutcome {
    const PT: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    const M_FRESH: [u8; 4] = [19, 4, 18, 19]; // "TEST"

    if cand.params.len() == 2 {
        // Mode 1: Z_26 integer list `(pt, k)`.
        let res_list = check_caesar_two_arg(
            session,
            cand,
            &PT,
            &M_FRESH,
            "Z_26 list",
            |sess, pt, k| {
                let val = call_fn_bounded(
                    sess,
                    &cand.dispatch_name,
                    vec![z26_list_val(pt), Value::Int(k as i128)],
                )?;
                value_to_z26_vec(&val)
            },
        );
        if !matches!(res_list, ProbeOutcome::NoMatch) {
            return res_list;
        }

        // Mode 2: ASCII `Str` `(pt, k)`.
        let res_str = check_caesar_two_arg(
            session,
            cand,
            &PT,
            &M_FRESH,
            "ASCII Str",
            |sess, pt, k| {
                let val = call_fn_bounded(
                    sess,
                    &cand.dispatch_name,
                    vec![Value::Str(z26_to_upper_string(pt)), Value::Int(k as i128)],
                )?;
                value_to_ascii_z26_vec(&val)
            },
        );
        if !matches!(res_str, ProbeOutcome::NoMatch) {
            return res_str;
        }
    } else if cand.params.len() == 1 {
        // 1-arg fixed-shift Caesar `(pt)` on Z_26 list or ASCII Str.
        for use_str in [false, true] {
            let call_one = |sess: &mut EvalSession, pt: &[u8]| -> Option<Vec<u8>> {
                let arg = if use_str {
                    Value::Str(z26_to_upper_string(pt))
                } else {
                    z26_list_val(pt)
                };
                let val = call_fn_bounded(sess, &cand.dispatch_name, vec![arg])?;
                if use_str {
                    value_to_ascii_z26_vec(&val)
                } else {
                    value_to_z26_vec(&val)
                }
            };
            let Some(ct) = call_one(session, &PT) else {
                continue;
            };
            let Some(shift) = uniform_z26_shift(&PT, &ct) else {
                continue;
            };
            if shift == 0 {
                continue;
            }
            let Some(ct_fresh) = call_one(session, &M_FRESH) else {
                continue;
            };
            if ct_fresh == M_FRESH || uniform_z26_shift(&M_FRESH, &ct_fresh) != Some(shift) {
                continue;
            }
            let mode_label = if use_str { "ASCII Str" } else { "Z_26 list" };
            return ProbeOutcome::Witness(build_caesar_eval_witness(
                cand,
                shift,
                mode_label,
                vec![
                    format!("Execute `{}(pt={PT:?})` in proofoven-eval ({mode_label}) -> uniform shift +{shift} mod 26", cand.name),
                    format!("Re-execute fresh input `{}(m_fresh={M_FRESH:?})` -> exact shift +{shift} mod 26 (!= m_fresh) -> VERIFIED", cand.name),
                ],
            ));
        }
    }

    ProbeOutcome::NoMatch
}

fn check_caesar_two_arg<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    pt: &[u8; 8],
    m_fresh: &[u8; 4],
    mode_label: &str,
    call: F,
) -> ProbeOutcome
where
    F: Fn(&mut EvalSession, &[u8], u8) -> Option<Vec<u8>>,
{
    let Some(ct7) = call(session, pt, 7) else {
        return ProbeOutcome::NoMatch;
    };
    let Some(s7) = uniform_z26_shift(pt, &ct7) else {
        return ProbeOutcome::NoMatch;
    };
    let Some(ct13) = call(session, pt, 13) else {
        return ProbeOutcome::NoMatch;
    };
    let Some(s13) = uniform_z26_shift(pt, &ct13) else {
        return ProbeOutcome::NoMatch;
    };

    // Skip decryption helpers `(c - k) % 26` (where k=7 gives +19 and k=13 gives +13).
    if s7 == 19 && s13 == 13 {
        return ProbeOutcome::DecryptHelper;
    }

    // Keyed Caesar: `f(pt, 7)` shifts by +7 and `f(pt, 13)` shifts by +13.
    if s7 == 7 && s13 == 13 {
        let mut matches = Vec::new();
        for s in 0u8..26 {
            if call(session, pt, s).as_deref() == Some(ct7.as_slice()) {
                matches.push(s);
            }
        }
        if matches.as_slice() != [7] {
            return ProbeOutcome::NoMatch;
        }
        let Some(ct_fresh) = call(session, m_fresh, 7) else {
            return ProbeOutcome::NoMatch;
        };
        if ct_fresh == m_fresh || uniform_z26_shift(m_fresh, &ct_fresh) != Some(7) {
            return ProbeOutcome::NoMatch;
        }
        return ProbeOutcome::Witness(build_caesar_eval_witness(
            cand,
            7,
            mode_label,
            vec![
                format!("Execute `{}(pt, 7)` and `{}(pt, 13)` in proofoven-eval ({mode_label}) -> exact additive shifts +7 and +13 mod 26", cand.name, cand.name),
                format!("Exhaustive key search s in 0..26 via `{}(pt, s) == ct` uniquely recovers shift=7", cand.name),
                format!("Re-execute fresh input `{}(m_fresh={m_fresh:?}, 7)` -> {ct_fresh:?} != m_fresh -> VERIFIED", cand.name),
            ],
        ));
    }

    // 2-arg fixed-shift Caesar ignoring `k` (e.g., `fn mystery_a(msg, k): [(ch + 7) % 26 | ch in msg]`).
    if s7 == s13 && s7 != 0 {
        let shift = s7;
        let Some(ct_fresh) = call(session, m_fresh, 13) else {
            return ProbeOutcome::NoMatch;
        };
        if ct_fresh == m_fresh || uniform_z26_shift(m_fresh, &ct_fresh) != Some(shift) {
            return ProbeOutcome::NoMatch;
        }
        return ProbeOutcome::Witness(build_caesar_eval_witness(
            cand,
            shift,
            mode_label,
            vec![
                format!("Execute `{}(pt, 7)` and `{}(pt, 13)` in proofoven-eval ({mode_label}) -> fixed monoalphabetic shift +{shift} mod 26", cand.name, cand.name),
                format!("Re-execute fresh input `{}(m_fresh={m_fresh:?}, 13)` -> exact shift +{shift} mod 26 (!= m_fresh) -> VERIFIED", cand.name),
            ],
        ));
    }

    ProbeOutcome::NoMatch
}

fn build_caesar_eval_witness(
    cand: &CandidateFn<'_>,
    shift: u8,
    mode_label: &str,
    trace_steps: Vec<String>,
) -> AttackWitness {
    let ks = resolve_key_msg_indices(cand).and_then(|(k, _)| candidate_keyspace(cand, k));
    let (total_desc, log2_desc) = match ks.as_ref() {
        Some(ks) => {
            let total = ks
                .total_u128
                .map(|t| t.to_string())
                .unwrap_or_else(|| format!("2^{}", fmt_log2(ks)));
            let log2 = ks
                .exact_pow2_bits
                .map(|b| b.to_string())
                .unwrap_or_else(|| format!("{:.4}", ks.log2));
            (total, log2)
        }
        None => ("26".to_string(), format!("{:.4}", 26f64.log2())),
    };
    let ks_text = format!(
        "Measured keyspace size {total_desc} provides only log2|K| = {log2_desc} bits of security."
    );
    let summary = format!(
        "Caesar / monoalphabetic shift cipher `{}` broken via proofoven-eval exhaustive key search: recovered shift={shift} ({mode_label}, Adv = 1.0; {ks_text}).",
        cand.name
    );
    let repairs = vec![
        "Replace Caesar shift cipher with an IND-CPA / AEAD scheme (e.g., AES-256-GCM or ChaCha20-Poly1305).".to_string(),
        ks_text,
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-19",
        &repairs,
    );
    AttackWitness {
        attack_id: "BRK-19".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps,
        recovered_secret: Some(format!("shift={shift}")),
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(1),
        data_bytes: Some(8),
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

// ---------------------------------------------------------------------------
// 5d. Feistel 1r/2r CPA (`BRK-21`) & 3r Luby-Rackoff CCA (`BRK-21-CCA`)
// ---------------------------------------------------------------------------

enum FeistelCpaOutcome {
    Broken(AttackWitness),
    Survivor(FeistelCandidate),
    NotFeistel,
}

fn feistel_shapes_for_arity(arity: usize) -> &'static [FeistelShape] {
    match arity {
        1 => &[FeistelShape::BlockOnly],
        2 => &[
            FeistelShape::BlockKeys,
            FeistelShape::KeysBlock,
            FeistelShape::LR,
        ],
        3 => &[
            FeistelShape::LRF,
            FeistelShape::FBlockKeys,
            FeistelShape::BlockFKeys,
            FeistelShape::BlockKeysF,
            FeistelShape::LRKeys,
        ],
        4 => &[FeistelShape::LRFKeys, FeistelShape::FLRKeys],
        _ => &[],
    }
}

fn shape_uses_rkeys(shape: FeistelShape) -> bool {
    matches!(
        shape,
        FeistelShape::FBlockKeys
            | FeistelShape::BlockFKeys
            | FeistelShape::BlockKeysF
            | FeistelShape::LRFKeys
            | FeistelShape::FLRKeys
            | FeistelShape::BlockKeys
            | FeistelShape::KeysBlock
            | FeistelShape::LRKeys
    )
}

fn make_feistel_word(val: u64, rep: FeistelRep) -> Value {
    match rep {
        FeistelRep::Int => Value::Int(val as i128),
        FeistelRep::Bytes8 => Value::Bytes(val.to_be_bytes().to_vec()),
    }
}

fn make_feistel_round_fn(rep: FeistelRep) -> Value {
    match rep {
        FeistelRep::Int => Value::BuiltinFn(format!("fn:{CA_FEISTEL_INT_FN}")),
        FeistelRep::Bytes8 => Value::BuiltinFn(format!("RO:{CA_FEISTEL_RO_NAME}")),
    }
}

fn make_feistel_rkeys(rep: FeistelRep, count: usize) -> Value {
    Value::List(
        FEISTEL_RKEYS_U64
            .iter()
            .take(count)
            .map(|&k| make_feistel_word(k, rep))
            .collect(),
    )
}

fn eval_feistel_block(
    session: &mut EvalSession,
    fn_name: &str,
    shape: FeistelShape,
    rep: FeistelRep,
    rkey_len: usize,
    l: u64,
    r: u64,
) -> Option<(u64, u64)> {
    eval_feistel_block_with_budget(session, fn_name, shape, rep, rkey_len, l, r, CA_EVAL_MAX_STEPS)
}

#[allow(clippy::too_many_arguments)]
fn eval_feistel_block_with_budget(
    session: &mut EvalSession,
    fn_name: &str,
    shape: FeistelShape,
    rep: FeistelRep,
    rkey_len: usize,
    l: u64,
    r: u64,
    max_steps: usize,
) -> Option<(u64, u64)> {
    let lv = make_feistel_word(l, rep);
    let rv = make_feistel_word(r, rep);
    let blk = Value::Tuple(vec![lv.clone(), rv.clone()]);
    let fval = make_feistel_round_fn(rep);
    let rkeys = make_feistel_rkeys(rep, rkey_len);

    let args = match shape {
        FeistelShape::LRF => vec![lv, rv, fval],
        FeistelShape::FBlockKeys => vec![fval, blk, rkeys],
        FeistelShape::BlockFKeys => vec![blk, fval, rkeys],
        FeistelShape::BlockKeysF => vec![blk, rkeys, fval],
        FeistelShape::LRFKeys => vec![lv, rv, fval, rkeys],
        FeistelShape::FLRKeys => vec![fval, lv, rv, rkeys],
        FeistelShape::BlockKeys => vec![blk, rkeys],
        FeistelShape::KeysBlock => vec![rkeys, blk],
        FeistelShape::LRKeys => vec![lv, rv, rkeys],
        FeistelShape::LR => vec![lv, rv],
        FeistelShape::BlockOnly => vec![blk],
    };

    let out = call_fn_with_budget(session, fn_name, args, max_steps)?;
    let Value::Tuple(xs) = out else {
        return None;
    };
    if xs.len() != 2 {
        return None;
    }
    Some((value_to_u64(&xs[0])?, value_to_u64(&xs[1])?))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamKind {
    Unknown,
    WordInt,
    WordBytes,
    BlockTuple(bool /* is_bytes */),
    KeyList,
    FnArg,
    Other,
}

fn classify_feistel_param(ty: Option<&TypeExpr>) -> ParamKind {
    let Some(ty) = ty else {
        return ParamKind::Unknown;
    };
    match ty {
        TypeExpr::Bits(_) | TypeExpr::Word(_) => ParamKind::WordInt,
        TypeExpr::Named { path, .. } => match path.last().map(String::as_str) {
            Some("Bytes" | "Hex") => ParamKind::WordBytes,
            Some("Int" | "Nat" | "U64" | "Word64") => ParamKind::WordInt,
            _ => ParamKind::Other,
        },
        TypeExpr::Tuple(elems) if elems.len() == 2 => {
            let is_bytes = matches!(
                (classify_feistel_param(Some(&elems[0])), classify_feistel_param(Some(&elems[1]))),
                (ParamKind::WordBytes, ParamKind::WordBytes)
            );
            let is_word = matches!(
                (classify_feistel_param(Some(&elems[0])), classify_feistel_param(Some(&elems[1]))),
                (ParamKind::WordInt, ParamKind::WordInt)
                    | (ParamKind::WordBytes, ParamKind::WordBytes)
                    | (ParamKind::Unknown, _)
                    | (_, ParamKind::Unknown)
            );
            if is_word {
                ParamKind::BlockTuple(is_bytes)
            } else {
                ParamKind::Other
            }
        }
        TypeExpr::Array { .. } => ParamKind::KeyList,
        TypeExpr::Fn { .. } => ParamKind::FnArg,
        _ => ParamKind::Other,
    }
}

fn slot_accepts(kind: ParamKind, expect: ExpectedSlot, rep: FeistelRep) -> bool {
    match kind {
        ParamKind::Unknown => true,
        ParamKind::WordInt => matches!(expect, ExpectedSlot::Word) && rep == FeistelRep::Int,
        ParamKind::WordBytes => matches!(expect, ExpectedSlot::Word) && rep == FeistelRep::Bytes8,
        ParamKind::BlockTuple(is_bytes) => {
            matches!(expect, ExpectedSlot::Block)
                && if is_bytes {
                    rep == FeistelRep::Bytes8
                } else {
                    rep == FeistelRep::Int
                }
        }
        ParamKind::KeyList => matches!(expect, ExpectedSlot::Keys),
        ParamKind::FnArg => matches!(expect, ExpectedSlot::Fn),
        ParamKind::Other => false,
    }
}

#[derive(Clone, Copy, Debug)]
enum ExpectedSlot {
    Word,
    Block,
    Keys,
    Fn,
}

fn shape_matches_params(shape: FeistelShape, params: &[Param], rep: FeistelRep) -> bool {
    use ExpectedSlot::*;
    let expected: &[ExpectedSlot] = match shape {
        FeistelShape::LRF => &[Word, Word, Fn],
        FeistelShape::FBlockKeys => &[Fn, Block, Keys],
        FeistelShape::BlockFKeys => &[Block, Fn, Keys],
        FeistelShape::BlockKeysF => &[Block, Keys, Fn],
        FeistelShape::LRFKeys => &[Word, Word, Fn, Keys],
        FeistelShape::FLRKeys => &[Fn, Word, Word, Keys],
        FeistelShape::BlockKeys => &[Block, Keys],
        FeistelShape::KeysBlock => &[Keys, Block],
        FeistelShape::LRKeys => &[Word, Word, Keys],
        FeistelShape::LR => &[Word, Word],
        FeistelShape::BlockOnly => &[Block],
    };
    if params.len() != expected.len() {
        return false;
    }
    params
        .iter()
        .zip(expected.iter())
        .all(|(p, &slot)| slot_accepts(classify_feistel_param(p.ty.as_ref()), slot, rep))
}

fn prefer_bytes_rep(params: &[Param]) -> bool {
    params.iter().any(|p| {
        p.ty.as_ref().is_some_and(|ty| {
            let dbg = format!("{ty:?}");
            dbg.contains("Bits") || dbg.contains("Bytes")
        })
    })
}

fn ret_may_be_feistel_block(ret: Option<&TypeExpr>) -> bool {
    match ret {
        None => true,
        Some(TypeExpr::Tuple(elems)) => elems.len() == 2,
        Some(TypeExpr::Named { path, .. }) => matches!(
            path.last().map(String::as_str),
            Some("Tuple" | "Block" | "Any" | "_")
        ),
        Some(_) => false,
    }
}

fn discover_feistel_binding(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
) -> Option<FeistelCandidate> {
    if !ret_may_be_feistel_block(cand.ret) {
        return None;
    }
    let shapes = feistel_shapes_for_arity(cand.params.len());
    if shapes.is_empty() {
        return None;
    }

    let reps = if prefer_bytes_rep(cand.params) {
        [FeistelRep::Bytes8, FeistelRep::Int]
    } else {
        [FeistelRep::Int, FeistelRep::Bytes8]
    };

    const P1: (u64, u64) = (0x1122_3344_5566_7788, 0x99AA_BBCC_DDEE_FF01);
    const P2: (u64, u64) = (0xCAFE_BABE_1234_5678, 0xDEAD_BEEF_8765_4321);

    for &shape in shapes {
        let rkey_lens: &[usize] = if shape_uses_rkeys(shape) {
            &[8, 4, 3, 2, 1]
        } else {
            &[0]
        };
        for &rep in &reps {
            if !shape_matches_params(shape, cand.params, rep) {
                continue;
            }
            for &rk_len in rkey_lens {
                let Some(c1) = eval_feistel_block_with_budget(
                    session,
                    &cand.dispatch_name,
                    shape,
                    rep,
                    rk_len,
                    P1.0,
                    P1.1,
                    CA_DISCOVERY_MAX_STEPS,
                ) else {
                    continue;
                };
                if c1 == P1 {
                    continue;
                }
                let Some(c2) = eval_feistel_block_with_budget(
                    session,
                    &cand.dispatch_name,
                    shape,
                    rep,
                    rk_len,
                    P2.0,
                    P2.1,
                    CA_DISCOVERY_MAX_STEPS,
                ) else {
                    continue;
                };
                if c2 == P2 || c2 == c1 {
                    continue;
                }
                return Some(FeistelCandidate {
                    name: cand.name.to_string(),
                    dispatch_name: cand.dispatch_name.clone(),
                    scheme_note: cand.scheme_note(),
                    span: cand.span,
                    shape,
                    rep,
                    rkey_len: rk_len,
                });
            }
        }
    }
    None
}

fn probe_feistel_cpa_eval(session: &mut EvalSession, cand: &CandidateFn<'_>) -> FeistelCpaOutcome {
    let Some(fc) = discover_feistel_binding(session, cand) else {
        return FeistelCpaOutcome::NotFeistel;
    };

    // 3 primary trials + 1 fresh verification trial for 1-round CPA.
    const TRIALS_1R: [(u64, u64); 4] = [
        (0x1111_2222_3333_4444, 0x5555_6666_7777_8888),
        (0x0123_4567_89AB_CDEF, 0xF0E1_D2C3_B4A5_9687),
        (0xA1B2_C3D4_E5F6_0718, 0x9988_7766_5544_3322),
        (0x3141_5926_5358_9793, 0x2718_2818_2845_9045),
    ];

    let mut noswap_1r = 0usize;
    let mut swap_1r = 0usize;
    for &(l0, r0) in &TRIALS_1R {
        let Some((cl, cr)) =
            eval_feistel_block(session, &fc.dispatch_name, fc.shape, fc.rep, fc.rkey_len, l0, r0)
        else {
            return FeistelCpaOutcome::NotFeistel;
        };
        if cl == r0 && cr != l0 {
            noswap_1r += 1;
        }
        if cr == r0 && cl != l0 {
            swap_1r += 1;
        }
    }
    if noswap_1r == TRIALS_1R.len() || swap_1r == TRIALS_1R.len() {
        let inv_desc = if noswap_1r == TRIALS_1R.len() {
            "C_L == R0 (and C_R != L0)"
        } else {
            "C_R == R0 (and C_L != L0)"
        };
        let summary = format!(
            "1-round Feistel cipher `{}` broken via proofoven-eval 1-query CPA distinguisher: `{inv_desc}` holds across all 4/4 independent trials (Adv = 1.0).",
            fc.name
        );
        let repairs = vec![
            "Increase Feistel round count to >= 3 (Luby-Rackoff minimum for CPA-PRP) or >= 4 for CCA-SPRP.".to_string(),
            "For production symmetric encryption, use AES-256 or ChaCha20 with a full round schedule.".to_string(),
        ];
        let diag = make_witness_diagnostic(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            fc.span,
            summary.clone(),
            BurnCause::AttackWitness,
            "BRK-21",
            &repairs,
        );
        return FeistelCpaOutcome::Broken(AttackWitness {
            attack_id: "BRK-21".to_string(),
            attack_class: "Distinguisher".to_string(),
            target_name: fc.name,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                "Execute 3 independent chosen-plaintext queries `(L0, R0)` through proofoven-eval".to_string(),
                format!("Observe 1-round Feistel invariant `{inv_desc}` in 3/3 trials (Adv = 1.0 vs 2^-64 for PRP)"),
                "Re-execute fresh 4th trial `(0x3141592653589793, 0x2718281828459045)` -> invariant holds -> VERIFIED".to_string(),
            ],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: Some(AttackGoal::Distinguisher),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(1),
            data_bytes: Some(16),
            repair_recipe: repairs,
            diagnostic: diag,
        });
    }

    // 3 primary trials + 1 fresh verification trial for 2-round CPA: `(l0a, l0b, r0)`.
    const TRIALS_2R: [(u64, u64, u64); 4] = [
        (0x0000_0000_0000_0001, 0x0000_0000_0000_0002, 0xAAAA_AAAA_AAAA_AAAA),
        (0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321, 0x5555_AAAA_3333_CCCC),
        (0x7777_8888_9999_AAAA, 0xBBBB_CCCC_DDDD_EEEE, 0x1357_9BDF_0246_8ACE),
        (0xDEAD_BEEF_0000_1111, 0xCAFE_BABE_2222_3333, 0x9E37_79B9_7F4A_7C15),
    ];

    let mut noswap_2r = 0usize;
    let mut swap_2r = 0usize;
    for &(l0a, l0b, r0) in &TRIALS_2R {
        let Some((cla, cra)) =
            eval_feistel_block(session, &fc.dispatch_name, fc.shape, fc.rep, fc.rkey_len, l0a, r0)
        else {
            return FeistelCpaOutcome::Survivor(fc);
        };
        let Some((clb, crb)) =
            eval_feistel_block(session, &fc.dispatch_name, fc.shape, fc.rep, fc.rkey_len, l0b, r0)
        else {
            return FeistelCpaOutcome::Survivor(fc);
        };
        if (cla ^ clb) == (l0a ^ l0b) && cla != r0 && cra != crb {
            noswap_2r += 1;
        }
        if (cra ^ crb) == (l0a ^ l0b) && cra != r0 && cla != clb {
            swap_2r += 1;
        }
    }
    if noswap_2r == TRIALS_2R.len() || swap_2r == TRIALS_2R.len() {
        let inv_desc = if noswap_2r == TRIALS_2R.len() {
            "(C_La xor C_Lb) == (L0a xor L0b) with C_La != R0 and C_Ra != C_Rb"
        } else {
            "(C_Ra xor C_Rb) == (L0a xor L0b) with C_Ra != R0 and C_La != C_Lb"
        };
        let summary = format!(
            "2-round Feistel cipher `{}` broken via proofoven-eval 2-query CPA distinguisher: `{inv_desc}` holds across all 4/4 independent pairs (Adv = 1.0).",
            fc.name
        );
        let repairs = vec![
            "Increase Feistel round count to >= 3 for CPA-PRP (Luby-Rackoff) or >= 4 for CCA-SPRP.".to_string(),
            "In practice, use significantly more rounds (e.g., 16-32+) when using small/simple round functions.".to_string(),
        ];
        let diag = make_witness_diagnostic(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            fc.span,
            summary.clone(),
            BurnCause::AttackWitness,
            "BRK-21",
            &repairs,
        );
        return FeistelCpaOutcome::Broken(AttackWitness {
            attack_id: "BRK-21".to_string(),
            attack_class: "Distinguisher".to_string(),
            target_name: fc.name,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                "Execute 3 independent chosen-plaintext pairs `(L0a, R0)` and `(L0b, R0)` through proofoven-eval".to_string(),
                format!("Observe 2-round Feistel invariant `{inv_desc}` in 3/3 pairs (Adv = 1.0)"),
                "Re-execute fresh 4th pair `(0xDEADBEEF00001111, 0xCAFEBABE22223333)` with shared R0 -> invariant holds -> VERIFIED".to_string(),
            ],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: Some(AttackGoal::Distinguisher),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(2),
            data_bytes: Some(32),
            repair_recipe: repairs,
            diagnostic: diag,
        });
    }

    FeistelCpaOutcome::Survivor(fc)
}

fn probe_feistel_cca_pairs_eval(
    session: &mut EvalSession,
    survivors: &[FeistelCandidate],
    witnesses: &mut Vec<AttackWitness>,
) {
    const INV_BLOCKS: [(u64, u64); 2] = [
        (0x1122_3344_5566_7788, 0x99AA_BBCC_DDEE_FF01),
        (0xCAFE_BABE_1234_5678, 0xDEAD_BEEF_8765_4321),
    ];
    // 3 primary trials + 1 fresh verification trial: `(l0, r0, delta)`.
    const CCA_TRIALS: [(u64, u64, u64); 4] = [
        (0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x0000_0000_0000_0001),
        (0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210, 0xA5A5_A5A5_5A5A_5A5A),
        (0x3141_5926_5358_9793, 0x2718_2818_2845_9045, 0x0F0F_F0F0_1234_5678),
        (0x8877_6655_4433_2211, 0x1029_3847_56AB_CDEF, 0xDEAD_C0DE_BEEF_0001),
    ];

    let mut reported_pairs: BTreeSet<(String, String)> = BTreeSet::new();

    for enc in survivors {
        for dec in survivors {
            if enc.dispatch_name == dec.dispatch_name {
                continue;
            }
            let pair_key = if enc.dispatch_name < dec.dispatch_name {
                (enc.dispatch_name.clone(), dec.dispatch_name.clone())
            } else {
                (dec.dispatch_name.clone(), enc.dispatch_name.clone())
            };
            if reported_pairs.contains(&pair_key) {
                continue;
            }

            // Confirm `dec` is the concrete inverse of `enc` on 2 independent blocks.
            let mut is_inverse = true;
            for &(l, r) in &INV_BLOCKS {
                let Some((cl, cr)) = eval_feistel_block(
                    session,
                    &enc.dispatch_name,
                    enc.shape,
                    enc.rep,
                    enc.rkey_len,
                    l,
                    r,
                ) else {
                    is_inverse = false;
                    break;
                };
                if (cl, cr) == (l, r) {
                    is_inverse = false;
                    break;
                }
                let Some((dl, dr)) = eval_feistel_block(
                    session,
                    &dec.dispatch_name,
                    dec.shape,
                    dec.rep,
                    dec.rkey_len,
                    cl,
                    cr,
                ) else {
                    is_inverse = false;
                    break;
                };
                if (dl, dr) != (l, r) {
                    is_inverse = false;
                    break;
                }
            }
            if !is_inverse {
                continue;
            }

            // Run the 3-query Luby-Rackoff CCA distinguisher across 4 independent trials.
            let mut hits_noswap = 0usize;
            let mut hits_swap = 0usize;
            for &(l0, r0, delta) in &CCA_TRIALS {
                let Some((s1, t1)) = eval_feistel_block(
                    session,
                    &enc.dispatch_name,
                    enc.shape,
                    enc.rep,
                    enc.rkey_len,
                    l0,
                    r0,
                ) else {
                    break;
                };
                let Some((s2, t2)) = eval_feistel_block(
                    session,
                    &enc.dispatch_name,
                    enc.shape,
                    enc.rep,
                    enc.rkey_len,
                    l0 ^ delta,
                    r0,
                ) else {
                    break;
                };
                if let Some((_, r3_ns)) = eval_feistel_block(
                    session,
                    &dec.dispatch_name,
                    dec.shape,
                    dec.rep,
                    dec.rkey_len,
                    s1,
                    t1 ^ delta,
                ) {
                    if s1 != s2 && r3_ns == (r0 ^ s1 ^ s2) {
                        hits_noswap += 1;
                    }
                }
                if let Some((_, r3_sw)) = eval_feistel_block(
                    session,
                    &dec.dispatch_name,
                    dec.shape,
                    dec.rep,
                    dec.rkey_len,
                    s1 ^ delta,
                    t1,
                ) {
                    if t1 != t2 && r3_sw == (r0 ^ t1 ^ t2) {
                        hits_swap += 1;
                    }
                }
            }

            let inv_desc = if hits_noswap == CCA_TRIALS.len() {
                "R3 == R0 xor S1 xor S2 for (L3, R3) = dec(S1, T1 xor delta)"
            } else if hits_swap == CCA_TRIALS.len() {
                "R3 == R0 xor T1 xor T2 for (L3, R3) = dec(S1 xor delta, T1)"
            } else {
                continue;
            };

            reported_pairs.insert(pair_key);
            let scheme_suffix = if !enc.scheme_note.is_empty() {
                format!(" Target scheme:{}", enc.scheme_note)
            } else if !dec.scheme_note.is_empty() {
                format!(" Target scheme:{}", dec.scheme_note)
            } else {
                String::new()
            };
            let summary = format!(
                "3-round Feistel cipher `{}` (with inverse `{}`) broken via proofoven-eval 3-query Luby-Rackoff CCA (SPRP) distinguisher: `{inv_desc}` holds in 4/4 trials (Adv = 1.0).{scheme_suffix}",
                enc.name, dec.name
            );
            let repairs = vec![
                "Increase Feistel round count to >= 4 for CCA-SPRP security (Luby-Rackoff 1988).".to_string(),
                "3-round Feistel remains a CPA-PRP; this distinguisher applies specifically to chosen-ciphertext (SPRP / CCA) security.".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                enc.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-21-CCA",
                &repairs,
            );
            witnesses.push(AttackWitness {
                attack_id: "BRK-21-CCA".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: enc.name.clone(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Verify concrete invertibility `{}`(`{}`(x)) == x on 2 independent blocks in proofoven-eval", dec.name, enc.name),
                    format!("Run 3-query CCA distinguisher (2 enc + 1 dec) across 3 independent trials -> `{inv_desc}` holds 3/3 (Adv = 1.0)"),
                    "Re-execute fresh 4th trial -> invariant holds -> VERIFIED".to_string(),
                ],
                recovered_secret: None,
                observed_advantage: Some(1.0),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenCiphertext),
                queries: Some(3),
                data_bytes: Some(48),
                repair_recipe: repairs,
                diagnostic: diag,
            });
        }
    }
}

// ---------------------------------------------------------------------------
// 5e. ECB Mode (`BRK-ECB`, 1-query 32-byte CPA Distinguisher)
// ---------------------------------------------------------------------------

fn make_ecb_val(bytes: &[u8], use_bytes: bool) -> Value {
    if use_bytes {
        Value::Bytes(bytes.to_vec())
    } else {
        Value::List(bytes.iter().map(|&b| Value::Byte(b)).collect())
    }
}

fn call_ecb(
    session: &mut EvalSession,
    fn_name: &str,
    pt: &[u8],
    key: &[u8],
    mode: EcbMode,
) -> Option<Vec<u8>> {
    let pv = make_ecb_val(pt, mode.use_bytes);
    let kv = make_ecb_val(key, mode.use_bytes);
    let args = if mode.swapped {
        vec![kv, pv]
    } else {
        vec![pv, kv]
    };
    let val = call_fn_with_budget(session, fn_name, args, CA_DISCOVERY_MAX_STEPS)?;
    value_to_byte_vec(&val)
}

fn probe_ecb_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    ecb_broken: &[(String, EcbMode)],
) -> Option<(AttackWitness, EcbMode)> {
    if cand.params.len() != 2 {
        return None;
    }
    const KEY: [u8; 16] = [0xA5; 16];
    const M0: [u8; 32] = [0x41; 32];
    const M2: [u8; 32] = [0x5A; 32];
    let mut m1 = [0x41u8; 32];
    m1[16..].fill(0x42);

    for use_bytes in [true, false] {
        for swapped in [false, true] {
            let mode = EcbMode { use_bytes, swapped };
            let Some(ct0) = call_ecb(session, &cand.dispatch_name, &M0, &KEY, mode) else {
                continue;
            };
            if ct0.len() != 32 || ct0 == M0 || ct0[..16] != ct0[16..32] {
                continue;
            }
            let Some(ct1) = call_ecb(session, &cand.dispatch_name, &m1, &KEY, mode) else {
                continue;
            };
            if ct1.len() != 32 || ct1[..16] == ct1[16..32] {
                continue;
            }
            // Independent fresh verification on distinct repeated block 0x5A*16 || 0x5A*16.
            let Some(ct2) = call_ecb(session, &cand.dispatch_name, &M2, &KEY, mode) else {
                continue;
            };
            if ct2.len() != 32 || ct2 == M2 || ct2 == ct0 || ct2[..16] != ct2[16..32] {
                continue;
            }

            // Skip if `cand` is the decryption inverse of an already-reported ECB encryptor.
            let is_inverse_of_prior = ecb_broken.iter().any(|(prev_name, prev_mode)| {
                call_ecb(session, prev_name, &m1, &KEY, *prev_mode)
                    .and_then(|prev_ct| call_ecb(session, &cand.dispatch_name, &prev_ct, &KEY, mode))
                    .is_some_and(|rt| rt == m1)
            });
            if is_inverse_of_prior {
                return None;
            }

            let rep_label = if use_bytes { "Bytes" } else { "Byte list" };
            let summary = format!(
                "ECB mode detected on `{}` via proofoven-eval 1-query CPA distinguisher: identical 16-byte blocks B || B produce identical ciphertext blocks C0 == C1 ({rep_label}, Adv = 1.0).",
                cand.name
            );
            let repairs = vec![
                "Replace ECB mode with an authenticated nonce-based mode (AES-256-GCM, AES-GCM-SIV, or ChaCha20-Poly1305).".to_string(),
                "Ensure each message uses a fresh, unique nonce so identical plaintext blocks never map to identical ciphertext blocks.".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                cand.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-ECB",
                &repairs,
            );
            let witness = AttackWitness {
                attack_id: "BRK-ECB".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Execute `{}(0x41*16 || 0x41*16, k=0xA5*16)` in proofoven-eval ({rep_label}) -> C0 == C1 (len=32, ct != pt)", cand.name),
                    format!("Execute control query `{}(0x41*16 || 0x42*16, k)` -> C0 != C1 (1-query IND-CPA Adv = 1.0)", cand.name),
                    format!("Re-execute fresh query `{}(0x5A*16 || 0x5A*16, k)` -> C0 == C1 (!= ct0) -> VERIFIED", cand.name),
                ],
                recovered_secret: None,
                observed_advantage: Some(1.0),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(1),
                data_bytes: Some(32),
                repair_recipe: repairs,
                diagnostic: diag,
            };
            return Some((witness, mode));
        }
    }

    None
}


// ---------------------------------------------------------------------------
// 5f. Qualified Scheme Dispatch Helpers + Keyspace / Generic Attack Detectors
// ---------------------------------------------------------------------------

/// Maximum number of keys the generic bounded brute-force detector (`BRK-22`) will
/// enumerate. Matches the `|K| <= 2^20` contract in the diagnostic registry.
const BRK22_MAX_KEYS: u128 = 1 << 20;
/// Maximum evaluator operations spent inside a single bounded brute-force search.
const BRK22_MAX_EVAL_OPS: u64 = 25_000_000;

fn tag_scheme_witness(cand: &CandidateFn<'_>, w: &mut AttackWitness) {
    let Some(sc) = &cand.scheme else {
        return;
    };
    let kind_desc = sc
        .kind
        .map(|k| format!(", kind {k:?}"))
        .unwrap_or_default();
    if !w.summary.contains(&sc.qualified_name) {
        w.summary.push_str(&format!(
            " Target scheme: `{}`{}; dispatched via canonical qualified method `{}`.",
            sc.qualified_name, kind_desc, cand.dispatch_name
        ));
    }
    if !w.diagnostic.message.contains(&sc.qualified_name) {
        w.diagnostic
            .message
            .push_str(&format!(" [scheme `{}`]", sc.qualified_name));
    }
    if !w
        .trace_steps
        .iter()
        .any(|s| s.contains(&cand.dispatch_name))
    {
        w.trace_steps.push(format!(
            "Resolved canonical qualified scheme method `{}` (scheme `{}`) in proofoven-eval -> VERIFIED",
            cand.dispatch_name, sc.qualified_name
        ));
    }
}

fn find_lambda_bits(items: &[Spanned<TopDecl>]) -> Option<u64> {
    for item in items {
        match &item.node {
            TopDecl::SecParam { name, default } if name == "lambda" => {
                return Some(
                    default
                        .as_ref()
                        .and_then(|e| eval_const_u64(&e.node))
                        .unwrap_or(128),
                );
            }
            TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                for p in params {
                    if p.name == "lambda" || p.is_secparam {
                        return Some(
                            p.default
                                .as_ref()
                                .and_then(|e| eval_const_u64(&e.node))
                                .unwrap_or(128),
                        );
                    }
                }
                if let Some(v) = find_lambda_bits(body) {
                    return Some(v);
                }
            }
            TopDecl::Algebra { body, .. } | TopDecl::Impl { body, .. } => {
                if let Some(v) = find_lambda_bits(body) {
                    return Some(v);
                }
            }
            _ => {}
        }
    }
    None
}

#[derive(Clone, Debug)]
struct KeySpaceInfo {
    canon: CanonType,
    log2: f64,
    total_u128: Option<u128>,
    exact_pow2_bits: Option<u64>,
}

fn keyspace_from_canon(canon: &CanonType) -> Option<KeySpaceInfo> {
    match canon {
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 0 {
                return Some(KeySpaceInfo {
                    canon: canon.clone(),
                    log2: 0.0,
                    total_u128: Some(1),
                    exact_pow2_bits: Some(0),
                });
            }
            let total = if w < 128 { Some(1u128 << w) } else { None };
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: w as f64,
                total_u128: total,
                exact_pow2_bits: Some(w),
            })
        }
        CanonType::Word(Some(w)) => {
            let w = *w;
            if w == 0 {
                return None;
            }
            let total = if w < 128 { Some(1u128 << w) } else { None };
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: w as f64,
                total_u128: total,
                exact_pow2_bits: Some(w),
            })
        }
        CanonType::Byte => Some(KeySpaceInfo {
            canon: canon.clone(),
            log2: 8.0,
            total_u128: Some(256),
            exact_pow2_bits: Some(8),
        }),
        CanonType::Bool => Some(KeySpaceInfo {
            canon: canon.clone(),
            log2: 1.0,
            total_u128: Some(2),
            exact_pow2_bits: Some(1),
        }),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q == 0 {
                return None;
            }
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: (q as f64).log2(),
                total_u128: Some(q),
                exact_pow2_bits: if q.is_power_of_two() {
                    Some(q.trailing_zeros() as u64)
                } else {
                    None
                },
            })
        }
        CanonType::Array(elem, Some(len)) => {
            let len = *len as u128;
            if len == 0 {
                return None;
            }
            let sub = keyspace_from_canon(elem)?;
            let len_u32 = u32::try_from(len).ok()?;
            let total_u128 = sub.total_u128.and_then(|t| t.checked_pow(len_u32));
            let exact_pow2_bits = sub
                .exact_pow2_bits
                .and_then(|b| b.checked_mul(len as u64));
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: sub.log2 * (len as f64),
                total_u128,
                exact_pow2_bits,
            })
        }
        CanonType::Tuple(elems) if !elems.is_empty() => {
            let mut log2 = 0.0;
            let mut total: Option<u128> = Some(1);
            let mut pow2: Option<u64> = Some(0);
            for e in elems {
                let sub = keyspace_from_canon(e)?;
                log2 += sub.log2;
                total = total.and_then(|t| sub.total_u128.and_then(|s| t.checked_mul(s)));
                pow2 = match (pow2, sub.exact_pow2_bits) {
                    (Some(a), Some(b)) => a.checked_add(b),
                    _ => None,
                };
            }
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2,
                total_u128: total,
                exact_pow2_bits: pow2,
            })
        }
        _ => None,
    }
}

fn fmt_log2(ks: &KeySpaceInfo) -> String {
    if let Some(b) = ks.exact_pow2_bits {
        return b.to_string();
    }
    let s = format!("{:.4}", ks.log2);
    s.trim_end_matches('0').trim_end_matches('.').to_string()
}

fn format_key_value(v: &Value) -> String {
    match v {
        Value::Bytes(bs) => {
            let mut s = String::from("0x");
            for b in bs {
                s.push_str(&format!("{b:02x}"));
            }
            s
        }
        Value::List(xs) => {
            let parts: Vec<String> = xs.iter().map(format_key_value).collect();
            format!("[{}]", parts.join(","))
        }
        Value::Tuple(xs) => {
            let parts: Vec<String> = xs.iter().map(format_key_value).collect();
            format!("({})", parts.join(","))
        }
        Value::Str(s) => format!("\"{s}\""),
        other => other.to_display_string(),
    }
}

fn big_endian_bytes_u128(idx: u128, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    let mut x = idx;
    for i in (0..len).rev() {
        out[i] = (x & 0xff) as u8;
        x >>= 8;
        if x == 0 {
            break;
        }
    }
    out
}

fn key_value_from_index(canon: &CanonType, idx: u128) -> Option<Value> {
    match canon {
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 0 {
                return Some(Value::Int(0));
            }
            if w == 8 {
                return Some(Value::Byte((idx & 0xff) as u8));
            }
            if w < 8 {
                return Some(Value::Int((idx & ((1u128 << w) - 1)) as i128));
            }
            let nbytes = ((w as usize) + 7) / 8;
            let mut bs = big_endian_bytes_u128(idx, nbytes);
            let rem = w % 8;
            if rem != 0 && !bs.is_empty() {
                bs[0] &= (1u8 << rem) - 1;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Word(Some(_)) | CanonType::Int | CanonType::Nat => {
            if idx <= i128::MAX as u128 {
                Some(Value::Int(idx as i128))
            } else {
                Some(Value::BigInt(BigInt::from(idx)))
            }
        }
        CanonType::Byte => Some(Value::Byte((idx & 0xff) as u8)),
        CanonType::Bool => Some(Value::Bool(idx % 2 == 1)),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q == 0 {
                return None;
            }
            let v = idx % q;
            if v <= i128::MAX as u128 {
                Some(Value::Int(v as i128))
            } else {
                Some(Value::ModInt {
                    val: BigInt::from(v),
                    modulus: BigInt::from(q),
                })
            }
        }
        CanonType::Array(elem, Some(len)) => {
            let len = *len as usize;
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) {
                return Some(Value::Bytes(big_endian_bytes_u128(idx, len)));
            }
            let sub = keyspace_from_canon(elem)?.total_u128?;
            if sub == 0 {
                return None;
            }
            let mut digits = vec![0u128; len];
            let mut rem = idx;
            for i in (0..len).rev() {
                digits[i] = rem % sub;
                rem /= sub;
            }
            let mut out = Vec::with_capacity(len);
            for d in digits {
                out.push(key_value_from_index(elem, d)?);
            }
            Some(Value::List(out))
        }
        CanonType::Tuple(elems) => {
            let mut totals = Vec::with_capacity(elems.len());
            for e in elems {
                totals.push(keyspace_from_canon(e)?.total_u128?);
            }
            let mut rem = idx;
            let mut digits = vec![0u128; elems.len()];
            for i in (0..elems.len()).rev() {
                let t = totals[i];
                if t == 0 {
                    return None;
                }
                digits[i] = rem % t;
                rem /= t;
            }
            let mut out = Vec::with_capacity(elems.len());
            for (e, d) in elems.iter().zip(digits) {
                out.push(key_value_from_index(e, d)?);
            }
            Some(Value::Tuple(out))
        }
        _ => None,
    }
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn sample_probe_value(canon: &CanonType, seed: u64, len_hint: Option<usize>) -> Option<Value> {
    let mut st = seed;
    match canon {
        CanonType::Byte => Some(Value::Byte((splitmix64(st) & 0xff) as u8)),
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 8 {
                return Some(Value::Byte((splitmix64(st) & 0xff) as u8));
            }
            if w < 8 {
                return Some(Value::Int(
                    (splitmix64(st) & ((1u64 << w) - 1)) as i128,
                ));
            }
            let nbytes = ((w as usize) + 7) / 8;
            let mut bs = Vec::with_capacity(nbytes);
            for _ in 0..nbytes {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                bs.push((splitmix64(st) & 0xff) as u8);
            }
            let rem = w % 8;
            if rem != 0 && !bs.is_empty() {
                bs[0] &= (1u8 << rem) - 1;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Bits(None) => {
            let mut bs = vec![0u8; len_hint.unwrap_or(16)];
            for b in &mut bs {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                *b = (splitmix64(st) & 0xff) as u8;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Word(Some(w)) => {
            let w = *w;
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            Some(Value::Int((splitmix64(st) & mask) as i128))
        }
        CanonType::Word(None) | CanonType::Int | CanonType::Nat => {
            Some(Value::Int((splitmix64(st) & 0xffff_ffff) as i128))
        }
        CanonType::Bool => Some(Value::Bool((splitmix64(st) & 1) == 1)),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q == 0 {
                return None;
            }
            let v = ((splitmix64(st) as u128) % q) as i128;
            Some(Value::Int(v))
        }
        CanonType::Bytes => {
            let mut bs = vec![0u8; len_hint.unwrap_or(16)];
            for b in &mut bs {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                *b = (splitmix64(st) & 0xff) as u8;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Str => {
            let n = len_hint.unwrap_or(16);
            let mut s = String::with_capacity(n);
            for _ in 0..n {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                s.push((b'A' + (splitmix64(st) % 26) as u8) as char);
            }
            Some(Value::Str(s))
        }
        CanonType::Array(elem, Some(len)) => {
            let len = *len as usize;
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) {
                let mut bs = vec![0u8; len];
                for b in &mut bs {
                    st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    *b = (splitmix64(st) & 0xff) as u8;
                }
                return Some(Value::Bytes(bs));
            }
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(sample_probe_value(
                    elem,
                    st.wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                    None,
                )?);
            }
            Some(Value::List(out))
        }
        CanonType::Array(elem, None) => {
            let len = len_hint.unwrap_or(16);
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) {
                let mut bs = vec![0u8; len];
                for b in &mut bs {
                    st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    *b = (splitmix64(st) & 0xff) as u8;
                }
                return Some(Value::Bytes(bs));
            }
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(sample_probe_value(
                    elem,
                    st.wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                    None,
                )?);
            }
            Some(Value::List(out))
        }
        CanonType::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for (i, e) in elems.iter().enumerate() {
                out.push(sample_probe_value(
                    e,
                    st.wrapping_add((i as u64 + 1).wrapping_mul(0x517C_C1B7_2722_0A95)),
                    None,
                )?);
            }
            Some(Value::Tuple(out))
        }
        _ => None,
    }
}

fn param_name_is_key(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "k" | "key" | "sym_key" | "secret_key" | "mac_key" | "enc_key" | "auth_key" | "sk"
    ) || low.ends_with("_key")
        || low.ends_with("key")
}

fn param_is_msg_like(canon: &CanonType) -> bool {
    matches!(
        canon,
        CanonType::Array(_, _)
            | CanonType::Bytes
            | CanonType::Str
            | CanonType::Tuple(_)
    )
}

fn resolve_key_msg_indices(cand: &CandidateFn<'_>) -> Option<(Option<usize>, usize)> {
    let n = cand.params.len();
    if n == 0 {
        return None;
    }
    let find_name = |wanted: &str| cand.params.iter().position(|p| p.name == wanted);
    let mut key_idx: Option<usize> = None;
    if let Some(sc) = &cand.scheme {
        if let Some(kname) = &sc.roles_key {
            key_idx = find_name(kname);
        }
        if key_idx.is_none() {
            if let Some(kg) = &sc.keygen_ret {
                let matches: Vec<usize> = cand
                    .param_canons
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| *p == kg || (types_compatible(p, kg) && !matches!(p, CanonType::Any)))
                    .map(|(i, _)| i)
                    .collect();
                if matches.len() == 1 {
                    key_idx = Some(matches[0]);
                }
            }
        }
    }
    if key_idx.is_none() {
        let any_key_name: Vec<usize> = cand
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| param_name_is_key(&p.name))
            .map(|(i, _)| i)
            .collect();
        if any_key_name.len() == 1 {
            key_idx = Some(any_key_name[0]);
        }
    }
    if key_idx.is_none() && n == 2 {
        let m0 = param_is_msg_like(&cand.param_canons[0]);
        let m1 = param_is_msg_like(&cand.param_canons[1]);
        if m0 && !m1 {
            key_idx = Some(1);
        } else if m1 && !m0 {
            key_idx = Some(0);
        } else {
            // Conventional `(msg, key)` ordering for ambiguous scalar pairs.
            key_idx = Some(1);
        }
    }
    if key_idx.is_none() && n == 1 {
        key_idx = None;
    }
    // Pick message index.
    let mut msg_idx: Option<usize> = None;
    if let Some(sc) = &cand.scheme {
        if let Some(mname) = &sc.roles_msg {
            if let Some(i) = find_name(mname) {
                if Some(i) != key_idx {
                    msg_idx = Some(i);
                }
            }
        }
    }
    if msg_idx.is_none() {
        if let Some(k) = key_idx {
            if n == 2 {
                msg_idx = Some(1 - k);
            } else {
                msg_idx = (0..n)
                    .find(|&i| i != k && param_is_msg_like(&cand.param_canons[i]))
                    .or_else(|| (0..n).find(|&i| i != k));
            }
        } else if n == 1 {
            msg_idx = Some(0);
        } else {
            msg_idx = (0..n)
                .find(|&i| param_is_msg_like(&cand.param_canons[i]))
                .or(Some(0));
        }
    }
    let msg_idx = msg_idx?;
    if let Some(k) = key_idx
        && k == msg_idx
    {
        return None;
    }
    if let Some(k) = key_idx {
        if k >= n {
            return None;
        }
    }
    Some((key_idx, msg_idx))
}

fn candidate_keyspace(
    cand: &CandidateFn<'_>,
    key_idx: Option<usize>,
) -> Option<KeySpaceInfo> {
    if let Some(sc) = &cand.scheme {
        if let Some(kg) = &sc.keygen_ret
            && !matches!(kg, CanonType::Any)
            && let Some(ks) = keyspace_from_canon(kg)
        {
            return Some(ks);
        }
    }
    let k = key_idx?;
    keyspace_from_canon(cand.param_canons.get(k)?)
}

fn make_ordered_args(
    n: usize,
    msg_idx: usize,
    key_idx: Option<usize>,
    msg_val: Value,
    key_val: Option<Value>,
) -> Option<Vec<Value>> {
    let mut args: Vec<Option<Value>> = vec![None; n];
    if msg_idx >= n {
        return None;
    }
    args[msg_idx] = Some(msg_val);
    if let Some(k) = key_idx {
        if k >= n || k == msg_idx {
            return None;
        }
        args[k] = Some(key_val?);
    }
    let mut out = Vec::with_capacity(n);
    for a in args {
        out.push(a?);
    }
    Some(out)
}

fn is_bare_scalar_zmod_helper(
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
) -> bool {
    if cand.scheme.is_some() {
        return false;
    }
    let msg_is_zmod = matches!(
        cand.param_canons.get(msg_idx),
        Some(CanonType::ZMod(_) | CanonType::Field(_))
    );
    if !msg_is_zmod {
        return false;
    }
    key_idx.is_some_and(|k| {
        matches!(
            cand.param_canons.get(k),
            Some(CanonType::ZMod(_) | CanonType::Field(_))
        )
    })
}

fn probe_bounded_bruteforce_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    existing_witnesses: &[AttackWitness],
    extra_diagnostics: &mut Vec<DiagnosticEnvelope>,
    lambda_bits: u64,
) -> Option<AttackWitness> {
    if cand.params.len() != 2 {
        return None;
    }
    let (key_idx_opt, msg_idx) = resolve_key_msg_indices(cand)?;
    let key_idx = key_idx_opt?;
    if is_bare_scalar_zmod_helper(cand, msg_idx, Some(key_idx)) {
        return None;
    }
    if cand.scheme.is_none() && !param_name_is_key(&cand.params[key_idx].name) {
        return None;
    }
    let ks = candidate_keyspace(cand, Some(key_idx))?;
    let log2_str = fmt_log2(&ks);

    if ks.log2 > 20.0 + 1e-9 {
        // Too large to enumerate within the 2^20 bounded budget: warn if below λ.
        if ks.log2 < lambda_bits as f64 - 1e-9 {
            let key_label = ks
                .total_u128
                .map(|t| t.to_string())
                .unwrap_or_else(|| format!("2^{log2_str}"));
            let msg = format!(
                "Small keyspace for `{}`{}: measured log2|K| = {log2_str} < λ = {lambda_bits} (key type `{}`, |K| = {key_label}); keyspace exceeds the bounded exhaustive-search budget (2^20 keys) but is below the required security parameter.",
                cand.name,
                cand.scheme_note(),
                ks.canon
            );
            let already = extra_diagnostics.iter().any(|d| {
                d.code == "W_SMALL_KEYSPACE"
                    && d.message.contains(&format!("`{}`", cand.name))
                    && d.message.contains(&ks.canon.to_string())
            });
            if !already {
                extra_diagnostics.push(
                    DiagnosticEnvelope::warning("W_SMALL_KEYSPACE", cand.span, msg).with_repair(
                        format!(
                            "Use a key type with at least λ = {lambda_bits} bits of entropy (e.g. `Bits({lambda_bits})` or `Byte[{}]`).",
                            (lambda_bits + 7) / 8
                        ),
                    ),
                );
            }
        }
        return None;
    }

    // Avoid duplicate crossing if this candidate already produced a witness from another probe.
    if existing_witnesses.iter().any(|w| w.target_name == cand.name) {
        return None;
    }

    let total = ks.total_u128?;
    if total == 0 || total > BRK22_MAX_KEYS {
        return None;
    }
    let msg_canon = &cand.param_canons[msg_idx];
    let pt1 = sample_probe_value(msg_canon, 0x1111_2222_3333_4444, None)?;
    let mut pt2 = sample_probe_value(msg_canon, 0x5555_6666_7777_8888, None)?;
    let pt3 = sample_probe_value(msg_canon, 0x9999_AAAA_BBBB_CCCC, None)?;
    if pt1 == pt2 {
        pt2 = sample_probe_value(msg_canon, 0xDEAD_BEEF_CAFE_BABE, None)?;
    }

    // Secret random key generated via evaluator keygen() when the scheme provides one.
    let mut oracle_key: Option<Value> = None;
    if let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        if let Some(kv) = call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
            oracle_key = Some(kv);
        }
    }
    if oracle_key.is_none() {
        let idx = (splitmix64(CA_EVAL_SEED ^ 0xBEEF_0001) as u128) % total;
        oracle_key = Some(key_value_from_index(&ks.canon, idx)?);
    }
    let oracle_key = oracle_key?;

    let args1 = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt1.clone(),
        Some(oracle_key.clone()),
    )?;
    let ct1 = call_fn_with_budget(session, &cand.dispatch_name, args1, CA_EVAL_MAX_STEPS)?;
    let args2 = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt2.clone(),
        Some(oracle_key.clone()),
    )?;
    let ct2 = call_fn_with_budget(session, &cand.dispatch_name, args2, CA_EVAL_MAX_STEPS)?;
    if ct1 == pt1 && ct2 == pt2 {
        return None;
    }

    let ops_start = session.op_count;
    let mut found: Option<(u128, Value, u128)> = None;
    let mut tried = 0u128;
    for idx in 0..total {
        if session.op_count.saturating_sub(ops_start) > BRK22_MAX_EVAL_OPS {
            break;
        }
        tried += 1;
        let Some(kv) = key_value_from_index(&ks.canon, idx) else {
            continue;
        };
        let args = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt1.clone(),
            Some(kv.clone()),
        )?;
        let Some(out) = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)
        else {
            continue;
        };
        if !proofoven_eval::stdlib::values_equal(&out, &ct1) {
            continue;
        }
        let args2 = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt2.clone(),
            Some(kv.clone()),
        )?;
        let Some(out2) = call_fn_with_budget(session, &cand.dispatch_name, args2, CA_EVAL_MAX_STEPS)
        else {
            continue;
        };
        if proofoven_eval::stdlib::values_equal(&out2, &ct2) {
            found = Some((idx, kv, tried));
            break;
        }
    }
    let (found_idx, found_key, tried) = found?;

    // Reject key-independent ciphers: if a different key also maps pt1 -> ct1, no key was recovered.
    if total > 1 {
        let alt_idx = if found_idx == 0 { 1 } else { 0 };
        if let Some(alt_key) = key_value_from_index(&ks.canon, alt_idx) {
            if let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                Some(key_idx),
                pt1.clone(),
                Some(alt_key),
            ) {
                if let Some(alt_out) =
                    call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)
                    && proofoven_eval::stdlib::values_equal(&alt_out, &ct1)
                {
                    return None;
                }
            }
        }
    }

    // Fresh third-plaintext verification under the secret oracle key.
    let args3_oracle = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt3.clone(),
        Some(oracle_key),
    )?;
    let ct3_oracle =
        call_fn_with_budget(session, &cand.dispatch_name, args3_oracle, CA_EVAL_MAX_STEPS)?;
    let args3_cand = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt3.clone(),
        Some(found_key.clone()),
    )?;
    let ct3_cand =
        call_fn_with_budget(session, &cand.dispatch_name, args3_cand, CA_EVAL_MAX_STEPS)?;
    if !proofoven_eval::stdlib::values_equal(&ct3_oracle, &ct3_cand) || ct3_oracle == pt3 {
        return None;
    }

    let total_desc = if let Some(b) = ks.exact_pow2_bits {
        format!("2^{b} = {total}")
    } else {
        total.to_string()
    };
    let key_str = format_key_value(&found_key);
    let summary = format!(
        "Generic bounded brute-force key search on `{}`{} recovered key `{}` over measured keyspace |K| = {} (log2|K| = {log2_str}, derived from `{}`) in {} trial(s); re-verified on a fresh third plaintext.",
        cand.name, cand.scheme_note(), key_str, total_desc, ks.canon, tried
    );
    let repairs = vec![
        format!(
            "Use a key type with at least λ = {lambda_bits} bits of entropy (e.g. `Bits({lambda_bits})` or `Byte[{}]`).",
            (lambda_bits + 7) / 8
        ),
        "Replace with a modern AEAD cipher with a full-size random key and unique nonces.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-22",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-22".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Derive keyspace from canonical type `{}`: |K| = {} (measured log2|K| = {log2_str})",
                ks.canon, total_desc
            ),
            "Generate two known (pt, ct) pairs under a secret key (scheme keygen() via proofoven-eval when present)".to_string(),
            format!(
                "Exhaustively test keys 0..{} against both pairs -> unique recovered key `{key_str}` at trial {}",
                total, tried
            ),
            format!(
                "Re-execute fresh third plaintext under recovered key vs secret key -> identical ciphertext (!= plaintext) -> VERIFIED (`{}` -> {})",
                cand.name, cand.dispatch_name
            ),
        ],
        recovered_secret: Some(key_str),
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(2),
        data_bytes: Some(32),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

// ---- BRK-23: structural linear / affine / XOR-key known-plaintext recovery ----

#[derive(Clone, Copy, Debug)]
struct ScalarSpec {
    modulus: Option<u128>,
    xor_width: Option<u32>,
}

fn scalar_spec(canon: &CanonType) -> Option<ScalarSpec> {
    match canon {
        CanonType::Byte => Some(ScalarSpec {
            modulus: Some(256),
            xor_width: Some(8),
        }),
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 0 || w > 64 {
                return None;
            }
            let modulus = Some(1u128 << w);
            Some(ScalarSpec {
                modulus,
                xor_width: Some(w as u32),
            })
        }
        CanonType::Word(Some(w)) => {
            let w = *w;
            if w == 0 || w > 64 {
                return None;
            }
            Some(ScalarSpec {
                modulus: Some(1u128 << w),
                xor_width: Some(w as u32),
            })
        }
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q < 2 || q > (1u128 << 64) {
                return None;
            }
            Some(ScalarSpec {
                modulus: Some(q),
                xor_width: if q.is_power_of_two() && q.trailing_zeros() <= 64 {
                    Some(q.trailing_zeros() as u32)
                } else {
                    None
                },
            })
        }
        CanonType::Int | CanonType::Nat => Some(ScalarSpec {
            modulus: Some(1u128 << 64),
            xor_width: Some(64),
        }),
        _ => None,
    }
}

fn masked_width(v: u128, w: u32) -> u128 {
    if w >= 128 {
        v
    } else {
        v & ((1u128 << w) - 1)
    }
}

fn scalar_value_for_canon(canon: &CanonType, value: u128) -> Option<Value> {
    match canon {
        CanonType::Byte => Some(Value::Byte((value & 0xff) as u8)),
        CanonType::Bits(Some(w)) => key_value_from_index(canon, masked_width(value, *w as u32)),
        CanonType::Word(Some(_)) => {
            if value <= i128::MAX as u128 {
                Some(Value::Int(value as i128))
            } else {
                Some(Value::BigInt(BigInt::from(value)))
            }
        }
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let v = value % *q;
            if v <= i128::MAX as u128 {
                Some(Value::Int(v as i128))
            } else {
                Some(Value::ModInt {
                    val: BigInt::from(v),
                    modulus: BigInt::from(*q),
                })
            }
        }
        CanonType::Int | CanonType::Nat => {
            if value <= i128::MAX as u128 {
                Some(Value::Int(value as i128))
            } else {
                Some(Value::BigInt(BigInt::from(value)))
            }
        }
        _ => None,
    }
}

fn value_to_scalar_u128(v: &Value) -> Option<u128> {
    match v {
        Value::Int(n) if *n >= 0 => Some(*n as u128),
        Value::Byte(b) => Some(*b as u128),
        Value::BigInt(b) => b.to_u128(),
        Value::ModInt { val, .. } => val.to_u128(),
        Value::GfElem { val, .. } => Some(*val as u128),
        Value::Bytes(bs) if !bs.is_empty() && bs.len() <= 16 => {
            let mut acc = 0u128;
            for &b in bs {
                acc = (acc << 8) | (b as u128);
            }
            Some(acc)
        }
        _ => None,
    }
}

fn mod_mul_u128(a: u128, b: u128, m: u128) -> Option<u128> {
    if m == 0 {
        return None;
    }
    a.checked_mul(b).map(|p| p % m)
}

fn scalar_call(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
    key_val: Option<&Value>,
    msg_canon: &CanonType,
    raw_msg: u128,
) -> Option<u128> {
    let msg_val = scalar_value_for_canon(msg_canon, raw_msg)?;
    let args = make_ordered_args(
        cand.params.len(),
        msg_idx,
        key_idx,
        msg_val,
        key_val.cloned(),
    )?;
    let out = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
    value_to_scalar_u128(&out)
}

#[allow(clippy::too_many_arguments)]
fn probe_linear_scalar(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
) -> Option<AttackWitness> {
    let msg_canon = &cand.param_canons[msg_idx];
    let spec = scalar_spec(msg_canon)?;
    let modulus = spec.modulus?;
    if modulus < 8 {
        return None;
    }
    // Probe plaintexts: 1, 2, then width-dependent high values so wrapping /
    // nonlinear bit operations (e.g. GF(2^8) xtime) cannot masquerade as affine maps.
    let (raw3, raw4) = match spec.xor_width {
        Some(8) => (0x93u128, 0xB5u128),
        Some(w) if w > 8 => (0x9E37_79B9_7F4A_7C15u128, 0xD1B5_4A32_D192_ED03u128),
        _ => (7u128, 19u128),
    };
    let raw_pts = [1u128, 2u128, raw3, raw4];
    let pts: Vec<u128> = raw_pts.iter().map(|p| p % modulus).collect();
    if pts.iter().collect::<BTreeSet<_>>().len() < 4 {
        return None;
    }

    if let Some(ki) = key_idx {
        if cand.scheme.is_none() && !param_name_is_key(&cand.params[ki].name) {
            return None;
        }
    }
    if cand.scheme.is_none()
        && key_idx.is_none()
        && matches!(msg_canon, CanonType::Int | CanonType::Nat)
    {
        return None;
    }
    let key_canon = key_idx.map(|k| &cand.param_canons[k]);
    let mut oracle_key_val: Option<Value> = None;
    if key_idx.is_some() {
        if let Some(sc) = &cand.scheme
            && let Some(kd) = &sc.keygen_dispatch
            && session.has_callable(kd)
        {
            oracle_key_val = call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS);
        }
        if oracle_key_val.is_none() {
            let ks = key_canon?;
            let kspec = scalar_spec(ks)?;
            let km = kspec.modulus?;
            let raw_k = 0x5A5A_5A5A_5A5A_5A5Au128 % km;
            oracle_key_val = Some(scalar_value_for_canon(ks, raw_k)?);
        }
    }

    let c1 = scalar_call(
        session,
        cand,
        msg_idx,
        key_idx,
        oracle_key_val.as_ref(),
        msg_canon,
        pts[0],
    )?;
    let c2 = scalar_call(
        session,
        cand,
        msg_idx,
        key_idx,
        oracle_key_val.as_ref(),
        msg_canon,
        pts[1],
    )?;
    let c3 = scalar_call(
        session,
        cand,
        msg_idx,
        key_idx,
        oracle_key_val.as_ref(),
        msg_canon,
        pts[2],
    )?;
    let c4 = scalar_call(
        session,
        cand,
        msg_idx,
        key_idx,
        oracle_key_val.as_ref(),
        msg_canon,
        pts[3],
    )?;

    // Model 1: additive shift c = p + k (mod M).
    let k_add = (c1 + modulus - (pts[0] % modulus)) % modulus;
    if k_add != 0
        && (pts[1] + k_add) % modulus == c2
        && (pts[2] + k_add) % modulus == c3
        && (pts[3] + k_add) % modulus == c4
        && c4 != pts[3]
    {
        let mut recovered_key_call_ok = false;
        if let (Some(ki), Some(kc), Some(kv)) = (key_idx, key_canon, oracle_key_val.as_ref()) {
            if let Some(recovered_val) = scalar_value_for_canon(kc, k_add) {
                if let Some(c4_rec) = scalar_call(
                    session,
                    cand,
                    msg_idx,
                    Some(ki),
                    Some(&recovered_val),
                    msg_canon,
                    pts[3],
                ) && c4_rec == c4
                {
                    recovered_key_call_ok = true;
                }
            }
            let _ = kv;
        }
        return Some(build_linear_witness(
            cand,
            "BRK-23",
            format!(
                "Linear additive-shift cipher `{}`{} broken by known-plaintext key recovery: solved k = ct - pt = {} (mod {}) from known pair(s); verified on fresh plaintext pt={} -> ct={}.",
                cand.name,
                cand.scheme_note(),
                k_add,
                modulus,
                pts[3],
                c4
            ),
            format!("key={k_add}"),
            vec![
                format!(
                    "Solve additive key model k = (ct - pt) mod {modulus} from known plaintext pair -> k={k_add}"
                ),
                format!(
                    "Check model on second/third pairs (pt={},{} -> ct={},{}) -> exact match",
                    pts[1], pts[2], c2, c3
                ),
                format!(
                    "Re-execute oracle on fresh plaintext pt={} -> ct={} == (pt+k) mod {modulus} -> VERIFIED{}",
                    pts[3],
                    c4,
                    if recovered_key_call_ok {
                        "; recovered key value reproduces ciphertext via encrypt(pt, k_hat)"
                    } else {
                        ""
                    }
                ),
            ],
            "Replace linear key mixing (`ct = pt + k mod M`) with a PRP such as `AES128` or an AEAD.",
        ));
    }

    // Model 2: XOR key c = p xor k.
    if let Some(w) = spec.xor_width {
        let p = |x: u128| masked_width(x, w);
        let k_xor = p(c1) ^ p(pts[0]);
        if k_xor != 0
            && (p(pts[1]) ^ k_xor) == p(c2)
            && (p(pts[2]) ^ k_xor) == p(c3)
            && (p(pts[3]) ^ k_xor) == p(c4)
            && p(c4) != p(pts[3])
        {
            let mut recovered_key_call_ok = false;
            if let (Some(ki), Some(kc)) = (key_idx, key_canon) {
                if let Some(recovered_val) = scalar_value_for_canon(kc, k_xor) {
                    if let Some(c4_rec) = scalar_call(
                        session,
                        cand,
                        msg_idx,
                        Some(ki),
                        Some(&recovered_val),
                        msg_canon,
                        pts[3],
                    ) && c4_rec == c4
                    {
                        recovered_key_call_ok = true;
                    }
                }
            }
            let key_label = format!("0x{k_xor:x}");
            return Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Linear XOR-key cipher `{}`{} broken by known-plaintext key recovery: solved k = ct xor pt = {} ({w}-bit); verified on fresh plaintext pt={} -> ct={}.",
                    cand.name, cand.scheme_note(), key_label, pts[3], c4
                ),
                format!("key={key_label}"),
                vec![
                    format!(
                        "Solve XOR key model k = ct xor pt ({w}-bit) from known plaintext pair -> k={key_label}"
                    ),
                    format!(
                        "Check model on second/third pairs (pt={},{} -> ct={},{}) -> exact match",
                        pts[1], pts[2], c2, c3
                    ),
                    format!(
                        "Re-execute oracle on fresh plaintext pt={} -> ct={} == pt xor k -> VERIFIED{}",
                        pts[3],
                        c4,
                        if recovered_key_call_ok {
                            "; recovered key value reproduces ciphertext via encrypt(pt, k_hat)"
                        } else {
                            ""
                        }
                    ),
                ],
                "Replace fixed-key XOR with a PRP/stream cipher with unique nonces (e.g. `AES128` or `ChaCha20`).",
            ));
        }
    }

    // Model 3: affine map c = a*p + b (mod M). p1=1, p2=2, so a = c2 - c1 mod M.
    let a = (c2 + modulus - c1) % modulus;
    let b = (c1 + modulus - mod_mul_u128(a, pts[0], modulus)?) % modulus;
    if a != 1
        && mod_mul_u128(a, pts[1], modulus).map(|v| (v + b) % modulus)? == c2
        && mod_mul_u128(a, pts[2], modulus).map(|v| (v + b) % modulus)? == c3
        && mod_mul_u128(a, pts[3], modulus).map(|v| (v + b) % modulus)? == c4
        && c4 != pts[3]
    {
        return Some(build_linear_witness(
            cand,
            "BRK-23",
            format!(
                "Affine cipher `{}`{} broken by known-plaintext model recovery: solved ct = {a}*pt + {b} (mod {modulus}); verified on fresh plaintext pt={} -> ct={}.",
                cand.name, cand.scheme_note(), pts[3], c4
            ),
            format!("a={a}, b={b}"),
            vec![
                format!(
                    "Solve affine model a = (c2-c1)/(p2-p1), b = c1 - a*p1 (mod {modulus}) -> a={a}, b={b}"
                ),
                format!(
                    "Check model on third pair pt={} -> ct={} == a*pt+b mod {modulus}",
                    pts[2], c3
                ),
                format!(
                    "Re-execute oracle on fresh plaintext pt={} -> ct={} == a*pt+b mod {modulus} -> VERIFIED",
                    pts[3], c4
                ),
            ],
            "Replace affine key mixing (`ct = a*pt + b`) with a PRP such as `AES128` or an AEAD.",
        ));
    }

    None
}

fn build_linear_witness(
    cand: &CandidateFn<'_>,
    attack_id: &str,
    summary: String,
    secret: String,
    trace_steps: Vec<String>,
    repair: &str,
) -> AttackWitness {
    let repairs = vec![
        repair.to_string(),
        "Replace with a modern AEAD cipher (e.g. AES-256-GCM or ChaCha20-Poly1305) with unique nonces."
            .to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        attack_id,
        &repairs,
    );
    AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps,
        recovered_secret: Some(secret),
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(2),
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

fn byte_pattern(seed: u64, len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| {
            let x = splitmix64(seed ^ (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
            (x & 0xff) as u8
        })
        .collect()
}

fn probe_linear_vector_1arg(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
) -> Option<AttackWitness> {
    if cand.params.len() != 1 {
        return None;
    }
    let msg_canon = &cand.param_canons[msg_idx];
    let is_z26_list = matches!(
        msg_canon,
        CanonType::Array(elem, _) if matches!(elem.as_ref(), CanonType::ZMod(ModSpec::Const(26)))
    );
    if is_z26_list {
        // Fixed-key affine cipher over Z_26 arrays: encrypt the alphabet to recover a,b.
        let alphabet: Vec<Value> = (0..26).map(|i| Value::Int(i)).collect();
        let out = call_fn_with_budget(
            session,
            &cand.dispatch_name,
            vec![Value::List(alphabet)],
            CA_EVAL_MAX_STEPS,
        )?;
        let c = value_to_z26_vec(&out)?;
        if c.len() != 26 {
            return None;
        }
        let a = (c[1] + 26 - c[0]) % 26;
        let b = c[0] % 26;
        if a == 1 || ((a * 0 + b) % 26 != c[0]) {
            return None; // additive shift handled by BRK-19; affine requires a != 1
        }
        if !(0..26).all(|i| (a * (i as u8) + b) % 26 == c[i as usize]) {
            return None;
        }
        // Fresh plaintext verification.
        let fresh = [7u8, 4, 11, 11, 14, 22, 14, 17, 11, 3];
        let fresh_val = Value::List(fresh.iter().map(|&x| Value::Int(x as i128)).collect());
        let ct_fresh = call_fn_with_budget(
            session,
            &cand.dispatch_name,
            vec![fresh_val],
            CA_EVAL_MAX_STEPS,
        )?;
        let ct_fresh = value_to_z26_vec(&ct_fresh)?;
        if ct_fresh.len() != fresh.len()
            || !fresh
                .iter()
                .zip(ct_fresh.iter())
                .all(|(&p, &cc)| (a * p + b) % 26 == cc)
            || ct_fresh == fresh
        {
            return None;
        }
        return Some(build_linear_witness(
            cand,
            "BRK-23",
            format!(
                "Affine cipher `{}`{} broken by chosen/known-plaintext recovery: recovered ct = {a}*pt + {b} (mod 26) from alphabet probe; re-verified on fresh plaintext.",
                cand.name, cand.scheme_note()
            ),
            format!("a={a}, b={b}"),
            vec![
                "Query encrypt on alphabet Z_26[0..26] -> solve a = c[1]-c[0], b = c[0] mod 26".to_string(),
                format!("Model ct = {a}*pt + {b} (mod 26) matches all 26 alphabet symbols"),
                "Re-execute fresh plaintext `HELLOWORLD` -> matches recovered affine model (!= plaintext) -> VERIFIED".to_string(),
            ],
            "Replace affine/linear symbol mixing with a PRP/AEAD cipher.",
        ));
    }

    let is_byte_seq = match msg_canon {
        CanonType::Bytes => true,
        CanonType::Array(elem, _) => {
            matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
        }
        _ => false,
    };
    if !is_byte_seq {
        return None;
    }
    let len = match msg_canon {
        CanonType::Array(_, Some(n)) if *n >= 2 => *n as usize,
        _ => 16,
    };
    let call = |sess: &mut EvalSession, bs: &[u8]| -> Option<Vec<u8>> {
        let out = call_fn_with_budget(
            sess,
            &cand.dispatch_name,
            vec![Value::Bytes(bs.to_vec())],
            CA_EVAL_MAX_STEPS,
        )?;
        value_to_byte_vec(&out)
    };

    let pt1 = byte_pattern(0x1111_2222_3333_4444, len);
    let pt2 = byte_pattern(0x5555_6666_7777_8888, len);
    let pt3 = byte_pattern(0x9999_AAAA_BBBB_CCCC, len);
    let ct1 = call(session, &pt1)?;
    let ct2 = call(session, &pt2)?;
    let ct3 = call(session, &pt3)?;
    if ct1.len() != len || ct2.len() != len || ct3.len() != len {
        return None;
    }

    // Constant-byte XOR keystream.
    let kx = ct1[0] ^ pt1[0];
    if kx != 0
        && pt1.iter().zip(&ct1).all(|(&p, &c)| (p ^ kx) == c)
        && pt2.iter().zip(&ct2).all(|(&p, &c)| (p ^ kx) == c)
        && pt3.iter().zip(&ct3).all(|(&p, &c)| (p ^ kx) == c)
        && ct3 != pt3
    {
        return Some(build_linear_witness(
            cand,
            "BRK-23",
            format!(
                "Fixed-key byte-XOR cipher `{}`{} broken by known-plaintext key recovery: recovered repeating key byte 0x{kx:02x}; re-verified on fresh plaintext.",
                cand.name, cand.scheme_note()
            ),
            format!("key=0x{kx:02x}"),
            vec![
                format!("Solve constant key byte k = ct[0] xor pt[0] = 0x{kx:02x} from known plaintext"),
                "Check k across all positions and second known pair -> exact match".to_string(),
                "Re-execute oracle on fresh plaintext -> ct == pt xor k (!= pt) -> VERIFIED".to_string(),
            ],
            "Do not reuse a fixed XOR key across blocks/messages; use a PRP/AEAD with unique nonces.",
        ));
    }

    // Constant-byte additive shift mod 256.
    let ka = ct1[0].wrapping_sub(pt1[0]);
    if ka != 0
        && pt1
            .iter()
            .zip(&ct1)
            .all(|(&p, &c)| p.wrapping_add(ka) == c)
        && pt2
            .iter()
            .zip(&ct2)
            .all(|(&p, &c)| p.wrapping_add(ka) == c)
        && pt3
            .iter()
            .zip(&ct3)
            .all(|(&p, &c)| p.wrapping_add(ka) == c)
        && ct3 != pt3
    {
        return Some(build_linear_witness(
            cand,
            "BRK-23",
            format!(
                "Fixed-key byte additive-shift cipher `{}`{} broken by known-plaintext key recovery: recovered byte key {ka} (mod 256); re-verified on fresh plaintext.",
                cand.name, cand.scheme_note()
            ),
            format!("key={ka}"),
            vec![
                format!("Solve constant shift k = ct[0]-pt[0] mod 256 = {ka} from known plaintext"),
                "Check k across all positions and second known pair -> exact match".to_string(),
                "Re-execute oracle on fresh plaintext -> ct == pt + k mod 256 (!= pt) -> VERIFIED".to_string(),
            ],
            "Replace bytewise additive key mixing with a PRP/AEAD cipher.",
        ));
    }
    None
}

fn probe_structural_linear_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
) -> Option<AttackWitness> {
    let (key_idx_opt, msg_idx) = resolve_key_msg_indices(cand)?;
    if cand.params.len() > 2 {
        return None;
    }
    if cand.params.len() == 1 {
        if let Some(w) = probe_linear_vector_1arg(session, cand, msg_idx) {
            return Some(w);
        }
    }
    let msg_canon = &cand.param_canons[msg_idx];
    if scalar_spec(msg_canon).is_some() {
        if let Some(ki) = key_idx_opt {
            if cand.params.len() == 2
                && scalar_spec(&cand.param_canons[ki]).is_some()
                && !is_bare_scalar_zmod_helper(cand, msg_idx, Some(ki))
            {
                if let Some(w) = probe_linear_scalar(session, cand, msg_idx, Some(ki)) {
                    return Some(w);
                }
            }
        } else if cand.params.len() == 1 {
            if let Some(w) = probe_linear_scalar(session, cand, msg_idx, None) {
                return Some(w);
            }
        }
    }
    None
}

// ---- BRK-24: monoalphabetic substitution recovery ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SubstMode {
    Z26List,
    AsciiStr,
    AsciiBytes,
}

fn subst_message_value(mode: SubstMode, indices: &[u8]) -> Value {
    match mode {
        SubstMode::Z26List => {
            Value::List(indices.iter().map(|&x| Value::Int(x as i128)).collect())
        }
        SubstMode::AsciiStr => Value::Str(indices.iter().map(|&x| (b'A' + x) as char).collect()),
        SubstMode::AsciiBytes => {
            Value::Bytes(indices.iter().map(|&x| b'A' + x).collect())
        }
    }
}

fn value_to_any_z26_vec(v: &Value) -> Option<Vec<u8>> {
    value_to_z26_vec(v).or_else(|| value_to_ascii_z26_vec(v))
}

fn permutation_indices(seed: u64) -> Vec<u8> {
    let mut v: Vec<u8> = (0..26).collect();
    let mut st = seed;
    for i in (1..26).rev() {
        st = splitmix64(st ^ (i as u64));
        let j = (st as usize) % (i + 1);
        v.swap(i, j);
    }
    v
}

fn subst_key_value(key_canon: &CanonType, mode: SubstMode) -> Option<Value> {
    let perm = permutation_indices(0x5A17_0AFE_1234_5678);
    match key_canon {
        CanonType::Str => Some(Value::Str(
            perm.iter().map(|&x| (b'A' + x) as char).collect(),
        )),
        CanonType::Bytes => Some(Value::Bytes(perm.iter().map(|&x| b'A' + x).collect())),
        CanonType::Array(elem, _) => match elem.as_ref() {
            CanonType::ZMod(ModSpec::Const(26))
            | CanonType::Int
            | CanonType::Nat
            | CanonType::Byte
            | CanonType::Field(_) => {
                if matches!(elem.as_ref(), CanonType::Byte) {
                    Some(Value::Bytes(perm))
                } else {
                    Some(Value::List(
                        perm.iter().map(|&x| Value::Int(x as i128)).collect(),
                    ))
                }
            }
            _ => None,
        },
        CanonType::Any => match mode {
            SubstMode::Z26List => Some(Value::List(
                perm.iter().map(|&x| Value::Int(x as i128)).collect(),
            )),
            SubstMode::AsciiStr => Some(Value::Str(
                perm.iter().map(|&x| (b'A' + x) as char).collect(),
            )),
            SubstMode::AsciiBytes => Some(Value::Bytes(perm.iter().map(|&x| b'A' + x).collect())),
        },
        _ => None,
    }
}

fn is_affine_substitution_table(t: &[u8; 26]) -> bool {
    for a in 0u8..26 {
        for b in 0u8..26 {
            if (0..26).all(|i| (a * (i as u8) + b) % 26 == t[i]) {
                return true;
            }
        }
    }
    false
}

fn probe_substitution_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
) -> Option<AttackWitness> {
    if cand.params.len() == 0 || cand.params.len() > 2 {
        return None;
    }
    let (key_idx_opt, msg_idx) = resolve_key_msg_indices(cand)?;
    let msg_canon = &cand.param_canons[msg_idx];

    let modes: Vec<SubstMode> = match msg_canon {
        CanonType::Array(elem, _)
            if matches!(elem.as_ref(), CanonType::ZMod(ModSpec::Const(26))) =>
        {
            vec![SubstMode::Z26List]
        }
        CanonType::Str => vec![SubstMode::AsciiStr],
        CanonType::Bytes => vec![SubstMode::AsciiBytes, SubstMode::AsciiStr],
        CanonType::Array(elem, _)
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) =>
        {
            vec![SubstMode::AsciiBytes, SubstMode::AsciiStr]
        }
        CanonType::Any => vec![
            SubstMode::Z26List,
            SubstMode::AsciiStr,
            SubstMode::AsciiBytes,
        ],
        _ => return None,
    };

    // Obtain a secret key via scheme keygen() if available (one deterministic key for all queries).
    let mut keygen_val: Option<Value> = None;
    if key_idx_opt.is_some()
        && let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        keygen_val = call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS);
    }
    let key_canon = key_idx_opt.map(|k| &cand.param_canons[k]);

    for mode in modes {
        let key_val: Option<Value> = if let Some(_k) = key_idx_opt {
            if let Some(kv) = &keygen_val {
                Some(kv.clone())
            } else {
                let kc = key_canon?;
                Some(subst_key_value(kc, mode)?)
            }
        } else {
            None
        };
        let call = |sess: &mut EvalSession, idxs: &[u8]| -> Option<Vec<u8>> {
            let msgv = subst_message_value(mode, idxs);
            let args = make_ordered_args(
                cand.params.len(),
                msg_idx,
                key_idx_opt,
                msgv,
                key_val.clone(),
            )?;
            let out = call_fn_with_budget(sess, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
            value_to_any_z26_vec(&out)
        };

        // 1. Chosen-plaintext alphabet query recovers the candidate substitution table.
        let alphabet: Vec<u8> = (0..26).collect();
        let Some(ct_alpha) = call(session, &alphabet) else {
            continue;
        };
        if ct_alpha.len() != 26 {
            continue;
        }
        let mut table = [0u8; 26];
        table.copy_from_slice(&ct_alpha);
        let mut sorted = table;
        sorted.sort_unstable();
        if !(0..26).all(|i| sorted[i] == i as u8) {
            continue; // not a bijection
        }
        if (0..26).all(|i| table[i] == i as u8) {
            continue; // identity / no encryption
        }
        // Exclude trivial affine maps already handled by BRK-19/BRK-23.
        if is_affine_substitution_table(&table) {
            continue;
        }

        // 2. Position-independence checks: rotated alphabet and repeated alphabet.
        let rotated: Vec<u8> = (0..26).map(|i| ((i + 7) % 26) as u8).collect();
        let Some(ct_rot) = call(session, &rotated) else {
            continue;
        };
        if ct_rot.len() != 26
            || !rotated
                .iter()
                .enumerate()
                .all(|(i, &p)| table[p as usize] == ct_rot[i])
        {
            continue;
        }
        let repeated: Vec<u8> = (0..52).map(|i| (i % 26) as u8).collect();
        let Some(ct_rep) = call(session, &repeated) else {
            continue;
        };
        if ct_rep.len() != 52
            || !repeated
                .iter()
                .enumerate()
                .all(|(i, &p)| table[p as usize] == ct_rep[i])
        {
            continue;
        }

        // 3. Fresh-plaintext verification with recovered table and its inverse.
        let fresh = [7u8, 4, 11, 11, 14, 22, 14, 17, 11, 3]; // HELLOWORLD
        let Some(ct_fresh) = call(session, &fresh) else {
            continue;
        };
        if ct_fresh.len() != fresh.len() || ct_fresh == fresh {
            continue;
        }
        let predicted: Vec<u8> = fresh.iter().map(|&p| table[p as usize]).collect();
        if predicted != ct_fresh {
            continue;
        }
        let mut inv = [0u8; 26];
        for (i, &c) in table.iter().enumerate() {
            inv[c as usize] = i as u8;
        }
        let decrypted: Vec<u8> = ct_fresh.iter().map(|&c| inv[c as usize]).collect();
        if decrypted != fresh {
            continue;
        }

        let table_str: String = table
            .iter()
            .map(|&x| (b'A' + x) as char)
            .collect();
        let summary = format!(
            "Monoalphabetic substitution cipher `{}`{} broken via chosen-plaintext table recovery: encrypting the alphabet recovered the 26-symbol permutation table `{table_str}` (26! ~= 2^88 keyspace); re-verified on fresh plaintext (decrypt(encrypt(HELLOWORLD)) == HELLOWORLD).",
            cand.name, cand.scheme_note()
        );
        let repairs = vec![
            "Do not use monoalphabetic substitution ciphers for confidentiality (keyspace 26! ~= 2^88 is below 128-bit security and broken by frequency/chosen-plaintext analysis).".to_string(),
            "Use `AES128`/`ChaCha20` (AEAD) with a 128-bit+ key instead.".to_string(),
        ];
        let diag = make_witness_diagnostic(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            cand.span,
            summary.clone(),
            BurnCause::AttackWitness,
            "BRK-24",
            &repairs,
        );
        let mode_label = match mode {
            SubstMode::Z26List => "Z_26 list",
            SubstMode::AsciiStr => "ASCII Str",
            SubstMode::AsciiBytes => "ASCII Bytes",
        };
        return Some(AttackWitness {
            attack_id: "BRK-24".to_string(),
            attack_class: "KeyRecovery".to_string(),
            target_name: cand.name.to_string(),
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!(
                    "Encrypt alphabet A..Z via proofoven-eval ({mode_label}) -> recovered permutation table `{table_str}`"
                ),
                "Confirm position-independence on rotated alphabet and repeated alphabet queries"
                    .to_string(),
                "Re-execute fresh plaintext HELLOWORLD -> matches table prediction; inverse table recovers HELLOWORLD -> VERIFIED"
                    .to_string(),
            ],
            recovered_secret: Some(format!("substitution_table={table_str}")),
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: Some(AttackGoal::KeyRecovery),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(4),
            data_bytes: Some((26 + 26 + 52 + fresh.len()) as u64),
            repair_recipe: repairs,
            diagnostic: diag,
        });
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
        Stmt::Recv { pattern, source, .. } => {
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
        Expr::Unary { op, expr } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr_compact(&expr.node)),
            UnaryOp::Neg => format!("-{}", format_expr_compact(&expr.node)),
            UnaryOp::BitNot => format!("~{}", format_expr_compact(&expr.node)),
            UnaryOp::Not => format!("not {}", format_expr_compact(&expr.node)),
        },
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
                BinOp::IsNotion => "is",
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
