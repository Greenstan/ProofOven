use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_eval::{EvalOptions, EvalSession, Value};
use proofoven_ir::scheme_roles::{resolve_call_schema, scheme_kind_to_role, PrimitiveRole};
use proofoven_ir::schemes::{canonical_method_role, SchemeInfo, SchemeKind};
use proofoven_ir::type_canon::{
    canonicalize_type, eval_const_u64, types_compatible, CanonType, ModSpec, TypeAliasTable,
};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, ProtoItem, TypedIr};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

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
    ret_canon: Option<CanonType>,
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
                let ret_canon = ret.as_ref().map(|t| canonicalize_type(t, aliases));
                out.push(CandidateFn {
                    name: name.as_str(),
                    dispatch_name,
                    params: params.as_slice(),
                    ret: ret.as_ref(),
                    span: item.span,
                    param_canons,
                    ret_canon,
                    scheme: scheme.cloned(),
                });
            }
            _ => {}
        }
    }
}

/// Run all L1 protocol, ZKP, Fiat-Shamir, nonce-reuse, and evaluator-backed cipher detectors.
pub fn falsify_protocols(ir: &TypedIr) -> ProtoFalsifyResult {
    falsify_protocols_with_options(ir, crate::AttackOptions::default())
}

/// Run all L1 detectors with an explicit attack-probe seed policy.
pub fn falsify_protocols_with_options(
    ir: &TypedIr,
    attack_opts: crate::AttackOptions,
) -> ProtoFalsifyResult {
    let mut out = ProtoFalsifyResult::default();
    let attack_seed = attack_opts.seed;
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

    let scheme_role_map = build_scheme_info_map(ir);
    let key_param_slots = build_key_param_slots(&fn_candidates);

    for decl in decls {
        match &decl.node {
            TopDecl::Protocol { name, params, requires, body, .. } => {
                let proto_item = proto_map.get(name.as_str()).copied();
                detect_replay(name, requires, body, proto_item, decl.span, &mut out.witnesses);
                detect_missing_zkp_vfy(name, body, decl.span, &mut out.witnesses);
                detect_frozen_heart_in_proto(
                    name,
                    params,
                    body,
                    decl.span,
                    &mut out.witnesses,
                    Some(ir),
                    attack_seed,
                );
                detect_nonce_reuse_in_proto(
                    name,
                    body,
                    decl.span,
                    &key_param_slots,
                    &scheme_role_map,
                    &mut out,
                );
            }
            TopDecl::Scenario { name, inputs, .. } => {
                detect_nonce_reuse_in_scenario(name, inputs, decl.span, &mut out);
            }
            TopDecl::Fn { name, params, ret, body, .. } => {
                let _ = (ret,);
                detect_frozen_heart_in_stmts(
                    name,
                    params,
                    body,
                    decl.span,
                    &mut out.witnesses,
                    Some(ir),
                    attack_seed,
                );
                detect_nonce_reuse_in_fn(
                    name,
                    params,
                    body,
                    decl.span,
                    Some(ir),
                    attack_seed,
                    &key_param_slots,
                    &scheme_role_map,
                    &mut out,
                );
            }
            _ => {}
        }
    }

    if !fn_candidates.is_empty() {
        analyze_cipher_functions_via_eval(
            ir,
            &fn_candidates,
            attack_opts,
            &mut out.witnesses,
            &mut out.extra_diagnostics,
        );
        probe_scheme_security_games_eval(
            ir,
            &fn_candidates,
            attack_opts,
            &mut out.witnesses,
        );
    }

    // Spec 18 Phase 6: executed two-time pad / additive-mask witnesses (`BRK-25`).
    probe_key_reuse_eval(ir, &fn_candidates, attack_opts, &mut out.witnesses);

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
// 1. Structural protocol detectors (replay, ZKP verification, Frozen Heart,
//    nonce reuse).  All findings here are *suspected* static findings emitted
//    as `W_HEURISTIC_FINDING` warnings; they never burn a verdict.
// ---------------------------------------------------------------------------

/// Build a suspected static-finding witness (`W_HEURISTIC_FINDING`).
///
/// Spec 16 D5 / AT-08: static detectors must never produce `🔥 BURNT`; only a
/// concretely re-executed witness may do that.  The witness keeps its detector
/// ID for JSON/UI consumers but carries a warning diagnostic.
#[allow(clippy::too_many_arguments)]
fn make_heuristic_witness(
    attack_id: &str,
    attack_class: &str,
    target_name: &str,
    span: Span,
    summary: String,
    trace_steps: Vec<String>,
    goal: AttackGoal,
    access_model: AccessModel,
    repairs: Vec<String>,
) -> AttackWitness {
    let message = format!(
        "[{attack_id}] {summary} (suspected by static analysis; not re-executed)"
    );
    let mut diag = DiagnosticEnvelope::warning("W_HEURISTIC_FINDING", span, message)
        .with_cause(BurnCause::AttackWitness);
    diag.witness_artifact = Some(attack_id.to_string());
    for tip in &repairs {
        diag = diag.with_repair(tip.clone());
    }
    AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: attack_class.to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: false,
        trace_steps,
        recovered_secret: None,
        observed_advantage: None,
        claimed_bound: None,
        goal: Some(goal),
        access_model: Some(access_model),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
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

#[derive(Default)]
struct ReplayFacts {
    state_vars: BTreeSet<String>,
    loop_vars: BTreeSet<String>,
    roundish_vars: BTreeSet<String>,
    updated_state_vars: BTreeSet<String>,
    guard_state_vars: BTreeSet<String>,
    manual_rounds: usize,
    has_loop_round: bool,
    has_send: bool,
    first_sender: Option<String>,
    first_receiver: Option<String>,
}

fn collect_replay_facts(body: &[Spanned<ProtoStmt>], facts: &mut ReplayFacts) {
    for item in body {
        match &item.node {
            ProtoStmt::State(entries) => {
                for (name, _) in entries {
                    facts.state_vars.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } => {
                facts.manual_rounds += 1;
                collect_replay_facts(body, facts);
            }
            ProtoStmt::LoopRound { var, body, .. } => {
                facts.has_loop_round = true;
                facts.loop_vars.insert(var.clone());
                facts.roundish_vars.insert(var.clone());
                collect_replay_facts(body, facts);
            }
            ProtoStmt::Phase { body, .. } => collect_replay_facts(body, facts),
            ProtoStmt::SendArrow { from, to, .. } => {
                facts.has_send = true;
                if facts.first_sender.is_none() {
                    facts.first_sender = Some(from.clone());
                }
                if facts.first_receiver.is_none() {
                    facts.first_receiver = Some(to.clone());
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_replay_stmt(&s.node, facts);
                }
            }
            ProtoStmt::Stmt(s) => collect_replay_stmt(s, facts),
        }
    }
}

fn collect_replay_stmt(stmt: &Stmt, facts: &mut ReplayFacts) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut lhs = Vec::new();
            collect_pattern_idents(pattern, &mut lhs);
            for n in &lhs {
                if facts.state_vars.contains(n) {
                    facts.updated_state_vars.insert(n.clone());
                }
            }
            if let Some(sv) = state_plus_one_operand(&value.node, &facts.state_vars) {
                let _ = sv;
                for n in lhs {
                    facts.roundish_vars.insert(n);
                }
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            if let Some(s) = freshness_guard_state_var(&cond.node, facts) {
                facts.guard_state_vars.insert(s);
            }
        }
        Stmt::Send { .. } | Stmt::Recv { .. } => facts.has_send = true,
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(s) = freshness_guard_state_var(&cond.node, facts) {
                facts.guard_state_vars.insert(s);
            }
            for s in then_branch {
                collect_replay_stmt(&s.node, facts);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_replay_stmt(&s.node, facts);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_replay_stmt(&s.node, facts);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            if let Some(s) = freshness_guard_state_var(&scrutinee.node, facts) {
                facts.guard_state_vars.insert(s);
            }
            for (_, body) in arms {
                for s in body {
                    collect_replay_stmt(&s.node, facts);
                }
            }
        }
        _ => {}
    }
}

fn is_ident_named(expr: &Expr, names: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Ident(s) if names.contains(s) => Some(s.clone()),
        _ => None,
    }
}

fn state_plus_one_operand(expr: &Expr, state_vars: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Binary { op: BinOp::Add, lhs, rhs } => {
            if matches!(lhs.node, Expr::Int(1)) {
                is_ident_named(&rhs.node, state_vars)
            } else if matches!(rhs.node, Expr::Int(1)) {
                is_ident_named(&lhs.node, state_vars)
            } else {
                None
            }
        }
        Expr::Binary { op: BinOp::Mod, lhs, .. } => state_plus_one_operand(&lhs.node, state_vars),
        _ => None,
    }
}

/// Structural freshness guard: `round == counter + 1` (or `counter == round - 1`),
/// where `round` is a loop round variable and `counter` is a persistent state slot.
fn freshness_guard_state_var(expr: &Expr, facts: &ReplayFacts) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => freshness_guard_state_var(&lhs.node, facts)
            .or_else(|| freshness_guard_state_var(&rhs.node, facts)),
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => match_round_eq_counter_plus_one(&lhs.node, &rhs.node, facts)
            .or_else(|| match_round_eq_counter_plus_one(&rhs.node, &lhs.node, facts)),
        _ => None,
    }
}

fn match_round_eq_counter_plus_one(
    round_side: &Expr,
    counter_side: &Expr,
    facts: &ReplayFacts,
) -> Option<String> {
    let _round = is_ident_named(round_side, &facts.roundish_vars)?;
    match counter_side {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let one_lhs = matches!(lhs.node, Expr::Int(1));
            let one_rhs = matches!(rhs.node, Expr::Int(1));
            if one_lhs {
                is_ident_named(&rhs.node, &facts.state_vars)
            } else if one_rhs {
                is_ident_named(&lhs.node, &facts.state_vars)
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::Int(1)) => {
            // Counter is written as `(round - 1) == counter`; re-use matcher by
            // swapping the counter/round roles is handled at the caller for the
            // common `counter == round - 1` shape only.
            let _ = lhs;
            None
        }
        _ => None,
    }
}

fn freshness_guard_state_var_reversed(expr: &Expr, facts: &ReplayFacts) -> Option<String> {
    // Also accept `counter == round - 1`.
    match expr {
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let counter = is_ident_named(&lhs.node, &facts.state_vars)?;
            match &rhs.node {
                Expr::Binary {
                    op: BinOp::Sub,
                    lhs: r,
                    rhs: one,
                } if matches!(one.node, Expr::Int(1))
                    && is_ident_named(&r.node, &facts.roundish_vars).is_some() =>
                {
                    Some(counter)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn detect_replay(
    name: &str,
    requires: &[Spanned<Expr>],
    body: &[Spanned<ProtoStmt>],
    _proto_item: Option<&ProtoItem>,
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut facts = ReplayFacts::default();
    collect_replay_facts(body, &mut facts);
    // Collect reversed `counter == round - 1` forms too.
    let mut reversed_guards = BTreeSet::new();
    collect_reversed_freshness_guards(body, &facts, &mut reversed_guards);
    facts.guard_state_vars.extend(reversed_guards);

    let has_valid_guard = facts
        .guard_state_vars
        .iter()
        .any(|s| facts.updated_state_vars.contains(s));
    let _ = requires; // requires text is never used as a guard heuristic

    let is_multi_round =
        facts.has_loop_round || (facts.manual_rounds >= 2 && !facts.state_vars.is_empty());
    if !is_multi_round || !facts.has_send || has_valid_guard {
        return;
    }

    let sender = facts
        .first_sender
        .unwrap_or_else(|| "Client".to_string());
    let receiver = facts
        .first_receiver
        .unwrap_or_else(|| "Server".to_string());
    let summary = format!(
        "Multi-round protocol `{name}` has no structural round-freshness guard pinning a loop round variable to `state_counter + 1` with a matching state update: replaying a prior-round message from `{sender}` into `{receiver}` is not rejected."
    );
    let repairs = vec![
        format!("Maintain a persistent round counter in `state:` on `{receiver}` and update it after each accepted round."),
        "Add `verify r == <counter> + 1 else abort(...)` before updating state or emitting outputs.".to_string(),
    ];
    let trace = vec![
        format!("Structural scan: loop_round={}, manual_rounds={}, state_slots={:?}", facts.has_loop_round, facts.manual_rounds, facts.state_vars),
        format!("No freshness guard binding a round variable to `state + 1` with a state update was found (abort strings are ignored)."),
    ];
    witnesses.push(make_heuristic_witness(
        "PROTO-REPLAY",
        "Replay",
        name,
        span,
        summary,
        trace,
        AttackGoal::SoundnessBreak,
        AccessModel::ActiveProtocol,
        repairs,
    ));
}

fn collect_reversed_freshness_guards(
    body: &[Spanned<ProtoStmt>],
    facts: &ReplayFacts,
    out: &mut BTreeSet<String>,
) {
    fn scan_stmt(stmt: &Stmt, facts: &ReplayFacts, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if let Some(s) = freshness_guard_state_var_reversed(&cond.node, facts) {
                    out.insert(s);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(s) = freshness_guard_state_var_reversed(&cond.node, facts) {
                    out.insert(s);
                }
                for s in then_branch {
                    scan_stmt(&s.node, facts, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, facts, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, facts, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, facts, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in body {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_reversed_freshness_guards(body, facts, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, facts, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, facts, out),
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Missing ZKP verification (structural, rename-tolerant)
// ---------------------------------------------------------------------------

fn sample_expr_is_proof_candidate(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(callee.node, Expr::Field { .. }) || args.len() >= 2
        }
        _ => false,
    }
}

fn pattern_is_tuple_like(pat: &Pattern) -> bool {
    matches!(pat, Pattern::Tuple(_) | Pattern::Constructor { .. })
}

fn collect_tuple_sample_vars(body: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Sample { pattern, dist } => {
                let take = pattern_is_tuple_like(pattern)
                    || sample_expr_is_proof_candidate(&dist.node);
                if take {
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    out.extend(names);
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                if let Expr::InlineSample(inner) = &value.node {
                    let take = pattern_is_tuple_like(pattern)
                        || sample_expr_is_proof_candidate(&inner.node);
                    if take {
                        let mut names = Vec::new();
                        collect_pattern_idents(pattern, &mut names);
                        out.extend(names);
                    }
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in body {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_tuple_sample_vars(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

fn collect_zkp_data_used_vars(body: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
            Stmt::Output(e) | Stmt::Yield(e) => collect_expr_idents(&e.node, out),
            Stmt::Deliver { msg, .. } => collect_expr_idents(&msg.node, out),
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            // Verify/Assert/Send/Recv/Sample/pattern/abort strings are not data uses.
            _ => {}
        }
    }
    for item in body {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_zkp_data_used_vars(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

fn expr_is_cryptographic_verify(expr: &Expr) -> bool {
    if expr_calls_verify(expr) {
        return true;
    }
    match expr {
        Expr::Binary { lhs, rhs, .. } => {
            // An equality relation that includes a call is a plausible algebraic
            // proof check; a pure predicate such as `len(pi) > 0` is not.
            matches!(expr_op(expr), Some(BinOp::Eq))
                && (expr_contains_call(&lhs.node) || expr_contains_call(&rhs.node))
        }
        Expr::Unary { expr, .. } => expr_is_cryptographic_verify(&expr.node),
        _ => false,
    }
}

fn expr_op(expr: &Expr) -> Option<BinOp> {
    match expr {
        Expr::Binary { op, .. } => Some(*op),
        _ => None,
    }
}

fn expr_contains_call(expr: &Expr) -> bool {
    match expr {
        Expr::Call { .. } => true,
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_contains_call(&expr.node),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_call(&lhs.node) || expr_contains_call(&rhs.node)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_contains_call(&x.node))
        }
        _ => false,
    }
}

fn detect_missing_zkp_vfy(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    proto_span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut tuple_vars = BTreeSet::new();
    collect_tuple_sample_vars(body, &mut tuple_vars);
    if tuple_vars.is_empty() {
        return;
    }
    let mut data_used = BTreeSet::new();
    collect_zkp_data_used_vars(body, &mut data_used);
    let proof_like: BTreeSet<String> = tuple_vars
        .iter()
        .filter(|v| !data_used.contains(*v))
        .cloned()
        .collect();
    if proof_like.is_empty() {
        return;
    }

    let state_vars = collect_proto_state_vars(body);
    let mut pending: BTreeMap<String, BTreeMap<String, Span>> = BTreeMap::new();
    let mut flagged: BTreeSet<(String, String)> = BTreeSet::new();
    let mut witnesses_out: Vec<AttackWitness> = Vec::new();

    fn flag(
        proto_name: &str,
        party: &str,
        pvar: &str,
        sink: &str,
        span: Span,
        out: &mut Vec<AttackWitness>,
    ) {
        let summary = format!(
            "Protocol `{proto_name}`: `{party}` reaches {sink} without a dominating cryptographic verification of received proof-like value `{pvar}` (a length/non-cryptographic `verify` does not count)."
        );
        let repairs = vec![
            format!("Add `verify ZKP.verify(vk, stmt, {pvar}) else abort(\"bad_zkp\")` before {sink} in `{party}`."),
            "Ensure every untrusted proof/commitment object is cryptographically verified before state mutation or output release.".to_string(),
        ];
        let trace = vec![
            format!("`{pvar}` was produced by a tuple-sampling/encapsulation step and transmitted to `{party}`"),
            format!("No cryptographic verification of `{pvar}` dominates {sink}"),
        ];
        out.push(make_heuristic_witness(
            "PROTO-MISSING-ZKP",
            "Forgery",
            proto_name,
            span,
            summary,
            trace,
            AttackGoal::SoundnessBreak,
            AccessModel::ActiveProtocol,
            repairs,
        ));
    }

    fn scan_stmt(
        proto_name: &str,
        party: &str,
        stmt: &Spanned<Stmt>,
        proof_like: &BTreeSet<String>,
        state_vars: &BTreeSet<String>,
        pending: &mut BTreeMap<String, BTreeMap<String, Span>>,
        flagged: &mut BTreeSet<(String, String)>,
        out: &mut Vec<AttackWitness>,
    ) {
        match &stmt.node {
            Stmt::Recv { pattern, .. } => {
                let mut names = Vec::new();
                collect_pattern_idents(pattern, &mut names);
                for n in names {
                    if proof_like.contains(&n) {
                        pending.entry(party.to_string()).or_default().insert(n, stmt.span);
                    }
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if expr_is_cryptographic_verify(&cond.node) {
                    let mut checked = BTreeSet::new();
                    collect_expr_idents(&cond.node, &mut checked);
                    if let Some(list) = pending.get_mut(party) {
                        for v in checked {
                            list.remove(&v);
                        }
                    }
                }
            }
            Stmt::Expr(e) if expr_calls_verify(&e.node) => {
                let mut checked = BTreeSet::new();
                collect_expr_idents(&e.node, &mut checked);
                if let Some(list) = pending.get_mut(party) {
                    for v in checked {
                        list.remove(&v);
                    }
                }
            }
            Stmt::Assign { pattern, .. } => {
                let mut lhs = Vec::new();
                collect_pattern_idents(pattern, &mut lhs);
                if lhs.iter().any(|n| state_vars.contains(n)) {
                    if let Some(list) = pending.get_mut(party) {
                        let vars: Vec<(String, Span)> =
                            list.iter().map(|(k, v)| (k.clone(), *v)).collect();
                        for (pvar, sp) in vars {
                            if flagged.insert((party.to_string(), pvar.clone())) {
                                flag(proto_name, party, &pvar, "state mutation", sp, out);
                            }
                        }
                        list.clear();
                    }
                }
            }
            Stmt::Output(_) => {
                if let Some(list) = pending.get_mut(party) {
                    let vars: Vec<(String, Span)> =
                        list.iter().map(|(k, v)| (k.clone(), *v)).collect();
                    for (pvar, sp) in vars {
                        if flagged.insert((party.to_string(), pvar.clone())) {
                            flag(proto_name, party, &pvar, "output release", sp, out);
                        }
                    }
                    list.clear();
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                for s in then_branch {
                    scan_stmt(proto_name, party, s, proof_like, state_vars, pending, flagged, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(proto_name, party, s, proof_like, state_vars, pending, flagged, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(proto_name, party, s, proof_like, state_vars, pending, flagged, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(proto_name, party, s, proof_like, state_vars, pending, flagged, out);
                    }
                }
            }
            _ => {}
        }
    }

    fn scan_proto(
        proto_name: &str,
        stmts: &[Spanned<ProtoStmt>],
        proof_like: &BTreeSet<String>,
        state_vars: &BTreeSet<String>,
        pending: &mut BTreeMap<String, BTreeMap<String, Span>>,
        flagged: &mut BTreeSet<(String, String)>,
        out: &mut Vec<AttackWitness>,
    ) {
        for item in stmts {
            match &item.node {
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => scan_proto(
                    proto_name, body, proof_like, state_vars, pending, flagged, out,
                ),
                ProtoStmt::SendArrow { to, msg, .. } => {
                    let mut idents = BTreeSet::new();
                    collect_expr_idents(&msg.node, &mut idents);
                    for id in idents {
                        if proof_like.contains(&id) {
                            pending
                                .entry(to.clone())
                                .or_default()
                                .entry(id)
                                .or_insert(item.span);
                        }
                    }
                }
                ProtoStmt::PartyBlock { party, body } => {
                    for s in body {
                        scan_stmt(
                            proto_name, party, s, proof_like, state_vars, pending, flagged, out,
                        );
                    }
                }
                ProtoStmt::OnHandler {
                    trigger,
                    args,
                    body,
                    ..
                } => {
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
                            if proof_like.contains(&id) {
                                pending
                                    .entry(actor.clone())
                                    .or_default()
                                    .entry(id)
                                    .or_insert(item.span);
                            }
                        }
                    }
                    for s in body {
                        scan_stmt(
                            proto_name, &actor, s, proof_like, state_vars, pending, flagged, out,
                        );
                    }
                }
                ProtoStmt::Stmt(s) => {
                    let sp = Spanned::new(s.clone(), item.span);
                    scan_stmt(
                        proto_name, "Receiver", &sp, proof_like, state_vars, pending, flagged,
                        out,
                    )
                }
                ProtoStmt::State(_) => {}
            }
        }
    }

    scan_proto(
        proto_name,
        body,
        &proof_like,
        &state_vars,
        &mut pending,
        &mut flagged,
        &mut witnesses_out,
    );

    for (party, list) in &pending {
        for (pvar, sp) in list {
            if flagged.insert((party.clone(), pvar.clone())) {
                flag(
                    proto_name,
                    party,
                    pvar,
                    "protocol termination / implicit acceptance",
                    if sp.line > 0 { *sp } else { proto_span },
                    &mut witnesses_out,
                );
            }
        }
    }
    witnesses.extend(witnesses_out);
}

// ---------------------------------------------------------------------------
// 3. Frozen Heart / Weak Fiat-Shamir (structural challenge/transcript analysis)
// ---------------------------------------------------------------------------

fn strip_outer_mod(expr: &Expr) -> &Expr {
    if let Expr::Binary {
        op: BinOp::Mod,
        lhs,
        ..
    } = expr
    {
        strip_outer_mod(&lhs.node)
    } else {
        expr
    }
}

fn collect_assignments<'a>(
    stmts: &'a [(Span, &'a Stmt)],
    out: &mut Vec<(Span, String, &'a Expr)>,
) {
    for (sp, s) in stmts {
        if let Stmt::Assign {
            pattern: Pattern::Ident(lhs),
            value,
            ..
        } = s
        {
            out.push((*sp, lhs.clone(), &value.node));
        }
    }
}

fn linear_response_parts(expr: &Expr) -> Option<(String, String, String)> {
    let expr = strip_outer_mod(expr);
    let Expr::Binary { op, lhs, rhs } = expr else {
        return None;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub) {
        return None;
    }
    let try_side = |nonce_expr: &Expr, prod_expr: &Expr| -> Option<(String, String, String)> {
        let Expr::Ident(n) = nonce_expr else {
            return None;
        };
        let Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } = prod_expr
        else {
            return None;
        };
        let li = match &lhs.node {
            Expr::Ident(s) => s.clone(),
            _ => return None,
        };
        let ri = match &rhs.node {
            Expr::Ident(s) => s.clone(),
            _ => return None,
        };
        Some((n.clone(), li, ri))
    };
    if let Some((n, a, b)) = try_side(&lhs.node, &rhs.node) {
        return Some((n, a, b));
    }
    if let Some((n, a, b)) = try_side(&rhs.node, &lhs.node) {
        return Some((n, a, b));
    }
    None
}

fn fs_hash_assignment<'a>(
    stmts: &'a [(Span, &'a Stmt)],
    challenge: &str,
) -> Option<(Span, &'a [CallArg])> {
    for (sp, s) in stmts {
        if let Stmt::Assign {
            pattern: Pattern::Ident(lhs),
            value,
            ..
        } = s
            && lhs == challenge
            && let Expr::Call { args, .. } = &value.node
        {
            return Some((*sp, args.as_slice()));
        }
    }
    None
}

fn pow_base_ident(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            ..
        } => match &lhs.node {
            Expr::Ident(s) => Some(s.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn assignment_dependencies(assigns: &[(Span, String, &Expr)]) -> BTreeMap<String, BTreeSet<String>> {
    let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (_, lhs, rhs) in assigns {
        let mut ids = BTreeSet::new();
        collect_expr_idents(rhs, &mut ids);
        deps.entry(lhs.clone()).or_default().extend(ids);
    }
    deps
}

/// Transitively expand identifiers through local assignment dataflow.
fn expand_dependency_idents(
    initial: &BTreeSet<String>,
    deps: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut out = initial.clone();
    for _ in 0..32 {
        let mut changed = false;
        let snapshot: Vec<String> = out.iter().cloned().collect();
        for id in snapshot {
            if let Some(ds) = deps.get(&id) {
                for d in ds {
                    if out.insert(d.clone()) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    out
}

/// Return `true` only when the function/protocol body is structurally a verifier
/// for the candidate response equation (response is an input parameter, or a
/// `verify`/`assert`/comparison return checks that response equation). Unrelated
/// `assert(true)` or `verify(...)` statements must NEVER disable Weak Fiat-Shamir.
fn is_verifier_for_response(
    stmts: &[(Span, &Stmt)],
    params: &[Param],
    resp_lhs: &str,
    challenge_name: &str,
    secret_name: &str,
) -> bool {
    if params.iter().any(|p| p.name == resp_lhs) {
        return true;
    }
    let expr_checks_response = |e: &Expr| -> bool {
        let mut ids = BTreeSet::new();
        collect_expr_idents(e, &mut ids);
        ids.contains(resp_lhs) && (ids.contains(challenge_name) || ids.contains(secret_name))
    };
    for (_, s) in stmts {
        match s {
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. }
                if expr_checks_response(&cond.node) =>
            {
                return true;
            }
            Stmt::Return(Some(e)) => {
                if let Expr::Binary { op, .. } = &e.node
                    && matches!(
                        op,
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                    )
                    && expr_checks_response(&e.node)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn find_weak_fs_findings(
    target_name: &str,
    params: &[Param],
    stmts: &[(Span, &Stmt)],
    fallback_span: Span,
    ir: Option<&TypedIr>,
    seed: u64,
) -> Vec<AttackWitness> {
    let mut assigns = Vec::new();
    collect_assignments(stmts, &mut assigns);
    let deps = assignment_dependencies(&assigns);
    let mut findings = Vec::new();
    let mut seen = BTreeSet::new();
    for (resp_span, resp_lhs, rhs) in &assigns {
        let Some((nonce, a, b)) = linear_response_parts(rhs) else {
            continue;
        };
        // Determine which of `a`, `b` is the hash-assigned challenge.
        let (challenge_name, secret_name, hash_span, hash_args) = {
            let mut found = None;
            for (ch, sec) in [(&a, &b), (&b, &a)] {
                if let Some((sp, args)) = fs_hash_assignment(stmts, ch) {
                    found = Some((ch.clone(), sec.clone(), sp, args));
                    break;
                }
            }
            let Some(x) = found else {
                continue;
            };
            x
        };
        if is_verifier_for_response(stmts, params, resp_lhs, &challenge_name, &secret_name) {
            continue;
        }
        let mut raw_hash_idents = BTreeSet::new();
        for a in hash_args {
            collect_expr_idents(&a.value.node, &mut raw_hash_idents);
        }
        let expanded_hash_idents = expand_dependency_idents(&raw_hash_idents, &deps);

        // Find a direct commitment-style assignment that consumes the nonce and is
        // not the response equation itself.
        let candidate_commits: Vec<(Span, String, &Expr)> = assigns
            .iter()
            .filter(|(_, lhs, _)| lhs != resp_lhs)
            .filter_map(|(sp, lhs, rhs)| {
                let mut ids = BTreeSet::new();
                collect_expr_idents(rhs, &mut ids);
                if ids.contains(&nonce) {
                    Some((*sp, lhs.clone(), *rhs))
                } else {
                    None
                }
            })
            .collect();
        if candidate_commits.is_empty() {
            continue;
        }
        let (commit_span, commitment_var, commitment_rhs) = candidate_commits
            .iter()
            .find(|(_, lhs, _)| expanded_hash_idents.contains(lhs))
            .cloned()
            .unwrap_or_else(|| candidate_commits[0].clone());

        let hashes_commitment = expanded_hash_idents.contains(&commitment_var);
        let commit_base = pow_base_ident(commitment_rhs);
        let mut required_public = BTreeSet::new();
        for p in params {
            if p.name == nonce || p.name == secret_name || Some(&p.name) == commit_base.as_ref() {
                continue;
            }
            // Every other declared parameter is a public statement/key binding
            // that strong Fiat-Shamir must include in the challenge transcript.
            required_public.insert(p.name.clone());
        }
        let missing_public: Vec<String> = required_public
            .iter()
            .filter(|p| !expanded_hash_idents.contains(*p))
            .cloned()
            .collect();
        let weak = !hashes_commitment || !missing_public.is_empty();
        if !weak {
            continue;
        }
        let span = if resp_span.line > 0 {
            *resp_span
        } else if hash_span.line > 0 {
            hash_span
        } else if commit_span.line > 0 {
            commit_span
        } else {
            fallback_span
        };
        let key = (span.line, span.col, challenge_name.clone());
        if !seen.insert(key) {
            continue;
        }

        // Execute the user's challenge/response computation when possible to record
        // concrete transcript values (never a hard-coded witness).
        let computed = ir.and_then(|ir| {
            execute_fs_transcript_probe(
                ir,
                target_name,
                params,
                stmts,
                &nonce,
                &challenge_name,
                &secret_name,
                &commitment_var,
                seed,
            )
        });
        let omitted_hint = if !hashes_commitment && !missing_public.is_empty() {
            format!(
                "commitment `{commitment_var}` and public binding(s) {:?}",
                missing_public
            )
        } else if !hashes_commitment {
            format!("commitment `{commitment_var}`")
        } else {
            format!("public binding(s) {:?}", missing_public)
        };
        let arg_strs: Vec<String> = hash_args
            .iter()
            .map(|a| format_expr_compact(&a.value.node))
            .collect();
        let summary = format!(
            "Weak Fiat-Shamir (Frozen Heart) in `{target_name}`: challenge `{challenge_name} = H({})` omits {omitted_hint}.",
            arg_strs.join(", ")
        );
        let repairs = vec![
            format!("Hash the full public statement and commitment, e.g. `{challenge_name} = H(dom, pk, stmt, {commitment_var})`."),
            "Follow strong Fiat-Shamir (Bernhard-Pereira-Warinschi) so challenges bind the entire statement and transcript.".to_string(),
        ];
        let mut trace = vec![
            format!("Structural binding analysis: nonce `{nonce}` -> commitment `{commitment_var}` -> challenge `{challenge_name}` -> response `{secret_name}`"),
            format!("Challenge hash inputs [{}] (expanded through assignments) omit {omitted_hint}", arg_strs.join(", ")),
        ];
        if let Some(note) = computed {
            trace.push(note);
        }
        findings.push(make_heuristic_witness(
            "PROTO-FROZEN-HEART",
            "Forgery",
            target_name,
            span,
            summary,
            trace,
            AttackGoal::Forgery,
            AccessModel::ActiveProtocol,
            repairs,
        ));
    }
    findings
}

fn execute_fs_transcript_probe(
    ir: &TypedIr,
    fn_name: &str,
    params: &[Param],
    _stmts: &[(Span, &Stmt)],
    nonce: &str,
    challenge: &str,
    secret: &str,
    commitment: &str,
    seed: u64,
) -> Option<String> {
    // Build an evaluator session over the file and supply the algebraic context
    // (`g`, `sk`) plus a deterministic hash helper for `H(...)` if the fixture
    // leaves it abstract.  If the user's function is callable, record the actual
    // transcript values it computes.
    let mut rng = ProbeRng::new(seed ^ 0xF20E_5E41);
    let mut session = build_eval_session(&ir.ast, seed);
    let g_val = 2 + (rng.next() % 4) as i128;
    let sk_val = 1 + (rng.next() % 97) as i128;
    let pk_val = 1 + (rng.next() % 97) as i128;
    let r_val = 1 + (rng.next() % 8) as i128;
    session.set_var("g".to_string(), Value::Int(g_val));
    session.set_var("G".to_string(), Value::Int(g_val));
    session.set_var(secret.to_string(), Value::Int(sk_val));
    // Provide a simple hash helper if `H` is not defined by the user file.
    if !session.has_callable("H") {
        let helper = format!(
            "fn H(x):\n  return ((x * {} + {}) % {})\n",
            (rng.next() % 50_000 + 397) as i128,
            (rng.next() % 50_000 + 101) as i128,
            1_000_003i128
        );
        if let Ok(ast) = proofoven_syntax::parse(&helper) {
            let _ = session.load_file(&ast);
        }
    }
    if !session.has_callable(fn_name) {
        // Fall back: evaluate the challenge input/commitment expressions only.
        let mut note = format!(
            "Executed structural transcript probe (function `{fn_name}` not directly callable): nonce `{nonce}`, commitment `{commitment}`, challenge `{challenge}`."
        );
        note.push_str(&format!(" (no re-executed forgery; suspected finding)"));
        return Some(note);
    }
    let mut args = Vec::with_capacity(params.len());
    for p in params {
        let v = if p.name == nonce {
            Value::Int(r_val)
        } else if p.name == secret {
            Value::Int(sk_val)
        } else {
            Value::Int(pk_val)
        };
        args.push(v);
    }
    match session.call_fn(fn_name, args) {
        Ok(val) => Some(format!(
            "Executed user computation `{fn_name}` on random inputs (g={g_val}, r={r_val}, sk={sk_val}, pk={pk_val}) -> returned {}; challenge transcript does not bind the omitted public/commitment data (static suspected finding; no verified forgery witness).",
            val.to_display_string()
        )),
        Err(_) => None,
    }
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
            ProtoStmt::Stmt(s) => out.push((item.span, s)),
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn detect_frozen_heart_in_proto(
    proto_name: &str,
    params: &[Param],
    body: &[Spanned<ProtoStmt>],
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
    ir: Option<&TypedIr>,
    seed: u64,
) {
    let mut all_stmts = Vec::new();
    collect_proto_stmts_flat(body, &mut all_stmts);
    witnesses.extend(find_weak_fs_findings(
        proto_name,
        params,
        &all_stmts,
        span,
        ir,
        seed,
    ));
}

fn detect_frozen_heart_in_stmts(
    fn_name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
    ir: Option<&TypedIr>,
    seed: u64,
) {
    let refs: Vec<(Span, &Stmt)> = body.iter().map(|s| (s.span, &s.node)).collect();
    witnesses.extend(find_weak_fs_findings(
        fn_name, params, &refs, span, ir, seed,
    ));
}

// ---------------------------------------------------------------------------
// 4. Nonce reuse (structural dataflow, rename-tolerant, manual-round aware)
// ---------------------------------------------------------------------------

fn expr_has_additive_term(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
        } => {
            (matches!(&lhs.node, Expr::Ident(s) if s == var)
                && expr_other_idents(&rhs.node, var).next().is_some())
                || (matches!(&rhs.node, Expr::Ident(s) if s == var)
                    && expr_other_idents(&lhs.node, var).next().is_some())
                || expr_has_additive_term(&lhs.node, var)
                || expr_has_additive_term(&rhs.node, var)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_additive_term(&lhs.node, var) || expr_has_additive_term(&rhs.node, var)
        }
        Expr::Unary { expr, .. } => expr_has_additive_term(&expr.node, var),
        _ => false,
    }
}

fn expr_uses_nonce_as_divisor_or_inv(expr: &Expr, nonce: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Div,
            rhs,
            ..
        } => matches!(&rhs.node, Expr::Ident(s) if s == nonce),
        Expr::Call { callee, args, .. } => {
            let cname = match &callee.node {
                Expr::Ident(s) => Some(s.as_str()),
                Expr::Field { field, .. } => Some(field.as_str()),
                _ => None,
            };
            if cname.is_some_and(|n| n.to_ascii_lowercase().contains("inv"))
                && args.iter().any(|a| {
                    matches!(&a.value.node, Expr::Ident(s) if s == nonce)
                })
            {
                return true;
            }
            args.iter().any(|a| expr_uses_nonce_as_divisor_or_inv(&a.value.node, nonce))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_uses_nonce_as_divisor_or_inv(&lhs.node, nonce)
                || expr_uses_nonce_as_divisor_or_inv(&rhs.node, nonce)
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            expr_uses_nonce_as_divisor_or_inv(&expr.node, nonce)
        }
        _ => false,
    }
}

fn expr_contains_product_of_two_vars(expr: &Expr) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            (matches!(lhs.node, Expr::Ident(_)) && matches!(rhs.node, Expr::Ident(_)))
                || expr_contains_product_of_two_vars(&lhs.node)
                || expr_contains_product_of_two_vars(&rhs.node)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_product_of_two_vars(&lhs.node)
                || expr_contains_product_of_two_vars(&rhs.node)
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            expr_contains_product_of_two_vars(&expr.node)
        }
        _ => false,
    }
}

fn expr_other_idents<'a>(
    expr: &'a Expr,
    exclude: &'a str,
) -> Box<dyn Iterator<Item = String> + 'a> {
    let mut set = BTreeSet::new();
    collect_expr_idents(expr, &mut set);
    set.remove(exclude);
    Box::new(set.into_iter())
}

fn expr_modulus(expr: &Expr) -> Option<u128> {
    match expr {
        Expr::Binary {
            op: BinOp::Mod,
            rhs,
            ..
        } => match &rhs.node {
            Expr::Int(m) if *m > 1 => Some(*m as u128),
            _ => expr_modulus(&rhs.node),
        },
        Expr::Binary { lhs, rhs, .. } => expr_modulus(&lhs.node).or_else(|| expr_modulus(&rhs.node)),
        _ => None,
    }
}

fn parse_linear_form(
    expr: &Expr,
    modulus: &BigInt,
    coeffs: &mut BTreeMap<String, BigInt>,
) -> Option<()> {
    use num_integer::Integer;
    use num_traits::Zero;
    match expr {
        Expr::Int(n) if *n >= 0 => Some(()),
        Expr::Ident(s) => {
            let cur = coeffs.entry(s.clone()).or_insert_with(BigInt::zero);
            *cur = (&*cur + BigInt::from(1u32)).mod_floor(modulus);
            Some(())
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Mod => parse_linear_form(&lhs.node, modulus, coeffs),
            BinOp::Add => {
                parse_linear_form(&lhs.node, modulus, coeffs)?;
                parse_linear_form(&rhs.node, modulus, coeffs)
            }
            BinOp::Sub => {
                parse_linear_form(&lhs.node, modulus, coeffs)?;
                let mut sub = BTreeMap::new();
                parse_linear_form(&rhs.node, modulus, &mut sub)?;
                for (k, v) in sub {
                    let cur = coeffs.entry(k).or_insert_with(BigInt::zero);
                    *cur = (&*cur - v).mod_floor(modulus);
                }
                Some(())
            }
            BinOp::Mul => match (&lhs.node, &rhs.node) {
                (Expr::Int(c), _) if *c >= 0 => {
                    let cb = BigInt::from(*c);
                    let mut sub = BTreeMap::new();
                    parse_linear_form(&rhs.node, modulus, &mut sub)?;
                    for (k, v) in sub {
                        coeffs.insert(k, (v * &cb).mod_floor(modulus));
                    }
                    Some(())
                }
                (_, Expr::Int(c)) if *c >= 0 => {
                    let cb = BigInt::from(*c);
                    let mut sub = BTreeMap::new();
                    parse_linear_form(&lhs.node, modulus, &mut sub)?;
                    for (k, v) in sub {
                        coeffs.insert(k, (v * &cb).mod_floor(modulus));
                    }
                    Some(())
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn nonce_algebra_key_recovery(
    ir: &TypedIr,
    fn_name: &str,
    params: &[Param],
    uses: &[(Span, String, &Expr)],
    nonce: &str,
    modulus: u128,
    seed: u64,
) -> Option<String> {
    use num_integer::Integer;
    use num_traits::Zero;
    let modulus_bi = BigInt::from(modulus);
    if modulus_bi <= BigInt::from(1u32) {
        return None;
    }
    // Extract linear equations out = sum c_i * x_i (mod m) for each response use.
    let mut equations = Vec::new();
    for (sp, _lhs, rhs) in uses {
        let mut coeffs = BTreeMap::new();
        parse_linear_form(rhs, &modulus_bi, &mut coeffs)?;
        equations.push((*sp, coeffs));
    }
    if equations.len() < 2 {
        return None;
    }
    // Find a shared secret variable (besides the nonce) present in >= 2 equations
    // with different coefficients and solve the elimination.
    let mut shared = BTreeSet::new();
    for (_, c) in &equations {
        for k in c.keys() {
            if k != nonce {
                shared.insert(k.clone());
            }
        }
    }
    let mut secret_var = None;
    for cand in &shared {
        let vals: BTreeSet<&BigInt> = equations
            .iter()
            .filter_map(|(_, c)| c.get(cand))
            .collect();
        if vals.len() >= 2 {
            secret_var = Some(cand.clone());
            break;
        }
    }
    let secret_var = secret_var?;
    let a0 = equations[0].1.get(nonce)?;
    let s0 = equations[0].1.get(&secret_var)?;
    let a1 = equations[1].1.get(nonce)?;
    let s1 = equations[1].1.get(&secret_var)?;
    if (a0 - a1).mod_floor(&modulus_bi) != BigInt::zero() {
        return None;
    }
    let denom = (s0 - s1).mod_floor(&modulus_bi);
    let denom_inv = mod_inv_bigint(&denom, &modulus_bi)?;
    // Evaluate the user function with one random secret value to obtain actual
    // observed outputs, then run the elimination solver on those outputs.
    let mut rng = ProbeRng::new(seed ^ 0x0000_5EED_CAFE);
    let max_secret = (modulus - 1).min((i128::MAX as u128) - 1).max(1);
    let secret_input = 1 + (rng.next() as u128 % max_secret);
    let secret_bi = BigInt::from(secret_input);
    let mut session = build_eval_session(&ir.ast, seed);
    if !session.has_callable(fn_name) {
        return None;
    }
    let mut args = Vec::new();
    for p in params {
        let val = if p.name == secret_var {
            Value::Int(secret_input as i128)
        } else if p.name == nonce {
            Value::Int(7)
        } else {
            Value::Int(1)
        };
        args.push(val);
    }
    let out = session.call_fn(fn_name, args).ok()?;
    let vals: Vec<u128> = match &out {
        Value::Tuple(xs) => xs.iter().filter_map(value_to_scalar_u128).collect(),
        Value::List(xs) => xs.iter().filter_map(value_to_scalar_u128).collect(),
        _ => return None,
    };
    if vals.len() < 2 {
        return None;
    }
    let y0 = BigInt::from(vals[0]).mod_floor(&modulus_bi);
    let y1 = BigInt::from(vals[1]).mod_floor(&modulus_bi);
    let diff = (&y0 - &y1).mod_floor(&modulus_bi);
    let recovered = (&diff * &denom_inv).mod_floor(&modulus_bi);
    if recovered != secret_bi {
        return None;
    }
    Some(format!(
        "Executed `{fn_name}` with random secret={secret_input} (mod {modulus}) -> observed outputs ({y0}, {y1}); solved elimination on actual equations ({s0}-{s1})*x = {diff} (mod {modulus}) -> recovered secret={recovered} (matches input; nonce coefficient eliminated: {a0}/{a1})."
    ))
}

fn build_scheme_info_map(ir: &TypedIr) -> BTreeMap<String, SchemeInfo> {
    let mut map: BTreeMap<String, SchemeInfo> = BTreeMap::new();
    let mut bare_counts: BTreeMap<String, usize> = BTreeMap::new();
    for s in &ir.schemes {
        *bare_counts.entry(s.name.clone()).or_insert(0) += 1;
        map.insert(s.qualified_name.clone(), s.clone());
    }
    for s in &ir.schemes {
        if bare_counts.get(&s.name).copied() == Some(1) && !map.contains_key(&s.name) {
            map.insert(s.name.clone(), s.clone());
        }
    }
    map
}

fn detect_nonce_reuse_in_fn(
    fn_name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    fallback_span: Span,
    ir: Option<&TypedIr>,
    seed: u64,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    out: &mut ProtoFalsifyResult,
) {
    // 1. Loop-hoisted sampled values reused inside a loop (structural, any name).
    let mut loop_sampled_outside: BTreeMap<String, Span> = BTreeMap::new();
    for st in body {
        match &st.node {
            Stmt::For { body: lb, .. } | Stmt::While { body: lb, .. } | Stmt::Loop { body: lb } => {
                let mut used = BTreeSet::new();
                let mut resampled = BTreeSet::new();
                for s in lb {
                    collect_stmt_all_idents(&s.node, &mut used);
                    collect_stmt_sampled_names(&s.node, &mut resampled);
                }
                for (n, sp) in &loop_sampled_outside {
                    if used.contains(n) && !resampled.contains(n) {
                        if loop_var_only_in_reusable_key_slots(n, lb, key_param_slots, schemes) {
                            continue;
                        }
                        let summary = format!(
                            "Sampled value `{n}` in function `{fn_name}` is defined outside the loop (line {}) and reused across loop iterations without resampling.",
                            sp.line
                        );
                        let trace = vec![
                            format!("`{n}` sampled at line {}", sp.line),
                            format!("Loop body uses `{n}` and never resamples it"),
                        ];
                        out.witnesses.push(make_heuristic_witness(
                            "NONCE-REUSE",
                            "NonceReuse",
                            fn_name,
                            st.span,
                            summary,
                            trace,
                            AttackGoal::KeyRecovery,
                            AccessModel::PassiveTranscript,
                            vec![
                                "Sample fresh ephemeral randomness inside each iteration of the loop.".to_string(),
                                "Never hoist a nonce/randomness value outside a signing/encryption loop.".to_string(),
                            ],
                        ));
                    }
                }
            }
            _ => {
                record_any_sampled_value(&st.node, st.span, &mut loop_sampled_outside);
            }
        }
    }

    // 2. Straight-line reuse: any assigned/sampled value used additively alongside a
    // shared secret in >= 2 distinct response equations.
    let mut assigned_values: BTreeMap<String, (Span, bool)> = BTreeMap::new();
    let mut mutated: BTreeSet<String> = BTreeSet::new();
    let mut assigns: Vec<(Span, String, &Expr)> = Vec::new();
    for st in body {
        if let Stmt::Assign {
            pattern: Pattern::Ident(lhs),
            value,
            ..
        } = &st.node
        {
            if matches!(
                value.node,
                Expr::Int(_) | Expr::Str(_) | Expr::HexBytes(_) | Expr::Bits { .. } | Expr::InlineSample(_)
            ) {
                assigned_values.entry(lhs.clone()).or_insert((st.span, true));
            } else if assigned_values.contains_key(lhs) {
                mutated.insert(lhs.clone());
            }
            assigns.push((st.span, lhs.clone(), &value.node));
        } else if let Stmt::Sample {
            pattern: Pattern::Ident(lhs),
            ..
        } = &st.node
        {
            assigned_values.entry(lhs.clone()).or_insert((st.span, true));
        }
    }
    let mut reported = BTreeSet::new();
    for (nonce, (def_span, _)) in &assigned_values {
        if mutated.contains(nonce) || !reported.insert(nonce.clone()) {
            continue;
        }
        let mut uses: Vec<(Span, String, &Expr)> = Vec::new();
        for (sp, lhs, rhs) in &assigns {
            if lhs == nonce {
                continue;
            }
            if expr_has_additive_term(rhs, nonce)
                || expr_uses_nonce_as_divisor_or_inv(rhs, nonce)
            {
                uses.push((*sp, lhs.clone(), *rhs));
            }
        }
        if uses.len() < 2 {
            continue;
        }
        // Require a shared other variable across uses (the secret key).
        let mut common_others: Option<BTreeSet<String>> = None;
        for (_, _, rhs) in &uses {
            let others: BTreeSet<String> = expr_other_idents(rhs, nonce).collect();
            common_others = Some(match common_others {
                None => others,
                Some(prev) => prev.intersection(&others).cloned().collect(),
            });
        }
        if common_others.is_none_or(|s| s.is_empty()) {
            continue;
        }
        let modulus = uses.iter().find_map(|(_, _, rhs)| expr_modulus(rhs));
        let computed = match (ir, modulus) {
            (Some(ir), Some(m)) => nonce_algebra_key_recovery(
                ir, fn_name, params, &uses, nonce, m, seed,
            ),
            _ => None,
        };
        let summary = format!(
            "Value `{nonce}` in function `{fn_name}` (line {}) is reused across {} response equations with a shared secret operand.",
            def_span.line,
            uses.len()
        );
        let mut trace = vec![format!(
            "Structural dataflow: `{nonce}` appears in {} distinct additive response equations (lines {:?})",
            uses.len(),
            uses.iter().map(|(s, _, _)| s.line).collect::<Vec<_>>()
        )];
        if let Some(note) = computed {
            trace.push(note);
        }
        out.witnesses.push(make_heuristic_witness(
            "NONCE-REUSE",
            "NonceReuse",
            fn_name,
            if uses[1].0.line > 0 {
                uses[1].0
            } else {
                fallback_span
            },
            summary,
            trace,
            AttackGoal::KeyRecovery,
            AccessModel::PassiveTranscript,
            vec![
                "Sample a fresh independent nonce inside every signature/encryption operation.".to_string(),
                "Never reuse a nonce with the same algebraic role across two outputs.".to_string(),
            ],
        ));
    }

    // 3. Common bug class: a constant/sampled value used in >=2 commitment-like
    // exponent/multiplication operations (e.g. g^r twice across signing rounds).
    for (nonce, (def_span, _)) in &assigned_values {
        if mutated.contains(nonce) || reported.contains(nonce) {
            continue;
        }
        let mut pow_uses = 0usize;
        for (_, _, rhs) in &assigns {
            if matches!(rhs, Expr::Binary { op: BinOp::Pow, rhs, .. } if matches!(&rhs.node, Expr::Ident(s) if s == nonce))
            {
                pow_uses += 1;
            }
        }
        if pow_uses >= 2 {
            reported.insert(nonce.clone());
            let summary = format!(
                "Value `{nonce}` in function `{fn_name}` (line {}) is reused in {pow_uses} exponentiation commitments.",
                def_span.line
            );
            out.witnesses.push(make_heuristic_witness(
                "NONCE-REUSE",
                "NonceReuse",
                fn_name,
                if def_span.line > 0 { *def_span } else { fallback_span },
                summary,
                vec![format!("Structural scan found {pow_uses} exponentiation uses of `{nonce}`")],
                AttackGoal::KeyRecovery,
                AccessModel::PassiveTranscript,
                vec!["Sample a fresh nonce per commitment/signature.".to_string()],
            ));
        }
    }
}

fn is_key_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "key" | "k" | "sk" | "ikm" | "k_enc" | "k_mac"
    )
}

fn is_nonce_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "nonce" | "iv" | "n" | "salt"
    )
}

/// Derive reusable-key argument indices from declared scheme `@roles` and
/// function parameter names rather than guessing positional slot 0.
fn build_key_param_slots(candidates: &[CandidateFn<'_>]) -> BTreeMap<String, Option<usize>> {
    let mut slots: BTreeMap<String, Option<usize>> = BTreeMap::new();
    let mut bare_conflicts: BTreeSet<String> = BTreeSet::new();
    for cand in candidates {
        let key_idx = cand
            .scheme
            .as_ref()
            .and_then(|sc| sc.roles_key.as_deref())
            .and_then(|rk| cand.params.iter().position(|p| p.name == rk))
            .or_else(|| {
                cand.params
                    .iter()
                    .position(|p| is_key_param_name(&p.name) && !is_nonce_param_name(&p.name))
            });
        let qual_lc = cand.dispatch_name.to_ascii_lowercase();
        slots.insert(qual_lc, key_idx);
        let bare_lc = cand.name.to_ascii_lowercase();
        if let Some(existing) = slots.get(&bare_lc) {
            if *existing != key_idx {
                bare_conflicts.insert(bare_lc);
            }
        } else {
            slots.insert(bare_lc, key_idx);
        }
    }
    for name in bare_conflicts {
        slots.remove(&name);
    }
    slots
}

fn loop_var_only_in_reusable_key_slots(
    var_name: &str,
    stmts: &[Spanned<Stmt>],
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
) -> bool {
    let mut usage = LoopVarUsage::default();
    for s in stmts {
        classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, &mut usage);
    }
    usage.used_in_reusable_key_slot && !usage.used_in_other_slot
}

fn proto_loop_var_only_in_reusable_key_slots(
    var_name: &str,
    stmts: &[Spanned<ProtoStmt>],
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
) -> bool {
    let mut usage = LoopVarUsage::default();
    for s in stmts {
        classify_var_usage_in_proto_stmt(var_name, &s.node, key_param_slots, schemes, &mut usage);
    }
    usage.used_in_reusable_key_slot && !usage.used_in_other_slot
}

#[derive(Default)]
struct LoopVarUsage {
    used_in_reusable_key_slot: bool,
    used_in_other_slot: bool,
}

fn call_callee_path(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => {
            let prefix = call_callee_path(&base.node);
            if prefix.is_empty() {
                field.clone()
            } else {
                format!("{prefix}.{field}")
            }
        }
        _ => String::new(),
    }
}

fn lookup_key_param_slot(
    key_param_slots: &BTreeMap<String, Option<usize>>,
    callee_lc: &str,
) -> Option<usize> {
    if let Some(schema_slot) = key_param_slots.get(callee_lc) {
        *schema_slot
    } else if let Some(bare) = callee_lc.rsplit('.').next()
        && let Some(schema_slot) = key_param_slots.get(bare)
    {
        *schema_slot
    } else {
        None
    }
}

/// Resolve `(is_non_reusable_otp, reusable_key_arg_index)` using declared
/// `SchemeInfo` metadata first and the exact stdlib role registry second.
/// Undeclared user identifiers never receive a guessed reusable key slot.
fn resolve_reusable_key_slot(
    callee_path: &str,
    arg_count: usize,
    schemes: &BTreeMap<String, SchemeInfo>,
    key_param_slots: &BTreeMap<String, Option<usize>>,
) -> (bool, Option<usize>) {
    let schema = resolve_call_schema(callee_path, arg_count, schemes);
    if schema.role == PrimitiveRole::Otp {
        return (true, None);
    }
    let callee_lc = callee_path.to_ascii_lowercase();
    let key_idx = if matches!(schema.role, PrimitiveRole::Aead | PrimitiveRole::SymEnc) {
        // Nonceless AEAD/SymEnc never has a safely reusable key slot in a loop.
        if schema.is_nonce_taking {
            schema
                .key_idx
                .or_else(|| lookup_key_param_slot(key_param_slots, &callee_lc))
        } else {
            None
        }
    } else if schema.role != PrimitiveRole::Unknown {
        if schema.is_reusable_key {
            schema
                .key_idx
                .or_else(|| lookup_key_param_slot(key_param_slots, &callee_lc))
        } else {
            None
        }
    } else {
        lookup_key_param_slot(key_param_slots, &callee_lc)
    };
    (false, key_idx)
}

fn classify_var_usage_in_proto_stmt(
    var_name: &str,
    stmt: &ProtoStmt,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    usage: &mut LoopVarUsage,
) {
    match stmt {
        ProtoStmt::ManualRound { body, .. }
        | ProtoStmt::LoopRound { body, .. }
        | ProtoStmt::Phase { body, .. } => {
            for s in body {
                classify_var_usage_in_proto_stmt(
                    var_name,
                    &s.node,
                    key_param_slots,
                    schemes,
                    usage,
                );
            }
        }
        ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        ProtoStmt::SendArrow { msg, .. } => {
            classify_var_usage_in_expr(var_name, &msg.node, key_param_slots, schemes, usage);
        }
        ProtoStmt::Stmt(s) => {
            classify_var_usage_in_stmt(var_name, s, key_param_slots, schemes, usage);
        }
        ProtoStmt::State(binds) => {
            for (_, e) in binds {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
        }
    }
}

fn classify_var_usage_in_stmt(
    var_name: &str,
    stmt: &Stmt,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    usage: &mut LoopVarUsage,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &value.node, key_param_slots, schemes, usage);
        }
        Stmt::Sample { pattern, dist } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &dist.node, key_param_slots, schemes, usage);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &source.node, key_param_slots, schemes, usage);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            classify_var_usage_in_expr(var_name, &msg.node, key_param_slots, schemes, usage);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
        }
        Stmt::Leak(args) => {
            for a in args {
                classify_var_usage_in_expr(
                    var_name,
                    &a.value.node,
                    key_param_slots,
                    schemes,
                    usage,
                );
            }
        }
        Stmt::For { var, iter, body } => {
            let mut ps = Vec::new();
            collect_pattern_idents(var, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &iter.node, key_param_slots, schemes, usage);
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
            if let Some(ei) = expected_iters {
                classify_var_usage_in_expr(var_name, &ei.node, key_param_slots, schemes, usage);
            }
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
            for s in then_branch {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            classify_var_usage_in_expr(var_name, &scrutinee.node, key_param_slots, schemes, usage);
            for (_, body) in arms {
                for s in body {
                    classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
                }
            }
        }
        _ => {}
    }
}

fn classify_var_usage_in_expr(
    var_name: &str,
    expr: &Expr,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    usage: &mut LoopVarUsage,
) {
    match expr {
        Expr::Ident(id) => {
            if id == var_name {
                usage.used_in_other_slot = true;
            }
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            classify_var_usage_in_expr(var_name, &callee.node, key_param_slots, schemes, usage);
            for (_, e) in using {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
            let callee_path = call_callee_path(&callee.node);
            let (is_non_reusable_otp, key_idx) =
                resolve_reusable_key_slot(&callee_path, args.len(), schemes, key_param_slots);
            let has_any_named_key = key_idx.is_some()
                && args
                    .iter()
                    .any(|a| a.name.as_deref().is_some_and(is_key_param_name));
            for (idx, a) in args.iter().enumerate() {
                let is_named_key = a.name.as_deref().is_some_and(is_key_param_name);
                let is_named_nonce = a.name.as_deref().is_some_and(is_nonce_param_name);
                let is_key_slot = if is_non_reusable_otp || is_named_nonce {
                    false
                } else if has_any_named_key {
                    is_named_key
                } else {
                    key_idx == Some(idx)
                };
                if is_key_slot {
                    if let Expr::Ident(id) = &a.value.node {
                        if id == var_name {
                            usage.used_in_reusable_key_slot = true;
                            continue;
                        }
                    }
                }
                classify_var_usage_in_expr(
                    var_name,
                    &a.value.node,
                    key_param_slots,
                    schemes,
                    usage,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            classify_var_usage_in_expr(var_name, &lhs.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &rhs.node, key_param_slots, schemes, usage);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            classify_var_usage_in_expr(var_name, &expr.node, key_param_slots, schemes, usage);
        }
        Expr::Field { base, .. } => {
            classify_var_usage_in_expr(var_name, &base.node, key_param_slots, schemes, usage);
        }
        Expr::Index { base, index } => {
            classify_var_usage_in_expr(var_name, &base.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &index.node, key_param_slots, schemes, usage);
        }
        Expr::Slice { base, start, end } => {
            classify_var_usage_in_expr(var_name, &base.node, key_param_slots, schemes, usage);
            if let Some(s) = start {
                classify_var_usage_in_expr(var_name, &s.node, key_param_slots, schemes, usage);
            }
            if let Some(e) = end {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
        }
        Expr::Range { start, end, .. } => {
            classify_var_usage_in_expr(var_name, &start.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &end.node, key_param_slots, schemes, usage);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                classify_var_usage_in_expr(var_name, &x.node, key_param_slots, schemes, usage);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                classify_var_usage_in_expr(var_name, &k.node, key_param_slots, schemes, usage);
                classify_var_usage_in_expr(var_name, &v.node, key_param_slots, schemes, usage);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &then_expr.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &else_expr.node, key_param_slots, schemes, usage);
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            classify_var_usage_in_expr(var_name, &elem.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &iter.node, key_param_slots, schemes, usage);
            if let Some(f) = filter {
                classify_var_usage_in_expr(var_name, &f.node, key_param_slots, schemes, usage);
            }
        }
        Expr::Lambda { body, .. } => match body {
            proofoven_syntax::LambdaBody::Expr(e) => {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
            proofoven_syntax::LambdaBody::Block(stmts) => {
                for s in stmts {
                    classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
                }
            }
        },
        _ => {}
    }
}

fn record_any_sampled_value(
    stmt: &Stmt,
    span: Span,
    out: &mut BTreeMap<String, Span>,
) {
    match stmt {
        Stmt::Sample { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                out.insert(n, span);
            }
        }
        Stmt::Assign { pattern, value, .. }
            if matches!(value.node, Expr::InlineSample(_)) =>
        {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                out.insert(n, span);
            }
        }
        _ => {}
    }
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

fn detect_nonce_reuse_in_proto(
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

// ---------------------------------------------------------------------------
// 5. Evaluator-Backed Cipher Cryptanalysis Engine (Kerckhoffs-Honest)
// ---------------------------------------------------------------------------
//
// Zero name-based triggers: every `.oven` function is judged strictly by
// executing it in `proofoven-eval` and independently verifying every recovered
// key or distinguisher on fresh inputs (`reexecuted_verified: true`).

const CA_EVAL_MAX_STEPS: usize = 200_000;
const CA_DISCOVERY_MAX_STEPS: usize = 25_000;
const CA_FEISTEL_INT_FN: &str = "__ca_splitmix64_f";
const CA_FEISTEL_RO_NAME: &str = "__ca_feistel_prf";

/// Per-run randomized probe RNG (Spec 16 AT-05/D4).  The run seed comes from
/// OS entropy unless the caller supplied `--seed <n>` or a test seed.
#[derive(Clone, Debug)]
struct ProbeRng {
    state: u64,
}

impl ProbeRng {
    fn new(seed: u64) -> Self {
        Self {
            state: splitmix64(seed ^ 0xA076_1D64_78BD_642F),
        }
    }
    fn next(&mut self) -> u64 {
        let v = splitmix64(self.state);
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        v
    }
    fn range(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
    fn range_usize(&mut self, n: usize) -> usize {
        if n == 0 { 0 } else { (self.next() as usize) % n }
    }
    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| (self.next() & 0xff) as u8).collect()
    }
    fn z26_vec(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| (self.next() % 26) as u8).collect()
    }
    fn permutation26(&mut self) -> Vec<u8> {
        let mut v: Vec<u8> = (0..26).collect();
        for i in (1..26).rev() {
            let j = (self.next() as usize) % (i + 1);
            v.swap(i, j);
        }
        v
    }
}

#[derive(Debug, Clone)]
enum CallFailure {
    /// Evaluator step/time budget exhausted, or an internal runtime error that
    /// prevents deciding whether the target is broken (AT-06).
    Inconclusive(String),
    /// Probe argument shape did not match the candidate function signature.
    ShapeMismatch,
}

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
    rkeys: [u64; 8],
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

fn build_eval_session(ast: &SourceFile, seed: u64) -> EvalSession {
    let make_session = || {
        let opts = EvalOptions {
            seed,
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

    // Register a per-run randomized 64-bit nonlinear round function for Feistel probing.
    let mut rng = ProbeRng::new(seed ^ 0xFE15_7E1A_0000_0001);
    let c1 = rng.next() | 1;
    let c2 = rng.next() | 1;
    let c3 = rng.next() | 1;
    let c4 = rng.next() | 1;
    let helper_src = format!(
        "fn {CA_FEISTEL_INT_FN}(x, k = 0):\n  z = (x + k * 0x{c1:016x} + 0x{c2:016x}) & 0xffffffffffffffff\n  z = ((z xor (z >> 30)) * 0x{c3:016x}) & 0xffffffffffffffff\n  z = ((z xor (z >> 27)) * 0x{c4:016x}) & 0xffffffffffffffff\n  return (z xor (z >> 31)) & 0xffffffffffffffff\n"
    );
    if let Ok(helper_ast) = proofoven_syntax::parse(&helper_src) {
        let _ = session.load_file(&helper_ast);
    }
    session
        .stub_output_bytes
        .insert(CA_FEISTEL_RO_NAME.to_string(), 8);
    session
}

fn classify_call_error(msg: &str) -> CallFailure {
    let low = msg.to_ascii_lowercase();
    if low.contains("step limit")
        || low.contains("budget")
        || low.contains("timeout")
        || low.contains("timed out")
        || low.contains("exceeded")
    {
        return CallFailure::Inconclusive(msg.to_string());
    }
    // Probe argument shape / arity / type mismatch: this simply means the probe
    // family does not apply to the candidate.
    if low.contains("argument")
        || low.contains("arity")
        || low.contains("expected")
        || low.contains("type")
        || low.contains("cannot convert")
        || low.contains("not callable")
        || low.contains("not found")
        || low.contains("undefined")
        || low.contains("unknown")
        || low.contains("unsupported for")
        || low.contains("mismatch")
        || low.contains("wrong type")
        || low.contains("does not fit")
        || low.contains("requires")
        || low.contains("out of bounds")
        || low.contains("out of range")
        || low.contains("index")
        || low.contains("cannot slice")
        || low.contains("cannot index")
        || low.contains("cannot destructure")
        || low.contains("cannot compare")
        || low.contains("cannot iterate")
        || low.contains("not a tuple")
        || low.contains("not a list")
        || low.contains("unsupported")
    {
        return CallFailure::ShapeMismatch;
    }
    CallFailure::Inconclusive(msg.to_string())
}

fn call_fn_with_budget(
    session: &mut EvalSession,
    name: &str,
    args: Vec<Value>,
    max_steps: usize,
) -> Result<Value, CallFailure> {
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
    // Never mask step-limit exhaustion as `ShapeMismatch` (`AUD-CA-25`).
    res.map_err(|msg| classify_call_error(&msg))
}

fn call_fn_bounded(
    session: &mut EvalSession,
    name: &str,
    args: Vec<Value>,
) -> Result<Value, CallFailure> {
    call_fn_with_budget(session, name, args, CA_EVAL_MAX_STEPS)
}

fn analyze_cipher_functions_via_eval(
    ir: &TypedIr,
    candidates: &[CandidateFn<'_>],
    attack_opts: crate::AttackOptions,
    witnesses: &mut Vec<AttackWitness>,
    extra_diagnostics: &mut Vec<DiagnosticEnvelope>,
) {
    let mut rng = ProbeRng::new(attack_opts.seed);
    let mut session = build_eval_session(&ir.ast, attack_opts.seed);
    let mut feistel_survivors: Vec<FeistelCandidate> = Vec::new();
    let mut ecb_broken: Vec<(String, EcbMode)> = Vec::new();
    let lambda_bits = find_lambda_bits(&ir.ast.items).unwrap_or(128);
    let mut inconclusive: Vec<(String, Span, String)> = Vec::new();

    for cand in candidates {
        if cand.name == CA_FEISTEL_INT_FN {
            continue;
        }
        let is_scheme_decrypt =
            cand.scheme.is_some() && matches!(cand.method_role(), Some("decrypt"));
        if let Some(sc) = &cand.scheme {
            if let Some(kind) = sc.kind
                && !matches!(kind, SchemeKind::SymEnc | SchemeKind::BlockCipher)
            {
                continue;
            }
            // Allowlist only encryption/decryption roles when the scheme defines a canonical
            // `encrypt`/`enc` method so internal helpers are never blamed on the scheme
            // (`AUD-CA-01`). When a scheme uses custom method names (e.g. `caesar_enc`), skip only
            // explicitly non-cipher roles (`keygen`, `verify`, `hash`, etc.).
            if sc.method_roles.values().any(|r| r == "encrypt") {
                if !matches!(cand.method_role(), Some("encrypt" | "decrypt")) {
                    continue;
                }
            } else if matches!(
                cand.method_role(),
                Some("keygen" | "setup" | "verify" | "hash" | "encode" | "decode" | "tag" | "commit" | "open")
            ) {
                continue;
            }
        }
        if !session.has_callable(&cand.dispatch_name) {
            continue;
        }
        let mut cand_inconclusive: Option<String> = None;

        // 0. Identity / cleartext cipher (`encrypt(k, m) == m`, `DEEP-AUX-05`).
        if !is_scheme_decrypt && cand.scheme.is_some() {
            match probe_identity_cipher_eval(&mut session, cand, &mut rng) {
                Ok(Some(mut w)) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                Ok(None) => {}
                Err(CallFailure::ShapeMismatch) => {}
                Err(CallFailure::Inconclusive(r)) => {
                    cand_inconclusive.get_or_insert(r);
                }
            }
        }

        if !is_scheme_decrypt {
            // 1. Repeating-key polyalphabetic / Vigenere (`BRK-20`).
            match probe_vigenere_eval(&mut session, cand, &mut rng) {
                Ok(ProbeOutcome::Witness(mut w)) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                Ok(ProbeOutcome::DecryptHelper) => continue,
                Ok(ProbeOutcome::NoMatch) => {}
                Err(CallFailure::ShapeMismatch) => {}
                Err(CallFailure::Inconclusive(r)) => {
                    cand_inconclusive.get_or_insert(r);
                }
            }

            // 2. Caesar / monoalphabetic shift (`BRK-19`).
            match probe_caesar_eval(&mut session, cand, &mut rng) {
                Ok(ProbeOutcome::Witness(mut w)) => {
                    tag_scheme_witness(cand, &mut w);
                    witnesses.push(w);
                    continue;
                }
                Ok(ProbeOutcome::DecryptHelper) => continue,
                Ok(ProbeOutcome::NoMatch) => {}
                Err(CallFailure::ShapeMismatch) => {}
                Err(CallFailure::Inconclusive(r)) => {
                    cand_inconclusive.get_or_insert(r);
                }
            }
        }

        // 3. Feistel 1-round & 2-round CPA (`BRK-21`), collecting survivors for 3-round CCA.
        match probe_feistel_cpa_eval(&mut session, cand, &mut rng) {
            Ok(FeistelCpaOutcome::Broken(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(FeistelCpaOutcome::Survivor(fc)) => {
                feistel_survivors.push(fc);
                continue;
            }
            Ok(FeistelCpaOutcome::NotFeistel) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }
        if is_scheme_decrypt {
            if let Some(r) = cand_inconclusive.take() {
                inconclusive.push((cand.dispatch_name.clone(), cand.span, r));
            }
            continue;
        }

        // 4. Generic bounded brute force (`BRK-22`) + type-derived keyspace warnings.
        match probe_bounded_bruteforce_eval(
            &mut session,
            cand,
            witnesses,
            extra_diagnostics,
            lambda_bits,
            &mut rng,
        ) {
            Ok(Some(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        // 5. Structural linear / affine / XOR-key known-plaintext recovery (`BRK-23`).
        match probe_structural_linear_eval(&mut session, cand, &mut rng) {
            Ok(Some(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        // 6. Monoalphabetic substitution table recovery (`BRK-24`).
        match probe_substitution_eval(&mut session, cand, &mut rng) {
            Ok(Some(mut w)) => {
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        // 7. ECB mode (`BRK-ECB`).
        match probe_ecb_eval(&mut session, cand, &ecb_broken, &mut rng) {
            Ok(Some((mut w, mode))) => {
                ecb_broken.push((cand.dispatch_name.clone(), mode));
                tag_scheme_witness(cand, &mut w);
                witnesses.push(w);
                continue;
            }
            Ok(None) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                cand_inconclusive.get_or_insert(r);
            }
        }

        if let Some(r) = cand_inconclusive.take() {
            inconclusive.push((cand.dispatch_name.clone(), cand.span, r));
        }
    }

    // 8. Pairwise 3-round Feistel Luby-Rackoff CCA distinguisher (`BRK-21-CCA`).
    if feistel_survivors.len() >= 2 {
        match probe_feistel_cca_pairs_eval(
            &mut session,
            &feistel_survivors,
            witnesses,
            &mut rng,
        ) {
            Ok(()) => {}
            Err(CallFailure::ShapeMismatch) => {}
            Err(CallFailure::Inconclusive(r)) => {
                if let Some(fc) = feistel_survivors.first() {
                    inconclusive.push((fc.dispatch_name.clone(), fc.span, r));
                }
            }
        }
    }

    let mut seen_inconclusive = BTreeSet::new();
    for (target, span, reason) in inconclusive {
        if !seen_inconclusive.insert(target.clone()) {
            continue;
        }
        let msg = format!(
            "[{target}] attack probe inconclusive: {reason}. This target is neither reported as an attack nor as 'no attack found'."
        );
        let mut diag = DiagnosticEnvelope::warning("W_ATTACK_INCONCLUSIVE", span, msg).with_repair(
            "Fix the evaluator error or raise the probe step/time budget; do not treat this target as verified secure.",
        );
        diag.verdict_impact = OvenVerdict::Underbaked;
        extra_diagnostics.push(diag);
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

/// Map a `call_fn_bounded` result into a probe result, treating argument-shape
/// mismatches as "not applicable" and budget/internal errors as inconclusive.
fn call_and_convert<F>(
    res: Result<Value, CallFailure>,
    convert: F,
) -> Result<Option<Vec<u8>>, CallFailure>
where
    F: FnOnce(Value) -> Option<Vec<u8>>,
{
    match res {
        Ok(v) => Ok(convert(v)),
        Err(CallFailure::ShapeMismatch) => Ok(None),
        Err(e) => Err(e),
    }
}

/// A declared scalar type that cannot hold a plaintext/key sequence. Untyped parameters
/// (`Any`), `Bits`/`Bytes`, lists and named types are not scalars here.
fn is_declared_scalar(c: &CanonType) -> bool {
    matches!(
        c,
        CanonType::Int
            | CanonType::Nat
            | CanonType::Bool
            | CanonType::Float
            | CanonType::Byte
            | CanonType::ZMod(_)
            | CanonType::Field(_)
    )
}

fn probe_vigenere_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<ProbeOutcome, CallFailure> {
    // KI-02: every Vigenère mode passes sequences (Z_26 lists, ASCII `Str` or `Bytes`) as the
    // plaintext and key. A parameter declared as a scalar cannot take either, and an adversary
    // can only submit well-typed inputs, so such a candidate is not a Vigenère target. Calling
    // it anyway (e.g. `complete_subtree_cover(m_leaves: Int, ...)` with `Bytes`) made `Bytes`
    // arithmetic yield a 63-bit loop bound and burned the whole step budget.
    if cand.param_canons.iter().any(is_declared_scalar)
        || cand.ret_canon.as_ref().is_some_and(is_declared_scalar)
    {
        return Ok(ProbeOutcome::NoMatch);
    }
    if cand.params.len() == 2 {
        // Mode 1: Z_26 integer lists — try `(pt, key)` then `(key, pt)`.
        for swapped in [false, true] {
            let outcome = check_vigenere_two_arg(
                session,
                cand,
                rng,
                "Z_26 list",
                |sess, pt, k| {
                    let args = if swapped {
                        vec![z26_list_val(k), z26_list_val(pt)]
                    } else {
                        vec![z26_list_val(pt), z26_list_val(k)]
                    };
                    call_and_convert(
                        call_fn_bounded(sess, &cand.dispatch_name, args),
                        |v| value_to_z26_vec(&v),
                    )
                },
            )?;
            if !matches!(outcome, ProbeOutcome::NoMatch) {
                return Ok(outcome);
            }
        }

        // Mode 2: ASCII `Str` or `Bytes`.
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
                let label = if use_bytes { "ASCII Bytes" } else { "ASCII Str" };
                let outcome = check_vigenere_two_arg(
                    session,
                    cand,
                    rng,
                    label,
                    |sess, pt, k| {
                        let args = if swapped {
                            vec![make_val(k), make_val(pt)]
                        } else {
                            vec![make_val(pt), make_val(k)]
                        };
                        call_and_convert(
                            call_fn_bounded(sess, &cand.dispatch_name, args),
                            |v| value_to_ascii_z26_vec(&v),
                        )
                    },
                )?;
                if !matches!(outcome, ProbeOutcome::NoMatch) {
                    return Ok(outcome);
                }
            }
        }
    } else if cand.params.len() == 1 {
        // 1-arg fixed repeating-key polyalphabetic function `f(pt)` over Z_26.
        let label = "Z_26 list";
        let pt_len = 24 + rng.range_usize(9);
        let c0 = rng.range(26) as u8;
        let m0 = vec![c0; pt_len];
        let Some(ct0) = call_and_convert(
            call_fn_bounded(session, &cand.dispatch_name, vec![z26_list_val(&m0)]),
            |v| value_to_z26_vec(&v),
        )?
        else {
            return Ok(ProbeOutcome::NoMatch);
        };
        if ct0.len() != pt_len {
            return Ok(ProbeOutcome::NoMatch);
        }
        let Some(period) = (2..=12.min(pt_len / 2)).find(|&p| {
            (0..pt_len - p).all(|i| ct0[i] == ct0[i + p])
                && ct0[..p].iter().any(|&x| x != ct0[0])
        }) else {
            return Ok(ProbeOutcome::NoMatch);
        };
        let shifts: Vec<u8> = ct0[..period]
            .iter()
            .map(|&x| (x + 26 - c0) % 26)
            .collect();
        let key_str = z26_to_upper_string(&shifts);
        let key_canon = shifts.clone();
        // Fresh re-execution on new random plaintexts.
        let mut successes = 0usize;
        let trials = 4usize;
        let mut queries = 1u64;
        let mut data_bytes = pt_len as u64;
        for _ in 0..trials {
            let pt = rng.z26_vec(pt_len);
            queries += 1;
            data_bytes += pt_len as u64;
            let Some(ct) = call_and_convert(
                call_fn_bounded(session, &cand.dispatch_name, vec![z26_list_val(&pt)]),
                |v| value_to_z26_vec(&v),
            )?
            else {
                break;
            };
            if ct.len() == pt_len
                && ct != pt
                && pt
                    .iter()
                    .enumerate()
                    .all(|(i, &p)| (p + key_canon[i % period]) % 26 == ct[i])
            {
                successes += 1;
            }
        }
        if successes == trials {
            let repairs = vigenere_repairs();
            let summary = format!(
                "Repeating-key polyalphabetic cipher `{}` broken via proofoven-eval 1-query CPA distinguisher + key recovery: measured period={period}, recovered key \"{key_str}\" ({label}, measured advantage {:.2} over {trials} fresh random trials).",
                cand.name,
                successes as f64 / trials as f64
            );
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                cand.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-20",
                &repairs,
            );
            return Ok(ProbeOutcome::Witness(AttackWitness {
                attack_id: "BRK-20".to_string(),
                attack_class: "KeyRecovery".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!(
                        "Execute `{}(constant {c0} x {pt_len})` in proofoven-eval ({label}) -> exact period {period} ciphertext",
                        cand.name
                    ),
                    format!("Recovered key shifts \"{key_str}\" from constant-plaintext query"),
                    format!(
                        "Re-executed on {trials} fresh random plaintexts: additive model matched {successes}/{trials} -> VERIFIED"
                    ),
                ],
                recovered_secret: Some(key_str),
                observed_advantage: Some(successes as f64 / trials as f64),
                claimed_bound: None,
                goal: Some(AttackGoal::KeyRecovery),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(queries),
                data_bytes: Some(data_bytes),
                repair_recipe: repairs,
                diagnostic: diag,
            }));
        }
    }

    Ok(ProbeOutcome::NoMatch)
}

#[allow(clippy::too_many_arguments)]
fn is_budget_error(reason: &str) -> bool {
    let low = reason.to_ascii_lowercase();
    low.contains("step limit")
        || low.contains("budget")
        || low.contains("timeout")
        || low.contains("timed out")
        || low.contains("exceeded")
}

/// Probe `|key| == |pt|` after a short-key call aborted with a non-budget precondition error.
/// A genuine OTP / full-key cipher changes output when the tail half of `eq_key` is mutated
/// and produces non-periodic output on a non-constant key; repeating-key ciphers (`key[i % k]`)
/// produce periodic output ignoring the tail key bytes and are recovered as verified `BRK-20`.
fn probe_eq_key_vigenere_or_otp<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
    mode_label: &str,
    pt_len: usize,
    orig_reason: &str,
    call: &F,
) -> Result<ProbeOutcome, CallFailure>
where
    F: Fn(&mut EvalSession, &[u8], &[u8]) -> Result<Option<Vec<u8>>, CallFailure>,
{
    let eq_len = pt_len.max(48);
    let half = eq_len / 2;
    let m0 = vec![0u8; eq_len];
    let mut eq_key = rng.z26_vec(eq_len);
    if eq_key.iter().all(|&x| x == eq_key[0]) {
        eq_key[0] = (eq_key[0] + 1) % 26;
    }

    let eq_ct = match call(session, &m0, &eq_key) {
        Ok(Some(v)) if v.len() == eq_len => v,
        Ok(None) => return Ok(ProbeOutcome::NoMatch),
        _ => return Err(CallFailure::Inconclusive(orig_reason.to_string())),
    };

    let mut eq_key_mut = eq_key.clone();
    for b in &mut eq_key_mut[half..] {
        *b = (*b + 1) % 26;
    }
    let eq_ct_mut = match call(session, &m0, &eq_key_mut) {
        Ok(Some(v)) if v.len() == eq_len => v,
        Ok(None) => return Ok(ProbeOutcome::NoMatch),
        _ => return Err(CallFailure::Inconclusive(orig_reason.to_string())),
    };

    // Check for repeating-key periodicity on `eq_key` (`period <= eq_len / 2`).
    let period_opt = (1..=half).find(|&p| {
        let is_periodic = (0..eq_len).all(|i| eq_ct[i] == eq_ct[i % p]);
        if !is_periodic {
            return false;
        }
        if p == 1 {
            eq_ct[0] != 0
        } else {
            eq_ct[..p].iter().any(|&x| x != eq_ct[0])
        }
    });

    if let Some(period) = period_opt {
        let k_hat = eq_ct[..period].to_vec();

        // Filter out subtraction decryption helpers `(ct - k) % 26`.
        if k_hat != eq_key[..period] {
            let mut p = rng.z26_vec(eq_len);
            if p.iter().all(|&x| x == p[0]) {
                p[0] = (p[0] + 1) % 26;
            }
            let ct = p
                .iter()
                .enumerate()
                .map(|(i, &x)| (x + eq_key[i % period]) % 26)
                .collect::<Vec<_>>();
            if let Some(rt) = call(session, &ct, &eq_key)?
                && rt == p
            {
                return Ok(ProbeOutcome::DecryptHelper);
            }
        }

        // Verify exact repeating-key additive recovery across fresh random plaintexts
        // and fresh tail-randomized equal-length keys sharing `k_hat`.
        let trials = 4usize;
        let mut successes = 0usize;
        for _ in 0..trials {
            let pt = rng.z26_vec(eq_len);
            let mut alt_key = rng.z26_vec(eq_len);
            alt_key[..period].copy_from_slice(&k_hat);
            let Some(c_orig) = call(session, &pt, &eq_key)? else {
                break;
            };
            let Some(c_alt) = call(session, &pt, &alt_key)? else {
                break;
            };
            if c_orig.len() == eq_len
                && c_orig != pt
                && c_orig == c_alt
                && pt
                    .iter()
                    .enumerate()
                    .all(|(i, &x)| (x + k_hat[i % period]) % 26 == c_orig[i])
            {
                successes += 1;
            }
        }
        if successes == trials {
            let key_str = z26_to_upper_string(&k_hat);
            let summary = format!(
                "Repeating-key Vigenere cipher `{}` broken via proofoven-eval CPA distinguisher + exact key recovery (even with |key| >= |pt| guard): recovered key \"{key_str}\" (period={period}, {mode_label}, key tail ignored, measured advantage {:.2} over {trials} fresh random trials).",
                cand.name,
                successes as f64 / trials as f64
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
            return Ok(ProbeOutcome::Witness(AttackWitness {
                attack_id: "BRK-20".to_string(),
                attack_class: "KeyRecovery".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!(
                        "Execute `{}` with |key| == |pt| == {eq_len} on zero plaintext -> exact period {period} ciphertext",
                        cand.name
                    ),
                    format!(
                        "Mutate key[{half}..] and re-execute with fresh tails: key[{period}..] ignored, recovered repeating key \"{key_str}\""
                    ),
                    format!(
                        "Re-executed {trials} fresh random plaintexts with tail-randomized keys: additive model matched {successes}/{trials} -> VERIFIED"
                    ),
                ],
                recovered_secret: Some(key_str),
                observed_advantage: Some(successes as f64 / trials as f64),
                claimed_bound: None,
                goal: Some(AttackGoal::KeyRecovery),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(2),
                data_bytes: Some((eq_len * 2) as u64),
                repair_recipe: repairs,
                diagnostic: diag,
            }));
        }
        return Err(CallFailure::Inconclusive(orig_reason.to_string()));
    }

    // Only accept as OTP/full-key (`NoMatch`) when mutating the tail half of `eq_key`
    // genuinely changes the output without leaving a trailing suffix untouched.
    let tail_changed = eq_ct_mut != eq_ct;
    let trailing_suffix_unchanged =
        eq_len - half >= 4 && eq_ct_mut[eq_len - 4..] == eq_ct[eq_len - 4..];
    if tail_changed && !trailing_suffix_unchanged {
        Ok(ProbeOutcome::NoMatch)
    } else {
        Err(CallFailure::Inconclusive(orig_reason.to_string()))
    }
}

fn check_vigenere_two_arg<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
    mode_label: &str,
    call: F,
) -> Result<ProbeOutcome, CallFailure>
where
    F: Fn(&mut EvalSession, &[u8], &[u8]) -> Result<Option<Vec<u8>>, CallFailure>,
{
    // Wider key-length family: 1, 5, 11, 20 and random lengths.
    for attempt in 0..6 {
        let key_len = match attempt {
            0 => 1,
            1 => 5,
            2 => 11,
            3 => 20,
            _ => 2 + rng.range_usize(22),
        };
        if key_len == 0 {
            continue;
        }
        let mut key = rng.z26_vec(key_len);
        if key.iter().all(|&x| x == key[0]) {
            key[0] = (key[0] + 1) % 26;
        }
        let pt_len = (key_len * 3).max(24) + rng.range_usize(13);
        if pt_len == key_len {
            continue;
        }
        let m0 = vec![0u8; pt_len];
        let ct0 = match call(session, &m0, &key) {
            Ok(Some(v)) => v,
            // Shape mismatch on this key/plaintext length: try another mode/length.
            Ok(None) => continue,
            Err(CallFailure::Inconclusive(reason)) => {
                // Distinguish genuine OTP preconditions (`|key| >= |pt|` consuming the full key)
                // from length-guarded repeating-key ciphers (`key[i % k]`) and unconditional aborts.
                if !is_budget_error(&reason) {
                    return probe_eq_key_vigenere_or_otp(
                        session,
                        cand,
                        rng,
                        mode_label,
                        pt_len,
                        &reason,
                        &call,
                    );
                }
                return Err(CallFailure::Inconclusive(reason));
            }
            Err(e) => return Err(e),
        };
        if ct0.len() != pt_len {
            continue;
        }
        let periodic = (0..pt_len).all(|i| ct0[i] == ct0[i % key_len]);
        let non_constant = ct0[..key_len].iter().any(|&x| x != ct0[0]);
        if !periodic || !non_constant {
            continue;
        }
        let k_hat = ct0[..key_len].to_vec();

        // Filter out subtraction decryption helpers `(ct - k) % 26`.
        if k_hat != key {
            let mut p = rng.z26_vec(pt_len);
            if p.iter().all(|&x| x == p[0]) {
                p[0] = (p[0] + 1) % 26;
            }
            let ct = p
                .iter()
                .enumerate()
                .map(|(i, &x)| (x + key[i % key_len]) % 26)
                .collect::<Vec<_>>();
            if let Some(rt) = call(session, &ct, &key)?
                && rt == p
            {
                return Ok(ProbeOutcome::DecryptHelper);
            }
        }

        // Control query with random plaintext: additive repeating-key model must hold.
        let mut pt1 = rng.z26_vec(pt_len);
        if pt1.iter().all(|&x| x == pt1[0]) {
            pt1[0] = (pt1[0] + 1) % 26;
        }
        let Some(ct1) = call(session, &pt1, &key)? else {
            continue;
        };
        if ct1.len() != pt_len || ct1 == pt1 {
            continue;
        }
        let additive_ok = k_hat == key
            && ct1
                .iter()
                .enumerate()
                .all(|(i, &c)| (pt1[i] + k_hat[i % key_len]) % 26 == c);
        if additive_ok {
            // Fresh re-execution verifier: separate loop over new random plaintexts,
            // comparing original-key and recovered-key calls.
            let mut successes = 0usize;
            let trials = 4usize;
            for _ in 0..trials {
                let pt = rng.z26_vec(pt_len);
                let Some(c_orig) = call(session, &pt, &key)? else {
                    break;
                };
                let Some(c_rec) = call(session, &pt, &k_hat)? else {
                    break;
                };
                if c_orig.len() == pt_len
                    && c_orig != pt
                    && c_orig == c_rec
                    && pt
                        .iter()
                        .enumerate()
                        .all(|(i, &p)| (p + k_hat[i % key_len]) % 26 == c_orig[i])
                {
                    successes += 1;
                }
            }
            if successes == trials {
                let key_str = z26_to_upper_string(&k_hat);
                let summary = format!(
                    "Repeating-key Vigenere cipher `{}` broken via proofoven-eval CPA distinguisher + exact key recovery: recovered key \"{key_str}\" (len={key_len}, {mode_label}, measured advantage {:.2} over {trials} fresh random trials).",
                    cand.name,
                    successes as f64 / trials as f64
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
                return Ok(ProbeOutcome::Witness(AttackWitness {
                    attack_id: "BRK-20".to_string(),
                    attack_class: "KeyRecovery".to_string(),
                    target_name: cand.name.to_string(),
                    summary,
                    reexecuted_verified: true,
                    trace_steps: vec![
                        format!(
                            "Execute `{}` with random key len={key_len} on constant plaintext -> periodic ciphertext",
                            cand.name
                        ),
                        format!("Recover key \"{key_str}\" from constant-plaintext ciphertext"),
                        format!(
                            "Re-executed fresh random plaintexts: original/recovered key agree and additive model holds {successes}/{trials} -> VERIFIED"
                        ),
                    ],
                    recovered_secret: Some(key_str),
                    observed_advantage: Some(successes as f64 / trials as f64),
                    claimed_bound: None,
                    goal: Some(AttackGoal::KeyRecovery),
                    access_model: Some(AccessModel::ChosenPlaintext),
                    queries: Some(1),
                    data_bytes: Some(pt_len as u64),
                    repair_recipe: repairs,
                    diagnostic: diag,
                }));
            }
            continue;
        }

        // Non-additive periodic cipher: constant random plaintext still reveals the
        // exact period; measure that property across fresh random constant queries.
        let mut hits = 0usize;
        let trials = 4usize;
        for _ in 0..trials {
            let c = rng.range(26) as u8;
            let m = vec![c; pt_len];
            let Some(ct) = call(session, &m, &key)? else {
                break;
            };
            if ct.len() == pt_len
                && ct != m
                && ct != ct0
                && (0..pt_len).all(|i| ct[i] == ct[i % key_len])
                && ct[..key_len].iter().any(|&x| x != ct[0])
            {
                hits += 1;
            }
        }
        if hits == trials {
            let summary = format!(
                "Repeating-key polyalphabetic cipher `{}` broken via proofoven-eval CPA distinguisher: random constant plaintext leaks exact period {key_len} ({mode_label}, measured advantage {:.2} over {trials} fresh queries).",
                cand.name,
                hits as f64 / trials as f64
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
            return Ok(ProbeOutcome::Witness(AttackWitness {
                attack_id: "BRK-20".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Execute `{}` with random key len={key_len} on random constant plaintext -> periodic ciphertext", cand.name),
                    format!("Fresh random constant queries preserved exact period in {hits}/{trials} trials -> VERIFIED"),
                ],
                recovered_secret: None,
                observed_advantage: Some(hits as f64 / trials as f64),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(1),
                data_bytes: Some(pt_len as u64),
                repair_recipe: repairs,
                diagnostic: diag,
            }));
        }
    }

    Ok(ProbeOutcome::NoMatch)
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

fn probe_caesar_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<ProbeOutcome, CallFailure> {
    // KI-02: every Caesar mode passes the plaintext sequence as the first argument (the
    // shift, when present, is an `Int`), so a first parameter declared as a scalar is not a
    // Caesar target. See `probe_vigenere_eval`.
    if cand.param_canons.first().is_some_and(is_declared_scalar)
        || cand.ret_canon.as_ref().is_some_and(is_declared_scalar)
    {
        return Ok(ProbeOutcome::NoMatch);
    }
    if cand.params.len() == 2 {
        let res_list = check_caesar_two_arg(
            session,
            cand,
            rng,
            "Z_26 list",
            |sess, pt, k| {
                call_and_convert(
                    call_fn_bounded(
                        sess,
                        &cand.dispatch_name,
                        vec![z26_list_val(pt), Value::Int(k as i128)],
                    ),
                    |v| value_to_z26_vec(&v),
                )
            },
        )?;
        if !matches!(res_list, ProbeOutcome::NoMatch) {
            return Ok(res_list);
        }

        let res_str = check_caesar_two_arg(
            session,
            cand,
            rng,
            "ASCII Str",
            |sess, pt, k| {
                call_and_convert(
                    call_fn_bounded(
                        sess,
                        &cand.dispatch_name,
                        vec![Value::Str(z26_to_upper_string(pt)), Value::Int(k as i128)],
                    ),
                    |v| value_to_ascii_z26_vec(&v),
                )
            },
        )?;
        if !matches!(res_str, ProbeOutcome::NoMatch) {
            return Ok(res_str);
        }
        let res_bytes = check_caesar_two_arg(
            session,
            cand,
            rng,
            "ASCII Bytes",
            |sess, pt, k| {
                call_and_convert(
                    call_fn_bounded(
                        sess,
                        &cand.dispatch_name,
                        vec![
                            Value::Bytes(z26_to_upper_string(pt).into_bytes()),
                            Value::Int(k as i128),
                        ],
                    ),
                    |v| value_to_ascii_z26_vec(&v),
                )
            },
        )?;
        if !matches!(res_bytes, ProbeOutcome::NoMatch) {
            return Ok(res_bytes);
        }
    } else if cand.params.len() == 1 {
        for use_str in [false, true] {
            let pt_len = 8 + rng.range_usize(9);
            let pt = rng.z26_vec(pt_len);
            let call_one = |sess: &mut EvalSession, p: &[u8]| -> Result<Option<Vec<u8>>, CallFailure> {
                let arg = if use_str {
                    Value::Str(z26_to_upper_string(p))
                } else {
                    z26_list_val(p)
                };
                call_and_convert(
                    call_fn_bounded(sess, &cand.dispatch_name, vec![arg]),
                    |v| {
                        if use_str {
                            value_to_ascii_z26_vec(&v)
                        } else {
                            value_to_z26_vec(&v)
                        }
                    },
                )
            };
            let mut queries = 0u64;
            queries += 1;
            let Some(ct) = call_one(session, &pt)? else {
                continue;
            };
            let Some(shift) = uniform_z26_shift(&pt, &ct) else {
                continue;
            };
            if shift == 0 {
                continue;
            }
            let mut successes = 0usize;
            let trials = 4usize;
            let mut data_bytes = pt_len as u64;
            for _ in 0..trials {
                let fresh = rng.z26_vec(pt_len);
                queries += 1;
                data_bytes += pt_len as u64;
                let Some(ct_fresh) = call_one(session, &fresh)? else {
                    break;
                };
                if ct_fresh != fresh && uniform_z26_shift(&fresh, &ct_fresh) == Some(shift) {
                    successes += 1;
                }
            }
            if successes == trials {
                let mode_label = if use_str { "ASCII Str" } else { "Z_26 list" };
                return Ok(ProbeOutcome::Witness(build_caesar_eval_witness(
                    cand,
                    shift,
                    mode_label,
                    vec![
                        format!(
                            "Execute `{}(random pt len={pt_len})` in proofoven-eval ({mode_label}) -> uniform shift +{shift} mod 26",
                            cand.name
                        ),
                        format!(
                            "Re-executed {trials} fresh random plaintexts: exact shift +{shift} held {successes}/{trials} -> VERIFIED"
                        ),
                    ],
                    Some(successes as f64 / trials as f64),
                    Some(queries),
                    Some(data_bytes),
                )));
            }
        }
    }

    Ok(ProbeOutcome::NoMatch)
}

fn check_caesar_two_arg<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
    mode_label: &str,
    call: F,
) -> Result<ProbeOutcome, CallFailure>
where
    F: Fn(&mut EvalSession, &[u8], u8) -> Result<Option<Vec<u8>>, CallFailure>,
{
    let pt_len = 8 + rng.range_usize(9);
    let pt = rng.z26_vec(pt_len);
    let s1 = (rng.range(25) + 1) as u8;
    let mut s2 = (rng.range(25) + 1) as u8;
    if s2 == s1 {
        s2 = (s1 % 25) + 1;
    }
    let Some(ct1) = call(session, &pt, s1)? else {
        return Ok(ProbeOutcome::NoMatch);
    };
    let Some(sh1) = uniform_z26_shift(&pt, &ct1) else {
        return Ok(ProbeOutcome::NoMatch);
    };
    let Some(ct2) = call(session, &pt, s2)? else {
        return Ok(ProbeOutcome::NoMatch);
    };
    let Some(sh2) = uniform_z26_shift(&pt, &ct2) else {
        return Ok(ProbeOutcome::NoMatch);
    };

    // Decryption helper `(ct - k) % 26`.
    if sh1 == (26 - s1) % 26 && sh2 == (26 - s2) % 26 {
        return Ok(ProbeOutcome::DecryptHelper);
    }

    // Keyed Caesar: `f(pt, k) = pt + k`.
    if sh1 == s1 && sh2 == s2 {
        let mut matches = Vec::new();
        for s in 0u8..26 {
            if call(session, &pt, s)?.as_deref() == Some(ct1.as_slice()) {
                matches.push(s);
            }
        }
        if matches.as_slice() != [s1] {
            return Ok(ProbeOutcome::NoMatch);
        }
        let mut successes = 0usize;
        let trials = 4usize;
        for _ in 0..trials {
            let fresh = rng.z26_vec(pt_len);
            let k = (rng.range(25) + 1) as u8;
            let Some(ct_fresh) = call(session, &fresh, k)? else {
                break;
            };
            if ct_fresh != fresh && uniform_z26_shift(&fresh, &ct_fresh) == Some(k) {
                successes += 1;
            }
        }
        if successes == trials {
            return Ok(ProbeOutcome::Witness(build_caesar_eval_witness(
                cand,
                s1,
                mode_label,
                vec![
                    format!(
                        "Execute `{}(random pt, {s1})` and `{}(random pt, {s2})` -> exact additive shifts +{s1} and +{s2} mod 26",
                        cand.name, cand.name
                    ),
                    format!("Exhaustive key search s in 0..26 on random plaintext uniquely recovers shift={s1}"),
                    format!(
                        "Re-executed {trials} fresh random (pt, shift) pairs: shift model held {successes}/{trials} -> VERIFIED"
                    ),
                ],
                Some(successes as f64 / trials as f64),
                Some(1),
                Some(pt_len as u64),
            )));
        }
    }

    // Fixed-shift Caesar ignoring `k`.
    if sh1 == sh2 && sh1 != 0 {
        let shift = sh1;
        let mut successes = 0usize;
        let trials = 4usize;
        for _ in 0..trials {
            let fresh = rng.z26_vec(pt_len);
            let k = rng.range(26) as u8;
            let Some(ct_fresh) = call(session, &fresh, k)? else {
                break;
            };
            if ct_fresh != fresh && uniform_z26_shift(&fresh, &ct_fresh) == Some(shift) {
                successes += 1;
            }
        }
        if successes == trials {
            return Ok(ProbeOutcome::Witness(build_caesar_eval_witness(
                cand,
                shift,
                mode_label,
                vec![
                    format!(
                        "Execute `{}(random pt, {s1})` and `{}(random pt, {s2})` -> fixed monoalphabetic shift +{shift} mod 26",
                        cand.name, cand.name
                    ),
                    format!(
                        "Re-executed {trials} fresh random plaintexts: fixed shift +{shift} held {successes}/{trials} -> VERIFIED"
                    ),
                ],
                Some(successes as f64 / trials as f64),
                Some(1),
                Some(pt_len as u64),
            )));
        }
    }

    Ok(ProbeOutcome::NoMatch)
}

fn build_caesar_eval_witness(
    cand: &CandidateFn<'_>,
    shift: u8,
    mode_label: &str,
    trace_steps: Vec<String>,
    observed_advantage: Option<f64>,
    queries: Option<u64>,
    data_bytes: Option<u64>,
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
        "Caesar / monoalphabetic shift cipher `{}` broken via proofoven-eval exhaustive key search: recovered shift={shift} ({mode_label}; {ks_text}).",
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
        observed_advantage,
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries,
        data_bytes,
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

fn make_feistel_rkeys(rep: FeistelRep, keys: &[u64; 8], count: usize) -> Value {
    Value::List(
        keys.iter()
            .take(count)
            .map(|&k| make_feistel_word(k, rep))
            .collect(),
    )
}

fn call_result_to_feistel(res: Result<Value, CallFailure>) -> Result<Option<(u64, u64)>, CallFailure> {
    match res {
        Ok(out) => {
            let Value::Tuple(xs) = out else {
                return Ok(None);
            };
            if xs.len() != 2 {
                return Ok(None);
            }
            let (Some(l), Some(r)) = (value_to_u64(&xs[0]), value_to_u64(&xs[1])) else {
                return Ok(None);
            };
            Ok(Some((l, r)))
        }
        Err(CallFailure::ShapeMismatch) => Ok(None),
        Err(e) => Err(e),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_feistel_block_with_budget(
    session: &mut EvalSession,
    fn_name: &str,
    shape: FeistelShape,
    rep: FeistelRep,
    rkey_len: usize,
    rkeys: &[u64; 8],
    l: u64,
    r: u64,
    max_steps: usize,
) -> Result<Option<(u64, u64)>, CallFailure> {
    let lv = make_feistel_word(l, rep);
    let rv = make_feistel_word(r, rep);
    let blk = Value::Tuple(vec![lv.clone(), rv.clone()]);
    let fval = make_feistel_round_fn(rep);
    let rkeys_val = make_feistel_rkeys(rep, rkeys, rkey_len);

    let args = match shape {
        FeistelShape::LRF => vec![lv, rv, fval],
        FeistelShape::FBlockKeys => vec![fval, blk, rkeys_val],
        FeistelShape::BlockFKeys => vec![blk, fval, rkeys_val],
        FeistelShape::BlockKeysF => vec![blk, rkeys_val, fval],
        FeistelShape::LRFKeys => vec![lv, rv, fval, rkeys_val],
        FeistelShape::FLRKeys => vec![fval, lv, rv, rkeys_val],
        FeistelShape::BlockKeys => vec![blk, rkeys_val],
        FeistelShape::KeysBlock => vec![rkeys_val, blk],
        FeistelShape::LRKeys => vec![lv, rv, rkeys_val],
        FeistelShape::LR => vec![lv, rv],
        FeistelShape::BlockOnly => vec![blk],
    };

    let res = call_fn_with_budget(session, fn_name, args, max_steps);
    call_result_to_feistel(res)
}

fn eval_feistel_block(
    session: &mut EvalSession,
    fc: &FeistelCandidate,
    l: u64,
    r: u64,
) -> Result<Option<(u64, u64)>, CallFailure> {
    eval_feistel_block_with_budget(
        session,
        &fc.dispatch_name,
        fc.shape,
        fc.rep,
        fc.rkey_len,
        &fc.rkeys,
        l,
        r,
        CA_EVAL_MAX_STEPS,
    )
}

fn eval_feistel_block_with_keys(
    session: &mut EvalSession,
    fc: &FeistelCandidate,
    keys: &[u64; 8],
    l: u64,
    r: u64,
) -> Result<Option<(u64, u64)>, CallFailure> {
    eval_feistel_block_with_budget(
        session,
        &fc.dispatch_name,
        fc.shape,
        fc.rep,
        fc.rkey_len,
        keys,
        l,
        r,
        CA_EVAL_MAX_STEPS,
    )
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

fn canon_may_be_feistel_half(c: &CanonType) -> bool {
    match c {
        CanonType::Bits(_)
        | CanonType::Word(_)
        | CanonType::Int
        | CanonType::Nat
        | CanonType::Byte
        | CanonType::Bytes
        | CanonType::Any => true,
        CanonType::Array(elem, _) => {
            matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
        }
        _ => false,
    }
}

fn ret_may_be_feistel_block(ret: Option<&TypeExpr>, ret_canon: Option<&CanonType>) -> bool {
    if let Some(CanonType::Tuple(elems)) = ret_canon {
        return elems.len() == 2 && elems.iter().all(canon_may_be_feistel_half);
    }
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
    rng: &mut ProbeRng,
) -> Result<Option<FeistelCandidate>, CallFailure> {
    if !ret_may_be_feistel_block(cand.ret, cand.ret_canon.as_ref()) {
        return Ok(None);
    }
    let shapes = feistel_shapes_for_arity(cand.params.len());
    if shapes.is_empty() {
        return Ok(None);
    }

    let reps = if prefer_bytes_rep(cand.params) {
        [FeistelRep::Bytes8, FeistelRep::Int]
    } else {
        [FeistelRep::Int, FeistelRep::Bytes8]
    };

    let p1 = (rng.next() | 1, rng.next() | 1);
    let mut p2 = (rng.next(), rng.next());
    if p2 == p1 {
        p2 = (p2.0 ^ 0xA5A5_A5A5_5A5A_5A5A, p2.1 ^ 1);
    }
    let mut rkeys = [0u64; 8];
    for k in &mut rkeys {
        *k = rng.next();
    }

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
                let c1 = eval_feistel_block_with_budget(
                    session,
                    &cand.dispatch_name,
                    shape,
                    rep,
                    rk_len,
                    &rkeys,
                    p1.0,
                    p1.1,
                    CA_DISCOVERY_MAX_STEPS,
                )?;
                let Some(c1) = c1 else {
                    continue;
                };
                if c1 == p1 {
                    continue;
                }
                let c2 = eval_feistel_block_with_budget(
                    session,
                    &cand.dispatch_name,
                    shape,
                    rep,
                    rk_len,
                    &rkeys,
                    p2.0,
                    p2.1,
                    CA_DISCOVERY_MAX_STEPS,
                )?;
                let Some(c2) = c2 else {
                    continue;
                };
                if c2 == p2 || c2 == c1 {
                    continue;
                }
                return Ok(Some(FeistelCandidate {
                    name: cand.name.to_string(),
                    dispatch_name: cand.dispatch_name.clone(),
                    scheme_note: cand.scheme_note(),
                    span: cand.span,
                    shape,
                    rep,
                    rkey_len: rk_len,
                    rkeys,
                }));
            }
        }
    }
    Ok(None)
}

fn probe_feistel_cpa_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<FeistelCpaOutcome, CallFailure> {
    let Some(fc) = discover_feistel_binding(session, cand, rng)? else {
        return Ok(FeistelCpaOutcome::NotFeistel);
    };

    // 1-round CPA: 4 independent random chosen-plaintext trials.
    let trials = 4usize;
    let mut trials_1r = Vec::with_capacity(trials);
    for _ in 0..trials {
        let mut l0 = rng.next();
        let r0 = rng.next();
        if l0 == r0 {
            l0 ^= 1;
        }
        trials_1r.push((l0, r0));
    }
    let mut noswap = 0usize;
    let mut swap = 0usize;
    for &(l0, r0) in &trials_1r {
        let Some((cl, cr)) = eval_feistel_block(session, &fc, l0, r0)? else {
            return Ok(FeistelCpaOutcome::NotFeistel);
        };
        if cl == r0 && cr != l0 {
            noswap += 1;
        }
        if cr == r0 && cl != l0 {
            swap += 1;
        }
    }
    if noswap == trials || swap == trials {
        let inv_desc = if noswap == trials {
            "C_L == R0 (and C_R != L0)"
        } else {
            "C_R == R0 (and C_L != L0)"
        };
        let adv = if noswap == trials {
            noswap as f64 / trials as f64
        } else {
            swap as f64 / trials as f64
        };
        let summary = format!(
            "1-round Feistel cipher `{}` broken via proofoven-eval 1-query CPA distinguisher: `{inv_desc}` holds across {}/{} independent random trials (measured advantage {adv:.2}).",
            fc.name, noswap.max(swap), trials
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
        return Ok(FeistelCpaOutcome::Broken(AttackWitness {
            attack_id: "BRK-21".to_string(),
            attack_class: "Distinguisher".to_string(),
            target_name: fc.name,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!("Execute {trials} random chosen-plaintext queries `(L0, R0)` through proofoven-eval"),
                format!("Observe 1-round Feistel invariant `{inv_desc}` in {}/{} random trials (measured advantage {adv:.2})", noswap.max(swap), trials),
                format!("Independent fresh trial batch already included in the {trials} trials -> VERIFIED"),
            ],
            recovered_secret: None,
            observed_advantage: Some(adv),
            claimed_bound: None,
            goal: Some(AttackGoal::Distinguisher),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(1),
            data_bytes: Some(16),
            repair_recipe: repairs,
            diagnostic: diag,
        }));
    }

    // 2-round CPA: 4 independent random pairs `(L0a, L0b, R0)`.
    let mut trials_2r = Vec::with_capacity(trials);
    for _ in 0..trials {
        let mut l0a = rng.next();
        let mut l0b = rng.next();
        if l0a == l0b {
            l0b ^= 1;
        }
        let r0 = rng.next();
        if l0a == r0 {
            l0a ^= 1;
        }
        trials_2r.push((l0a, l0b, r0));
    }
    let mut noswap_2r = 0usize;
    let mut swap_2r = 0usize;
    for &(l0a, l0b, r0) in &trials_2r {
        let Some((cla, cra)) = eval_feistel_block(session, &fc, l0a, r0)? else {
            return Ok(FeistelCpaOutcome::Survivor(fc));
        };
        let Some((clb, crb)) = eval_feistel_block(session, &fc, l0b, r0)? else {
            return Ok(FeistelCpaOutcome::Survivor(fc));
        };
        if (cla ^ clb) == (l0a ^ l0b) && cla != r0 && cra != crb {
            noswap_2r += 1;
        }
        if (cra ^ crb) == (l0a ^ l0b) && cra != r0 && cla != clb {
            swap_2r += 1;
        }
    }
    if noswap_2r == trials || swap_2r == trials {
        let inv_desc = if noswap_2r == trials {
            "(C_La xor C_Lb) == (L0a xor L0b) with C_La != R0 and C_Ra != C_Rb"
        } else {
            "(C_Ra xor C_Rb) == (L0a xor L0b) with C_Ra != R0 and C_La != C_Lb"
        };
        let adv = if noswap_2r == trials {
            noswap_2r as f64 / trials as f64
        } else {
            swap_2r as f64 / trials as f64
        };
        let summary = format!(
            "2-round Feistel cipher `{}` broken via proofoven-eval 2-query CPA distinguisher: `{inv_desc}` holds across {}/{} independent random pairs (measured advantage {adv:.2}).",
            fc.name, noswap_2r.max(swap_2r), trials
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
        return Ok(FeistelCpaOutcome::Broken(AttackWitness {
            attack_id: "BRK-21".to_string(),
            attack_class: "Distinguisher".to_string(),
            target_name: fc.name,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!("Execute {trials} random chosen-plaintext pairs `(L0a, R0)` and `(L0b, R0)` through proofoven-eval"),
                format!("Observe 2-round Feistel invariant `{inv_desc}` in {}/{} random pairs (measured advantage {adv:.2})", noswap_2r.max(swap_2r), trials),
                format!("Independent fresh verification included across the {trials} random pairs -> VERIFIED"),
            ],
            recovered_secret: None,
            observed_advantage: Some(adv),
            claimed_bound: None,
            goal: Some(AttackGoal::Distinguisher),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(2),
            data_bytes: Some(32),
            repair_recipe: repairs,
            diagnostic: diag,
        }));
    }

    Ok(FeistelCpaOutcome::Survivor(fc))
}

fn probe_feistel_cca_pairs_eval(
    session: &mut EvalSession,
    survivors: &[FeistelCandidate],
    witnesses: &mut Vec<AttackWitness>,
    rng: &mut ProbeRng,
) -> Result<(), CallFailure> {
    let inv_blocks = [(rng.next() | 1, rng.next() | 1), (rng.next(), rng.next())];
    let trials = 4usize;
    let mut cca_trials = Vec::with_capacity(trials);
    for _ in 0..trials {
        let l0 = rng.next();
        let r0 = rng.next();
        let mut delta = rng.next();
        if delta == 0 {
            delta = 1;
        }
        cca_trials.push((l0, r0, delta));
    }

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

            let mut is_inverse = true;
            for &(l, r) in &inv_blocks {
                let Some((cl, cr)) = eval_feistel_block_with_keys(session, enc, &enc.rkeys, l, r)? else {
                    is_inverse = false;
                    break;
                };
                if (cl, cr) == (l, r) {
                    is_inverse = false;
                    break;
                }
                let Some((dl, dr)) = eval_feistel_block_with_keys(session, dec, &enc.rkeys, cl, cr)? else {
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

            let mut hits_noswap = 0usize;
            let mut hits_swap = 0usize;
            for &(l0, r0, delta) in &cca_trials {
                let Some((s1, t1)) = eval_feistel_block_with_keys(session, enc, &enc.rkeys, l0, r0)? else {
                    continue;
                };
                let Some((s2, t2)) = eval_feistel_block_with_keys(session, enc, &enc.rkeys, l0 ^ delta, r0)? else {
                    continue;
                };
                if let Some((_, r3_ns)) = eval_feistel_block_with_keys(session, dec, &enc.rkeys, s1, t1 ^ delta)? {
                    if s1 != s2 && r3_ns == (r0 ^ s1 ^ s2) {
                        hits_noswap += 1;
                    }
                }
                if let Some((_, r3_sw)) = eval_feistel_block_with_keys(session, dec, &enc.rkeys, s1 ^ delta, t1)? {
                    if t1 != t2 && r3_sw == (r0 ^ t1 ^ t2) {
                        hits_swap += 1;
                    }
                }
            }

            let (hits, inv_desc) = if hits_noswap == trials {
                (hits_noswap, "R3 == R0 xor S1 xor S2 for (L3, R3) = dec(S1, T1 xor delta)")
            } else if hits_swap == trials {
                (hits_swap, "R3 == R0 xor T1 xor T2 for (L3, R3) = dec(S1 xor delta, T1)")
            } else {
                continue;
            };
            let adv = hits as f64 / trials as f64;
            reported_pairs.insert(pair_key);
            let scheme_suffix = if !enc.scheme_note.is_empty() {
                format!(" Target scheme:{}", enc.scheme_note)
            } else if !dec.scheme_note.is_empty() {
                format!(" Target scheme:{}", dec.scheme_note)
            } else {
                String::new()
            };
            let summary = format!(
                "3-round Feistel cipher `{}` (with inverse `{}`) broken via proofoven-eval 3-query Luby-Rackoff CCA (SPRP) distinguisher: `{inv_desc}` holds in {hits}/{trials} random trials (measured advantage {adv:.2}).{scheme_suffix}",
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
                    format!("Verify concrete invertibility `{}`(`{}`(x)) == x on 2 random blocks in proofoven-eval", dec.name, enc.name),
                    format!("Run 3-query CCA distinguisher (2 enc + 1 dec) across {trials} random trials -> `{inv_desc}` holds {hits}/{trials} (measured advantage {adv:.2})"),
                    "Independent fresh random trials are included in the {trials} trials -> VERIFIED".to_string(),
                ],
                recovered_secret: None,
                observed_advantage: Some(adv),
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
    Ok(())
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
) -> Result<Option<Vec<u8>>, CallFailure> {
    let pv = make_ecb_val(pt, mode.use_bytes);
    let kv = make_ecb_val(key, mode.use_bytes);
    let args = if mode.swapped {
        vec![kv, pv]
    } else {
        vec![pv, kv]
    };
    match call_fn_with_budget(session, fn_name, args, CA_DISCOVERY_MAX_STEPS) {
        Ok(val) => Ok(value_to_byte_vec(&val)),
        Err(CallFailure::ShapeMismatch) => Ok(None),
        Err(e) => Err(e),
    }
}

fn probe_ecb_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    ecb_broken: &[(String, EcbMode)],
    rng: &mut ProbeRng,
) -> Result<Option<(AttackWitness, EcbMode)>, CallFailure> {
    if cand.params.len() != 2 || cand.ret_canon.as_ref().is_some_and(is_declared_scalar) {
        return Ok(None);
    }
    // Random per-run key and block values (never fixed probe constants).
    let key_vec = rng.bytes(16);
    let a_block = rng.bytes(16);
    let mut b_block = rng.bytes(16);
    if a_block == b_block {
        b_block[0] ^= 0x01;
    }
    let mut d_block = rng.bytes(16);
    if d_block == a_block || d_block == b_block {
        d_block[0] ^= 0x80;
    }
    let m0: Vec<u8> = a_block.iter().chain(a_block.iter()).copied().collect();
    let m1: Vec<u8> = a_block.iter().chain(b_block.iter()).copied().collect();
    let m2: Vec<u8> = d_block.iter().chain(d_block.iter()).copied().collect();

    for use_bytes in [true, false] {
        for swapped in [false, true] {
            let mode = EcbMode { use_bytes, swapped };
            let mut active_key = key_vec.clone();
            let ct0 = match call_ecb(session, &cand.dispatch_name, &m0, &active_key, mode) {
                Ok(Some(v)) => v,
                Ok(None) => continue,
                Err(CallFailure::Inconclusive(reason)) => {
                    if !is_budget_error(&reason) {
                        let mut eq_key = rng.bytes(m0.len());
                        if eq_key[..16] == eq_key[16..32] {
                            eq_key[16] ^= 0x01;
                        }
                        match call_ecb(session, &cand.dispatch_name, &m0, &eq_key, mode) {
                            Ok(Some(eq_ct))
                                if eq_ct.len() == 32
                                    && eq_ct != m0
                                    && eq_ct[..16] == eq_ct[16..32] =>
                            {
                                active_key = eq_key;
                                eq_ct
                            }
                            Ok(Some(eq_ct)) if eq_ct.len() == 32 => {
                                let mut eq_key_mut = eq_key.clone();
                                for b in &mut eq_key_mut[16..] {
                                    *b ^= 0xFF;
                                }
                                if let Ok(Some(eq_ct_mut)) = call_ecb(
                                    session,
                                    &cand.dispatch_name,
                                    &m0,
                                    &eq_key_mut,
                                    mode,
                                ) && eq_ct_mut != eq_ct
                                {
                                    return Ok(None);
                                }
                                return Err(CallFailure::Inconclusive(reason));
                            }
                            Ok(None) => return Ok(None),
                            _ => return Err(CallFailure::Inconclusive(reason)),
                        }
                    } else {
                        return Err(CallFailure::Inconclusive(reason));
                    }
                }
                Err(e) => return Err(e),
            };
            if ct0.len() != 32 || ct0 == m0 || ct0[..16] != ct0[16..32] {
                continue;
            }
            let Some(ct1) = call_ecb(session, &cand.dispatch_name, &m1, &active_key, mode)? else {
                continue;
            };
            if ct1.len() != 32 || ct1[..16] == ct1[16..32] {
                continue;
            }
            // Fresh random repeated-block verification (new random block D || D).
            let Some(ct2) = call_ecb(session, &cand.dispatch_name, &m2, &active_key, mode)? else {
                continue;
            };
            if ct2.len() != 32 || ct2 == m2 || ct2 == ct0 || ct2[..16] != ct2[16..32] {
                continue;
            }

            // Skip if `cand` is the decryption inverse of an already-reported ECB encryptor.
            let mut is_inverse_of_prior = false;
            for (prev_name, prev_mode) in ecb_broken {
                let Some(prev_ct) = call_ecb(session, prev_name, &m1, &active_key, *prev_mode)?
                else {
                    continue;
                };
                let Some(rt) = call_ecb(session, &cand.dispatch_name, &prev_ct, &active_key, mode)?
                else {
                    continue;
                };
                if rt == m1 {
                    is_inverse_of_prior = true;
                    break;
                }
            }
            if is_inverse_of_prior {
                return Ok(None);
            }

            // Measure advantage over fresh random repeated-block queries.
            let trials = 4usize;
            let mut successes = 0usize;
            for _ in 0..trials {
                let block = rng.bytes(16);
                let pt: Vec<u8> = block.iter().chain(block.iter()).copied().collect();
                let Some(ct) = call_ecb(session, &cand.dispatch_name, &pt, &active_key, mode)?
                else {
                    break;
                };
                if ct.len() == 32
                    && ct != pt
                    && ct[..16] == ct[16..32]
                    && ct[..16] != ct0[..16]
                    && ct[16..32] != ct0[16..32]
                {
                    successes += 1;
                }
            }
            if successes != trials {
                continue;
            }
            let adv = successes as f64 / trials as f64;
            let rep_label = if use_bytes { "Bytes" } else { "Byte list" };
            let summary = format!(
                "ECB mode detected on `{}` via proofoven-eval CPA distinguisher: identical random 16-byte blocks B || B produce identical ciphertext blocks C0 == C1 ({rep_label}, measured advantage {adv:.2} over {trials} fresh random block queries).",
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
                    format!("Execute `{}` on random repeated block B || B in proofoven-eval ({rep_label}) -> C0 == C1", cand.name),
                    format!("Execute control query on distinct blocks A || B -> C0 != C1"),
                    format!("Re-executed {trials} fresh random repeated-block queries: C0 == C1 in {successes}/{trials} trials (measured advantage {adv:.2}) -> VERIFIED"),
                ],
                recovered_secret: None,
                observed_advantage: Some(adv),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(1),
                data_bytes: Some(32),
                repair_recipe: repairs,
                diagnostic: diag,
            };
            return Ok(Some((witness, mode)));
        }
    }

    Ok(None)
}

// ---------------------------------------------------------------------------
// 5f. Qualified Scheme Dispatch Helpers + Keyspace / Generic Attack Detectors
// ---------------------------------------------------------------------------

/// Wall-clock cap for the generic brute-force detector (Spec 16 D3).
const BRK22_WALL_CLOCK_CAP: Duration = Duration::from_secs(20);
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
    // Never gate or select key slots by parameter spelling (`DEEP-AUX-09`).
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

fn value_xor_elem(a: &Value, b: &Value) -> Option<Value> {
    match (a, b) {
        (Value::Byte(x), Value::Byte(y)) => Some(Value::Byte(x ^ y)),
        (Value::Int(x), Value::Int(y)) if *x >= 0 && *y >= 0 => Some(Value::Int(x ^ y)),
        (Value::Byte(x), Value::Int(y)) | (Value::Int(y), Value::Byte(x)) if *y >= 0 => {
            Some(Value::Int((*x as i128) ^ y))
        }
        (Value::Bytes(x), Value::Bytes(y)) if x.len() == y.len() => {
            Some(Value::Bytes(x.iter().zip(y).map(|(a, b)| a ^ b).collect()))
        }
        _ => None,
    }
}

fn value_add_in_canon(a: &Value, b: &Value, canon: &CanonType) -> Option<Value> {
    match (a, b) {
        (Value::Byte(x), Value::Byte(y)) => Some(Value::Byte(x.wrapping_add(*y))),
        (Value::Int(x), Value::Int(y)) => match canon {
            CanonType::Byte | CanonType::Bits(Some(8)) => {
                Some(Value::Byte((*x as u8).wrapping_add(*y as u8)))
            }
            CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w > 0 && *w < 127 => {
                let mask = (1i128 << w) - 1;
                Some(Value::Int(x.wrapping_add(*y) & mask))
            }
            CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q))
                if *q > 0 && *q <= i128::MAX as u128 =>
            {
                let q = *q as i128;
                Some(Value::Int((*x + *y).rem_euclid(q)))
            }
            _ => x.checked_add(*y).map(Value::Int),
        },
        _ => None,
    }
}

fn compatible_algebraic_domains(a: &CanonType, b: &CanonType) -> bool {
    a == b
        || matches!(
            (a, b),
            (CanonType::Byte, CanonType::Bits(Some(8)))
                | (CanonType::Bits(Some(8)), CanonType::Byte)
        )
}

/// Detect pure standalone binary algebraic multiplication / bitwise-AND operators
/// (`gf_mul`, `*`, `&`) using ring/boolean axioms rather than `f(pt, 0) == 0` alone:
/// 1. Two-sided zero absorption: `f(x, 0) == f(y, 0) == f(0, k1) == f(0, k2) == 0`
/// 2. Commutativity: `f(x, k1) == f(k1, x)` and `f(y, k2) == f(k2, y)`
/// 3. Distributivity over XOR (for `GF(2^n)` mul / `&`) or addition (for `*`) on
///    two distinct non-trivial keys `k1, k2 >= 2`, combined with either multiplicative
///    identity `1` (`f(a, 1) == a && f(1, a) == a`) or idempotence (`f(a, a) == a`).
#[allow(clippy::too_many_arguments)]
fn is_algebraic_mul_operator(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: usize,
    msg_canon: &CanonType,
    key_canon: &CanonType,
    total: u128,
    rng: &mut ProbeRng,
) -> bool {
    if cand.params.len() != 2 || !compatible_algebraic_domains(msg_canon, key_canon) {
        return false;
    }
    let Some(zero_m) = key_value_from_index(msg_canon, 0) else {
        return false;
    };
    let Some(zero_k) = key_value_from_index(key_canon, 0) else {
        return false;
    };
    let Some(one_m) = key_value_from_index(msg_canon, 1) else {
        return false;
    };
    let Some(one_k) = key_value_from_index(key_canon, 1) else {
        return false;
    };
    let eq = proofoven_eval::stdlib::values_equal;
    let eval2 = |session: &mut EvalSession, m: &Value, k: &Value| -> Option<Value> {
        let args = make_ordered_args(2, msg_idx, Some(key_idx), m.clone(), Some(k.clone()))?;
        call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS).ok()
    };

    if total == 2 {
        return eval2(session, &zero_m, &zero_k).is_some_and(|v| eq(&v, &zero_k))
            && eval2(session, &zero_m, &one_k).is_some_and(|v| eq(&v, &zero_k))
            && eval2(session, &one_m, &zero_k).is_some_and(|v| eq(&v, &zero_k))
            && eval2(session, &one_m, &one_k).is_some_and(|v| eq(&v, &one_k));
    }
    if total < 4 {
        return false;
    }

    let pick_ge2 = |rng: &mut ProbeRng, avoid: &[u128]| -> u128 {
        let span = total - 2;
        for _ in 0..16 {
            let v = 2 + ((rng.next() as u128) % span);
            if !avoid.contains(&v) {
                return v;
            }
        }
        (2..total).find(|v| !avoid.contains(v)).unwrap_or(2)
    };
    let x_idx = pick_ge2(rng, &[]);
    let y_idx = pick_ge2(rng, &[x_idx]);
    let k1_idx = pick_ge2(rng, &[x_idx, y_idx]);
    let k2_idx = pick_ge2(rng, &[x_idx, y_idx, k1_idx]);
    let (Some(x), Some(y), Some(k1), Some(k2)) = (
        key_value_from_index(msg_canon, x_idx),
        key_value_from_index(msg_canon, y_idx),
        key_value_from_index(key_canon, k1_idx),
        key_value_from_index(key_canon, k2_idx),
    ) else {
        return false;
    };
    let (Some(x_as_k), Some(y_as_k), Some(k1_as_m), Some(k2_as_m)) = (
        key_value_from_index(key_canon, x_idx),
        key_value_from_index(key_canon, y_idx),
        key_value_from_index(msg_canon, k1_idx),
        key_value_from_index(msg_canon, k2_idx),
    ) else {
        return false;
    };

    // 1. Two-sided zero absorption.
    if !eval2(session, &x, &zero_k).is_some_and(|v| eq(&v, &zero_k))
        || !eval2(session, &y, &zero_k).is_some_and(|v| eq(&v, &zero_k))
        || !eval2(session, &zero_m, &k1).is_some_and(|v| eq(&v, &zero_k))
        || !eval2(session, &zero_m, &k2).is_some_and(|v| eq(&v, &zero_k))
    {
        return false;
    }

    // 2. Commutativity on two distinct pairs.
    let (Some(xk1), Some(k1x), Some(yk2), Some(k2y)) = (
        eval2(session, &x, &k1),
        eval2(session, &k1_as_m, &x_as_k),
        eval2(session, &y, &k2),
        eval2(session, &k2_as_m, &y_as_k),
    ) else {
        return false;
    };
    if !eq(&xk1, &k1x) || !eq(&yk2, &k2y) {
        return false;
    }
    let Some(yk1) = eval2(session, &y, &k1) else {
        return false;
    };
    let Some(xk2) = eval2(session, &x, &k2) else {
        return false;
    };

    // 3. Distributivity over XOR (GF(2^n) mul, bitwise `&`) or over addition (integer/mod `*`).
    let xor_dist = value_xor_elem(&x, &y).is_some_and(|xy| {
        let ok_k1 = eval2(session, &xy, &k1)
            .zip(value_xor_elem(&xk1, &yk1))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        let ok_k2 = eval2(session, &xy, &k2)
            .zip(value_xor_elem(&xk2, &yk2))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        ok_k1 && ok_k2
    });
    let add_dist = value_add_in_canon(&x, &y, msg_canon).is_some_and(|xy| {
        let ok_k1 = eval2(session, &xy, &k1)
            .zip(value_add_in_canon(&xk1, &yk1, msg_canon))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        let ok_k2 = eval2(session, &xy, &k2)
            .zip(value_add_in_canon(&xk2, &yk2, msg_canon))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        ok_k1 && ok_k2
    });
    if !xor_dist && !add_dist {
        return false;
    }

    // 4. Multiplicative identity `1` (for `gf_mul` / `*`) or idempotence (for `&`).
    let has_identity = eval2(session, &x, &one_k).is_some_and(|v| eq(&v, &x))
        && eval2(session, &y, &one_k).is_some_and(|v| eq(&v, &y))
        && eval2(session, &one_m, &k1).is_some_and(|v| eq(&v, &k1))
        && eval2(session, &one_m, &k2).is_some_and(|v| eq(&v, &k2));
    if has_identity {
        return true;
    }
    xor_dist
        && eval2(session, &x, &x_as_k).is_some_and(|v| eq(&v, &x))
        && eval2(session, &y, &y_as_k).is_some_and(|v| eq(&v, &y))
        && eval2(session, &k1_as_m, &k1).is_some_and(|v| eq(&v, &k1))
}

fn probe_bounded_bruteforce_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    existing_witnesses: &[AttackWitness],
    extra_diagnostics: &mut Vec<DiagnosticEnvelope>,
    lambda_bits: u64,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let max_keys = proofoven_ir::limits::BRUTE_FORCE_MAX_KEYS;
    let max_log2 = proofoven_ir::limits::BRUTE_FORCE_MAX_KEYS_LOG2;
    if cand.params.len() != 2 {
        return Ok(None);
    }
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
    let Some(key_idx) = key_idx_opt else {
        return Ok(None);
    };
    if is_bare_scalar_zmod_helper(cand, msg_idx, Some(key_idx)) {
        return Ok(None);
    }
    // Alpha-invariant: never gate standalone BRK-22 on `param_name_is_key` (`DEEP-AUX-09`).
    let Some(ks) = candidate_keyspace(cand, Some(key_idx)) else {
        return Ok(None);
    };
    let log2_str = fmt_log2(&ks);

    if ks.log2 > max_log2 as f64 + 1e-9 {
        // Too large to enumerate within the shared 2^24 bounded budget: warn if below λ.
        if ks.log2 < lambda_bits as f64 - 1e-9 {
            let key_label = ks
                .total_u128
                .map(|t| t.to_string())
                .unwrap_or_else(|| format!("2^{log2_str}"));
            let msg = format!(
                "Small keyspace for `{}`{}: measured log2|K| = {log2_str} < λ = {lambda_bits} (key type `{}`, |K| = {key_label}); keyspace exceeds the bounded exhaustive-search budget (2^{max_log2} keys) but is below the required security parameter.",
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
        return Ok(None);
    }

    // Avoid duplicate crossing if this candidate already produced a witness from another probe.
    if existing_witnesses.iter().any(|w| w.target_name == cand.name) {
        return Ok(None);
    }

    let Some(total) = ks.total_u128 else {
        return Ok(None);
    };
    if total == 0 || total > max_keys {
        return Ok(None);
    }
    let msg_canon = &cand.param_canons[msg_idx];
    let mut sample = || -> Option<Value> {
        sample_probe_value(msg_canon, rng.next(), None)
    };
    let Some(pt1) = sample() else {
        return Ok(None);
    };
    let mut pt2 = sample().unwrap_or_else(|| pt1.clone());
    let _pt3 = sample().unwrap_or_else(|| pt1.clone());
    if pt1 == pt2 {
        pt2 = sample_probe_value(msg_canon, rng.next() ^ 0xDEAD_BEEF, None)
            .unwrap_or_else(|| pt1.clone());
    }

    // Secret random key generated via evaluator keygen() when the scheme provides one.
    let mut oracle_key: Option<Value> = None;
    if let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        if let Ok(kv) = call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
            oracle_key = Some(kv);
        }
    }
    if oracle_key.is_none() {
        let idx = (rng.next() as u128) % total;
        if let Some(k) = key_value_from_index(&ks.canon, idx) {
            oracle_key = Some(k);
        }
    }
    let Some(oracle_key) = oracle_key else {
        return Ok(None);
    };

    let mut queries = 0u64;
    let Some(args1) = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt1.clone(),
        Some(oracle_key.clone()),
    ) else {
        return Ok(None);
    };
    queries += 1;
    let ct1 = call_fn_with_budget(session, &cand.dispatch_name, args1, CA_EVAL_MAX_STEPS)?;
    let Some(args2) = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt2.clone(),
        Some(oracle_key.clone()),
    ) else {
        return Ok(None);
    };
    queries += 1;
    let ct2 = call_fn_with_budget(session, &cand.dispatch_name, args2, CA_EVAL_MAX_STEPS)?;
    if ct1 == pt1 && ct2 == pt2 {
        return Ok(None);
    }

    // For standalone (non-scheme) 2-arg functions, skip genuine algebraic multiplication /
    // bitwise-AND operators (such as `gf_mul`, `*`, or `&`) characterized by two-sided zero
    // absorption, commutativity, and distributivity + identity/idempotence — never purely
    // because `k == 0` outputs `0`.
    if cand.scheme.is_none()
        && is_algebraic_mul_operator(session, cand, msg_idx, key_idx, msg_canon, &ks.canon, total, rng)
    {
        return Ok(None);
    }

    let ops_start = session.op_count;
    let wall_start = Instant::now();
    let mut found: Option<(u128, Value, u128)> = None;
    let mut tried = 0u128;
    let mut hit_budget = false;
    for idx in 0..total {
        if session.op_count.saturating_sub(ops_start) > BRK22_MAX_EVAL_OPS
            || wall_start.elapsed() > BRK22_WALL_CLOCK_CAP
        {
            hit_budget = true;
            break;
        }
        tried += 1;
        let Some(kv) = key_value_from_index(&ks.canon, idx) else {
            continue;
        };
        let Some(args) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt1.clone(),
            Some(kv.clone()),
        ) else {
            continue;
        };
        let out = match call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)
        {
            Ok(v) => v,
            Err(CallFailure::ShapeMismatch) => continue,
            Err(CallFailure::Inconclusive(r)) => {
                return Err(CallFailure::Inconclusive(format!(
                    "brute-force search on `{}` became inconclusive after {tried} key(s): {r}",
                    cand.name
                )));
            }
        };
        if !proofoven_eval::stdlib::values_equal(&out, &ct1) {
            continue;
        }
        let Some(args2) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt2.clone(),
            Some(kv.clone()),
        ) else {
            continue;
        };
        let out2 = match call_fn_with_budget(session, &cand.dispatch_name, args2, CA_EVAL_MAX_STEPS)
        {
            Ok(v) => v,
            Err(CallFailure::ShapeMismatch) => continue,
            Err(CallFailure::Inconclusive(r)) => {
                return Err(CallFailure::Inconclusive(format!(
                    "brute-force search on `{}` became inconclusive during verification: {r}",
                    cand.name
                )));
            }
        };
        if proofoven_eval::stdlib::values_equal(&out2, &ct2) {
            found = Some((idx, kv, tried));
            break;
        }
    }
    let Some((found_idx, found_key, tried)) = found else {
        if hit_budget {
            return Err(CallFailure::Inconclusive(format!(
                "exhaustive key search over {total} keys on `{}` hit the wall-clock/operation cap after {tried} key(s)",
                cand.name
            )));
        }
        return Ok(None);
    };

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
                if let Ok(alt_out) =
                    call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)
                    && proofoven_eval::stdlib::values_equal(&alt_out, &ct1)
                {
                    return Ok(None);
                }
            }
        }
    }

    // Fresh random-plaintext verification under the secret oracle key vs recovered key;
    // measure the success rate over several fresh inputs.
    let mut successes = 0usize;
    let trials = 4usize;
    let data_bytes = 0u64;
    for _ in 0..trials {
        let Some(pt_fresh) = sample_probe_value(msg_canon, rng.next(), None) else {
            break;
        };
        let Some(args_oracle) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt_fresh.clone(),
            Some(oracle_key.clone()),
        ) else {
            break;
        };
        let Some(args_cand) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt_fresh.clone(),
            Some(found_key.clone()),
        ) else {
            break;
        };
        queries += 1;
        let ct_oracle =
            match call_fn_with_budget(session, &cand.dispatch_name, args_oracle, CA_EVAL_MAX_STEPS) {
                Ok(v) => v,
                Err(CallFailure::ShapeMismatch) => break,
                Err(e) => return Err(e),
            };
        let ct_cand =
            match call_fn_with_budget(session, &cand.dispatch_name, args_cand, CA_EVAL_MAX_STEPS) {
                Ok(v) => v,
                Err(CallFailure::ShapeMismatch) => break,
                Err(e) => return Err(e),
            };
        if proofoven_eval::stdlib::values_equal(&ct_oracle, &ct_cand)
            && !proofoven_eval::stdlib::values_equal(&ct_oracle, &pt_fresh)
        {
            successes += 1;
        }
    }
    if successes != trials || trials == 0 {
        return Ok(None);
    }
    let adv = successes as f64 / trials as f64;
    let total_desc = if let Some(b) = ks.exact_pow2_bits {
        format!("2^{b} = {total}")
    } else {
        total.to_string()
    };
    let key_str = format_key_value(&found_key);
    let summary = format!(
        "Generic bounded brute-force key search on `{}`{} recovered key `{}` over measured keyspace |K| = {} (log2|K| = {log2_str}, derived from `{}`) in {} trial(s); fresh random re-verification succeeded {successes}/{trials} (measured advantage {adv:.2}).",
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
    Ok(Some(AttackWitness {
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
            "Generated fresh random (pt, ct) pairs under a random secret key".to_string(),
            format!(
                "Exhaustively tested keys 0..{} against both pairs -> unique recovered key `{key_str}` at trial {}",
                total, tried
            ),
            format!(
                "Re-executed {trials} fresh random plaintexts under recovered vs original key: {successes}/{trials} matched (measured advantage {adv:.2}) -> VERIFIED (`{}` -> {})",
                cand.name, cand.dispatch_name
            ),
        ],
        recovered_secret: Some(key_str),
        observed_advantage: Some(adv),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(queries),
        data_bytes: Some(data_bytes + 32),
        repair_recipe: repairs,
        diagnostic: diag,
    }))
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
) -> Result<Option<u128>, CallFailure> {
    let Some(msg_val) = scalar_value_for_canon(msg_canon, raw_msg) else {
        return Ok(None);
    };
    let Some(args) = make_ordered_args(
        cand.params.len(),
        msg_idx,
        key_idx,
        msg_val,
        key_val.cloned(),
    ) else {
        return Ok(None);
    };
    let out = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
    Ok(value_to_scalar_u128(&out))
}

fn fresh_scalar_model_rate<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
    key_val: Option<&Value>,
    msg_canon: &CanonType,
    rng: &mut ProbeRng,
    modulus: u128,
    model: F,
) -> Result<(usize, usize, u64, u64), CallFailure>
where
    F: Fn(u128, u128) -> bool,
{
    let trials = 4usize;
    let mut successes = 0usize;
    let mut queries = 0u64;
    let mut bytes = 0u64;
    for _ in 0..trials {
        let raw = (rng.next() as u128) % modulus;
        queries += 1;
        bytes += 8;
        let Some(c) = scalar_call(
            session,
            cand,
            msg_idx,
            key_idx,
            key_val,
            msg_canon,
            raw,
        )? else {
            break;
        };
        if c != raw % modulus && model(raw % modulus, c) {
            successes += 1;
        }
    }
    Ok((successes, trials, queries, bytes))
}

#[allow(clippy::too_many_arguments)]
fn probe_linear_scalar(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let msg_canon = &cand.param_canons[msg_idx];
    if cand
        .ret_canon
        .as_ref()
        .is_some_and(|r| !matches!(r, CanonType::Any) && scalar_spec(r).is_none())
    {
        return Ok(None);
    }
    let Some(spec) = scalar_spec(msg_canon) else {
        return Ok(None);
    };
    let Some(modulus) = spec.modulus else {
        return Ok(None);
    };
    if modulus < 8 {
        return Ok(None);
    }
    // Randomized probe plaintexts (width-aware so GF arithmetic cannot masquerade).
    let mask = |v: u128| match spec.xor_width {
        Some(w) => masked_width(v, w),
        None => v % modulus,
    };
    let p1 = mask(rng.next() as u128) % modulus;
    let p2 = (p1 + 1) % modulus;
    let mut p3 = (rng.next() as u128) % modulus;
    if p3 == p1 || p3 == p2 {
        p3 = (p2 + 1) % modulus;
    }
    let mut p4 = (rng.next() as u128) % modulus;
    if [p1, p2, p3].contains(&p4) {
        p4 = (p3 + 1) % modulus;
    }
    let pts = [p1, p2, p3, p4];
    if pts.iter().collect::<BTreeSet<_>>().len() < 4 {
        return Ok(None);
    }

    // Alpha-invariant: never gate standalone BRK-23 on `param_name_is_key` (`DEEP-AUX-09`).
    if cand.scheme.is_none()
        && key_idx.is_none()
        && matches!(msg_canon, CanonType::Int | CanonType::Nat)
    {
        return Ok(None);
    }
    let key_canon = key_idx.map(|k| &cand.param_canons[k]);
    let mut oracle_key_val: Option<Value> = None;
    if key_idx.is_some() {
        if let Some(sc) = &cand.scheme
            && let Some(kd) = &sc.keygen_dispatch
            && session.has_callable(kd)
        {
            oracle_key_val = match call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
                Ok(v) => Some(v),
                Err(CallFailure::ShapeMismatch) => None,
                Err(e) => return Err(e),
            };
        }
        if oracle_key_val.is_none() {
            let Some(ks) = key_canon else {
                return Ok(None);
            };
            let Some(kspec) = scalar_spec(ks) else {
                return Ok(None);
            };
            let Some(km) = kspec.modulus else {
                return Ok(None);
            };
            let raw_k = (rng.next() as u128) % km;
            oracle_key_val = scalar_value_for_canon(ks, raw_k);
        }
    }

    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    let mut call_oracle = |pt: u128| -> Result<Option<u128>, CallFailure> {
        queries += 1;
        data_bytes += 8;
        scalar_call(
            session,
            cand,
            msg_idx,
            key_idx,
            oracle_key_val.as_ref(),
            msg_canon,
            pt,
        )
    };
    let Some(c1) = call_oracle(pts[0])? else {
        return Ok(None);
    };
    let Some(c2) = call_oracle(pts[1])? else {
        return Ok(None);
    };
    let Some(c3) = call_oracle(pts[2])? else {
        return Ok(None);
    };
    let Some(c4) = call_oracle(pts[3])? else {
        return Ok(None);
    };

    // Model 1: additive shift c = p + k (mod M).
    let k_add = (c1 + modulus - (pts[0] % modulus)) % modulus;
    if k_add != 0
        && (pts[1] + k_add) % modulus == c2
        && (pts[2] + k_add) % modulus == c3
        && (pts[3] + k_add) % modulus == c4
        && c4 != pts[3]
    {
        let recovered_val = key_canon.and_then(|kc| scalar_value_for_canon(kc, k_add));
        let (hits, trials, fq, fb) = fresh_scalar_model_rate(
            session,
            cand,
            msg_idx,
            key_idx,
            recovered_val.as_ref().or(oracle_key_val.as_ref()),
            msg_canon,
            rng,
            modulus,
            |p, c| (p + k_add) % modulus == c,
        )?;
        if hits == trials {
            let mut trace = vec![
                format!("Solve additive key model k = (ct - pt) mod {modulus} from randomized known-plaintext pair -> k={k_add}"),
                format!("Check model on randomized pairs (pt={},{} -> ct={},{}) -> exact match", pts[1], pts[2], c2, c3),
                format!("Re-executed {trials} fresh random plaintexts: additive model held {hits}/{trials} -> VERIFIED"),
            ];
            if recovered_val.is_some() {
                trace.push("Recovered key value also reproduces ciphertext via encrypt(pt, k_hat)".to_string());
            }
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Linear additive-shift cipher `{}`{} broken by known-plaintext key recovery: solved k = ct - pt = {} (mod {}) from randomized pairs; re-verified on fresh random inputs ({hits}/{trials}).",
                    cand.name, cand.scheme_note(), k_add, modulus
                ),
                format!("key={k_add}"),
                trace,
                "Replace linear key mixing (`ct = pt + k mod M`) with a PRP such as `AES128` or an AEAD.",
                Some(hits as f64 / trials as f64),
                Some(queries + fq),
                Some(data_bytes + fb),
            )));
        }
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
            let recovered_val = key_canon.and_then(|kc| scalar_value_for_canon(kc, k_xor));
            let (hits, trials, fq, fb) = fresh_scalar_model_rate(
                session,
                cand,
                msg_idx,
                key_idx,
                recovered_val.as_ref().or(oracle_key_val.as_ref()),
                msg_canon,
                rng,
                modulus,
                |pt, c| (p(pt) ^ k_xor) == p(c),
            )?;
            if hits == trials {
                let key_label = format!("0x{k_xor:x}");
                let mut trace = vec![
                    format!("Solve XOR key model k = ct xor pt ({w}-bit) from randomized pair -> k={key_label}"),
                    format!("Check model on randomized pairs (pt={},{} -> ct={},{}) -> exact match", pts[1], pts[2], c2, c3),
                    format!("Re-executed {trials} fresh random plaintexts: XOR model held {hits}/{trials} -> VERIFIED"),
                ];
                if recovered_val.is_some() {
                    trace.push("Recovered key value reproduces ciphertext via encrypt(pt, k_hat)".to_string());
                }
                return Ok(Some(build_linear_witness(
                    cand,
                    "BRK-23",
                    format!(
                        "Linear XOR-key cipher `{}`{} broken by known-plaintext key recovery: solved k = ct xor pt = {} ({w}-bit) from randomized pairs; re-verified on fresh random inputs ({hits}/{trials}).",
                        cand.name, cand.scheme_note(), key_label
                    ),
                    format!("key={key_label}"),
                    trace,
                    "Replace fixed-key XOR with a PRP/stream cipher with unique nonces (e.g. `AES128` or `ChaCha20`).",
                    Some(hits as f64 / trials as f64),
                    Some(queries + fq),
                    Some(data_bytes + fb),
                )));
            }
        }
    }

    // Model 3: affine map c = a*p + b (mod M); p2 = p1 + 1, so a = c2 - c1 mod M.
    // A constant map (a == 0) is degenerate and not an invertible affine cipher
    // (e.g. modular reduction helpers like `mod_q(x, q)` return `x` whenever `q > x`).
    let a = (c2 + modulus - c1) % modulus;
    let b = (c1 + modulus - mod_mul_u128(a, pts[0], modulus).unwrap_or(0)) % modulus;
    if a != 0
        && a != 1
        && mod_mul_u128(a, pts[1], modulus).map(|v| (v + b) % modulus) == Some(c2)
        && mod_mul_u128(a, pts[2], modulus).map(|v| (v + b) % modulus) == Some(c3)
        && mod_mul_u128(a, pts[3], modulus).map(|v| (v + b) % modulus) == Some(c4)
        && c4 != pts[3]
    {
        let (hits, trials, fq, fb) = fresh_scalar_model_rate(
            session,
            cand,
            msg_idx,
            key_idx,
            oracle_key_val.as_ref(),
            msg_canon,
            rng,
            modulus,
            |p, c| mod_mul_u128(a, p, modulus).map(|v| (v + b) % modulus) == Some(c),
        )?;
        if hits == trials {
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Affine cipher `{}`{} broken by known-plaintext model recovery: solved ct = {a}*pt + {b} (mod {modulus}); re-verified on fresh random inputs ({hits}/{trials}).",
                    cand.name, cand.scheme_note()
                ),
                format!("a={a}, b={b}"),
                vec![
                    format!("Solve affine model a = (c2-c1)/(p2-p1), b = c1 - a*p1 (mod {modulus}) -> a={a}, b={b}"),
                    format!("Check model on third randomized pair pt={} -> ct={} == a*pt+b mod {modulus}", pts[2], c3),
                    format!("Re-executed {trials} fresh random plaintexts: affine model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace affine key mixing (`ct = a*pt + b`) with a PRP such as `AES128` or an AEAD.",
                Some(hits as f64 / trials as f64),
                Some(queries + fq),
                Some(data_bytes + fb),
            )));
        }
    }

    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn build_linear_witness(
    cand: &CandidateFn<'_>,
    attack_id: &str,
    summary: String,
    secret: String,
    trace_steps: Vec<String>,
    repair: &str,
    observed_advantage: Option<f64>,
    queries: Option<u64>,
    data_bytes: Option<u64>,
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
        observed_advantage,
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries,
        data_bytes,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

fn probe_linear_vector_1arg(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    if cand.params.len() != 1 {
        return Ok(None);
    }
    let msg_canon = &cand.param_canons[msg_idx];
    let is_z26_list = matches!(
        msg_canon,
        CanonType::Array(elem, _) if matches!(elem.as_ref(), CanonType::ZMod(ModSpec::Const(26)))
    );
    if is_z26_list {
        // Chosen-plaintext alphabet query is structurally required for an affine table.
        let alphabet: Vec<Value> = (0..26).map(|i| Value::Int(i)).collect();
        let out = match call_fn_with_budget(
            session,
            &cand.dispatch_name,
            vec![Value::List(alphabet)],
            CA_EVAL_MAX_STEPS,
        ) {
            Ok(v) => v,
            Err(CallFailure::ShapeMismatch) => return Ok(None),
            Err(e) => return Err(e),
        };
        let Some(c) = value_to_z26_vec(&out) else {
            return Ok(None);
        };
        if c.len() != 26 {
            return Ok(None);
        }
        let a = (c[1] + 26 - c[0]) % 26;
        let b = c[0] % 26;
        if a == 1 || ((a as u16 * 0 + b as u16) % 26 != c[0] as u16) {
            return Ok(None); // additive shift handled by BRK-19
        }
        // Widen to u16 to avoid u8 overflow for affine multipliers a >= 11 (`R4-CA-09`).
        if !(0..26).all(|i| (((a as u16) * (i as u16) + (b as u16)) % 26) as u8 == c[i as usize]) {
            return Ok(None);
        }
        let trials = 4usize;
        let mut successes = 0usize;
        let mut queries = 1u64;
        let mut data_bytes = 26u64;
        for _ in 0..trials {
            let len = 8 + rng.range_usize(7);
            let fresh = rng.z26_vec(len);
            let fresh_val = z26_list_val(&fresh);
            queries += 1;
            data_bytes += len as u64;
            let ct_fresh = match call_fn_with_budget(
                session,
                &cand.dispatch_name,
                vec![fresh_val],
                CA_EVAL_MAX_STEPS,
            ) {
                Ok(v) => v,
                Err(CallFailure::ShapeMismatch) => break,
                Err(e) => return Err(e),
            };
            let Some(ct_fresh) = value_to_z26_vec(&ct_fresh) else {
                break;
            };
            if ct_fresh.len() == fresh.len()
                && fresh
                    .iter()
                    .zip(ct_fresh.iter())
                    .all(|(&p, &cc)| (((a as u16) * (p as u16) + (b as u16)) % 26) as u8 == cc)
                && ct_fresh != fresh
            {
                successes += 1;
            }
        }
        if successes != trials {
            return Ok(None);
        }
        let adv = successes as f64 / trials as f64;
        return Ok(Some(build_linear_witness(
            cand,
            "BRK-23",
            format!(
                "Affine cipher `{}`{} broken by chosen/known-plaintext recovery: recovered ct = {a}*pt + {b} (mod 26) from alphabet probe; re-verified on {successes}/{trials} random fresh plaintexts (measured advantage {adv:.2}).",
                cand.name, cand.scheme_note()
            ),
            format!("a={a}, b={b}"),
            vec![
                "Query encrypt on alphabet Z_26[0..26] -> solve a = c[1]-c[0], b = c[0] mod 26".to_string(),
                format!("Model ct = {a}*pt + {b} (mod 26) matches all 26 alphabet symbols"),
                format!("Re-executed {trials} random fresh plaintexts: model matched {successes}/{trials} -> VERIFIED"),
            ],
            "Replace affine/linear symbol mixing with a PRP/AEAD cipher.",
            Some(adv),
            Some(queries),
            Some(data_bytes),
        )));
    }

    let is_byte_seq = match msg_canon {
        CanonType::Bytes => true,
        CanonType::Array(elem, _) => {
            matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
        }
        _ => false,
    };
    if !is_byte_seq {
        return Ok(None);
    }
    let len = match msg_canon {
        CanonType::Array(_, Some(n)) if *n >= 2 => *n as usize,
        _ => 16,
    };
    let call = |sess: &mut EvalSession, bs: &[u8]| -> Result<Option<Vec<u8>>, CallFailure> {
        match call_fn_with_budget(
            sess,
            &cand.dispatch_name,
            vec![Value::Bytes(bs.to_vec())],
            CA_EVAL_MAX_STEPS,
        ) {
            Ok(out) => Ok(value_to_byte_vec(&out)),
            Err(CallFailure::ShapeMismatch) => Ok(None),
            Err(e) => Err(e),
        }
    };

    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    let pt1 = rng.bytes(len);
    let pt2 = rng.bytes(len);
    let pt3 = rng.bytes(len);
    queries += 3;
    data_bytes += (len * 3) as u64;
    let Some(ct1) = call(session, &pt1)? else {
        return Ok(None);
    };
    let Some(ct2) = call(session, &pt2)? else {
        return Ok(None);
    };
    let Some(ct3) = call(session, &pt3)? else {
        return Ok(None);
    };
    if ct1.len() != len || ct2.len() != len || ct3.len() != len {
        return Ok(None);
    }

    let measure = |model: &dyn Fn(&[u8], &[u8]) -> bool,
                   session: &mut EvalSession,
                   rng: &mut ProbeRng,
                   queries: &mut u64,
                   data_bytes: &mut u64|
     -> Result<(usize, usize), CallFailure> {
        let trials = 4usize;
        let mut hits = 0usize;
        for _ in 0..trials {
            let pt = rng.bytes(len);
            *queries += 1;
            *data_bytes += len as u64;
            let Some(ct) = call(session, &pt)? else {
                break;
            };
            if ct.len() == len && ct != pt && model(&pt, &ct) {
                hits += 1;
            }
        }
        Ok((hits, trials))
    };

    // Constant-byte XOR keystream.
    let kx = ct1[0] ^ pt1[0];
    if kx != 0
        && pt1.iter().zip(&ct1).all(|(&p, &c)| (p ^ kx) == c)
        && pt2.iter().zip(&ct2).all(|(&p, &c)| (p ^ kx) == c)
        && pt3.iter().zip(&ct3).all(|(&p, &c)| (p ^ kx) == c)
        && ct3 != pt3
    {
        let model = |p: &[u8], c: &[u8]| p.iter().zip(c).all(|(&a, &b)| (a ^ kx) == b);
        let (hits, trials) = measure(&model, session, rng, &mut queries, &mut data_bytes)?;
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Fixed-key byte-XOR cipher `{}`{} broken by known-plaintext key recovery: recovered repeating key byte 0x{kx:02x}; re-verified on random fresh plaintexts ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name, cand.scheme_note()
                ),
                format!("key=0x{kx:02x}"),
                vec![
                    format!("Solve constant key byte k = ct[0] xor pt[0] = 0x{kx:02x} from a random known plaintext"),
                    "Check k across all positions and random control plaintexts -> exact match".to_string(),
                    format!("Re-executed {trials} random fresh plaintexts: XOR model held {hits}/{trials} -> VERIFIED"),
                ],
                "Do not reuse a fixed XOR key across blocks/messages; use a PRP/AEAD with unique nonces.",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }

    // Constant-byte additive shift mod 256.
    let ka = ct1[0].wrapping_sub(pt1[0]);
    if ka != 0
        && pt1.iter().zip(&ct1).all(|(&p, &c)| p.wrapping_add(ka) == c)
        && pt2.iter().zip(&ct2).all(|(&p, &c)| p.wrapping_add(ka) == c)
        && pt3.iter().zip(&ct3).all(|(&p, &c)| p.wrapping_add(ka) == c)
        && ct3 != pt3
    {
        let model = |p: &[u8], c: &[u8]| p.iter().zip(c).all(|(&a, &b)| a.wrapping_add(ka) == b);
        let (hits, trials) = measure(&model, session, rng, &mut queries, &mut data_bytes)?;
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Fixed-key byte additive-shift cipher `{}`{} broken by known-plaintext key recovery: recovered byte key {ka} (mod 256); re-verified on random fresh plaintexts ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name, cand.scheme_note()
                ),
                format!("key={ka}"),
                vec![
                    format!("Solve constant shift k = ct[0]-pt[0] mod 256 = {ka} from a random known plaintext"),
                    "Check k across all positions and random control plaintexts -> exact match".to_string(),
                    format!("Re-executed {trials} random fresh plaintexts: additive model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace bytewise additive key mixing with a PRP/AEAD cipher.",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }
    Ok(None)
}

fn probe_identity_cipher_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let Some(sc) = &cand.scheme else {
        return Ok(None);
    };
    if !matches!(sc.kind, Some(SchemeKind::SymEnc | SchemeKind::BlockCipher))
        || cand.method_role() != Some("encrypt")
    {
        return Ok(None);
    }
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
    let msg_canon = &cand.param_canons[msg_idx];
    let trials = if matches!(msg_canon, CanonType::Bool | CanonType::Bits(Some(1..=3))) {
        8usize
    } else {
        4usize
    };
    let mut keys: Vec<Option<Value>> = Vec::with_capacity(2);
    if let Some(ki) = key_idx_opt {
        let kcanon = &cand.param_canons[ki];
        let mut k1 = None;
        if let Some(kd) = &sc.keygen_dispatch
            && session.has_callable(kd)
        {
            k1 = match call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
                Ok(v) => Some(v),
                Err(CallFailure::ShapeMismatch) => None,
                Err(e) => return Err(e),
            };
        }
        if k1.is_none() {
            k1 = sample_probe_value(kcanon, rng.next(), None);
        }
        let Some(k1) = k1 else {
            return Ok(None);
        };
        let k2 = sample_probe_value(kcanon, rng.next() ^ 0xA5A5_5A5A_1234_5678, None)
            .unwrap_or_else(|| k1.clone());
        keys.push(Some(k1));
        keys.push(Some(k2));
    } else {
        keys.push(None);
    }

    let mut distinct_seen = BTreeSet::new();
    let mut hits = 0usize;
    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    for t in 0..trials {
        let key_val = keys[t % keys.len()].clone();
        let Some(msg_val) = sample_probe_value(msg_canon, rng.next(), None) else {
            return Ok(None);
        };
        distinct_seen.insert(format_key_value(&msg_val));
        let mut args = Vec::with_capacity(cand.params.len());
        for idx in 0..cand.params.len() {
            if idx == msg_idx {
                args.push(msg_val.clone());
            } else if Some(idx) == key_idx_opt {
                let Some(kv) = key_val.clone() else {
                    return Ok(None);
                };
                args.push(kv);
            } else {
                let Some(extra) = sample_probe_value(&cand.param_canons[idx], rng.next(), None)
                else {
                    return Ok(None);
                };
                args.push(extra);
            }
        }
        queries += 1;
        data_bytes += value_message_bytes(&msg_val);
        let ct = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
        if ct != msg_val {
            return Ok(None);
        }
        hits += 1;
    }
    if hits != trials || distinct_seen.len() < 2 {
        return Ok(None);
    }
    let adv = hits as f64 / trials as f64;
    let summary = format!(
        "Identity/cleartext cipher `{}`{}: `encrypt` returned the plaintext verbatim (`ct == pt`) on {hits}/{trials} fresh random trials (measured advantage {adv:.2}).",
        cand.name,
        cand.scheme_note()
    );
    let repairs = vec![
        "Replace identity/passthrough encryption with an IND-CPA / AEAD scheme (e.g. AES-256-GCM or ChaCha20-Poly1305) with a random key and unique nonce.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-23",
        &repairs,
    );
    Ok(Some(AttackWitness {
        attack_id: "BRK-23".to_string(),
        attack_class: "MessageRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Query `{}` on {queries} fresh random plaintexts across distinct keys/nonces", cand.name),
            format!("Every output equaled its input plaintext verbatim (`ct == pt`, {hits}/{trials}) -> VERIFIED"),
        ],
        recovered_secret: None,
        observed_advantage: Some(adv),
        claimed_bound: None,
        goal: Some(AttackGoal::MessageRecovery),
        access_model: Some(AccessModel::CiphertextOnly),
        queries: Some(1),
        data_bytes: Some(data_bytes.max(1)),
        repair_recipe: repairs,
        diagnostic: diag,
    }))
}

fn value_to_big_bits(v: &Value, canon: &CanonType) -> Option<(num_bigint::BigUint, usize)> {
    use num_bigint::BigUint;
    let width_bits = match canon {
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w > 64 && *w <= 512 => *w as usize,
        CanonType::Array(elem, Some(len))
            if matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
                && *len >= 2
                && *len <= 64 =>
        {
            (*len as usize) * 8
        }
        CanonType::Bytes => match v {
            Value::Bytes(bs) if bs.len() >= 2 && bs.len() <= 64 => bs.len() * 8,
            _ => return None,
        },
        _ => return None,
    };
    let n = match v {
        Value::Bytes(bs) => BigUint::from_bytes_be(bs),
        Value::BigInt(bi) => bi.to_biguint()?,
        Value::Int(i) if *i >= 0 => BigUint::from(*i as u128),
        Value::List(xs) => {
            let mut bs = Vec::with_capacity(xs.len());
            for x in xs {
                match x {
                    Value::Byte(b) => bs.push(*b),
                    Value::Int(i) if (0..=255).contains(i) => bs.push(*i as u8),
                    _ => return None,
                }
            }
            BigUint::from_bytes_be(&bs)
        }
        _ => return None,
    };
    Some((n, width_bits))
}

fn probe_big_xor_add_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: usize,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    use num_bigint::BigUint;
    use num_traits::Zero;

    let msg_canon = &cand.param_canons[msg_idx];
    let key_canon = &cand.param_canons[key_idx];
    let supported = |c: &CanonType| {
        matches!(c, CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w > 64 && *w <= 512)
            || matches!(c, CanonType::Bytes)
            || matches!(
                c,
                CanonType::Array(elem, Some(len))
                    if matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
                        && *len >= 2
                        && *len <= 64
            )
    };
    if !supported(msg_canon) || !supported(key_canon) {
        return Ok(None);
    }

    let mut oracle_key_val: Option<Value> = None;
    if let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        oracle_key_val = match call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
            Ok(v) => Some(v),
            Err(CallFailure::ShapeMismatch) => None,
            Err(e) => return Err(e),
        };
    }
    if oracle_key_val.is_none() {
        oracle_key_val = sample_probe_value(key_canon, rng.next(), None);
    }
    let Some(oracle_key_val) = oracle_key_val else {
        return Ok(None);
    };

    let mut pairs = Vec::with_capacity(4);
    let mut width_bits: Option<usize> = None;
    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    for _ in 0..4 {
        let Some(pt_val) = sample_probe_value(msg_canon, rng.next(), None) else {
            return Ok(None);
        };
        let Some((pt_num, wb)) = value_to_big_bits(&pt_val, msg_canon) else {
            return Ok(None);
        };
        if let Some(prev) = width_bits {
            if prev != wb {
                return Ok(None);
            }
        } else {
            width_bits = Some(wb);
        }
        let Some(args) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt_val.clone(),
            Some(oracle_key_val.clone()),
        ) else {
            return Ok(None);
        };
        queries += 1;
        data_bytes += value_message_bytes(&pt_val);
        let ct_val = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
        let Some((ct_num, _)) = value_to_big_bits(&ct_val, msg_canon) else {
            return Ok(None);
        };
        pairs.push((pt_num, ct_num));
    }
    let Some(w) = width_bits else {
        return Ok(None);
    };
    let modulus = BigUint::from(1u8) << w;

    // Model 1: wide fixed-key XOR `c = p xor k` (`DEEP-AUX-05`, e.g. `Bits(128)`).
    let k_xor = &pairs[0].0 ^ &pairs[0].1;
    if !k_xor.is_zero() && pairs.iter().all(|(p, c)| (p ^ &k_xor) == *c) {
        let trials = 4usize;
        let mut hits = 0usize;
        for _ in 0..trials {
            let Some(pt_val) = sample_probe_value(msg_canon, rng.next(), None) else {
                break;
            };
            let Some((pt_num, wb)) = value_to_big_bits(&pt_val, msg_canon) else {
                break;
            };
            if wb != w {
                break;
            }
            let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                Some(key_idx),
                pt_val.clone(),
                Some(oracle_key_val.clone()),
            ) else {
                break;
            };
            queries += 1;
            data_bytes += value_message_bytes(&pt_val);
            let ct_val = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
            let Some((ct_num, _)) = value_to_big_bits(&ct_val, msg_canon) else {
                break;
            };
            if ct_num != pt_num && (&pt_num ^ &k_xor) == ct_num {
                hits += 1;
            }
        }
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            let key_label = format!("0x{}", k_xor.to_str_radix(16));
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Linear XOR-key cipher `{}`{} broken by known-plaintext key recovery: solved k = ct xor pt = {key_label} ({w}-bit) from randomized pairs; re-verified on fresh random inputs ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name,
                    cand.scheme_note()
                ),
                format!("key={key_label}"),
                vec![
                    format!("Solve {w}-bit XOR key k = ct xor pt = {key_label} from random known-plaintext pair"),
                    format!("Re-executed {trials} fresh random plaintexts: XOR model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace fixed-key XOR with an AEAD cipher with unique nonces (e.g. AES-256-GCM or ChaCha20-Poly1305).",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }

    // Model 2: wide fixed-key modular addition `c = (p + k) mod 2^w`.
    let k_add = (&pairs[0].1 + &modulus - (&pairs[0].0 % &modulus)) % &modulus;
    if !k_add.is_zero() && pairs.iter().all(|(p, c)| (p + &k_add) % &modulus == *c) {
        let trials = 4usize;
        let mut hits = 0usize;
        for _ in 0..trials {
            let Some(pt_val) = sample_probe_value(msg_canon, rng.next(), None) else {
                break;
            };
            let Some((pt_num, wb)) = value_to_big_bits(&pt_val, msg_canon) else {
                break;
            };
            if wb != w {
                break;
            }
            let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                Some(key_idx),
                pt_val.clone(),
                Some(oracle_key_val.clone()),
            ) else {
                break;
            };
            queries += 1;
            data_bytes += value_message_bytes(&pt_val);
            let ct_val = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
            let Some((ct_num, _)) = value_to_big_bits(&ct_val, msg_canon) else {
                break;
            };
            if ct_num != pt_num && (&pt_num + &k_add) % &modulus == ct_num {
                hits += 1;
            }
        }
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            let key_label = format!("0x{}", k_add.to_str_radix(16));
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Linear additive-shift cipher `{}`{} broken by known-plaintext key recovery: solved k = ct - pt = {key_label} (mod 2^{w}); re-verified on fresh random inputs ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name,
                    cand.scheme_note()
                ),
                format!("key={key_label}"),
                vec![
                    format!("Solve {w}-bit additive key k = (ct - pt) mod 2^{w} = {key_label} from random known-plaintext pair"),
                    format!("Re-executed {trials} fresh random plaintexts: additive model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace linear additive key mixing with an AEAD cipher with unique nonces.",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }

    Ok(None)
}

fn probe_structural_linear_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
    if cand.params.len() > 2 {
        return Ok(None);
    }
    if cand.params.len() == 1 {
        if let Some(w) = probe_linear_vector_1arg(session, cand, msg_idx, rng)? {
            return Ok(Some(w));
        }
    }
    let msg_canon = &cand.param_canons[msg_idx];
    if let Some(ki) = key_idx_opt {
        if cand.params.len() == 2 && !is_bare_scalar_zmod_helper(cand, msg_idx, Some(ki)) {
            let slots: Vec<(usize, usize)> = if cand.scheme.is_none() {
                vec![(msg_idx, ki), (ki, msg_idx)]
            } else {
                vec![(msg_idx, ki)]
            };
            for (mi, kk) in slots {
                if scalar_spec(&cand.param_canons[mi]).is_some()
                    && scalar_spec(&cand.param_canons[kk]).is_some()
                {
                    if let Some(w) = probe_linear_scalar(session, cand, mi, Some(kk), rng)? {
                        return Ok(Some(w));
                    }
                }
                if let Some(w) = probe_big_xor_add_eval(session, cand, mi, kk, rng)? {
                    return Ok(Some(w));
                }
            }
        }
    } else if cand.params.len() == 1 && scalar_spec(msg_canon).is_some() {
        if let Some(w) = probe_linear_scalar(session, cand, msg_idx, None, rng)? {
            return Ok(Some(w));
        }
    }
    Ok(None)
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
        SubstMode::AsciiBytes => Value::Bytes(indices.iter().map(|&x| b'A' + x).collect()),
    }
}

fn value_to_any_z26_vec(v: &Value) -> Option<Vec<u8>> {
    value_to_z26_vec(v).or_else(|| value_to_ascii_z26_vec(v))
}

fn subst_key_value(key_canon: &CanonType, mode: SubstMode, perm: &[u8]) -> Option<Value> {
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
                    Some(Value::Bytes(perm.to_vec()))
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
    // Widen to u16 to prevent u8 overflow for affine multipliers a >= 11 (`R4-CA-09`).
    for a in 0u16..26 {
        for b in 0u16..26 {
            if (0..26).all(|i| ((a * (i as u16) + b) % 26) as u8 == t[i]) {
                return true;
            }
        }
    }
    false
}

fn probe_substitution_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    if cand.params.len() == 0
        || cand.params.len() > 2
        || cand.ret_canon.as_ref().is_some_and(is_declared_scalar)
    {
        return Ok(None);
    }
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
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
        _ => return Ok(None),
    };

    // Obtain a secret key via scheme keygen() if available (random per run/seed).
    let mut keygen_val: Option<Value> = None;
    if key_idx_opt.is_some()
        && let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        keygen_val = match call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
            Ok(v) => Some(v),
            Err(CallFailure::ShapeMismatch) => None,
            Err(e) => return Err(e),
        };
    }
    let key_canon = key_idx_opt.map(|k| &cand.param_canons[k]);

    for mode in modes {
        let random_perm = rng.permutation26();
        let key_val: Option<Value> = if key_idx_opt.is_some() {
            if let Some(kv) = &keygen_val {
                Some(kv.clone())
            } else {
                let Some(kc) = key_canon else {
                    continue;
                };
                let Some(v) = subst_key_value(kc, mode, &random_perm) else {
                    continue;
                };
                Some(v)
            }
        } else {
            None
        };
        let call = |sess: &mut EvalSession, idxs: &[u8]| -> Result<Option<Vec<u8>>, CallFailure> {
            let msgv = subst_message_value(mode, idxs);
            let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                key_idx_opt,
                msgv,
                key_val.clone(),
            ) else {
                return Ok(None);
            };
            match call_fn_with_budget(sess, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS) {
                Ok(v) => Ok(value_to_any_z26_vec(&v)),
                Err(CallFailure::ShapeMismatch) => Ok(None),
                Err(e) => Err(e),
            }
        };

        // 1. Chosen-plaintext alphabet query recovers the candidate substitution table.
        let alphabet: Vec<u8> = (0..26).collect();
        let mut queries = 1u64;
        let mut data_bytes = 26u64;
        let Some(ct_alpha) = call(session, &alphabet)? else {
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
            continue;
        }
        if (0..26).all(|i| table[i] == i as u8) {
            continue;
        }
        if is_affine_substitution_table(&table) {
            continue;
        }

        // 2. Position-independence checks with randomized rotated/repeated queries.
        let shift = (rng.range(25) + 1) as u8;
        let rotated: Vec<u8> = (0..26)
            .map(|i| ((i as u8 + shift) % 26) as u8)
            .collect();
        queries += 1;
        data_bytes += 26;
        let Some(ct_rot) = call(session, &rotated)? else {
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
        let repeated_len = 26 + rng.range_usize(26);
        let repeated: Vec<u8> = (0..repeated_len).map(|i| (i % 26) as u8).collect();
        queries += 1;
        data_bytes += repeated_len as u64;
        let Some(ct_rep) = call(session, &repeated)? else {
            continue;
        };
        if ct_rep.len() != repeated_len
            || !repeated
                .iter()
                .enumerate()
                .all(|(i, &p)| table[p as usize] == ct_rep[i])
        {
            continue;
        }

        // 3. Fresh random-plaintext verification with recovered table and its inverse.
        let trials = 4usize;
        let mut successes = 0usize;
        let mut inv = [0u8; 26];
        for (i, &c) in table.iter().enumerate() {
            inv[c as usize] = i as u8;
        }
        for _ in 0..trials {
            let fresh_len = 8 + rng.range_usize(9);
            let fresh = rng.z26_vec(fresh_len);
            queries += 1;
            data_bytes += fresh_len as u64;
            let Some(ct_fresh) = call(session, &fresh)? else {
                break;
            };
            if ct_fresh.len() != fresh.len() || ct_fresh == fresh {
                continue;
            }
            let predicted: Vec<u8> = fresh.iter().map(|&p| table[p as usize]).collect();
            if predicted != ct_fresh {
                continue;
            }
            let decrypted: Vec<u8> = ct_fresh.iter().map(|&c| inv[c as usize]).collect();
            if decrypted == fresh {
                successes += 1;
            }
        }
        if successes != trials {
            continue;
        }

        let adv = successes as f64 / trials as f64;
        let table_str: String = table
            .iter()
            .map(|&x| (b'A' + x) as char)
            .collect();
        let summary = format!(
            "Monoalphabetic substitution cipher `{}`{} broken via chosen-plaintext table recovery: encrypting the alphabet recovered the 26-symbol permutation table `{table_str}` (26! ~= 2^88 keyspace); re-verified on {successes}/{trials} random fresh plaintexts (measured advantage {adv:.2}).",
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
        return Ok(Some(AttackWitness {
            attack_id: "BRK-24".to_string(),
            attack_class: "KeyRecovery".to_string(),
            target_name: cand.name.to_string(),
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!(
                    "Encrypt alphabet A..Z via proofoven-eval ({mode_label}) -> recovered permutation table `{table_str}`"
                ),
                "Confirm position-independence on randomized rotated and repeated alphabet queries"
                    .to_string(),
                format!(
                    "Re-executed {trials} random fresh plaintexts: table prediction and inverse table held {successes}/{trials} -> VERIFIED"
                ),
            ],
            recovered_secret: Some(format!("substitution_table={table_str}")),
            observed_advantage: Some(adv),
            claimed_bound: None,
            goal: Some(AttackGoal::KeyRecovery),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(queries),
            data_bytes: Some(data_bytes),
            repair_recipe: repairs,
            diagnostic: diag,
        }));
    }
    Ok(None)
}


// ---------------------------------------------------------------------------
// 9. Executed two-time pad / additive-mask reuse witnesses (`BRK-25`, Spec 18 Phase 6)
// ---------------------------------------------------------------------------

const KEY_REUSE_TRIALS: usize = 4;
const KEY_REUSE_SYNTH_FN: &str = "__po_brk25_probe";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KeyReuseRelation {
    Xor,
    Additive(Option<u64>),
}

impl KeyReuseRelation {
    fn label(self) -> String {
        match self {
            KeyReuseRelation::Xor => "c1 xor c2 == m1 xor m2".to_string(),
            KeyReuseRelation::Additive(Some(n)) => {
                format!("c1 - c2 == m1 - m2 (mod {n})")
            }
            KeyReuseRelation::Additive(None) => "c1 - c2 == m1 - m2".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
struct KeyReuseGameTarget {
    path: Vec<String>,
    name: String,
    body: Vec<Spanned<Stmt>>,
    span: Span,
    has_base_or_patches: bool,
}

fn key_reuse_relations(
    group: &[proofoven_ir::freshness::KeyReuseFinding],
) -> Vec<KeyReuseRelation> {
    use proofoven_ir::freshness::ReuseOperation;
    let mut out: Vec<KeyReuseRelation> = Vec::new();
    for f in group {
        let mut push = |rel: KeyReuseRelation| {
            if !out.contains(&rel) {
                out.push(rel);
            }
        };
        match f.operation {
            ReuseOperation::Xor => push(KeyReuseRelation::Xor),
            ReuseOperation::Additive => push(KeyReuseRelation::Additive(f.modulus)),
            ReuseOperation::Unknown => {
                push(KeyReuseRelation::Xor);
                push(KeyReuseRelation::Additive(f.modulus));
            }
        }
    }
    if out.is_empty() {
        out.push(KeyReuseRelation::Xor);
    }
    out
}

fn value_to_raw_bytes(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::Bytes(bs) if !bs.is_empty() => Some(bs.clone()),
        Value::Int(n) if *n >= 0 => Some((*n as u64).to_be_bytes().to_vec()),
        _ => None,
    }
}

fn xor_bytes(a: &[u8], b: &[u8]) -> Option<Vec<u8>> {
    if a.len() != b.len() {
        return None;
    }
    Some(a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect())
}

fn is_aad_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "aad" | "ad" | "associated_data" | "assoc_data"
    )
}

fn is_pt_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "pt" | "plaintext" | "msg" | "m" | "data" | "message"
    )
}

fn is_ct_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "ct" | "ciphertext" | "c" | "c_dem"
    )
}

fn is_tag_param_name(name: &str) -> bool {
    matches!(name.to_ascii_lowercase().as_str(), "tag" | "t" | "mac")
}

/// Active, evaluator-backed security game probes (`Opus:RT-4-5`):
/// 1. Degenerate KEM `keygen()` returning `pk == sk`.
/// 2. Cross-call SymEnc/CTR nonce reuse (`c1 xor c2 == m1 xor m2` across two encrypt calls).
/// 3. Cross-call signature nonce reuse (`r1 == r2` across distinct messages under one key).
/// 4. AEAD/DEM ignoring associated data (`open(..., tampered_aad) == pt`).
fn probe_scheme_security_games_eval(
    ir: &TypedIr,
    candidates: &[CandidateFn<'_>],
    attack_opts: crate::AttackOptions,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut rng = ProbeRng::new(attack_opts.seed ^ 0x4741_4D45_5255_4E31);
    let mut session = build_eval_session(&ir.ast, attack_opts.seed);

    let mut by_owner: BTreeMap<String, Vec<&CandidateFn<'_>>> = BTreeMap::new();
    for cand in candidates {
        let owner = cand
            .dispatch_name
            .rsplit_once('.')
            .map(|(p, _)| p.to_string())
            .unwrap_or_default();
        by_owner.entry(owner).or_default().push(cand);
    }

    for (owner, members) in &by_owner {
        if let Some(w) = probe_kem_pk_eq_sk(&mut session, owner, members) {
            if !witnesses
                .iter()
                .any(|x| x.attack_id == w.attack_id && x.target_name == w.target_name)
            {
                witnesses.push(w);
            }
        }
        if let Some(w) = probe_aead_ignore_aad(&mut session, owner, members, &mut rng) {
            if !witnesses
                .iter()
                .any(|x| x.attack_id == w.attack_id && x.target_name == w.target_name)
            {
                witnesses.push(w);
            }
        }
    }

    for cand in candidates {
        if !session.has_callable(&cand.dispatch_name) {
            continue;
        }
        let role = cand.method_role();
        let name_lc = cand.name.to_ascii_lowercase();
        let is_enc = role == Some("encrypt") || matches!(name_lc.as_str(), "encrypt" | "enc");
        if is_enc
            && cand.params.len() == 2
            && !witnesses
                .iter()
                .any(|w| w.attack_id == "BRK-25" && w.target_name == cand.dispatch_name)
        {
            if let Some(w) = probe_cross_call_encrypt_nonce_reuse(&mut session, cand, &mut rng) {
                witnesses.push(w);
            }
        }
        let is_sig_scheme = cand
            .scheme
            .as_ref()
            .and_then(|s| s.kind)
            .is_some_and(|k| scheme_kind_to_role(k) == PrimitiveRole::Signature);
        let is_sign = is_sig_scheme && (role == Some("sign") || name_lc == "sign");
        if is_sign
            && cand.params.len() >= 2
            && !witnesses.iter().any(|w| {
                w.attack_id == "BRK-SIG-NONCE-REUSE" && w.target_name == cand.dispatch_name
            })
        {
            if let Some(w) = probe_cross_call_sign_nonce_reuse(&mut session, cand, &mut rng) {
                witnesses.push(w);
            }
        }
    }
}

fn probe_kem_pk_eq_sk(
    session: &mut EvalSession,
    owner: &str,
    members: &[&CandidateFn<'_>],
) -> Option<AttackWitness> {
    let keygen = members.iter().copied().find(|c| {
        c.params.is_empty()
            && (c.method_role() == Some("keygen") || matches!(c.name, "keygen" | "gen"))
    })?;
    let is_kem_like = keygen
        .scheme
        .as_ref()
        .is_some_and(|s| s.kind == Some(SchemeKind::KEM))
        || (members.iter().any(|c| matches!(c.name, "encaps" | "encap"))
            && members.iter().any(|c| matches!(c.name, "decaps" | "decap")));
    if !is_kem_like || !session.has_callable(&keygen.dispatch_name) {
        return None;
    }
    for _ in 0..2 {
        let out = call_fn_bounded(session, &keygen.dispatch_name, Vec::new()).ok()?;
        let Value::Tuple(xs) = out else {
            return None;
        };
        if xs.len() < 2 {
            return None;
        }
        if matches!(xs[0], Value::Unit) || xs[0] != xs[1] {
            return None;
        }
    }
    let target = if owner.is_empty() {
        keygen.dispatch_name.clone()
    } else {
        owner.to_string()
    };
    let summary = format!(
        "KEM keygen `{}` outputs identical public and secret keys (`pk == sk`) on repeated executions, exposing the secret key directly (IND-CPA/KeyRecovery advantage 1.0).",
        keygen.dispatch_name
    );
    let repairs = vec![
        "Generate a distinct public key from the secret key via a one-way trapdoor/group map (never return `(sk, sk)`).".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "BRK-KEM-PK-EQ-SK",
        OvenVerdict::Burnt,
        keygen.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-KEM-PK-EQ-SK",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-KEM-PK-EQ-SK".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: target,
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Invoked `{}` twice with no arguments", keygen.dispatch_name),
            "Verified returned tuple satisfies `pk == sk` on both independent executions".to_string(),
            "Any adversary holding `pk` immediately recovers `sk = pk` -> VERIFIED!".to_string(),
        ],
        recovered_secret: Some("sk == pk".to_string()),
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::CiphertextOnly),
        queries: Some(2),
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

fn probe_cross_call_encrypt_nonce_reuse(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let p0 = &cand.params[0].name;
    let p1 = &cand.params[1].name;
    let orderings: Vec<(usize, usize)> = if is_key_param_name(p0) || is_pt_param_name(p1) {
        vec![(1, 0)]
    } else if is_key_param_name(p1) || is_pt_param_name(p0) {
        vec![(0, 1)]
    } else {
        vec![(0, 1), (1, 0)]
    };

    for (pt_idx, key_idx) in orderings {
        let pt_canon = &cand.param_canons[pt_idx];
        let key_canon = &cand.param_canons[key_idx];
        if !matches!(
            pt_canon,
            CanonType::Bytes | CanonType::Bits(_) | CanonType::Any
        ) {
            continue;
        }
        let mut verified = true;
        let mut last_len = 0usize;
        for _ in 0..2 {
            let key_val = cand
                .scheme
                .as_ref()
                .and_then(|sc| sc.keygen_dispatch.as_deref())
                .filter(|kg| session.has_callable(kg))
                .and_then(|kg| call_fn_bounded(session, kg, Vec::new()).ok())
                .or_else(|| sample_probe_value(key_canon, rng.next(), Some(16)));
            let Some(k) = key_val else {
                verified = false;
                break;
            };
            let len_hint = match pt_canon {
                CanonType::Bits(Some(w)) => Some((*w as usize).div_ceil(8).max(1)),
                _ => Some(16),
            };
            let (Some(m1), Some(m2)) = (
                sample_probe_value(pt_canon, rng.next(), len_hint),
                sample_probe_value(pt_canon, rng.next(), len_hint),
            ) else {
                verified = false;
                break;
            };
            let (Some(m1b), Some(m2b)) = (value_to_raw_bytes(&m1), value_to_raw_bytes(&m2)) else {
                verified = false;
                break;
            };
            if m1b.len() < 4 || m1b == m2b {
                verified = false;
                break;
            }
            let mut args1 = vec![Value::Unit; 2];
            args1[pt_idx] = m1;
            args1[key_idx] = k.clone();
            let mut args2 = vec![Value::Unit; 2];
            args2[pt_idx] = m2;
            args2[key_idx] = k;
            let (Ok(c1), Ok(c2)) = (
                call_fn_bounded(session, &cand.dispatch_name, args1),
                call_fn_bounded(session, &cand.dispatch_name, args2),
            ) else {
                verified = false;
                break;
            };
            let (Some(c1b), Some(c2b)) = (value_to_raw_bytes(&c1), value_to_raw_bytes(&c2)) else {
                verified = false;
                break;
            };
            if c1b.len() != m1b.len() || c2b.len() != m2b.len() {
                verified = false;
                break;
            }
            // Reject trivial identity encryption (handled by probe_identity_cipher_eval).
            if c1b == m1b && c2b == m2b {
                verified = false;
                break;
            }
            let (Some(dx_m), Some(dx_c)) = (xor_bytes(&m1b, &m2b), xor_bytes(&c1b, &c2b)) else {
                verified = false;
                break;
            };
            if dx_m != dx_c {
                verified = false;
                break;
            }
            last_len = m1b.len();
        }
        if verified {
            let summary = format!(
                "Cross-call nonce/keystream reuse in `{}`: two encrypt calls under the same key satisfy `(c1 xor c2) == (m1 xor m2)` across 2 independent trials (IND-CPA advantage 1.0).",
                cand.dispatch_name
            );
            let repairs = vec![
                "Sample a fresh CSPRNG nonce/IV on every encrypt call and return `(iv, ct)` (or use a unique counter state).".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "BRK-25",
                OvenVerdict::Burnt,
                cand.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-25",
                &repairs,
            );
            return Some(AttackWitness {
                attack_id: "BRK-25".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: cand.dispatch_name.clone(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!(
                        "Executed `{}` twice under the same key on distinct {last_len}-byte plaintexts",
                        cand.dispatch_name
                    ),
                    "Observed `(c1 xor c2) == (m1 xor m2)` on 2 independent random (key, m1, m2) trials".to_string(),
                    "Identical keystream reused across calls -> VERIFIED IND-CPA break!".to_string(),
                ],
                recovered_secret: None,
                observed_advantage: Some(1.0),
                claimed_bound: Some(0.0),
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(4),
                data_bytes: Some((last_len * 4) as u64),
                repair_recipe: repairs,
                diagnostic: diag,
            });
        }
    }
    None
}

fn probe_cross_call_sign_nonce_reuse(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let nparams = cand.params.len();
    let sk_idx = cand
        .params
        .iter()
        .position(|p| is_key_param_name(&p.name))
        .unwrap_or(0);
    let msg_idx = cand
        .params
        .iter()
        .position(|p| is_pt_param_name(&p.name))
        .or_else(|| (0..nparams).find(|&i| i != sk_idx))?;
    if sk_idx == msg_idx {
        return None;
    }

    let q_val: u64 = 97;
    let g_val: u64 = 5;
    let p_val: u64 = 199;
    let has_q_param = cand.params.iter().any(|p| p.name.eq_ignore_ascii_case("q"));
    let sk1 = 2 + (rng.next() % 90);
    let sk2 = if sk1 < 50 { sk1 + 17 } else { sk1 - 17 };
    let mut build_args = |sk: u64, msg: u64| -> Option<Vec<Value>> {
        let mut args = Vec::with_capacity(nparams);
        for (i, p) in cand.params.iter().enumerate() {
            let v = if i == sk_idx {
                Value::Int(sk as i128)
            } else if i == msg_idx {
                Value::Int(msg as i128)
            } else {
                match p.name.to_ascii_lowercase().as_str() {
                    "q" => Value::Int(q_val as i128),
                    "g" => Value::Int(g_val as i128),
                    "p" => Value::Int(p_val as i128),
                    _ => sample_probe_value(&cand.param_canons[i], rng.next(), Some(8))?,
                }
            };
            args.push(v);
        }
        Some(args)
    };
    let mut recovered_note = None;

    let mut pair_outputs = Vec::new();
    for (m1, m2) in [(10u64, 11u64), (23u64, 29u64)] {
        let (Some(a1), Some(a2)) = (build_args(sk1, m1), build_args(sk1, m2)) else {
            return None;
        };
        let (Ok(Value::Tuple(t1)), Ok(Value::Tuple(t2))) = (
            call_fn_bounded(session, &cand.dispatch_name, a1),
            call_fn_bounded(session, &cand.dispatch_name, a2),
        ) else {
            return None;
        };
        if t1.len() < 2 || t2.len() < 2 {
            return None;
        }
        let (r1, s1) = (&t1[0], &t1[1]);
        let (r2, s2) = (&t2[0], &t2[1]);
        if r1 != r2 || s1 == s2 {
            return None;
        }
        if has_q_param
            && recovered_note.is_none()
            && let (Some(sv1), Some(sv2)) = (value_to_scalar_u128(s1), value_to_scalar_u128(s2))
        {
            use num_integer::Integer;
            let q_bi = BigInt::from(q_val);
            let dm = BigInt::from(m2 - m1);
            if let Some(dm_inv) = mod_inv_bigint(&dm, &q_bi) {
                let ds = (BigInt::from(sv2) - BigInt::from(sv1)).mod_floor(&q_bi);
                let sk_rec = (ds * dm_inv).mod_floor(&q_bi);
                if sk_rec == BigInt::from(sk1) {
                    recovered_note = Some(format!("sk={sk_rec} (mod {q_val})"));
                }
            }
        }
        pair_outputs.push((format!("{r1:?}"), format!("{s1:?}"), format!("{s2:?}")));
    }

    // Confirm signature depends on sk (avoid flagging degenerate non-signing helpers).
    let (Some(a_sk1), Some(a_sk2)) = (build_args(sk1, 10), build_args(sk2, 10)) else {
        return None;
    };
    let (Ok(Value::Tuple(o1)), Ok(Value::Tuple(o2))) = (
        call_fn_bounded(session, &cand.dispatch_name, a_sk1),
        call_fn_bounded(session, &cand.dispatch_name, a_sk2),
    ) else {
        return None;
    };
    if o1.len() < 2 || o2.len() < 2 || o1[1] == o2[1] {
        return None;
    }

    let summary = format!(
        "Cross-call signing nonce reuse in `{}`: distinct messages under the same key produce identical commitment `r` with differing response `s` across two independent message pairs (EUF-CMA/KeyRecovery advantage 1.0).",
        cand.dispatch_name
    );
    let repairs = vec![
        "Sample a fresh CSPRNG nonce per signature, or derive it deterministically from both `sk` and `msg` (RFC 6979 / EdDSA).".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "BRK-SIG-NONCE-REUSE",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-SIG-NONCE-REUSE",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-SIG-NONCE-REUSE".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.dispatch_name.clone(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Called `{}` on message pairs (10, 11) and (23, 29) under sk={sk1}",
                cand.dispatch_name
            ),
            format!(
                "Repeated commitment r across distinct messages: pair1={:?}, pair2={:?}",
                pair_outputs[0], pair_outputs[1]
            ),
            "Verified signature response depends on secret key -> VERIFIED nonce reuse!".to_string(),
        ],
        recovered_secret: recovered_note,
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::ActiveProtocol),
        queries: Some(6),
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

fn probe_aead_ignore_aad(
    session: &mut EvalSession,
    owner: &str,
    members: &[&CandidateFn<'_>],
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let seal = members.iter().copied().find(|c| {
        matches!(
            c.name.to_ascii_lowercase().as_str(),
            "seal" | "encrypt" | "aead_encrypt" | "enc"
        ) && c.params.iter().any(|p| is_aad_param_name(&p.name))
    })?;
    let open = members.iter().copied().find(|c| {
        matches!(
            c.name.to_ascii_lowercase().as_str(),
            "open" | "decrypt" | "aead_decrypt" | "dec"
        ) && c.params.iter().any(|p| is_aad_param_name(&p.name))
    })?;
    if !session.has_callable(&seal.dispatch_name) || !session.has_callable(&open.dispatch_name) {
        return None;
    }

    for _ in 0..2 {
        let mut env_vals: BTreeMap<String, Value> = BTreeMap::new();
        let mut seal_args = Vec::with_capacity(seal.params.len());
        let mut pt_val: Option<Value> = None;
        for (i, p) in seal.params.iter().enumerate() {
            let v = if is_aad_param_name(&p.name) {
                Value::Bytes(rng.bytes(16))
            } else if is_pt_param_name(&p.name) {
                let pv = match &seal.param_canons[i] {
                    CanonType::Bytes | CanonType::Bits(None) | CanonType::Any => {
                        Value::Bytes(rng.bytes(32))
                    }
                    other => sample_probe_value(other, rng.next(), Some(32))?,
                };
                pt_val = Some(pv.clone());
                pv
            } else {
                sample_probe_value(&seal.param_canons[i], rng.next(), Some(16))?
            };
            env_vals.insert(p.name.to_ascii_lowercase(), v.clone());
            seal_args.push(v);
        }
        let Some(pt) = pt_val else {
            return None;
        };
        let sealed = call_fn_bounded(session, &seal.dispatch_name, seal_args).ok()?;
        let (ct, tag_opt) = match sealed {
            Value::Tuple(mut xs) if xs.len() == 2 => {
                let tag = xs.pop()?;
                let ct = xs.pop()?;
                (ct, Some(tag))
            }
            other => (other, None),
        };
        let honest_aad = seal
            .params
            .iter()
            .find(|p| is_aad_param_name(&p.name))
            .and_then(|p| env_vals.get(&p.name.to_ascii_lowercase()))?;
        let mut aad_tampered = Value::Bytes(rng.bytes(16));
        while &aad_tampered == honest_aad {
            aad_tampered = Value::Bytes(rng.bytes(16));
        }
        let build_open_args = |aad_val: &Value| -> Option<Vec<Value>> {
            let mut args = Vec::with_capacity(open.params.len());
            for p in open.params {
                let plc = p.name.to_ascii_lowercase();
                let v = if is_aad_param_name(&plc) {
                    aad_val.clone()
                } else if is_ct_param_name(&plc) {
                    ct.clone()
                } else if is_tag_param_name(&plc) {
                    tag_opt.clone()?
                } else if let Some(prev) = env_vals.get(&plc) {
                    prev.clone()
                } else {
                    return None;
                };
                args.push(v);
            }
            Some(args)
        };
        let honest_args = build_open_args(honest_aad)?;
        let honest_out = call_fn_bounded(session, &open.dispatch_name, honest_args).ok()?;
        if honest_out != pt {
            return None;
        }
        let tampered_args = build_open_args(&aad_tampered)?;
        let tampered_out = call_fn_bounded(session, &open.dispatch_name, tampered_args).ok()?;
        if tampered_out != pt {
            return None;
        }
    }

    let target = if owner.is_empty() {
        open.dispatch_name.clone()
    } else {
        owner.to_string()
    };
    let summary = format!(
        "AEAD/DEM `{target}` accepts tampered associated data (AAD): `{}` returns the original plaintext after modifying `aad` on 2 independent trials (INT-CTXT / AEAD forgery advantage 1.0).",
        open.dispatch_name
    );
    let repairs = vec![
        "Include the associated data `aad` (with unambiguous length/domain separation) in the MAC/authentication tag computation in both `seal` and `open`.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "BRK-AEAD-IGNORE-AAD",
        OvenVerdict::Burnt,
        open.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-AEAD-IGNORE-AAD",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-AEAD-IGNORE-AAD".to_string(),
        attack_class: "Forgery".to_string(),
        target_name: target,
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Sealed honest plaintext with `{}` and verified honest roundtrip in `{}`", seal.dispatch_name, open.dispatch_name),
            format!("Substituted distinct 16-byte `aad` and called `{}`", open.dispatch_name),
            "Tampered AAD was accepted and decrypted to the original plaintext on 2 independent trials -> VERIFIED!".to_string(),
        ],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        goal: Some(AttackGoal::Forgery),
        access_model: Some(AccessModel::ChosenCiphertext),
        queries: Some(6),
        data_bytes: Some(128),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

fn probe_key_reuse_eval(
    ir: &TypedIr,
    candidates: &[CandidateFn<'_>],
    attack_opts: crate::AttackOptions,
    witnesses: &mut Vec<AttackWitness>,
) {
    let findings = proofoven_ir::freshness::scan_key_reuse(ir);
    let mut groups: BTreeMap<(String, bool), Vec<proofoven_ir::freshness::KeyReuseFinding>> =
        BTreeMap::new();
    for f in findings {
        if f.policy != proofoven_ir::freshness::ReusePolicy::OneTimeMask {
            continue;
        }
        groups
            .entry((f.target.clone(), f.in_function))
            .or_default()
            .push(f);
    }
    if groups.is_empty() {
        return;
    }

    // Domain-separate the key-reuse probe RNG from the cipher probes; seed still
    // comes exclusively from AttackOptions / CLI `--seed`.
    let mut rng = ProbeRng::new(attack_opts.seed ^ 0x4B52_3235_0000_0001);
    let mut fn_session = if groups.keys().any(|(_, is_fn)| *is_fn) {
        Some(build_eval_session(&ir.ast, attack_opts.seed))
    } else {
        None
    };

    for ((target, in_function), group) in groups {
        let witness = if in_function {
            match fn_session.as_mut() {
                Some(session) => {
                    probe_key_reuse_function(session, candidates, &target, &group, &mut rng)
                }
                None => None,
            }
        } else {
            probe_key_reuse_game(ir, &target, &group, attack_opts.seed, &mut rng)
        };
        if let Some(w) = witness {
            witnesses.push(w);
        }
    }
}

fn fresh_random_bytes(rng: &mut ProbeRng, len: usize) -> Value {
    Value::Bytes(rng.bytes(len))
}

fn fresh_message_len(rng: &mut ProbeRng) -> usize {
    16 + rng.range_usize(17)
}

fn canon_is_bytes_like(canon: &CanonType) -> bool {
    matches!(
        canon,
        CanonType::Any
            | CanonType::Bytes
            | CanonType::Bits(_)
            | CanonType::Array(_, _)
    )
}

fn fresh_arg_for_canon(
    canon: &CanonType,
    rng: &mut ProbeRng,
    len_hint: Option<usize>,
) -> Option<Value> {
    match canon {
        CanonType::Any | CanonType::Bytes | CanonType::Bits(None) => {
            let len = match len_hint {
                Some(n) => n,
                None => fresh_message_len(rng),
            };
            Some(fresh_random_bytes(rng, len))
        }
        other => sample_probe_value(other, rng.next(), len_hint),
    }
}

fn fresh_message_pair_for_canons(
    c1: &CanonType,
    c2: &CanonType,
    rng: &mut ProbeRng,
    len_hint: Option<usize>,
) -> Option<(Value, Value)> {
    if canon_is_bytes_like(c1) && canon_is_bytes_like(c2) {
        for _ in 0..8 {
            let len = len_hint.unwrap_or_else(|| fresh_message_len(rng));
            let m1 = fresh_random_bytes(rng, len);
            let m2 = fresh_random_bytes(rng, len);
            if m1 != m2 {
                return Some((m1, m2));
            }
        }
        return None;
    }
    for _ in 0..16 {
        let m1 = fresh_arg_for_canon(c1, rng, None)?;
        let m2 = fresh_arg_for_canon(c2, rng, None)?;
        if m1 != m2 {
            return Some((m1, m2));
        }
    }
    None
}

const MAX_OUTPUT_PAIR_SCAN: usize = 256;
const MAX_OUTPUT_PAIR_FALLBACK_SCAN: usize = 64;
const MAX_OUTPUT_PAIR_MATCHES: usize = 1024;

/// Find distinct index pairs `(a, b)` with `a < b` in tuple/list outputs of length >= 2
/// satisfying `relation(m1, m2, out[a], out[b])`.
///
/// Uses `BTreeMap` target bucketing (`O(n log n)`) up to `MAX_OUTPUT_PAIR_SCAN` elements for
/// `Bytes` and scalar integer outputs, avoiding silent truncation at 16 elements and avoiding
/// quadratic scans on large tuples/lists; falls back to pairwise scan up to
/// `MAX_OUTPUT_PAIR_FALLBACK_SCAN` for nested lists or heterogeneous values.
fn find_matching_output_pairs(
    out: &Value,
    relation: KeyReuseRelation,
    m1: &Value,
    m2: &Value,
) -> Option<Vec<(usize, usize)>> {
    let xs = match out {
        Value::Tuple(xs) | Value::List(xs) if xs.len() >= 2 => xs,
        _ => return None,
    };
    let cap = xs.len().min(MAX_OUTPUT_PAIR_SCAN);
    let mut matches = Vec::new();

    match (relation, m1, m2) {
        (KeyReuseRelation::Xor, Value::Bytes(a), Value::Bytes(b))
            if !a.is_empty() && a.len() == b.len() && a != b =>
        {
            let diff: Vec<u8> = a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect();
            let mut seen: BTreeMap<&[u8], Vec<usize>> = BTreeMap::new();
            let mut target = vec![0u8; diff.len()];
            for (idx, val) in xs.iter().take(cap).enumerate() {
                if let Value::Bytes(bs) = val
                    && bs.len() == diff.len()
                {
                    for i in 0..diff.len() {
                        target[i] = bs[i] ^ diff[i];
                    }
                    if let Some(prev_idxs) = seen.get(target.as_slice()) {
                        for &p_idx in prev_idxs {
                            if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                matches.push((p_idx, idx));
                                if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                    return Some(matches);
                                }
                            }
                        }
                    }
                    seen.entry(bs.as_slice()).or_default().push(idx);
                }
            }
            return Some(matches);
        }
        (KeyReuseRelation::Additive(modulus), Value::Bytes(a), Value::Bytes(b))
            if !a.is_empty() && a.len() == b.len() && a != b =>
        {
            if let Some(n) = modulus.map(i128::from).filter(|&q| q > 0 && q <= 256) {
                let norm = |x: u8| (x as i128).rem_euclid(n);
                let diff: Vec<i128> = a
                    .iter()
                    .zip(b.iter())
                    .map(|(&x, &y)| (norm(x) - norm(y)).rem_euclid(n))
                    .collect();
                let mut seen: BTreeMap<Vec<u8>, Vec<usize>> = BTreeMap::new();
                for (idx, val) in xs.iter().take(cap).enumerate() {
                    if let Value::Bytes(bs) = val
                        && bs.len() == diff.len()
                    {
                        let key: Vec<u8> = bs.iter().map(|&x| norm(x) as u8).collect();
                        let target: Vec<u8> = key
                            .iter()
                            .zip(diff.iter())
                            .map(|(&x, &d)| (x as i128 + d).rem_euclid(n) as u8)
                            .collect();
                        if let Some(prev_idxs) = seen.get(&target) {
                            for &p_idx in prev_idxs {
                                if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                    matches.push((p_idx, idx));
                                    if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                        return Some(matches);
                                    }
                                }
                            }
                        }
                        seen.entry(key).or_default().push(idx);
                    }
                }
                return Some(matches);
            }
        }
        (KeyReuseRelation::Xor, _, _) => {
            if let (Some(a), Some(b)) = (value_as_i128(m1), value_as_i128(m2))
                && a != b
            {
                let diff = a ^ b;
                let mut seen: BTreeMap<i128, Vec<usize>> = BTreeMap::new();
                for (idx, val) in xs.iter().take(cap).enumerate() {
                    if let Some(cv) = value_as_i128(val) {
                        let target = cv ^ diff;
                        if let Some(prev_idxs) = seen.get(&target) {
                            for &p_idx in prev_idxs {
                                if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                    matches.push((p_idx, idx));
                                    if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                        return Some(matches);
                                    }
                                }
                            }
                        }
                        seen.entry(cv).or_default().push(idx);
                    }
                }
                return Some(matches);
            }
        }
        (KeyReuseRelation::Additive(modulus), _, _) => {
            if let (Some(a), Some(b)) = (value_as_i128(m1), value_as_i128(m2))
                && a != b
            {
                let common_mod = modulus.map(i128::from).or_else(|| {
                    value_modulus(m1).filter(|&q| value_modulus(m2) == Some(q))
                });
                let has_mixed_mod = common_mod.is_none()
                    && xs.iter().take(cap).any(|v| value_modulus(v).is_some());
                if let Some(n) = common_mod.filter(|&q| q > 0)
                    && !has_mixed_mod
                {
                    let diff = (a - b).rem_euclid(n);
                    let mut seen: BTreeMap<i128, Vec<usize>> = BTreeMap::new();
                    for (idx, val) in xs.iter().take(cap).enumerate() {
                        if let Some(cv) = value_as_i128(val) {
                            let key = cv.rem_euclid(n);
                            let target = (key + diff).rem_euclid(n);
                            if let Some(prev_idxs) = seen.get(&target) {
                                for &p_idx in prev_idxs {
                                    if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                        matches.push((p_idx, idx));
                                        if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                            return Some(matches);
                                        }
                                    }
                                }
                            }
                            seen.entry(key).or_default().push(idx);
                        }
                    }
                    return Some(matches);
                }
            }
        }
    }

    let fb_cap = xs.len().min(MAX_OUTPUT_PAIR_FALLBACK_SCAN);
    for a in 0..fb_cap {
        for b in (a + 1)..fb_cap {
            if relation_holds(relation, m1, m2, &xs[a], &xs[b]) {
                matches.push((a, b));
                if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                    return Some(matches);
                }
            }
        }
    }
    Some(matches)
}

fn value_as_i128(v: &Value) -> Option<i128> {
    match v {
        Value::Int(n) => Some(*n),
        Value::Byte(b) => Some(*b as i128),
        Value::BigInt(n) => n.to_i128(),
        Value::ModInt { val, .. } => val.to_i128(),
        _ => None,
    }
}

fn value_modulus(v: &Value) -> Option<i128> {
    match v {
        Value::ModInt { modulus, .. } => modulus.to_i128().filter(|m| *m > 0),
        _ => None,
    }
}

fn check_xor_relation_values(m1: &Value, m2: &Value, c1: &Value, c2: &Value) -> bool {
    if m1 == m2 || (c1 == m1 && c2 == m2) {
        return false;
    }
    match (m1, m2, c1, c2) {
        (Value::Bytes(a), Value::Bytes(b), Value::Bytes(c), Value::Bytes(d)) => {
            !a.is_empty()
                && a.len() == b.len()
                && a.len() == c.len()
                && a.len() == d.len()
                && (0..a.len()).all(|i| (a[i] ^ b[i]) == (c[i] ^ d[i]))
        }
        (Value::List(a), Value::List(b), Value::List(c), Value::List(d)) => {
            !a.is_empty()
                && a.len() == b.len()
                && a.len() == c.len()
                && a.len() == d.len()
                && (0..a.len()).all(|i| {
                    check_xor_relation_values(&a[i], &b[i], &c[i], &d[i])
                })
        }
        _ => match (
            value_as_i128(m1),
            value_as_i128(m2),
            value_as_i128(c1),
            value_as_i128(c2),
        ) {
            (Some(a), Some(b), Some(c), Some(d)) => {
                (a ^ b) == (c ^ d) && !(c == a && d == b)
            }
            _ => false,
        },
    }
}

fn check_additive_relation_values(
    m1: &Value,
    m2: &Value,
    c1: &Value,
    c2: &Value,
    modulus: Option<u64>,
) -> bool {
    if m1 == m2 || (c1 == m1 && c2 == m2) {
        return false;
    }
    match (m1, m2, c1, c2) {
        (Value::Bytes(a), Value::Bytes(b), Value::Bytes(c), Value::Bytes(d)) => {
            let Some(n) = modulus.map(i128::from).or_else(|| value_modulus(c1)) else {
                return false;
            };
            if n <= 0
                || a.is_empty()
                || a.len() != b.len()
                || a.len() != c.len()
                || a.len() != d.len()
            {
                return false;
            }
            let norm = |x: u8| (x as i128).rem_euclid(n);
            a.iter().zip(b.iter()).zip(c.iter().zip(d.iter())).all(
                |((&a_i, &b_i), (&c_i, &d_i))| {
                    (norm(c_i) - norm(d_i)).rem_euclid(n)
                        == (norm(a_i) - norm(b_i)).rem_euclid(n)
                },
            )
        }
        (Value::List(a), Value::List(b), Value::List(c), Value::List(d)) => {
            !a.is_empty()
                && a.len() == b.len()
                && a.len() == c.len()
                && a.len() == d.len()
                && (0..a.len()).all(|i| {
                    check_additive_relation_values(&a[i], &b[i], &c[i], &d[i], modulus)
                })
        }
        _ => {
            let n = modulus
                .map(i128::from)
                .or_else(|| {
                    value_modulus(m1)
                        .filter(|&q| value_modulus(m2) == Some(q))
                        .filter(|&q| value_modulus(c1) == Some(q))
                        .filter(|&q| value_modulus(c2) == Some(q))
                })
                .or_else(|| value_modulus(c1));
            let Some(n) = n.filter(|q| *q > 0) else {
                return false;
            };
            match (
                value_as_i128(m1),
                value_as_i128(m2),
                value_as_i128(c1),
                value_as_i128(c2),
            ) {
                (Some(a), Some(b), Some(c), Some(d)) => {
                    let diff_m = (a - b).rem_euclid(n);
                    let diff_c = (c - d).rem_euclid(n);
                    diff_m != 0 && diff_m == diff_c && !(c == a && d == b)
                }
                _ => false,
            }
        }
    }
}

fn relation_holds(
    relation: KeyReuseRelation,
    m1: &Value,
    m2: &Value,
    c1: &Value,
    c2: &Value,
) -> bool {
    match relation {
        KeyReuseRelation::Xor => check_xor_relation_values(m1, m2, c1, c2),
        KeyReuseRelation::Additive(n) => check_additive_relation_values(m1, m2, c1, c2, n),
    }
}

fn value_message_bytes(v: &Value) -> u64 {
    match v {
        Value::Bytes(b) => b.len() as u64,
        Value::List(xs) => xs.iter().map(value_message_bytes).sum(),
        Value::Int(_) | Value::Byte(_) => 8,
        Value::BigInt(_) | Value::ModInt { .. } => 16,
        _ => 0,
    }
}

fn verify_key_reuse_trials<F>(
    session: &mut EvalSession,
    dispatch: &str,
    relation: KeyReuseRelation,
    mut build_args: F,
    rng: &mut ProbeRng,
) -> Option<(usize, u64)>
where
    F: FnMut(&mut ProbeRng) -> Option<(Vec<Value>, Value, Value)>,
{
    let mut data_bytes = 0u64;
    let mut surviving: Option<Vec<(usize, usize)>> = None;
    let mut hits = 0usize;
    for _ in 0..KEY_REUSE_TRIALS {
        let (args, m1, m2) = build_args(rng)?;
        let out = call_fn_with_budget(session, dispatch, args, CA_EVAL_MAX_STEPS).ok()?;
        let next_surviving: Vec<(usize, usize)> = match surviving {
            None => find_matching_output_pairs(&out, relation, &m1, &m2)?,
            Some(prev) => {
                let xs = match &out {
                    Value::Tuple(xs) | Value::List(xs) if xs.len() >= 2 => xs,
                    _ => return None,
                };
                prev.into_iter()
                    .filter(|&(a, b)| {
                        a < xs.len()
                            && b < xs.len()
                            && relation_holds(relation, &m1, &m2, &xs[a], &xs[b])
                    })
                    .collect()
            }
        };
        if next_surviving.is_empty() {
            return None;
        }
        surviving = Some(next_surviving);
        hits += 1;
        data_bytes += value_message_bytes(&m1) + value_message_bytes(&m2);
    }
    Some((hits, data_bytes))
}

#[allow(clippy::too_many_arguments)]
fn build_key_reuse_witness(
    target_display: &str,
    span: Span,
    var_name: Option<&str>,
    relation: KeyReuseRelation,
    hits: usize,
    trials: usize,
    queries: u64,
    data_bytes: u64,
) -> AttackWitness {
    let rel_desc = relation.label();
    let var_desc = var_name
        .map(|v| format!("sample `{v}`"))
        .unwrap_or_else(|| "sampled pad".to_string());
    let measured_adv = hits as f64 / trials as f64;
    let summary = format!(
        "Two-time pad / additive-mask reuse in `{target_display}`: re-executed `{target_display}` on {trials} fresh random message pairs through proofoven-eval; {rel_desc} held {hits}/{trials} trials (measured advantage {measured_adv:.2}) -> VERIFIED"
    );
    let repairs = vec![
        "Sample a fresh independent one-time pad/mask per message; never reuse a `OneTimeMask` sample across distinct plaintexts.".to_string(),
        "Or use an IND-CPA authenticated encryption scheme (AES-GCM / ChaCha20-Poly1305) with unique nonces.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-25",
        &repairs,
    );
    AttackWitness {
        attack_id: "BRK-25".to_string(),
        attack_class: "Distinguisher".to_string(),
        target_name: target_display.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Static freshness finding: OneTimeMask {var_desc} is reused as a one-time mask in `{target_display}` (Spec 18)"
            ),
            format!(
                "Re-executed `{target_display}` via proofoven-eval on {trials} fresh random plaintext pairs (AttackOptions probe RNG)"
            ),
            format!("Verified {rel_desc} on {hits}/{trials} trials -> VERIFIED"),
        ],
        recovered_secret: None,
        observed_advantage: Some(measured_adv),
        claimed_bound: None,
        goal: Some(AttackGoal::Distinguisher),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(queries),
        data_bytes: Some(data_bytes),
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

fn probe_key_reuse_function(
    session: &mut EvalSession,
    candidates: &[CandidateFn<'_>],
    target: &str,
    group: &[proofoven_ir::freshness::KeyReuseFinding],
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let cand = candidates
        .iter()
        .find(|c| c.dispatch_name == target || c.name == target)?;

    #[derive(Debug, Clone, Copy)]
    enum ArgPlan {
        Pair(usize, usize),
        List(usize),
    }

    let n = cand.params.len();
    let mut plans: Vec<ArgPlan> = Vec::new();
    if n == 1 {
        if canon_is_bytes_like(&cand.param_canons[0])
            || matches!(cand.param_canons[0], CanonType::Array(..))
        {
            plans.push(ArgPlan::List(0));
        }
    } else if n >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                let ci = &cand.param_canons[i];
                let cj = &cand.param_canons[j];
                let compatible = types_compatible(ci, cj)
                    || (canon_is_bytes_like(ci) && canon_is_bytes_like(cj));
                if compatible {
                    plans.push(ArgPlan::Pair(i, j));
                }
            }
        }
    }
    if plans.is_empty() {
        if n >= 2 {
            plans.push(ArgPlan::Pair(0, 1));
        } else if n == 1 {
            plans.push(ArgPlan::List(0));
        }
    }

    let relations = key_reuse_relations(group);
    let var_name = group.first().map(|f| f.var_name.as_str());
    let len_attempts: Vec<Option<usize>> = vec![
        Some(32),
        Some(16),
        Some(24),
        Some(20),
        Some(48),
        Some(64),
        None,
    ];
    for plan in plans {
        for relation in relations.iter().copied() {
            for len_attempt in len_attempts.iter().copied() {
                let verified = match plan {
                    ArgPlan::Pair(i, j) => {
                        let ci = cand.param_canons.get(i)?.clone();
                        let cj = cand.param_canons.get(j)?.clone();
                        verify_key_reuse_trials(
                            session,
                            &cand.dispatch_name,
                            relation,
                            |rng| {
                                let (m1, m2) =
                                    fresh_message_pair_for_canons(&ci, &cj, rng, len_attempt)?;
                                let mut args = Vec::with_capacity(n);
                                for idx in 0..n {
                                    if idx == i {
                                        args.push(m1.clone());
                                    } else if idx == j {
                                        args.push(m2.clone());
                                    } else {
                                        let canon = cand.param_canons.get(idx)?;
                                        args.push(fresh_arg_for_canon(canon, rng, None)?);
                                    }
                                }
                                Some((args, m1, m2))
                            },
                            rng,
                        )
                    }
                    ArgPlan::List(idx) => {
                        let _ = idx;
                        verify_key_reuse_trials(
                            session,
                            &cand.dispatch_name,
                            relation,
                            |rng| {
                                let len = len_attempt.unwrap_or_else(|| fresh_message_len(rng));
                                let m1 = fresh_random_bytes(rng, len);
                                let m2 = fresh_random_bytes(rng, len);
                                if m1 == m2 {
                                    return None;
                                }
                                // Single-argument functions receive a list of two messages.
                                let args = vec![Value::List(vec![m1.clone(), m2.clone()])];
                                Some((args, m1, m2))
                            },
                            rng,
                        )
                    }
                };
                if let Some((hits, data_bytes)) = verified {
                    return Some(build_key_reuse_witness(
                        cand.name,
                        cand.span,
                        var_name,
                        relation,
                        hits,
                        KEY_REUSE_TRIALS,
                        (2 * KEY_REUSE_TRIALS) as u64,
                        data_bytes,
                    ));
                }
            }
        }
    }
    None
}

fn find_key_reuse_game_in(
    items: &[Spanned<TopDecl>],
    prefix: &mut Vec<String>,
    target: &str,
    out: &mut Option<KeyReuseGameTarget>,
) {
    if out.is_some() {
        return;
    }
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                prefix.push(name.clone());
                find_key_reuse_game_in(body, prefix, target, out);
                prefix.pop();
                if out.is_some() {
                    return;
                }
            }
            TopDecl::Game {
                name,
                params,
                base,
                patches,
                body,
                ..
            } => {
                let mut path = prefix.clone();
                path.push(name.clone());
                if path.join(".") == target {
                    *out = Some(KeyReuseGameTarget {
                        path: prefix.clone(),
                        name: name.clone(),
                        body: body.clone(),
                        span: item.span,
                        has_base_or_patches: base.is_some()
                            || !patches.is_empty()
                            || !params.is_empty(),
                    });
                    return;
                }
            }
            TopDecl::Assumption { games, .. } => {
                find_key_reuse_game_in(games, prefix, target, out);
                if out.is_some() {
                    return;
                }
            }
            _ => {}
        }
    }
}

fn insert_key_reuse_probe_fn(
    items: &mut Vec<Spanned<TopDecl>>,
    path: &[String],
    game_name: &str,
    probe_fn: &Spanned<TopDecl>,
) -> bool {
    if path.is_empty() {
        if items
            .iter()
            .any(|it| matches!(&it.node, TopDecl::Game { name, .. } if name == game_name))
        {
            items.push(probe_fn.clone());
            return true;
        }
        return false;
    }
    for item in items.iter_mut() {
        match &mut item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
                if name == &path[0] =>
            {
                if insert_key_reuse_probe_fn(body, &path[1..], game_name, probe_fn) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_key_reuse_known_names(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Module {
                name, params, body, ..
            }
            | TopDecl::Scheme {
                name, params, body, ..
            }
            | TopDecl::Algebra {
                name, params, body, ..
            } => {
                out.insert(name.clone());
                for p in params {
                    out.insert(p.name.clone());
                }
                collect_key_reuse_known_names(body, out);
            }
            TopDecl::SecParam { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Fn { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Assumption { name, games, .. } => {
                out.insert(name.clone());
                collect_key_reuse_known_names(games, out);
            }
            _ => {}
        }
    }
}

fn collect_key_reuse_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s) => {
            if s != "_" {
                out.insert(s.clone());
            }
        }
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                collect_key_reuse_pattern(x, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
            out.insert(base.clone());
        }
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn collect_key_reuse_free_expr(
    expr: &Expr,
    bound: &BTreeSet<String>,
    known: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let mut add = |s: &str| {
        if s != "_"
            && s != "true"
            && s != "false"
            && s != "None"
            && s != "Some"
            && !bound.contains(s)
            && !known.contains(s)
            && !out.iter().any(|x| x == s)
        {
            out.push(s.to_string());
        }
    };
    match expr {
        Expr::Ident(s) => add(s),
        Expr::Unary { expr, .. }
        | Expr::Field { base: expr, .. }
        | Expr::Card(expr)
        | Expr::Prob(expr)
        | Expr::InlineSample(expr) => {
            collect_key_reuse_free_expr(&expr.node, bound, known, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_key_reuse_free_expr(&lhs.node, bound, known, out);
            collect_key_reuse_free_expr(&rhs.node, bound, known, out);
        }
        Expr::Call { args, using, .. } => {
            for (_, e) in using {
                collect_key_reuse_free_expr(&e.node, bound, known, out);
            }
            for a in args {
                collect_key_reuse_free_expr(&a.value.node, bound, known, out);
            }
        }
        Expr::Index { base, index } => {
            collect_key_reuse_free_expr(&base.node, bound, known, out);
            collect_key_reuse_free_expr(&index.node, bound, known, out);
        }
        Expr::Slice { base, start, end } => {
            collect_key_reuse_free_expr(&base.node, bound, known, out);
            if let Some(s) = start {
                collect_key_reuse_free_expr(&s.node, bound, known, out);
            }
            if let Some(e) = end {
                collect_key_reuse_free_expr(&e.node, bound, known, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_key_reuse_free_expr(&x.node, bound, known, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_key_reuse_free_expr(&k.node, bound, known, out);
                collect_key_reuse_free_expr(&v.node, bound, known, out);
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            collect_key_reuse_free_expr(&iter.node, bound, known, out);
            let mut inner = bound.clone();
            collect_key_reuse_pattern(var, &mut inner);
            collect_key_reuse_free_expr(&elem.node, &inner, known, out);
            if let Some(f) = filter {
                collect_key_reuse_free_expr(&f.node, &inner, known, out);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    collect_key_reuse_free_expr(&e.node, &inner, known, out);
                }
                LambdaBody::Block(stmts) => {
                    collect_key_reuse_free_stmts(stmts, &inner, known, out);
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_key_reuse_free_expr(&cond.node, bound, known, out);
            collect_key_reuse_free_expr(&then_expr.node, bound, known, out);
            collect_key_reuse_free_expr(&else_expr.node, bound, known, out);
        }
        Expr::Range { start, end, .. } => {
            collect_key_reuse_free_expr(&start.node, bound, known, out);
            collect_key_reuse_free_expr(&end.node, bound, known, out);
        }
        Expr::Realizes { proto, func } => {
            collect_key_reuse_free_expr(&proto.node, bound, known, out);
            collect_key_reuse_free_expr(&func.node, bound, known, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_key_reuse_free_expr(&construction.node, bound, known, out);
            collect_key_reuse_free_expr(&ideal.node, bound, known, out);
            if let Some(s) = simulator {
                collect_key_reuse_free_expr(&s.node, bound, known, out);
            }
        }
        _ => {}
    }
}

fn collect_key_reuse_free_stmts(
    stmts: &[Spanned<Stmt>],
    bound: &BTreeSet<String>,
    known: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let mut local = bound.clone();
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_key_reuse_free_expr(&value.node, &local, known, out);
                collect_key_reuse_pattern(pattern, &mut local);
            }
            Stmt::Sample { pattern, dist } => {
                collect_key_reuse_free_expr(&dist.node, &local, known, out);
                collect_key_reuse_pattern(pattern, &mut local);
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_key_reuse_free_expr(&source.node, &local, known, out);
                collect_key_reuse_pattern(pattern, &mut local);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_key_reuse_free_expr(&cond.node, &local, known, out);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_key_reuse_free_expr(&x.node, &local, known, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) => {
                collect_key_reuse_free_expr(&e.node, &local, known, out);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                collect_key_reuse_free_expr(&msg.node, &local, known, out);
            }
            Stmt::Leak(args) => {
                for a in args {
                    collect_key_reuse_free_expr(&a.value.node, &local, known, out);
                }
            }
            Stmt::Return(Some(e)) => {
                collect_key_reuse_free_expr(&e.node, &local, known, out);
            }
            Stmt::For { var, iter, body } => {
                collect_key_reuse_free_expr(&iter.node, &local, known, out);
                let mut inner = local.clone();
                collect_key_reuse_pattern(var, &mut inner);
                collect_key_reuse_free_stmts(body, &inner, known, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_key_reuse_free_expr(&cond.node, &local, known, out);
                collect_key_reuse_free_stmts(body, &local, known, out);
            }
            Stmt::Loop { body } => {
                collect_key_reuse_free_stmts(body, &local, known, out);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_key_reuse_free_expr(&cond.node, &local, known, out);
                collect_key_reuse_free_stmts(then_branch, &local, known, out);
                if let Some(eb) = else_branch {
                    collect_key_reuse_free_stmts(eb, &local, known, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_key_reuse_free_expr(&scrutinee.node, &local, known, out);
                for (pat, body) in arms {
                    let mut inner = local.clone();
                    collect_key_reuse_pattern(pat, &mut inner);
                    collect_key_reuse_free_stmts(body, &inner, known, out);
                }
            }
            _ => {}
        }
    }
}

fn probe_key_reuse_game(
    ir: &TypedIr,
    target: &str,
    group: &[proofoven_ir::freshness::KeyReuseFinding],
    attack_seed: u64,
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let mut game_opt = None;
    find_key_reuse_game_in(&ir.ast.items, &mut Vec::new(), target, &mut game_opt);
    let game = game_opt?;
    if game.has_base_or_patches {
        return None;
    }

    let mut known = BTreeSet::new();
    collect_key_reuse_known_names(&ir.ast.items, &mut known);
    let mut free_inputs = Vec::new();
    collect_key_reuse_free_stmts(
        &game.body,
        &BTreeSet::new(),
        &known,
        &mut free_inputs,
    );
    if free_inputs.is_empty() {
        return None;
    }

    let probe_params: Vec<Param> = free_inputs
        .iter()
        .map(|name| Param {
            name: name.clone(),
            ty: None,
            default: None,
            is_secparam: false,
            is_const: false,
        })
        .collect();
    let probe_fn = Spanned::new(
        TopDecl::Fn {
            attrs: Vec::new(),
            name: KEY_REUSE_SYNTH_FN.to_string(),
            params: probe_params,
            ret: None,
            cost: None,
            decreases: None,
            body: game.body.clone(),
        },
        game.span,
    );
    let mut augmented = ir.ast.clone();
    if !insert_key_reuse_probe_fn(&mut augmented.items, &game.path, &game.name, &probe_fn) {
        return None;
    }
    let mut session = build_eval_session(&augmented, attack_seed);
    let dispatch = if game.path.is_empty() {
        KEY_REUSE_SYNTH_FN.to_string()
    } else {
        format!("{}.{KEY_REUSE_SYNTH_FN}", game.path.join("."))
    };

    #[derive(Clone, Copy)]
    enum GamePlan {
        Pair(usize, usize),
        List,
    }
    let n = free_inputs.len();
    let mut plans: Vec<GamePlan> = Vec::new();
    if n == 1 {
        plans.push(GamePlan::List);
    } else if n >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                plans.push(GamePlan::Pair(i, j));
            }
        }
    }

    let relations = key_reuse_relations(group);
    let var_name = group.first().map(|f| f.var_name.as_str());
    let len_attempts: Vec<Option<usize>> = vec![
        Some(32),
        Some(16),
        Some(24),
        Some(20),
        Some(48),
        Some(64),
        None,
    ];
    for plan in plans {
        for relation in relations.iter().copied() {
            for len_attempt in len_attempts.iter().copied() {
                let verified = match plan {
                    GamePlan::Pair(i, j) => verify_key_reuse_trials(
                        &mut session,
                        &dispatch,
                        relation,
                        |rng| {
                            let len = len_attempt.unwrap_or_else(|| fresh_message_len(rng));
                            let m1 = fresh_random_bytes(rng, len);
                            let m2 = fresh_random_bytes(rng, len);
                            if m1 == m2 {
                                return None;
                            }
                            let mut args = Vec::with_capacity(n);
                            for idx in 0..n {
                                if idx == i {
                                    args.push(m1.clone());
                                } else if idx == j {
                                    args.push(m2.clone());
                                } else {
                                    let len = fresh_message_len(rng);
                                    args.push(fresh_random_bytes(rng, len));
                                }
                            }
                            Some((args, m1, m2))
                        },
                        rng,
                    ),
                    GamePlan::List => verify_key_reuse_trials(
                        &mut session,
                        &dispatch,
                        relation,
                        |rng| {
                            let len = len_attempt.unwrap_or_else(|| fresh_message_len(rng));
                            let m1 = fresh_random_bytes(rng, len);
                            let m2 = fresh_random_bytes(rng, len);
                            if m1 == m2 {
                                return None;
                            }
                            let args = vec![Value::List(vec![m1.clone(), m2.clone()])];
                            Some((args, m1, m2))
                        },
                        rng,
                    ),
                };
                if let Some((hits, data_bytes)) = verified {
                    return Some(build_key_reuse_witness(
                        &game.name,
                        game.span,
                        var_name,
                        relation,
                        hits,
                        KEY_REUSE_TRIALS,
                        (2 * KEY_REUSE_TRIALS) as u64,
                        data_bytes,
                    ));
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Arithmetic & AST Helpers
// ---------------------------------------------------------------------------

fn mod_inv_bigint(a: &BigInt, modulus: &BigInt) -> Option<BigInt> {
    use num_integer::Integer;
    use num_traits::{One, Zero};
    if *modulus <= BigInt::zero() {
        return None;
    }
    let a_norm = a.mod_floor(modulus);
    let eg = a_norm.extended_gcd(modulus);
    if !eg.gcd.is_one() {
        return None;
    }
    Some(eg.x.mod_floor(modulus))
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

#[cfg(test)]
mod scheme_role_tests {
    use super::*;

    #[test]
    fn unannotated_foo_gcm_custom_has_no_reusable_key_slot() {
        let schemes = BTreeMap::new();
        let key_param_slots = BTreeMap::new();
        assert_eq!(
            resolve_reusable_key_slot("FooGCM_Custom.encrypt", 3, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("hmac_evil", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("hkdf_evil", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("OTP.encrypt", 2, &schemes, &key_param_slots),
            (true, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("AES_GCM.encrypt", 3, &schemes, &key_param_slots),
            (false, Some(0))
        );
        assert_eq!(
            resolve_reusable_key_slot("AES_GCM.encrypt", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("HMAC", 2, &schemes, &key_param_slots),
            (false, Some(0))
        );
    }
}
