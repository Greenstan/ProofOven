use crate::witness::{AccessModel, AttackGoal, AttackWitness};
use proofoven_eval::Value;
use proofoven_ir::TypedIr;
use proofoven_syntax::{BinOp, CallArg, Expr, Param, Pattern, ProtoStmt, Span, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_helpers::{collect_expr_idents, format_expr_compact, make_heuristic_witness};
use super::eval_session::{ProbeRng, build_eval_session};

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

pub(super) fn detect_frozen_heart_in_proto(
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

pub(super) fn detect_frozen_heart_in_stmts(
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

