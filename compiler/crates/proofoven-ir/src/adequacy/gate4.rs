use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::*;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_expr_idents, collect_pattern_idents, format_expr};
use crate::types::ProtoItem;

use super::gate4_assump::{assump_matches, collect_assumption_atoms, collect_proof_assump_usage};

// ---------------------------------------------------------------------------
// Gate 4: E_ADEQ_SIM_ISOLATION_VIOLATION, E_ADEQ_UNDECLARED_ASSUMPTION, W_UNUSED_ASSUMPTION
// ---------------------------------------------------------------------------

pub(super) fn gate4_isolation_and_assumptions(
    decls: &[&Spanned<TopDecl>],
    _proto_map: &BTreeMap<&str, &ProtoItem>,
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 4a. Simulator isolation violation (tracks aliases, containers, bracket indexing, all fields)
    for decl in decls {
        match &decl.node {
            TopDecl::Simulator { name, body, .. } => {
                let mut honest_aliases = BTreeSet::new();
                honest_aliases.insert("honest".to_string());
                check_sim_isolation_stmts(name, body, &mut honest_aliases, diags);
            }
            TopDecl::Theorem { name, proof, .. } | TopDecl::Lemma { name, proof, .. } => {
                check_sim_isolation_proof_cases(name, proof, diags);
            }
            _ => {}
        }
    }

    // 4b. Undeclared & unused assumptions on theorems and lemmas
    for decl in decls {
        let (name, headers, proof) = match &decl.node {
            TopDecl::Theorem {
                name,
                headers,
                proof,
                ..
            }
            | TopDecl::Lemma {
                name,
                headers,
                proof,
                ..
            } => (name, headers, proof),
            _ => continue,
        };

        let mut declared_assumps: Vec<(String, Span)> = Vec::new();
        for a in &headers.assuming {
            let mut atoms = Vec::new();
            collect_assumption_atoms(&a.node, &mut atoms);
            for atom in atoms {
                declared_assumps.push((atom, a.span));
            }
        }

        let mut declared_reqs: Vec<String> = Vec::new();
        for r in &headers.requires {
            collect_assumption_atoms(&r.node, &mut declared_reqs);
        }

        let mut reduced: Vec<(String, Span)> = Vec::new();
        let mut consumed_texts: BTreeSet<String> = BTreeSet::new();
        collect_proof_assump_usage(proof, lemma_assumps, &mut reduced, &mut consumed_texts);

        for (used, span) in &reduced {
            let in_assump = declared_assumps.iter().any(|(d, _)| assump_matches(d, used));
            let in_req = declared_reqs.iter().any(|d| assump_matches(d, used));
            if !in_assump && !in_req {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_UNDECLARED_ASSUMPTION",
                        OvenVerdict::Underbaked,
                        *span,
                        format!(
                            "proof of '{name}' reduces to assumption '{used}', which is not declared in its 'assuming' header"
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair(format!("Add '{used}' to the 'assuming' header of '{name}'.")),
                );
            }
        }

        if !proof.is_empty() {
            for (decl_a, span) in &declared_assumps {
                let used = reduced.iter().any(|(u, _)| assump_matches(decl_a, u))
                    || consumed_texts.iter().any(|c| assump_matches(decl_a, c));
                if !used {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_UNUSED_ASSUMPTION",
                            *span,
                            format!(
                                "assumption '{decl_a}' declared on '{name}' is never consumed by any reduction hop or lemma"
                            ),
                        )
                        .with_repair(format!("Remove '{decl_a}' from 'assuming' or cite it in a reduction hop.")),
                    );
                }
            }
        }
    }
}

fn is_honest_ident(id: &str, aliases: &BTreeSet<String>) -> bool {
    id == "honest" || id == "honest_input" || aliases.contains(id)
}

fn check_sim_isolation_proof_cases(
    owner_name: &str,
    items: &[Spanned<ProofItem>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        if let ProofItem::Case { using, body, .. } = &item.node {
            if let Some(sim_expr) = using {
                let sim_name = format_expr(&sim_expr.node);
                let mut aliases = BTreeSet::new();
                aliases.insert("honest".to_string());
                let mut stmts = Vec::new();
                for sub in body {
                    if let ProofItem::Stmt(st) = &sub.node {
                        stmts.push(Spanned::new(st.clone(), sub.span));
                    }
                }
                if !stmts.is_empty() {
                    let label = format!("{owner_name}::{sim_name}");
                    check_sim_isolation_stmts(&label, &stmts, &mut aliases, diags);
                }
            }
            check_sim_isolation_proof_cases(owner_name, body, diags);
        }
    }
}

fn expr_reaches_honest(expr: &Expr, aliases: &BTreeSet<String>) -> bool {
    let mut ids = BTreeSet::new();
    collect_expr_idents(expr, &mut ids);
    ids.iter().any(|id| is_honest_ident(id, aliases))
}

fn emit_sim_isolation(
    sim_name: &str,
    access: &str,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    diags.push(
        DiagnosticEnvelope::error(
            "E_ADEQ_SIM_ISOLATION_VIOLATION",
            OvenVerdict::Underbaked,
            span,
            format!(
                "simulator '{sim_name}' directly accesses honest party private value '{access}'"
            ),
        )
        .with_cause(BurnCause::SecretEscape)
        .with_repair("Restrict the simulator to public messages, ideal-functionality leakage, and extracted adversary inputs."),
    );
}

fn check_sim_isolation_stmts(
    sim_name: &str,
    stmts: &[Spanned<Stmt>],
    aliases: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                let is_pure_alias =
                    matches!(&value.node, Expr::Ident(id) if id == "honest" || aliases.contains(id))
                        || matches!(
                            &value.node,
                            Expr::List(_) | Expr::Tuple(_) | Expr::Map(_) | Expr::Set(_)
                        );
                check_sim_isolation_expr_inner(
                    sim_name,
                    &value.node,
                    value.span,
                    aliases,
                    is_pure_alias,
                    diags,
                );
                let reaches = expr_reaches_honest(&value.node, aliases);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    if b == "_" {
                        continue;
                    }
                    if reaches {
                        aliases.insert(b);
                    } else if b != "honest" {
                        aliases.remove(&b);
                    }
                }
            }
            Stmt::Sample { dist, .. } => {
                check_sim_isolation_expr(sim_name, &dist.node, dist.span, aliases, diags)
            }
            Stmt::Recv { source, .. } => {
                check_sim_isolation_expr(sim_name, &source.node, source.span, aliases, diags)
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, aliases, diags);
            }
            Stmt::Print(exprs) | Stmt::Log(exprs) => {
                for e in exprs {
                    check_sim_isolation_expr(sim_name, &e.node, e.span, aliases, diags);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                check_sim_isolation_expr(sim_name, &e.node, e.span, aliases, diags);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                check_sim_isolation_expr(sim_name, &msg.node, msg.span, aliases, diags);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    check_sim_isolation_expr(sim_name, &a.value.node, a.value.span, aliases, diags);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                check_sim_isolation_expr(sim_name, &e.node, e.span, aliases, diags);
            }
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
            Stmt::For { iter, body, .. } => {
                check_sim_isolation_expr(sim_name, &iter.node, iter.span, aliases, diags);
                let mut inner = aliases.clone();
                check_sim_isolation_stmts(sim_name, body, &mut inner, diags);
                aliases.extend(inner);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, aliases, diags);
                if let Some(ei) = expected_iters {
                    check_sim_isolation_expr(sim_name, &ei.node, ei.span, aliases, diags);
                }
                let mut inner = aliases.clone();
                check_sim_isolation_stmts(sim_name, body, &mut inner, diags);
                aliases.extend(inner);
            }
            Stmt::Loop { body } => {
                let mut inner = aliases.clone();
                check_sim_isolation_stmts(sim_name, body, &mut inner, diags);
                aliases.extend(inner);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, aliases, diags);
                let mut te = aliases.clone();
                check_sim_isolation_stmts(sim_name, then_branch, &mut te, diags);
                let mut ee = aliases.clone();
                if let Some(eb) = else_branch {
                    check_sim_isolation_stmts(sim_name, eb, &mut ee, diags);
                }
                aliases.extend(te);
                aliases.extend(ee);
            }
            Stmt::Match { scrutinee, arms } => {
                check_sim_isolation_expr(sim_name, &scrutinee.node, scrutinee.span, aliases, diags);
                let base = aliases.clone();
                for (_, body) in arms {
                    let mut ae = base.clone();
                    check_sim_isolation_stmts(sim_name, body, &mut ae, diags);
                    aliases.extend(ae);
                }
            }
            Stmt::StepRound { round } => {
                check_sim_isolation_expr(sim_name, &round.node, round.span, aliases, diags);
            }
            Stmt::Time { expr, iters, .. } => {
                check_sim_isolation_expr(sim_name, &expr.node, expr.span, aliases, diags);
                if let Some(it) = iters {
                    check_sim_isolation_expr(sim_name, &it.node, it.span, aliases, diags);
                }
            }
            Stmt::BigO { target, vary } => {
                check_sim_isolation_expr(sim_name, &target.node, target.span, aliases, diags);
                for (_, v) in vary {
                    check_sim_isolation_expr(sim_name, &v.node, v.span, aliases, diags);
                }
            }
        }
    }
}

fn check_sim_isolation_expr(
    sim_name: &str,
    expr: &Expr,
    span: Span,
    aliases: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    check_sim_isolation_expr_inner(sim_name, expr, span, aliases, false, diags);
}

fn check_sim_isolation_expr_inner(
    sim_name: &str,
    expr: &Expr,
    span: Span,
    aliases: &BTreeSet<String>,
    allow_container_alias: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Field { base, field } => {
            if expr_reaches_honest(&base.node, aliases) {
                emit_sim_isolation(sim_name, &format!("{}.{field}", format_expr(&base.node)), span, diags);
                return;
            }
            check_sim_isolation_expr(sim_name, &base.node, base.span, aliases, diags);
        }
        Expr::Index { base, index } => {
            if expr_reaches_honest(&base.node, aliases) {
                emit_sim_isolation(sim_name, &format!("{}[{}]", format_expr(&base.node), format_expr(&index.node)), span, diags);
                return;
            }
            check_sim_isolation_expr(sim_name, &base.node, base.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &index.node, index.span, aliases, diags);
        }
        Expr::Ident(id) => {
            if !allow_container_alias && is_honest_ident(id, aliases) {
                emit_sim_isolation(sim_name, id, span, diags);
            }
        }
        Expr::Call { callee, using, args } => {
            check_sim_isolation_expr(sim_name, &callee.node, callee.span, aliases, diags);
            for (_, uexpr) in using {
                check_sim_isolation_expr(sim_name, &uexpr.node, uexpr.span, aliases, diags);
            }
            for a in args {
                check_sim_isolation_expr(sim_name, &a.value.node, a.value.span, aliases, diags);
            }
        }
        Expr::Slice { base, start, end, .. } => {
            if expr_reaches_honest(&base.node, aliases) {
                emit_sim_isolation(sim_name, &format_expr(expr), span, diags);
                return;
            }
            check_sim_isolation_expr(sim_name, &base.node, base.span, aliases, diags);
            if let Some(s) = start {
                check_sim_isolation_expr(sim_name, &s.node, s.span, aliases, diags);
            }
            if let Some(e) = end {
                check_sim_isolation_expr(sim_name, &e.node, e.span, aliases, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_sim_isolation_expr(sim_name, &start.node, start.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &end.node, end.span, aliases, diags);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            check_sim_isolation_expr(sim_name, &expr.node, expr.span, aliases, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_sim_isolation_expr(sim_name, &lhs.node, lhs.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &rhs.node, rhs.span, aliases, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_sim_isolation_expr_inner(sim_name, &x.node, x.span, aliases, allow_container_alias, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                check_sim_isolation_expr_inner(sim_name, &k.node, k.span, aliases, allow_container_alias, diags);
                check_sim_isolation_expr_inner(sim_name, &v.node, v.span, aliases, allow_container_alias, diags);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            check_sim_isolation_expr(sim_name, &iter.node, iter.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &elem.node, elem.span, aliases, diags);
            if let Some(f) = filter {
                check_sim_isolation_expr(sim_name, &f.node, f.span, aliases, diags);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            check_sim_isolation_expr(sim_name, &e.node, e.span, aliases, diags);
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            let mut inner = aliases.clone();
            check_sim_isolation_stmts(sim_name, stmts, &mut inner, diags);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_sim_isolation_expr(sim_name, &cond.node, cond.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &then_expr.node, then_expr.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &else_expr.node, else_expr.span, aliases, diags);
        }
        Expr::Realizes { proto, func } => {
            check_sim_isolation_expr(sim_name, &proto.node, proto.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &func.node, func.span, aliases, diags);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            check_sim_isolation_expr(sim_name, &construction.node, construction.span, aliases, diags);
            check_sim_isolation_expr(sim_name, &ideal.node, ideal.span, aliases, diags);
            if let Some(sim) = simulator {
                check_sim_isolation_expr(sim_name, &sim.node, sim.span, aliases, diags);
            }
        }
        Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Str(_) | Expr::Bits { .. } | Expr::HexBytes(_) => {}
    }
}
