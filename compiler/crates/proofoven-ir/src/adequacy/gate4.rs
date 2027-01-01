use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::*;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_expr_idents, format_expr, root_ident};
use crate::types::ProtoItem;

// ---------------------------------------------------------------------------
// Gate 4: E_ADEQ_SIM_ISOLATION_VIOLATION, E_ADEQ_UNDECLARED_ASSUMPTION, W_UNUSED_ASSUMPTION
// ---------------------------------------------------------------------------

pub(super) fn gate4_isolation_and_assumptions(
    decls: &[&Spanned<TopDecl>],
    _proto_map: &BTreeMap<&str, &ProtoItem>,
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 4a. Simulator isolation violation
    for decl in decls {
        if let TopDecl::Simulator { name, body, .. } = &decl.node {
            check_sim_isolation_stmts(name, body, diags);
        }
    }

    // 4b. Undeclared & unused assumptions on theorems and lemmas
    for decl in decls {
        let (name, headers, proof) = match &decl.node {
            TopDecl::Theorem { name, headers, proof, .. }
            | TopDecl::Lemma { name, headers, proof, .. } => (name, headers, proof),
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

fn check_sim_isolation_stmts(
    sim_name: &str,
    stmts: &[Spanned<Stmt>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => check_sim_isolation_expr(sim_name, &value.node, value.span, diags),
            Stmt::Sample { dist, .. } => check_sim_isolation_expr(sim_name, &dist.node, dist.span, diags),
            Stmt::Recv { source, .. } => check_sim_isolation_expr(sim_name, &source.node, source.span, diags),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
            }
            Stmt::Print(exprs) | Stmt::Log(exprs) => {
                for e in exprs {
                    check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                check_sim_isolation_expr(sim_name, &msg.node, msg.span, diags);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    check_sim_isolation_expr(sim_name, &a.value.node, a.value.span, diags);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
            }
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
            Stmt::For { iter, body, .. } => {
                check_sim_isolation_expr(sim_name, &iter.node, iter.span, diags);
                check_sim_isolation_stmts(sim_name, body, diags);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
                if let Some(ei) = expected_iters {
                    check_sim_isolation_expr(sim_name, &ei.node, ei.span, diags);
                }
                check_sim_isolation_stmts(sim_name, body, diags);
            }
            Stmt::Loop { body } => check_sim_isolation_stmts(sim_name, body, diags),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
                check_sim_isolation_stmts(sim_name, then_branch, diags);
                if let Some(eb) = else_branch {
                    check_sim_isolation_stmts(sim_name, eb, diags);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                check_sim_isolation_expr(sim_name, &scrutinee.node, scrutinee.span, diags);
                for (_, body) in arms {
                    check_sim_isolation_stmts(sim_name, body, diags);
                }
            }
            Stmt::StepRound { round } => {
                check_sim_isolation_expr(sim_name, &round.node, round.span, diags);
            }
            Stmt::Time { expr, iters, .. } => {
                check_sim_isolation_expr(sim_name, &expr.node, expr.span, diags);
                if let Some(it) = iters {
                    check_sim_isolation_expr(sim_name, &it.node, it.span, diags);
                }
            }
            Stmt::BigO { target, vary } => {
                check_sim_isolation_expr(sim_name, &target.node, target.span, diags);
                for (_, v) in vary {
                    check_sim_isolation_expr(sim_name, &v.node, v.span, diags);
                }
            }
        }
    }
}

fn check_sim_isolation_expr(
    sim_name: &str,
    expr: &Expr,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Field { base, field } => {
            if root_ident(&base.node) == Some("honest")
                && matches!(
                    field.as_str(),
                    "sk" | "input" | "inputs" | "secret" | "randomness" | "coins" | "witness" | "priv"
                )
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_SIM_ISOLATION_VIOLATION",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "simulator '{sim_name}' directly accesses honest party private value 'honest.{field}'"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Restrict the simulator to public messages, ideal-functionality leakage, and extracted adversary inputs."),
                );
            }
            check_sim_isolation_expr(sim_name, &base.node, base.span, diags);
        }
        Expr::Call { callee, using, args } => {
            check_sim_isolation_expr(sim_name, &callee.node, callee.span, diags);
            for (_, uexpr) in using {
                check_sim_isolation_expr(sim_name, &uexpr.node, uexpr.span, diags);
            }
            for a in args {
                check_sim_isolation_expr(sim_name, &a.value.node, a.value.span, diags);
            }
        }
        Expr::Index { base, index } => {
            check_sim_isolation_expr(sim_name, &base.node, base.span, diags);
            check_sim_isolation_expr(sim_name, &index.node, index.span, diags);
        }
        Expr::Slice { base, start, end } => {
            check_sim_isolation_expr(sim_name, &base.node, base.span, diags);
            if let Some(s) = start {
                check_sim_isolation_expr(sim_name, &s.node, s.span, diags);
            }
            if let Some(e) = end {
                check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_sim_isolation_expr(sim_name, &start.node, start.span, diags);
            check_sim_isolation_expr(sim_name, &end.node, end.span, diags);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            check_sim_isolation_expr(sim_name, &expr.node, expr.span, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_sim_isolation_expr(sim_name, &lhs.node, lhs.span, diags);
            check_sim_isolation_expr(sim_name, &rhs.node, rhs.span, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_sim_isolation_expr(sim_name, &x.node, x.span, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                check_sim_isolation_expr(sim_name, &k.node, k.span, diags);
                check_sim_isolation_expr(sim_name, &v.node, v.span, diags);
            }
        }
        Expr::ListComp {
            elem,
            iter,
            filter,
            ..
        }
        | Expr::SetComp {
            elem,
            iter,
            filter,
            ..
        } => {
            check_sim_isolation_expr(sim_name, &iter.node, iter.span, diags);
            check_sim_isolation_expr(sim_name, &elem.node, elem.span, diags);
            if let Some(f) = filter {
                check_sim_isolation_expr(sim_name, &f.node, f.span, diags);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            check_sim_isolation_stmts(sim_name, stmts, diags);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
            check_sim_isolation_expr(sim_name, &then_expr.node, then_expr.span, diags);
            check_sim_isolation_expr(sim_name, &else_expr.node, else_expr.span, diags);
        }
        Expr::Realizes { proto, func } => {
            check_sim_isolation_expr(sim_name, &proto.node, proto.span, diags);
            check_sim_isolation_expr(sim_name, &func.node, func.span, diags);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            check_sim_isolation_expr(sim_name, &construction.node, construction.span, diags);
            check_sim_isolation_expr(sim_name, &ideal.node, ideal.span, diags);
            if let Some(sim) = simulator {
                check_sim_isolation_expr(sim_name, &sim.node, sim.span, diags);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => {}
    }
}

pub(super) fn collect_assumption_atoms(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Binary { op: BinOp::BitOr, lhs, rhs } => {
            collect_assumption_atoms(&lhs.node, out);
            collect_assumption_atoms(&rhs.node, out);
        }
        _ => out.push(format_expr(expr)),
    }
}

fn assump_matches(declared: &str, used: &str) -> bool {
    if declared == used {
        return true;
    }
    let d_head = assump_head(declared);
    let u_head = assump_head(used);
    if d_head == u_head {
        return true;
    }
    let d_tail = d_head.rsplit('.').next().unwrap_or(d_head);
    let u_tail = u_head.rsplit('.').next().unwrap_or(u_head);
    d_tail == u_tail
}

fn assump_head(s: &str) -> &str {
    s.split('(').next().unwrap_or(s).trim()
}

fn collect_proof_assump_usage(
    proof: &[Spanned<ProofItem>],
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    reduced: &mut Vec<(String, Span)>,
    consumed: &mut BTreeSet<String>,
) {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                collect_proof_assump_usage(body, lemma_assumps, reduced, consumed);
            }
            ProofItem::HopChain { hops, .. } => {
                for h in hops {
                    record_strategy_usage(&h.strategy, item.span, lemma_assumps, reduced, consumed);
                    if let Some(loss) = &h.loss {
                        collect_expr_idents(&loss.node, consumed);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                record_strategy_usage(strat, item.span, lemma_assumps, reduced, consumed);
            }
            ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
        }
    }
}

fn record_strategy_usage(
    strat: &HopStrategy,
    span: Span,
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    reduced: &mut Vec<(String, Span)>,
    consumed: &mut BTreeSet<String>,
) {
    if strat.kind == "reduce" {
        let name = if !strat.detail.is_empty() {
            strat.detail.clone()
        } else if let Some(first) = strat.args.first() {
            format_expr(&first.node)
        } else {
            String::new()
        };
        if !name.is_empty() {
            consumed.insert(name.clone());
            reduced.push((name, span));
        }
    }
    // If strategy invokes a lemma (e.g., `using single_round_ddh_rerand`), pull its assumptions.
    if !strat.detail.is_empty() {
        if let Some(assumps) = lemma_assumps.get(strat.detail.trim()) {
            for a in assumps {
                consumed.insert(a.clone());
            }
        }
    }
    for a in &strat.args {
        let mut idents = BTreeSet::new();
        collect_expr_idents(&a.node, &mut idents);
        for id in idents {
            if let Some(assumps) = lemma_assumps.get(&id) {
                for la in assumps {
                    consumed.insert(la.clone());
                }
            }
            consumed.insert(id);
        }
    }
}
