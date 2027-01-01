use proofoven_syntax::*;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{callee_base_name_of_call, extract_device_hint, lower_cohort_decls};

pub(super) fn check_admits_in_proof(
    thm_name: &str,
    level: Level,
    proof: &[Spanned<ProofItem>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => check_admits_in_proof(thm_name, level, body, diags),
            ProofItem::HopChain { hops, .. } => {
                for step in hops {
                    if step.strategy.kind == "admit" {
                        emit_admit_diag(thm_name, level, item.span, &step.strategy.detail, diags);
                    }
                }
            }
            ProofItem::ByStrategy(strat) if strat.kind == "admit" => {
                emit_admit_diag(thm_name, level, item.span, &strat.detail, diags);
            }
            ProofItem::Stmt(Stmt::Expr(e))
                if callee_base_name_of_call(&e.node) == Some("admit") =>
            {
                emit_admit_diag(thm_name, level, e.span, "admit()", diags);
            }
            _ => {}
        }
    }
}

fn emit_admit_diag(
    thm_name: &str,
    level: Level,
    span: Span,
    detail: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if level == Level::L3 {
        diags.push(
            DiagnosticEnvelope::error(
                "E_L3_ADMIT_FORBIDDEN",
                OvenVerdict::Underbaked,
                span,
                format!("unproved admit '{detail}' in '{thm_name}' is forbidden at level L3"),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair("Discharge this hop using a sound strategy (egg, reduce, bad_event, stat_tvd, hybrid, or lean)."),
        );
    } else if level == Level::L2 {
        let mut d = DiagnosticEnvelope::warning(
            "W_ADMIT_HOP",
            span,
            format!("open admit '{detail}' in '{thm_name}' leaves proof outline PAR-BAKED"),
        );
        d.verdict_impact = OvenVerdict::ParBaked;
        diags.push(d);
    }
}

// ---------------------------------------------------------------------------
// 5. GPU Fallback check
// ---------------------------------------------------------------------------

pub(super) fn is_gpu_hint(attrs: &[Attr]) -> bool {
    extract_device_hint(attrs).is_some_and(|h| h.eq_ignore_ascii_case("gpu"))
}

pub(super) fn proto_has_stateful_loop_or_send(stmts: &[Spanned<ProtoStmt>]) -> bool {
    stmts.iter().any(|item| match &item.node {
        ProtoStmt::SendArrow { .. } => true,
        ProtoStmt::ManualRound { body, .. }
        | ProtoStmt::LoopRound { body, .. }
        | ProtoStmt::Phase { body, .. } => proto_has_stateful_loop_or_send(body),
        ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
            stmts_have_stateful_loop_or_send(body)
        }
        ProtoStmt::Stmt(s) => stmt_has_stateful_loop_or_send(s),
        ProtoStmt::State(_) => false,
    })
}

pub(super) fn stmts_have_stateful_loop_or_send(stmts: &[Spanned<Stmt>]) -> bool {
    stmts.iter().any(|s| stmt_has_stateful_loop_or_send(&s.node))
}

fn stmt_has_stateful_loop_or_send(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::While { .. } | Stmt::Loop { .. } | Stmt::Send { .. } | Stmt::Recv { .. } => true,
        Stmt::For { body, .. } => stmts_have_stateful_loop_or_send(body),
        Stmt::If { then_branch, else_branch, .. } => {
            stmts_have_stateful_loop_or_send(then_branch)
                || else_branch.as_deref().is_some_and(stmts_have_stateful_loop_or_send)
        }
        Stmt::Match { arms, .. } => arms.iter().any(|(_, b)| stmts_have_stateful_loop_or_send(b)),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 6. W_MISSING_ZKP_VFY
// ---------------------------------------------------------------------------


pub(super) fn check_cohort_declarations(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in decls {
        let (owner_kind, owner_name, cohorts) = match &decl.node {
            TopDecl::Protocol { name, cohorts, .. } => {
                ("protocol", name.as_str(), cohorts.as_slice())
            }
            TopDecl::Functionality { name, cohorts, .. } => {
                ("functionality", name.as_str(), cohorts.as_slice())
            }
            _ => continue,
        };

        for cohort in lower_cohort_decls(cohorts) {
            if let (Some(size), Some(threshold)) = (cohort.size_const, cohort.threshold_const) {
                if threshold >= size {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_COHORT_THRESHOLD_EXCEEDS_SIZE",
                            OvenVerdict::Underbaked,
                            cohort.span,
                            format!(
                                "cohort '{}' in {owner_kind} '{owner_name}' has threshold {threshold} >= size {size}",
                                cohort.name
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Set threshold strictly smaller than cohort size (e.g., 0 < threshold < {size})."
                        )),
                    );
                } else if threshold == 0 {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_COHORT_ZERO_THRESHOLD",
                            cohort.span,
                            format!(
                                "cohort '{}' in {owner_kind} '{owner_name}' declares threshold 0",
                                cohort.name
                            ),
                        )
                        .with_repair(
                            "Specify a positive corruption threshold (1 <= threshold < size) or omit 'threshold:'.",
                        ),
                    );
                }
            } else if cohort.threshold_const == Some(0) {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_COHORT_ZERO_THRESHOLD",
                        cohort.span,
                        format!(
                            "cohort '{}' in {owner_kind} '{owner_name}' declares threshold 0",
                            cohort.name
                        ),
                    )
                    .with_repair(
                        "Specify a positive corruption threshold or omit 'threshold:'.",
                    ),
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 9. Abadi-Needham Principles 1-6 Static Protocol Lints & W_CBCMAC_VARLEN
//    (W_AN_ENC_WITHOUT_MAC, W_AN_MISSING_IDENTITY, W_AN_MISSING_FRESHNESS,
//     W_CBCMAC_VARLEN)
// ---------------------------------------------------------------------------

