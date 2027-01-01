use proofoven_syntax::{Expr, ProtoStmt, Span, Spanned, Stmt, TopDecl};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::lower_protocol_irs;
use crate::types::{CorruptionMode, TypedIr};

// ---------------------------------------------------------------------------
// Gate 5: E_ADEQ_VACUOUS_PROTOCOL
// ---------------------------------------------------------------------------

#[derive(Default, Clone, Copy)]
struct FlowStatus {
    always_aborts: bool,
    produced_output: bool,
    abort_span: Option<Span>,
}

pub(super) fn gate5_vacuous_protocols(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    for decl in decls {
        if let TopDecl::Protocol { name, body, .. } = &decl.node {
            let flow = analyze_proto_flow(body);
            if flow.always_aborts && !flow.produced_output {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_VACUOUS_PROTOCOL",
                        OvenVerdict::Underbaked,
                        flow.abort_span.unwrap_or(decl.span),
                        format!(
                            "protocol '{name}' unconditionally aborts before producing any output or deliver (vacuous completeness failure)"
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair("Ensure an honest execution path reaches 'output' or 'deliver' without unconditionally aborting."),
                );
            }
        }
    }
}

fn analyze_proto_flow(stmts: &[Spanned<ProtoStmt>]) -> FlowStatus {
    let mut status = FlowStatus::default();
    let mut handler_count = 0usize;
    let mut aborting_handlers = 0usize;
    let mut handler_abort_span = None;

    for item in stmts {
        if status.always_aborts {
            break;
        }
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                let sub = analyze_proto_flow(body);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !status.produced_output {
                    status.always_aborts = true;
                    status.abort_span = sub.abort_span.or(Some(item.span));
                }
            }
            ProtoStmt::PartyBlock { body, .. } => {
                let sub = analyze_stmt_flow(body);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !status.produced_output {
                    status.always_aborts = true;
                    status.abort_span = sub.abort_span.or(Some(item.span));
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                handler_count += 1;
                let sub = analyze_stmt_flow(body);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !sub.produced_output {
                    aborting_handlers += 1;
                    handler_abort_span = handler_abort_span.or(sub.abort_span);
                }
            }
            ProtoStmt::Stmt(s) => {
                let sub = analyze_single_stmt_flow(s, item.span);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !status.produced_output {
                    status.always_aborts = true;
                    status.abort_span = sub.abort_span.or(Some(item.span));
                }
            }
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }

    if !status.always_aborts
        && !status.produced_output
        && handler_count > 0
        && aborting_handlers == handler_count
    {
        status.always_aborts = true;
        status.abort_span = handler_abort_span;
    }

    status
}

fn analyze_stmt_flow(stmts: &[Spanned<Stmt>]) -> FlowStatus {
    let mut status = FlowStatus::default();
    for s in stmts {
        if status.always_aborts {
            break;
        }
        let sub = analyze_single_stmt_flow(&s.node, s.span);
        if sub.produced_output {
            status.produced_output = true;
        }
        if sub.always_aborts && !status.produced_output {
            status.always_aborts = true;
            status.abort_span = sub.abort_span.or(Some(s.span));
        }
    }
    status
}

fn analyze_single_stmt_flow(stmt: &Stmt, span: Span) -> FlowStatus {
    match stmt {
        Stmt::Output(_) | Stmt::Deliver { .. } => FlowStatus {
            always_aborts: false,
            produced_output: true,
            abort_span: None,
        },
        Stmt::Abort(_) => FlowStatus {
            always_aborts: true,
            produced_output: false,
            abort_span: Some(span),
        },
        Stmt::Verify { cond: Spanned { node: Expr::Bool(false), .. }, .. } => FlowStatus {
            always_aborts: true,
            produced_output: false,
            abort_span: Some(span),
        },
        Stmt::If { then_branch, else_branch: Some(eb), .. } => {
            let t = analyze_stmt_flow(then_branch);
            let e = analyze_stmt_flow(eb);
            FlowStatus {
                always_aborts: t.always_aborts && e.always_aborts,
                produced_output: t.produced_output || e.produced_output,
                abort_span: t.abort_span.or(e.abort_span),
            }
        }
        Stmt::If { then_branch, else_branch: None, .. } => {
            let t = analyze_stmt_flow(then_branch);
            FlowStatus {
                always_aborts: false,
                produced_output: t.produced_output,
                abort_span: None,
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            analyze_stmt_flow(body)
        }
        Stmt::Match { arms, .. } => {
            if arms.is_empty() {
                return FlowStatus::default();
            }
            let flows: Vec<FlowStatus> = arms.iter().map(|(_, b)| analyze_stmt_flow(b)).collect();
            FlowStatus {
                always_aborts: flows.iter().all(|f| f.always_aborts),
                produced_output: flows.iter().any(|f| f.produced_output),
                abort_span: flows.iter().find_map(|f| f.abort_span),
            }
        }
        _ => FlowStatus::default(),
    }
}

// ---------------------------------------------------------------------------
// Gate 6: E_ADEQ_MOBILE_MISSING_ON_HEAL, W_MOBILE_ON_HEAL_NO_REFRESH
// ---------------------------------------------------------------------------

pub(super) fn gate6_mobile_corruption(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    for proto in lower_protocol_irs(&ir.ast) {
        let is_mobile = matches!(proto.corruption_mode, Some(CorruptionMode::Mobile { .. }));
        if is_mobile && proto.on_heal_hooks.is_empty() {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ADEQ_MOBILE_MISSING_ON_HEAL",
                    OvenVerdict::Underbaked,
                    proto.span,
                    format!(
                        "protocol '{}' declares a Mobile corruption threat model without an 'on_heal(...):' epoch-refresh / proactive key-resharing hook",
                        proto.name
                    ),
                )
                .with_cause(BurnCause::AdequacyCollapse)
                .with_repair(
                    "Add an 'on_heal(party):' hook that samples fresh randomness and refreshes or reshares secret state (e.g., 'sk[party] <-$ Z_q').",
                ),
            );
        }

        for hook in &proto.on_heal_hooks {
            if !hook.refreshes_state {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_MOBILE_ON_HEAL_NO_REFRESH",
                        hook.span,
                        format!(
                            "on_heal hook in protocol '{}' does not sample fresh randomness ('<-$') or perform a state update/resharing",
                            proto.name
                        ),
                    )
                    .with_repair(
                        "Refresh secret material inside 'on_heal' using fresh randomness ('<-$') or key resharing so a previously corrupted party cannot retain stale state.",
                    ),
                );
            }
        }
    }
}
