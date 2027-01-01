use crate::render::RenderConfig;
use proofoven_cryptanalysis::trace_equiv::{DistinguishKind, EquivVerdict};
use proofoven_pipeline::Ac4CircuitReport;

#[derive(Debug, Clone, serde::Serialize)]
pub(super) struct TraceEquivItemReport {
    pub(super) protocol: String,
    pub(super) status: String,
    pub(super) verdict: EquivVerdict,
}

pub(super) fn format_trace_equiv_lines(items: &[TraceEquivItemReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.2 Observational / Trace Equivalence ({} protocol(s))",
        items.len()
    ))];
    for item in items {
        match &item.verdict {
            EquivVerdict::Equivalent {
                nodes_explored,
                max_depth_reached,
                states_pruned_por,
                static_checks,
            } => {
                lines.push(format!(
                    "  {} `{}` — EQUIVALENT (nodes={nodes_explored}, depth={max_depth_reached}, por_pruned={states_pruned_por}, static_checks={static_checks})",
                    cfg.emerald("✓"),
                    cfg.cyan(&item.protocol)
                ));
            }
            EquivVerdict::Distinguished(trace) => {
                lines.push(format!(
                    "  {} `{}` — DISTINGUISHED (reexecuted_verified={}, nodes={})",
                    cfg.crimson("✗"),
                    cfg.cyan(&item.protocol),
                    trace.reexecuted_verified,
                    trace.nodes_explored
                ));
                lines.push(format!("    Summary : {}", trace.summary));
                match &trace.kind {
                    DistinguishKind::StaticEquivalence(w) => {
                        lines.push(format!(
                            "    Test    : {} (L: {} | R: {})",
                            w.test, w.left_outcome, w.right_outcome
                        ));
                    }
                    DistinguishKind::BranchDivergence {
                        thread_id,
                        reason,
                        left_passed,
                        right_passed,
                    } => {
                        lines.push(format!(
                            "    Branch  : thread `{thread_id}` {reason} (L={left_passed}, R={right_passed})"
                        ));
                    }
                    DistinguishKind::InputPatternDivergence {
                        thread_id,
                        recipe,
                        left_matched,
                        right_matched,
                    } => {
                        lines.push(format!(
                            "    Input   : thread `{thread_id}` recipe `{recipe}` (L={left_matched}, R={right_matched})"
                        ));
                    }
                }
                for (i, step) in trace.steps.iter().enumerate() {
                    lines.push(format!(
                        "    Step #{}: [{} | {}] {}",
                        i + 1,
                        step.thread_id,
                        step.action_kind,
                        step.detail
                    ));
                }
            }
            EquivVerdict::Inconclusive {
                reason,
                nodes_explored,
            } => {
                lines.push(format!(
                    "  {} `{}` — INCONCLUSIVE (nodes={nodes_explored}): {reason}",
                    cfg.amber("?"),
                    cfg.cyan(&item.protocol)
                ));
            }
        }
    }
    lines
}

pub(super) fn format_ac4_lines(reports: &[Ac4CircuitReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.4b Linear-First AC4 F_p Verifier ({} circuit(s))",
        reports.len()
    ))];
    for rep in reports {
        let icon = match rep.status.as_str() {
            "uniquely_determined" => cfg.emerald("✓"),
            "under_constrained" | "over_constrained_unsat" | "invalid_prime" => cfg.crimson("✗"),
            _ => cfg.amber("?"),
        };
        lines.push(format!(
            "  {icon} `{}` (F_{}, {} constraint(s)) — {}",
            cfg.cyan(&rep.target),
            rep.prime,
            rep.constraint_count,
            rep.detail
        ));
        if let (Some(w1), Some(w2)) = (&rep.witness_1, &rep.witness_2) {
            lines.push(format!("    w1: {w1:?}"));
            lines.push(format!("    w2: {w2:?}"));
        }
    }
    lines
}
