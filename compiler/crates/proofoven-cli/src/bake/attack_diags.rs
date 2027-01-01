use crate::common::LoadedFile;
use proofoven_cryptanalysis::AnalysisReport;
use proofoven_cryptanalysis::plugin_registry::PluginAuditReport;
use proofoven_cryptanalysis::targeted::ConcreteAuditReport;
use proofoven_cryptanalysis::trace_equiv::EquivVerdict;
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_pipeline::{Ac4CircuitReport, dedup_diagnostics, plugin_finding_to_diag};
use proofoven_syntax::Span;
use super::attack_format::TraceEquivItemReport;
use super::symbolic::SymbolicEnginePassOutput;
use super::symbolic_witness::symbolic_results_to_witnesses;

#[allow(clippy::too_many_arguments)]
pub(super) fn build_attack_merged_diags(
    stage1_error_diags: &[DiagnosticEnvelope],
    report: &Option<AnalysisReport>,
    plugin_report: &Option<PluginAuditReport>,
    ac4_reports: &[Ac4CircuitReport],
    equiv_results: &Option<Vec<TraceEquivItemReport>>,
    file_concrete_audit: &Option<ConcreteAuditReport>,
    bv_failed: bool,
    symbolic_pass: &Option<SymbolicEnginePassOutput>,
    loaded: &Option<LoadedFile>,
    sym_explicit: bool,
) -> Vec<DiagnosticEnvelope> {
    let mut merged_diags: Vec<DiagnosticEnvelope> = stage1_error_diags.to_vec();
    if let Some(r) = report {
        merged_diags.extend(r.diagnostics.clone());
        if r.diagnostics.is_empty() {
            for w in &r.witnesses {
                merged_diags.push(w.diagnostic.clone());
            }
        }
    }
    if let Some(pr) = plugin_report {
        for f in &pr.findings {
            let (d, _) = plugin_finding_to_diag(f);
            merged_diags.push(d);
        }
    }
    for rep in ac4_reports {
        match rep.status.as_str() {
            "over_constrained_unsat" => merged_diags.push(
                DiagnosticEnvelope::error(
                    "E_ZK_OVERCONSTRAINED_INCONSISTENT",
                    OvenVerdict::Burnt,
                    Span::default(),
                    format!("AC4 `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness),
            ),
            "under_constrained" => merged_diags.push(
                DiagnosticEnvelope::error(
                    "E_ZK_UNCONSTRAINED_WITNESS",
                    OvenVerdict::Burnt,
                    Span::default(),
                    format!("AC4 `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness),
            ),
            "invalid_prime" => merged_diags.push(DiagnosticEnvelope::error(
                "E_ZK_INVALID_MODULUS",
                OvenVerdict::Raw,
                Span::default(),
                format!("AC4 `{}`: {}", rep.target, rep.detail),
            )),
            "unknown" => merged_diags.push(DiagnosticEnvelope::warning(
                "W_ATTACK_INCONCLUSIVE",
                Span::default(),
                format!("AC4 `{}`: {}", rep.target, rep.detail),
            )),
            _ => {}
        }
    }
    if let Some(evs) = equiv_results {
        for item in evs {
            match &item.verdict {
                EquivVerdict::Distinguished(trace) => merged_diags.push(
                    DiagnosticEnvelope::error(
                        "E_CA_ATTACK_VERIFIED",
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "Trace equivalence distinguished for protocol `{}`: {}",
                            item.protocol, trace.summary
                        ),
                    )
                    .with_cause(BurnCause::AttackWitness),
                ),
                EquivVerdict::Inconclusive { reason, .. } => {
                    merged_diags.push(DiagnosticEnvelope::warning(
                        "W_ATTACK_INCONCLUSIVE",
                        Span::default(),
                        format!(
                            "Trace equivalence inconclusive for protocol `{}`: {reason}",
                            item.protocol
                        ),
                    ));
                }
                EquivVerdict::Equivalent { .. } => {}
            }
        }
    }
    if let Some(ca) = file_concrete_audit {
        merged_diags.extend(ca.diagnostics.clone());
        if ca.diagnostics.is_empty() {
            for w in &ca.witnesses {
                merged_diags.push(w.diagnostic.clone());
            }
        }
    }
    if bv_failed {
        merged_diags.push(DiagnosticEnvelope::error(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            Span::default(),
            "Bit-vector audit probe failed verification.".to_string(),
        ));
    }
    if let Some(sp) = symbolic_pass {
        let (_, sd) =
            symbolic_results_to_witnesses(sp, loaded.as_ref().map(|l| &l.ir), sym_explicit);
        merged_diags.extend(sd);
    }
    let merged_diags = dedup_diagnostics(merged_diags);
    merged_diags
}
