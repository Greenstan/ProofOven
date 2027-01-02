//! Pure plugin diagnostic conversion, unified information-flow diagnostic
//! conversion, and ZK/AC4 circuit bake checks.

use crate::ac4_audit::{run_ac4_zk_audit, Ac4CircuitReport};
use crate::diags::combine_verdict;
use proofoven_cryptanalysis::plugin_registry::{DetectorRegistry, PluginFinding};
use proofoven_cryptanalysis::{
    AccessModel, AnalysisReport, AttackGoal, AttackOptions, AttackWitness,
};
use proofoven_ir::diag_registry::lookup_diagnostic;
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_prover::InfoFlowReport;
use proofoven_syntax::{SourceFile, Span, Spanned, TopDecl};

pub fn ast_has_user_plugins(items: &[Spanned<TopDecl>]) -> bool {
    for item in items {
        match &item.node {
            TopDecl::Detector { .. } | TopDecl::AttackModel { .. } => return true,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if ast_has_user_plugins(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub fn registered_plugin_diag_code(code: &str, is_error: bool) -> String {
    if lookup_diagnostic(code).is_some() {
        code.to_string()
    } else if is_error {
        "E_DET_USER_PLUGIN".to_string()
    } else {
        "W_HEURISTIC_FINDING".to_string()
    }
}

pub fn plugin_finding_to_diag(f: &PluginFinding) -> (DiagnosticEnvelope, bool) {
    let sev_low = f.severity.trim().to_ascii_lowercase();
    let is_error = matches!(sev_low.as_str(), "error" | "critical" | "burnt");
    let code = registered_plugin_diag_code(&f.code, is_error);
    let msg = format!("[plugin `{}` on `{}`] {}", f.strategy_id, f.target, f.message);
    let mut d = if is_error {
        DiagnosticEnvelope::error(code, OvenVerdict::Burnt, Span::default(), msg)
            .with_cause(BurnCause::AttackWitness)
    } else if matches!(sev_low.as_str(), "info" | "note") {
        let mut note = DiagnosticEnvelope::warning(code, Span::default(), msg);
        note.severity = Severity::Note;
        note
    } else {
        DiagnosticEnvelope::warning(code, Span::default(), msg)
    };
    if let Some(ref hint) = f.repair_hint
        && !hint.is_empty()
    {
        d = d.with_repair(hint.clone());
    }
    (d, is_error)
}

/// Convert an `InfoFlowReport` into unified `DiagnosticEnvelope` records.
pub fn infoflow_report_to_diags(report: &InfoFlowReport) -> Vec<DiagnosticEnvelope> {
    report
        .findings
        .iter()
        .map(|f| {
            let msg = format!(
                "[protocol `{}`] secret `{}` flows to sink `{}`: {} (hint: {})",
                f.protocol, f.variable, f.sink, f.message, f.repair_hint
            );
            if f.code == "E_INFOFLOW_SECRET_LEAK" {
                DiagnosticEnvelope::error(&f.code, OvenVerdict::Underbaked, f.span, msg)
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair(f.repair_hint.clone())
            } else {
                DiagnosticEnvelope::warning(&f.code, f.span, msg)
            }
        })
        .collect()
}

/// Execute AC4 linear-first F_p solver + `UnderConstrainedCircuitDetector`
/// on every `zk_tx` / `@circuit` declaration inside `oven bake`.
pub fn run_zk_bake_checks(
    ast: &SourceFile,
    ir: &TypedIr,
    attack_opts: AttackOptions,
    analysis: &mut AnalysisReport,
) -> Vec<Ac4CircuitReport> {
    let ac4_reports = run_ac4_zk_audit(ast);
    for rep in &ac4_reports {
        let span = ir
            .zktx_items
            .iter()
            .find(|z| z.name == rep.target)
            .map(|z| z.span)
            .unwrap_or_default();
        match rep.status.as_str() {
            "over_constrained_unsat" => {
                let diag = DiagnosticEnvelope::error(
                    "E_ZK_OVERCONSTRAINED_INCONSISTENT",
                    OvenVerdict::Burnt,
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(
                    "Fix the contradictory `require:` constraints so a valid witness exists.",
                );
                let witness = AttackWitness {
                    attack_id: "ZK-AC4-UNSAT".to_string(),
                    attack_class: "ZkOverConstrainedUnsat".to_string(),
                    target_name: rep.target.clone(),
                    summary: rep.detail.clone(),
                    reexecuted_verified: true,
                    trace_steps: vec![format!(
                        "AC4 over F_{} proved `require:` system unsatisfiable (rows {:?})",
                        rep.prime, rep.unsat_row_indices
                    )],
                    recovered_secret: None,
                    observed_advantage: Some(1.0),
                    claimed_bound: Some(0.0),
                    goal: Some(AttackGoal::SoundnessBreak),
                    access_model: Some(AccessModel::StaticAudit),
                    queries: None,
                    data_bytes: None,
                    repair_recipe: vec![
                        "Fix the contradictory `require:` constraints so a valid witness exists."
                            .to_string(),
                    ],
                    diagnostic: diag.clone(),
                };
                analysis.witnesses.push(witness);
                analysis.diagnostics.push(diag);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            }
            "under_constrained" => {
                let diag = DiagnosticEnvelope::error(
                    "E_ZK_UNCONSTRAINED_WITNESS",
                    OvenVerdict::Burnt,
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(format!(
                    "Constrain free private witness variable(s) [{}] in `require:`.",
                    rep.free_vars.join(", ")
                ));
                let witness = AttackWitness {
                    attack_id: "ZK-AC4-UNDERCONSTRAINED".to_string(),
                    attack_class: "ZkUnderConstrained".to_string(),
                    target_name: rep.target.clone(),
                    summary: rep.detail.clone(),
                    reexecuted_verified: true,
                    trace_steps: vec![format!(
                        "AC4 over F_{} found distinct witnesses w1 != w2 for free vars [{}]",
                        rep.prime,
                        rep.free_vars.join(", ")
                    )],
                    recovered_secret: None,
                    observed_advantage: Some(1.0),
                    claimed_bound: Some(0.0),
                    goal: Some(AttackGoal::SoundnessBreak),
                    access_model: Some(AccessModel::StaticAudit),
                    queries: None,
                    data_bytes: None,
                    repair_recipe: vec![format!(
                        "Constrain free private witness variable(s) [{}] in `require:`.",
                        rep.free_vars.join(", ")
                    )],
                    diagnostic: diag.clone(),
                };
                analysis.witnesses.push(witness);
                analysis.diagnostics.push(diag);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            }
            "invalid_prime" => {
                let diag = DiagnosticEnvelope::error(
                    "E_ZK_INVALID_MODULUS",
                    OvenVerdict::Raw,
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                )
                .with_repair(
                    "Declare a prime field modulus p >= 2 (e.g., 2, 65537, BN254, BLS12-381).",
                );
                analysis.diagnostics.push(diag);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Raw);
            }
            "unknown" => {
                let diag = DiagnosticEnvelope::warning(
                    "W_ATTACK_INCONCLUSIVE",
                    span,
                    format!("zk_tx `{}`: {}", rep.target, rep.detail),
                );
                analysis.diagnostics.push(diag);
            }
            _ => {}
        }
    }

    if !ir.zktx_items.is_empty() || !ac4_reports.is_empty() {
        let registry = DetectorRegistry::with_builtins();
        let zk_plugin_report =
            registry.run_filtered_many_with_options(ast, ir, Some("zk"), &[], Some(attack_opts));
        for f in &zk_plugin_report.findings {
            let (diag, is_error) = plugin_finding_to_diag(f);
            if is_error {
                let witness = AttackWitness {
                    attack_id: format!("ZK-{}", f.code),
                    attack_class: "ZkCircuitDefect".to_string(),
                    target_name: f.target.clone(),
                    summary: format!("[{}] {}", f.strategy_id, f.message),
                    reexecuted_verified: false,
                    trace_steps: vec![format!(
                        "ZK detector `{}` flagged `{}`: {}",
                        f.strategy_id, f.target, f.message
                    )],
                    recovered_secret: None,
                    observed_advantage: Some(1.0),
                    claimed_bound: Some(0.0),
                    goal: Some(AttackGoal::SoundnessBreak),
                    access_model: Some(AccessModel::StaticAudit),
                    queries: None,
                    data_bytes: None,
                    repair_recipe: f
                        .repair_hint
                        .iter()
                        .filter(|h| !h.is_empty())
                        .cloned()
                        .collect(),
                    diagnostic: diag.clone(),
                };
                analysis.witnesses.push(witness);
                analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            }
            analysis.diagnostics.push(diag);
        }
    }
    ac4_reports
}

#[cfg(test)]
mod tests {
    use super::*;
    use proofoven_prover::InfoFlowFinding;

    #[test]
    fn infoflow_report_to_diags_preserves_qualified_protocol() {
        let report = InfoFlowReport {
            ok: false,
            secret_vars: vec!["sk".to_string()],
            declassified_vars: Vec::new(),
            findings: vec![InfoFlowFinding {
                code: "E_INFOFLOW_SECRET_LEAK".to_string(),
                protocol: "ModA.P".to_string(),
                variable: "sk".to_string(),
                sink: "Alice -> Bob".to_string(),
                message: "leaks in ModA.P".to_string(),
                repair_hint: "encrypt sk".to_string(),
                span: Span::default(),
            }],
        };
        let diags = infoflow_report_to_diags(&report);
        assert_eq!(diags.len(), 1);
        assert!(
            diags[0].message.contains("[protocol `ModA.P`]"),
            "unexpected diagnostic message: {}",
            diags[0].message
        );
    }
}
