use crate::common::LoadedFile;
use crate::render::RenderConfig;
use proofoven_cryptanalysis::AnalysisReport;
use proofoven_cryptanalysis::plugin_registry::PluginAuditReport;
use proofoven_cryptanalysis::symbolic_msr::MsrVerdict;
use proofoven_cryptanalysis::symmetric_trails::{ActiveSBoxBoundCert, SBoxReport};
use proofoven_cryptanalysis::targeted::ConcreteAuditReport;
use proofoven_cryptanalysis::trace_equiv::EquivVerdict;
use proofoven_engines::EngineVerdictKind;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_pipeline::{Ac4CircuitReport, combine_verdict, dedup_diagnostics};
use std::time::Instant;
use super::attack_diags::build_attack_merged_diags;
use super::attack_format::TraceEquivItemReport;
use super::concrete_emit::concrete_exit_code;
use super::probes::BvAuditProbe;
use super::symbolic::{
    SymbolicEnginePassOutput,
    symbolic_exit6_label,
    symbolic_result_has_security_header,
};

pub(super) struct AttackFinalOutcome {
    pub(super) verdict: OvenVerdict,
    pub(super) exit_code: i32,
    pub(super) ok: bool,
    pub(super) json_verdict: serde_json::Value,
    pub(super) card_title: &'static str,
    pub(super) badge: String,
    pub(super) border_rgb: (u8, u8, u8),
    pub(super) result_label: String,
    pub(super) horizon_override: Option<String>,
    pub(super) has_findings: bool,
    pub(super) has_inconclusive: bool,
    pub(super) diagnostics: Vec<DiagnosticEnvelope>,
    pub(super) sym_exit6: Option<&'static str>,
    pub(super) sym_has_disagreement: bool,
    pub(super) sym_has_unavailable: bool,
    pub(super) sym_has_illformed: bool,
    pub(super) has_l1_burnt: bool,
    pub(super) has_l1_inconclusive: bool,
    pub(super) has_l1_warnings: bool,
    pub(super) has_ac4_invalid_prime: bool,
    pub(super) stage1_error_diags: Vec<DiagnosticEnvelope>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compute_attack_outcome(
    loaded: &Option<LoadedFile>,
    report: &Option<AnalysisReport>,
    plugin_report: &Option<PluginAuditReport>,
    ac4_reports: &[Ac4CircuitReport],
    equiv_results: &Option<Vec<TraceEquivItemReport>>,
    bv_probe: &Option<BvAuditProbe>,
    sym_result: &Option<(SBoxReport, ActiveSBoxBoundCert, String)>,
    file_concrete_audit: &Option<ConcreteAuditReport>,
    symbolic_pass: &Option<SymbolicEnginePassOutput>,
    sym_explicit: bool,
    certify_lrat: bool,
    start: Instant,
    cfg: &RenderConfig,
) -> (AttackFinalOutcome, f64) {
    let sym_has_disagreement = symbolic_pass
        .as_ref()
        .is_some_and(|sp| sp.disagreement_or_replay_failed);
    let sym_has_burnt = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().any(|r| r.verdict == EngineVerdictKind::Burnt)
            || sp.native_reports.iter().any(|nr| {
                matches!(nr.overall_verdict, MsrVerdict::AttackFound { .. })
                    || nr.property_results
                        .iter()
                        .any(|(_, v)| matches!(v, MsrVerdict::AttackFound { .. }))
            })
    });
    let sym_has_unavailable = symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable);
    let sym_has_illformed = symbolic_pass
        .as_ref()
        .is_some_and(|sp| sp.model_illformed && sym_explicit);
    let sym_has_lowering_failed = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().any(|r| {
            r.verdict == EngineVerdictKind::Unknown
                && r.notes
                    .iter()
                    .any(|n| n.starts_with("symbolic lowering failed:"))
        })
    });
    let sym_has_unknown = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().enumerate().any(|(idx, r)| {
            r.verdict == EngineVerdictKind::Unknown
                && (sym_explicit
                    || r.notes
                        .iter()
                        .any(|n| n.starts_with("symbolic lowering failed:"))
                    || loaded.as_ref().is_some_and(|l| {
                        symbolic_result_has_security_header(sp, idx, &l.ir, &r.protocol_name)
                    }))
        }) || sp.native_reports.iter().any(|nr| {
            matches!(nr.overall_verdict, MsrVerdict::BudgetExhausted { .. })
                || nr.property_results
                    .iter()
                    .any(|(_, v)| matches!(v, MsrVerdict::BudgetExhausted { .. }))
        })
    });
    let sym_has_proved = symbolic_pass
        .as_ref()
        .is_some_and(|sp| sp.results.iter().any(|r| r.verdict == EngineVerdictKind::Proved));

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let has_l1_burnt = report.as_ref().is_some_and(|r| {
        r.verdict == OvenVerdict::Burnt
            || r.witnesses
                .iter()
                .any(|w| w.reexecuted_verified && w.diagnostic.verdict_impact == OvenVerdict::Burnt)
            || r.diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Burnt)
    });
    let has_l1_inconclusive = report.as_ref().is_some_and(|r| {
        r.diagnostics.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE")
    });
    let has_l1_warnings = report.as_ref().is_some_and(|r| {
        r.witnesses.iter().any(|w| !w.reexecuted_verified)
            || r.diagnostics.iter().any(|d| {
                d.severity == Severity::Warning
                    || d.code == "W_HEURISTIC_FINDING"
                    || d.code == "W_ATTACK_INCONCLUSIVE"
            })
    });
    // TOOL-02: Only plugin findings with severity `error` (or critical/burnt) cause exit 5;
    // `warning` / `info` findings are reported without failing with exit 5.
    // Model-illformed `E_ZK_INVALID_MODULUS` maps to exit 1 (matching `cmd_bake`).
    let has_plugin_errors = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings.iter().any(|f| {
            f.code != "E_ZK_INVALID_MODULUS"
                && matches!(
                    f.severity.trim().to_ascii_lowercase().as_str(),
                    "error" | "critical" | "burnt"
                )
        })
    });
    let has_plugin_warnings = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings.iter().any(|f| {
            matches!(
                f.severity.trim().to_ascii_lowercase().as_str(),
                "warning" | "warn" | "info"
            )
        })
    });
    let has_equiv_distinguished = equiv_results
        .as_ref()
        .is_some_and(|evs| evs.iter().any(|e| e.status == "distinguished"));
    let has_equiv_inconclusive = equiv_results.as_ref().is_some_and(|evs| {
        evs.iter()
            .any(|e| matches!(e.verdict, EquivVerdict::Inconclusive { .. }))
    });
    let has_ac4_findings = ac4_reports
        .iter()
        .any(|r| r.status == "under_constrained" || r.status == "over_constrained_unsat");
    let has_ac4_invalid_prime = ac4_reports.iter().any(|r| r.status == "invalid_prime")
        || plugin_report.as_ref().is_some_and(|pr| {
            pr.findings.iter().any(|f| f.code == "E_ZK_INVALID_MODULUS")
        });
    let has_ac4_unknown = ac4_reports.iter().any(|r| r.status == "unknown");
    let bv_failed = bv_probe
        .as_ref()
        .is_some_and(|b| !b.unsat_verified || !b.sat_verified);
    let concrete_exit = file_concrete_audit
        .as_ref()
        .map(concrete_exit_code)
        .unwrap_or(0);
    let has_concrete_burnt = concrete_exit == 5;
    let has_concrete_weak = concrete_exit == 4;
    let stage1_error_diags: Vec<DiagnosticEnvelope> = loaded
        .as_ref()
        .map(|l| {
            dedup_diagnostics(
                l.diagnostics
                    .iter()
                    .filter(|d| d.severity == Severity::Error)
                    .cloned()
                    .collect(),
            )
        })
        .unwrap_or_default();
    let stage1_worst_impact: Option<OvenVerdict> = stage1_error_diags.iter().fold(None, |acc, d| {
        let impact = match d.verdict_impact {
            OvenVerdict::Baked
            | OvenVerdict::Proofed
            | OvenVerdict::NoClaims
            | OvenVerdict::ParBaked => OvenVerdict::Raw,
            other => other,
        };
        Some(acc.map_or(impact, |cur| combine_verdict(cur, impact)))
    });
    let has_stage1_burnt = stage1_worst_impact == Some(OvenVerdict::Burnt);

    // Opus:RT-6-10: Single unified `AttackFinalOutcome` driving exit code, plain card
    // title/badge/Result line/diagnostics, JSON `ok`/`verdict`/`diagnostics`, and SARIF.

    let merged_diags = build_attack_merged_diags(
        &stage1_error_diags,
        report,
        plugin_report,
        ac4_reports,
        equiv_results,
        file_concrete_audit,
        bv_failed,
        symbolic_pass,
        loaded,
        sym_explicit,
    );
    let sym_exit6 = if sym_has_disagreement {
        symbolic_pass.as_ref().map(symbolic_exit6_label)
    } else {
        None
    };

    let outcome_exit_code = if sym_has_disagreement {
        6
    } else if sym_explicit && sym_has_unavailable {
        3
    } else if has_l1_burnt
        || sym_has_burnt
        || has_plugin_errors
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
        || has_concrete_burnt
    {
        OvenVerdict::Burnt.exit_code(false)
    } else if has_ac4_invalid_prime || sym_has_illformed {
        1
    } else if let Some(s1_verdict) = stage1_worst_impact {
        s1_verdict.exit_code(false)
    } else if sym_has_unavailable || sym_has_lowering_failed {
        3
    } else if has_concrete_weak {
        OvenVerdict::BurntWeak.exit_code(false)
    } else if has_ac4_unknown
        || has_l1_inconclusive
        || has_equiv_inconclusive
        || sym_has_unknown
    {
        2
    } else {
        0
    };

    let outcome_verdict = match outcome_exit_code {
        5 => OvenVerdict::Burnt,
        4 => OvenVerdict::BurntWeak,
        1 => OvenVerdict::Raw,
        2 | 3 => OvenVerdict::Underbaked,
        _ => OvenVerdict::Baked,
    };
    let outcome_has_findings = has_l1_burnt
        || sym_has_burnt
        || sym_has_disagreement
        || sym_has_illformed
        || stage1_worst_impact.is_some()
        || has_plugin_errors
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
        || has_concrete_burnt
        || has_concrete_weak
        || has_ac4_invalid_prime;
    let outcome_has_inconclusive = has_l1_inconclusive
        || has_ac4_unknown
        || sym_has_unavailable
        || sym_has_lowering_failed
        || has_equiv_inconclusive
        || sym_has_unknown;
    let outcome_horizon_override = if let Some(lbl) = sym_exit6 {
        Some(lbl.to_string())
    } else if outcome_exit_code == 1 && (sym_has_illformed || has_ac4_invalid_prime) {
        Some("MODEL ILLFORMED".to_string())
    } else if outcome_exit_code == 3 && sym_has_unavailable {
        Some("ENGINE UNAVAILABLE".to_string())
    } else if outcome_exit_code == 3 && sym_has_lowering_failed {
        Some(proofoven_cryptanalysis::witness::INCONCLUSIVE_VERDICT_LABEL.to_string())
    } else {
        None
    };
    let outcome_json_verdict = match sym_exit6 {
        Some(lbl) => serde_json::Value::String(lbl.to_string()),
        None if outcome_exit_code == 3 && sym_has_unavailable => {
            serde_json::Value::String("ENGINE-UNAVAILABLE".to_string())
        }
        None if outcome_exit_code == 0 => serde_json::Value::Null,
        None => serde_json::to_value(outcome_verdict).unwrap_or(serde_json::Value::Null),
    };
    let (outcome_badge_head, outcome_border) = if let Some(lbl) = sym_exit6 {
        (lbl.to_string(), cfg.verdict_border_rgb(OvenVerdict::Burnt))
    } else if sym_explicit && sym_has_unavailable {
        ("ENGINE UNAVAILABLE".to_string(), (245, 194, 66))
    } else if has_l1_burnt
        || sym_has_burnt
        || has_plugin_errors
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
        || has_concrete_burnt
    {
        (
            "FINDINGS DETECTED".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if has_ac4_invalid_prime || sym_has_illformed {
        ("MODEL ILLFORMED".to_string(), (239, 68, 68))
    } else if has_stage1_burnt {
        (
            "FINDINGS DETECTED".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if stage1_worst_impact == Some(OvenVerdict::Underbaked) {
        (
            "UNDERBAKED".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::Underbaked),
        )
    } else if stage1_worst_impact == Some(OvenVerdict::BurntWeak) {
        (
            "WEAK KEY / POLICY WARNING".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else if sym_has_unavailable {
        ("ENGINE UNAVAILABLE".to_string(), (245, 194, 66))
    } else if sym_has_lowering_failed
        || has_l1_inconclusive
        || has_ac4_unknown
        || has_equiv_inconclusive
        || sym_has_unknown
    {
        ("INCONCLUSIVE".to_string(), (245, 194, 66))
    } else if has_concrete_weak {
        (
            "WEAK KEY / POLICY WARNING".to_string(),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else if sym_has_proved && !has_l1_warnings && !has_plugin_warnings {
        ("SYMBOLIC PROVED".to_string(), (52, 211, 153))
    } else if has_plugin_warnings || has_l1_warnings {
        ("WARNINGS DETECTED".to_string(), (245, 194, 66))
    } else if equiv_results.is_some() {
        ("TRACE EQUIVALENT".to_string(), (52, 211, 153))
    } else if bv_probe.is_some() {
        ("QF_BV + LRAT VERIFIED".to_string(), (52, 211, 153))
    } else if certify_lrat
        && sym_result
            .as_ref()
            .is_some_and(|(_, cert, _)| !cert.lrat_proof.is_empty())
    {
        ("LRAT CERTIFIED".to_string(), (52, 211, 153))
    } else {
        ("NO WITNESS".to_string(), (52, 211, 153))
    };
    let outcome_result_label = if let Some(lbl) = sym_exit6 {
        cfg.crimson(lbl)
    } else if sym_explicit && sym_has_unavailable {
        cfg.amber("ENGINE UNAVAILABLE")
    } else if has_l1_burnt || sym_has_burnt {
        cfg.crimson(&proofoven_cryptanalysis::witness::ATTACK_FOUND_VERDICT_LABEL)
    } else if has_ac4_invalid_prime {
        cfg.crimson("INVALID FIELD MODULUS (MODEL-ILLFORMED)")
    } else if sym_has_illformed {
        cfg.crimson("MODEL ILLFORMED")
    } else if has_stage1_burnt || has_plugin_errors || has_equiv_distinguished || has_ac4_findings || bv_failed || has_concrete_burnt {
        cfg.crimson(crate::render::FINDINGS_DETECTED_VERDICT_LABEL)
    } else if sym_has_unavailable {
        cfg.amber("ENGINE UNAVAILABLE")
    } else if sym_has_lowering_failed
        || has_l1_inconclusive
        || has_ac4_unknown
        || has_equiv_inconclusive
        || sym_has_unknown
    {
        cfg.amber(&proofoven_cryptanalysis::witness::INCONCLUSIVE_VERDICT_LABEL)
    } else if has_concrete_weak || stage1_worst_impact == Some(OvenVerdict::BurntWeak) {
        cfg.orange("WEAK KEY / POLICY WARNING")
    } else if stage1_worst_impact == Some(OvenVerdict::Underbaked) {
        cfg.amber("UNDERBAKED")
    } else if has_plugin_warnings || has_l1_warnings {
        cfg.amber(&outcome_badge_head)
    } else {
        cfg.emerald(&outcome_badge_head)
    };
    let out = AttackFinalOutcome {
        verdict: outcome_verdict,
        exit_code: outcome_exit_code,
        ok: outcome_exit_code == 0,
        json_verdict: outcome_json_verdict,
        card_title: "ProofOven Attack",
        badge: format!("{outcome_badge_head} [{:.0}ms]", elapsed_ms),
        border_rgb: outcome_border,
        result_label: outcome_result_label,
        horizon_override: outcome_horizon_override,
        has_findings: outcome_has_findings,
        has_inconclusive: outcome_has_inconclusive,
        diagnostics: merged_diags,
        sym_exit6,
        sym_has_disagreement,
        sym_has_unavailable,
        sym_has_illformed,
        has_l1_burnt,
        has_l1_inconclusive,
        has_l1_warnings,
        has_ac4_invalid_prime,
        stage1_error_diags,
    };
    (out, elapsed_ms)
}
