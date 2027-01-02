use crate::common::{LoadedFile, emit_io_error, short_digest};
use crate::render::{RenderConfig, render_card, render_diagnostics};
use crate::sarif::build_sarif_nonempty_on_failure;
use crate::tui_attack::{AttackTuiApp, run_attack_tui};
use proofoven_cryptanalysis::{AnalysisReport, AttackOptions, EpistemicHorizonReceipt};
use proofoven_cryptanalysis::plugin_registry::PluginAuditReport;
use proofoven_cryptanalysis::symmetric_trails::{ActiveSBoxBoundCert, SBoxReport};
use proofoven_cryptanalysis::targeted::ConcreteAuditReport;
use proofoven_cryptanalysis::witness::NO_ATTACK_VERDICT_LABEL;
use proofoven_ir::{DiagnosticEnvelope, Severity};
use proofoven_pipeline::{Ac4CircuitReport, dedup_diagnostics, reconcile_horizon_label};
use super::attack_format::{TraceEquivItemReport, format_ac4_lines, format_trace_equiv_lines};
use super::attack_outcome::AttackFinalOutcome;
use super::concrete_emit::render_concrete_report_lines;
use super::options::{format_horizon_lines, render_burnt_card, sanitize_diags_for_display};
use super::probes::{
    BvAuditProbe,
    NtAuditProbe,
    format_bv_audit_lines,
    format_nt_audit_lines,
    format_plugin_finding_lines,
    format_sym_audit_lines,
};
use super::sym_engines::{SymEnginesReport, format_sym_engines_lines, format_user_sbox_lines};
use super::symbolic::{SymbolicEnginePassOutput, render_diagnostics_exit6_aware};
use super::symbolic_format::format_symbolic_engine_lines;

pub(super) struct AttackEmitCtx<'a> {
    pub(super) loaded: &'a Option<LoadedFile>,
    pub(super) pillar_norm: &'a str,
    pub(super) sym_mode_norm: &'a Option<String>,
    pub(super) plugins: &'a [String],
    pub(super) certify_lrat: bool,
    pub(super) tui: bool,
    pub(super) sym_explicit: bool,
    pub(super) attack_opts: AttackOptions,
    pub(super) attack_seed_label: &'a str,
    pub(super) elapsed_ms: f64,
    pub(super) report: &'a mut Option<AnalysisReport>,
    pub(super) plugin_report: &'a mut Option<PluginAuditReport>,
    pub(super) ac4_reports: &'a [Ac4CircuitReport],
    pub(super) equiv_results: &'a Option<Vec<TraceEquivItemReport>>,
    pub(super) bv_probe: &'a Option<BvAuditProbe>,
    pub(super) sym_result: &'a Option<(SBoxReport, ActiveSBoxBoundCert, String)>,
    pub(super) user_sbox_reports: &'a [SBoxReport],
    pub(super) sym_engines_report: &'a Option<SymEnginesReport>,
    pub(super) nt_probe: &'a Option<NtAuditProbe>,
    pub(super) file_concrete_audit: &'a mut Option<ConcreteAuditReport>,
    pub(super) symbolic_pass: &'a Option<SymbolicEnginePassOutput>,
    pub(super) horizon_notes: &'a [String],
    pub(super) outcome: AttackFinalOutcome,
    pub(super) cfg: &'a RenderConfig,
}

pub(super) fn emit_attack_output(ctx: AttackEmitCtx<'_>) -> i32 {
    let AttackEmitCtx {
        loaded,
        pillar_norm,
        sym_mode_norm,
        plugins,
        certify_lrat,
        tui,
        sym_explicit,
        attack_opts,
        attack_seed_label,
        elapsed_ms,
        report,
        plugin_report,
        ac4_reports,
        equiv_results,
        bv_probe,
        sym_result,
        user_sbox_reports,
        sym_engines_report,
        nt_probe,
        file_concrete_audit,
        symbolic_pass,
        horizon_notes,
        outcome,
        cfg,
    } = ctx;
    let sym_exit6 = outcome.sym_exit6;
    let sym_has_disagreement = outcome.sym_has_disagreement;
    let sym_has_unavailable = outcome.sym_has_unavailable;
    let sym_has_illformed = outcome.sym_has_illformed;
    let has_l1_burnt = outcome.has_l1_burnt;
    let has_l1_inconclusive = outcome.has_l1_inconclusive;
    let has_l1_warnings = outcome.has_l1_warnings;
    let has_ac4_invalid_prime = outcome.has_ac4_invalid_prime;
    let stage1_error_diags = &outcome.stage1_error_diags;
    let exit_code = outcome.exit_code;
    let attack_verdict = outcome.verdict;
    let attack_has_findings = outcome.has_findings;
    let attack_has_inconclusive = outcome.has_inconclusive;

    if !stage1_error_diags.is_empty()
        && let Some(r) = report.as_mut()
    {
        let mut merged = stage1_error_diags.clone();
        merged.extend(r.diagnostics.clone());
        r.diagnostics = dedup_diagnostics(merged);
    }
    if let Some(r) = report.as_mut() {
        if matches!(exit_code, 1..=5) {
            r.verdict = attack_verdict;
        }
        reconcile_horizon_label(
            &mut r.horizon,
            attack_verdict,
            attack_has_inconclusive,
            attack_has_findings,
        );
        if let Some(ref ov) = outcome.horizon_override {
            r.horizon.verdict_label = ov.clone();
        }
    }
    if let Some(pr) = plugin_report.as_mut() {
        reconcile_horizon_label(
            &mut pr.epistemic_horizon,
            attack_verdict,
            attack_has_inconclusive,
            attack_has_findings,
        );
        if let Some(ref ov) = outcome.horizon_override {
            pr.epistemic_horizon.verdict_label = ov.clone();
        }
    }
    let mut pillar_horizon: Option<EpistemicHorizonReceipt> =
        if report.is_none() && plugin_report.is_none() && !horizon_notes.is_empty() {
            Some(EpistemicHorizonReceipt {
                verdict_label: NO_ATTACK_VERDICT_LABEL.to_string(),
                searched_attacks: vec![format!("pillar `{pillar_norm}` target extraction")],
                horizon_bounds: horizon_notes.join("; "),
                unmodeled_classes: vec![
                    "Targets not declared in the input `.oven` file are not synthesized or probed."
                        .to_string(),
                ],
            })
        } else {
            None
        };
    if let Some(ref mut h) = pillar_horizon {
        reconcile_horizon_label(h, attack_verdict, attack_has_inconclusive, attack_has_findings);
        if let Some(ref ov) = outcome.horizon_override {
            h.verdict_label = ov.clone();
        }
    }
    if let Some(ca) = file_concrete_audit.as_mut() {
        reconcile_horizon_label(
            &mut ca.horizon,
            attack_verdict,
            attack_has_inconclusive,
            attack_has_findings,
        );
        if let Some(ref ov) = outcome.horizon_override {
            ca.horizon.verdict_label = ov.clone();
        }
    }

    if tui && !cfg.is_json() && !cfg.is_sarif() {
        let target_label = loaded
            .as_ref()
            .map(|l| l.path.as_str())
            .unwrap_or("<standalone-audit>");
        let sym_ref = sym_result.as_ref().map(|(sbox, cert, _)| (sbox, cert));
        let mut app = AttackTuiApp::from_attack_outputs(
            target_label,
            pillar_norm,
            report.as_ref(),
            plugin_report.as_ref(),
            sym_ref,
        );
        let mut extra_findings: Vec<crate::tui_attack::AttackFindingItem> = Vec::new();
        for diag in &outcome.diagnostics {
            if diag.severity == Severity::Error || diag.verdict_impact.exit_code(false) >= 4 {
                extra_findings.push(crate::tui_attack::AttackFindingItem {
                    code: diag.code.clone(),
                    severity: "HIGH".to_string(),
                    pillar: pillar_norm.to_string(),
                    strategy_id: "pipeline".to_string(),
                    target: target_label.to_string(),
                    message: diag.message.clone(),
                    witness: None,
                    trace_steps: Vec::new(),
                    repair_hint: diag.repair_recipe.first().cloned(),
                });
            }
        }
        if !extra_findings.is_empty() {
            app = app.with_extra_findings(extra_findings);
        }
        if let Some(ref ov) = outcome.horizon_override {
            app = app.with_verdict_override(ov.clone());
        } else if outcome.exit_code == 5 {
            app = app.with_verdict_override("BURNT");
        } else if outcome.exit_code == 4 {
            app = app.with_verdict_override("BURNT-WEAK");
        } else if outcome.exit_code == 2 {
            app = app.with_verdict_override("INCONCLUSIVE");
        }
        match run_attack_tui(&mut app) {
            Ok(true) => return exit_code,
            Ok(false) => {
                if !cfg.quiet {
                    eprintln!(
                        "note: `--tui` requested without an interactive TTY; falling back to standard attack report."
                    );
                }
            }
            Err(e) => {
                emit_io_error(target_label, &format!("Attack TUI error: {e}"), cfg);
                return 1;
            }
        }
    }

    if cfg.is_sarif() {
        let (target_uri, target_src) = match loaded {
            Some(l) => (l.path.as_str(), l.source.as_str()),
            None => ("<pillar-audit>", ""),
        };
        cfg.print_json(&build_sarif_nonempty_on_failure(
            "attack",
            target_uri,
            target_src,
            &outcome.diagnostics,
            outcome.exit_code,
            "E_CA_ATTACK_VERIFIED",
            "ProofOven attack detected a finding.",
        ));
        return outcome.exit_code;
    }

    if cfg.is_json() {
        let mut report_json = report
            .as_ref()
            .and_then(|r| serde_json::to_value(r).ok())
            .unwrap_or(serde_json::Value::Null);
        if let Some(obj) = report_json.as_object_mut()
            && (sym_exit6.is_some() || matches!(outcome.exit_code, 1..=5))
        {
            obj.insert("verdict".to_string(), outcome.json_verdict.clone());
        }
        cfg.print_json(&serde_json::json!({
            "ok": outcome.ok,
            "verdict": outcome.json_verdict,
            "file": loaded.as_ref().map(|l| l.path.as_str()),
            "pillar": pillar_norm,
            "sym_mode": sym_mode_norm,
            "plugin": plugins.first(),
            "plugins": plugins,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": outcome.exit_code,
            "seed": format!("0x{:016x}", attack_opts.seed),
            "seed_source": if attack_opts.deterministic { "deterministic" } else { "os" },
            "diagnostics": &outcome.diagnostics,
            "stage1_diagnostics": stage1_error_diags,
            "report": report_json,
            "plugin_audit": plugin_report,
            "ac4_audit": if ac4_reports.is_empty() { serde_json::Value::Null } else { serde_json::to_value(ac4_reports).unwrap_or(serde_json::Value::Null) },
            "trace_equiv": equiv_results,
            "bv_audit": bv_probe,
            "symmetric": sym_result.as_ref().map(|(sbox, cert, heatmap)| serde_json::json!({
                "sbox": sbox,
                "lrat_cert": cert,
                "heatmap": heatmap,
            })),
            "user_sboxes": if user_sbox_reports.is_empty() { serde_json::Value::Null } else { serde_json::to_value(user_sbox_reports).unwrap_or(serde_json::Value::Null) },
            "sym_engines": sym_engines_report,
            "number_theory": nt_probe,
            "concrete_audit": file_concrete_audit,
            "symbolic_engines": symbolic_pass,
            "horizon_notes": horizon_notes,
            "horizon": pillar_horizon,
        }));
        return outcome.exit_code;
    }

    let has_non_l1_plugin_findings = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings
            .iter()
            .any(|f| f.strategy_id != "protocol_falsifier")
    });

    if has_l1_burnt
        && !sym_has_disagreement
        && !(sym_explicit && sym_has_unavailable)
        && !sym_has_illformed
        && !has_ac4_invalid_prime
        && !has_non_l1_plugin_findings
        && !certify_lrat
        && file_concrete_audit.is_none()
        && let (Some(l), Some(r)) = (loaded, report.as_mut())
    {
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Attack",
                &l.path,
                &l.source,
                r,
                elapsed_ms,
                cfg,
            )
        );
        return exit_code;
    }

    let mut sections = Vec::new();
    if let Some(l) = loaded.as_ref() {
        sections.push(vec![
            format!(
                "Target  {}  (pillar: {}{})",
                cfg.bold(&l.path),
                pillar_norm,
                if plugins.is_empty() {
                    String::new()
                } else {
                    format!(", plugin: {}", plugins.join(", "))
                }
            ),
            format!("Digest  {}", cfg.cyan(short_digest(&l.ir.blake3_digest))),
            format!("Result  {}", outcome.result_label),
            format!("Seed    {attack_seed_label}"),
        ]);
    } else {
        sections.push(vec![
            format!("Mode    Standalone Cryptanalysis Audit (pillar: {pillar_norm})"),
            format!(
                "LRAT    {}",
                if certify_lrat { "enabled" } else { "default" }
            ),
        ]);
    }

    if let Some(pr) = plugin_report.as_ref() {
        if !pr.findings.is_empty() {
            sections.push(format_plugin_finding_lines(&pr.findings, cfg));
        }
    }
    if !ac4_reports.is_empty() {
        sections.push(format_ac4_lines(ac4_reports, cfg));
    }
    if let Some(evs) = equiv_results.as_ref() {
        sections.push(format_trace_equiv_lines(evs, cfg));
    }
    if let Some(bv) = bv_probe.as_ref() {
        sections.push(format_bv_audit_lines(bv, cfg));
    }
    if let Some((sbox, cert, heatmap)) = sym_result.as_ref() {
        sections.push(format_sym_audit_lines(sbox, cert, heatmap, cfg));
    } else if !user_sbox_reports.is_empty() {
        sections.push(format_user_sbox_lines(user_sbox_reports, cfg));
    }
    if let Some(sym_eng) = sym_engines_report.as_ref() {
        sections.push(format_sym_engines_lines(sym_eng, cfg));
    }
    if let Some(probe) = nt_probe.as_ref() {
        sections.push(format_nt_audit_lines(probe, cfg));
    }
    if let Some(ca) = file_concrete_audit.as_ref() {
        sections.push(render_concrete_report_lines(ca, cfg));
    }
    if let Some(sp) = symbolic_pass.as_ref() {
        sections.push(format_symbolic_engine_lines(sp, cfg));
    }
    if let Some(l) = loaded.as_ref() {
        let errs: Vec<DiagnosticEnvelope> = outcome
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .cloned()
            .collect();
        if !errs.is_empty() {
            let mut esec = vec![cfg.crimson("Diagnostics")];
            let display_errs = sanitize_diags_for_display(&errs, outcome.verdict);
            esec.extend(render_diagnostics_exit6_aware(&l.path, &l.source, &display_errs, cfg));
            sections.push(esec);
        }
        if !cfg.quiet {
            let inconc_warns: Vec<DiagnosticEnvelope> = outcome
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Warning && d.code == "W_ATTACK_INCONCLUSIVE")
                .cloned()
                .collect();
            if !inconc_warns.is_empty() {
                let mut wsec = vec![cfg.amber("Warnings")];
                let display_warns = sanitize_diags_for_display(&inconc_warns, outcome.verdict);
                wsec.extend(render_diagnostics(&l.path, &l.source, &display_warns, cfg));
                sections.push(wsec);
            }
        }
    }
    if !horizon_notes.is_empty() {
        let mut nsec = vec![cfg.bold("Horizon Notes")];
        for n in horizon_notes {
            nsec.push(format!("  • {n}"));
        }
        sections.push(nsec);
    }
    let prefer_l1_horizon = report.as_ref().is_some_and(|r| {
        has_l1_inconclusive
            || has_l1_warnings
            || r.witnesses.iter().any(|w| w.reexecuted_verified)
    });
    if prefer_l1_horizon && let Some(r) = report.as_ref() {
        sections.push(format_horizon_lines(&r.horizon, cfg));
    } else if let Some(pr) = plugin_report.as_ref() {
        sections.push(format_horizon_lines(&pr.epistemic_horizon, cfg));
    } else if let Some(r) = report.as_ref() {
        sections.push(format_horizon_lines(&r.horizon, cfg));
    } else if let Some(ref h) = pillar_horizon {
        sections.push(format_horizon_lines(h, cfg));
    }

    print!(
        "{}",
        render_card(
            outcome.card_title,
            &outcome.badge,
            &sections,
            cfg,
            Some(outcome.border_rgb)
        )
    );
    outcome.exit_code
}
