use crate::common::{LoadedFile, level_name};
use crate::render::{RenderConfig, render_card};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::AnalysisReport;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_pipeline::{
    combine_verdict,
    dedup_diagnostics,
    fold_error_verdict,
    reconcile_horizon_label,
};
use proofoven_prover::{CegisResult, InfoFlowReport};
use proofoven_syntax::Level;
use std::time::Instant;
use super::options::{
    BakeOptions,
    format_horizon_lines,
    render_burnt_card,
    sanitize_diags_for_display,
};
use super::probes::format_synthesized_sim_lines;
use super::symbolic::{
    SymbolicEnginePassOutput,
    render_diagnostics_exit6_aware,
    symbolic_exit6_label,
};
use super::symbolic_format::format_symbolic_engine_lines;

pub(super) struct BakeStage2BurntCtx<'a> {
    pub(super) loaded: &'a LoadedFile,
    pub(super) opts: &'a BakeOptions<'a>,
    pub(super) eff_level: Level,
    pub(super) start: Instant,
    pub(super) has_burnt: bool,
    pub(super) has_inline_test_failure: bool,
    pub(super) infoflow_report: &'a InfoFlowReport,
    pub(super) infoflow_diags: &'a [DiagnosticEnvelope],
    pub(super) synthesized_sims: &'a [CegisResult],
    pub(super) analysis: &'a mut AnalysisReport,
    pub(super) claims: &'a proofoven_pipeline::ClaimSet,
    pub(super) l3_correct: &'a crate::scheme_correct::L3CorrectnessStore,
    pub(super) symbolic_pass: &'a Option<SymbolicEnginePassOutput>,
    pub(super) sym_explicit: bool,
    pub(super) cfg: &'a RenderConfig,
}

pub(super) fn emit_bake_stage2_burnt(ctx: BakeStage2BurntCtx<'_>) -> i32 {
    let BakeStage2BurntCtx {
        loaded,
        opts,
        eff_level,
        start,
        has_burnt,
        has_inline_test_failure,
        infoflow_report,
        infoflow_diags,
        synthesized_sims,
        analysis,
        claims,
        l3_correct,
        symbolic_pass,
        sym_explicit,
        cfg,
    } = ctx;
    let ir = &loaded.ir;
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let final_verdict = if has_inline_test_failure || analysis.verdict == OvenVerdict::Raw {
        combine_verdict(
            OvenVerdict::Raw,
            if has_burnt {
                OvenVerdict::Burnt
            } else {
                analysis.verdict
            },
        )
    } else if has_burnt {
        OvenVerdict::Burnt
    } else {
        analysis.verdict
    };
    let final_verdict = fold_error_verdict(final_verdict, &analysis.diagnostics);
    let sym_exit_override = symbolic_pass.as_ref().and_then(|sp| {
        if sp.disagreement_or_replay_failed {
            Some(6)
        } else if sp.unavailable && sym_explicit {
            Some(3)
        } else if sp.model_illformed && sym_explicit {
            Some(1)
        } else {
            None
        }
    });
    let exit_code = sym_exit_override.unwrap_or_else(|| final_verdict.exit_code(opts.strict));
    let sym_exit6 = if exit_code == 6 {
        symbolic_pass.as_ref().map(symbolic_exit6_label)
    } else {
        None
    };
    reconcile_horizon_label(
        &mut analysis.horizon,
        final_verdict,
        analysis
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        !analysis.witnesses.is_empty()
            || has_inline_test_failure
            || analysis
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error),
    );
    if let Some(lbl) = sym_exit6 {
        analysis.horizon.verdict_label = lbl.to_string();
    } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
        analysis.horizon.verdict_label = "ENGINE UNAVAILABLE".to_string();
    }
    if cfg.is_sarif() {
        let mut all_diags = loaded.diagnostics.clone();
        all_diags.extend(infoflow_diags.iter().cloned());
        all_diags.extend(analysis.diagnostics.clone());
        let all_diags = dedup_diagnostics(all_diags);
        cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
        return exit_code;
    }
    if cfg.is_json() {
        let mut all_diags = loaded.diagnostics.clone();
        all_diags.extend(infoflow_diags.iter().cloned());
        all_diags.extend(analysis.diagnostics.clone());
        let all_diags = dedup_diagnostics(all_diags);
        let json_verdict = match sym_exit6 {
            Some(lbl) => serde_json::Value::String(lbl.to_string()),
            None => serde_json::to_value(final_verdict).unwrap_or(serde_json::Value::Null),
        };
        cfg.print_json(&serde_json::json!({
            "ok": false,
            "stage": if sym_exit6.is_some() { "symbolic_engines" } else { "falsifier" },
            "verdict": json_verdict,
            "exit_code": exit_code,
            "file": loaded.path,
            "level": level_name(eff_level),
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "elapsed_ms": elapsed_ms,
            "checked_default_notions": claims.checked_default_notions,
            "scheme_correctness": l3_correct.to_json(),
            "diagnostics": all_diags,
            "infoflow": infoflow_report,
            "symbolic_engines": symbolic_pass,
            "synthesized_simulators": synthesized_sims,
            "report": analysis,
        }));
        return exit_code;
    }
    if !claims.checked_default_notions.is_empty() {
        let nsec: Vec<String> = claims
            .checked_default_notions
            .iter()
            .map(|n| format!("Claims  {n}"))
            .collect();
        print!(
            "{}",
            render_card(
                "ProofOven Bake — Default Scheme Notions",
                &format!("{} notion(s)", claims.checked_default_notions.len()),
                &[nsec],
                cfg,
                Some((148, 163, 184)),
            )
        );
    }
    let mut display_analysis = analysis.clone();
    let mut merged_diags = loaded.diagnostics.clone();
    merged_diags.extend(infoflow_diags.iter().cloned());
    merged_diags.extend(analysis.diagnostics.clone());
    display_analysis.diagnostics = dedup_diagnostics(merged_diags);
    if let Some(lbl) = sym_exit6 {
        let mut sections = vec![vec![
            format!("Target   {}", cfg.bold(&loaded.path)),
            format!("Verdict  {}", cfg.crimson(lbl)),
            format!(
                "Status   Reference symbolic engines did not confirm a verified attack or proof ({lbl})."
            ),
        ]];
        let errs: Vec<_> = display_analysis
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .cloned()
            .collect();
        if !errs.is_empty() {
            let mut esec = vec![cfg.crimson("Diagnostics")];
            let display_errs = sanitize_diags_for_display(&errs, OvenVerdict::Underbaked);
            esec.extend(render_diagnostics_exit6_aware(&loaded.path, &loaded.source, &display_errs, cfg));
            sections.push(esec);
        }
        if let Some(sp) = symbolic_pass {
            sections.push(format_symbolic_engine_lines(sp, cfg));
        }
        sections.push(format_horizon_lines(&display_analysis.horizon, cfg));
        print!(
            "{}",
            render_card(
                &format!("ProofOven Bake — {lbl}"),
                &format!("{lbl} [{:.0}ms]", elapsed_ms),
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
            )
        );
        if !display_analysis.witnesses.is_empty() {
            print!(
                "{}",
                render_burnt_card(
                    "ProofOven Bake — Additional Witness Forensics",
                    &loaded.path,
                    &loaded.source,
                    &display_analysis,
                    elapsed_ms,
                    cfg,
                )
            );
        }
    } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
        let mut sections = vec![vec![
            format!("Target   {}", cfg.bold(&loaded.path)),
            format!("Verdict  {}", cfg.amber("ENGINE UNAVAILABLE")),
            "Status   Required symbolic protocol engine is unavailable (no silent fallback)."
                .to_string(),
        ]];
        let errs: Vec<_> = display_analysis
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .cloned()
            .collect();
        if !errs.is_empty() {
            let mut esec = vec![cfg.crimson("Diagnostics")];
            let display_errs = sanitize_diags_for_display(&errs, OvenVerdict::Underbaked);
            esec.extend(render_diagnostics_exit6_aware(
                &loaded.path,
                &loaded.source,
                &display_errs,
                cfg,
            ));
            sections.push(esec);
        }
        if let Some(sp) = symbolic_pass {
            sections.push(format_symbolic_engine_lines(sp, cfg));
        }
        sections.push(format_horizon_lines(&display_analysis.horizon, cfg));
        print!(
            "{}",
            render_card(
                "ProofOven Bake — ENGINE UNAVAILABLE",
                &format!("ENGINE UNAVAILABLE [{:.0}ms]", elapsed_ms),
                &sections,
                cfg,
                Some((245, 194, 66)),
            )
        );
    } else {
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Bake — Burnt Forensics",
                &loaded.path,
                &loaded.source,
                &display_analysis,
                elapsed_ms,
                cfg,
            )
        );
        if let Some(sp) = symbolic_pass {
            let ssec = format_symbolic_engine_lines(sp, cfg);
            let (sym_badge, sym_rgb) = if sp.disagreement_or_replay_failed {
                (
                    symbolic_exit6_label(sp).to_string(),
                    cfg.verdict_border_rgb(OvenVerdict::Burnt),
                )
            } else if sp.model_illformed {
                (
                    "MODEL ILLFORMED".to_string(),
                    cfg.verdict_border_rgb(OvenVerdict::Raw),
                )
            } else if sp.unavailable {
                ("ENGINE UNAVAILABLE".to_string(), (245, 194, 66))
            } else if !sp.native_reports.is_empty() {
                (
                    format!("{} native [EXPERIMENTAL]", sp.native_reports.len()),
                    (245, 194, 66),
                )
            } else {
                (
                    format!("{} result(s)", sp.results.len()),
                    (125, 211, 252),
                )
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Symbolic Protocol Engines",
                    &sym_badge,
                    &[ssec],
                    cfg,
                    Some(sym_rgb),
                )
            );
        }
    }
    if !synthesized_sims.is_empty() {
        let ssec = format_synthesized_sim_lines(synthesized_sims, cfg);
        print!(
            "{}",
            render_card(
                "ProofOven CEGIS Simulator Synthesis",
                &format!("{} simulator(s)", synthesized_sims.len()),
                &[ssec],
                cfg,
                Some((125, 211, 252)),
            )
        );
    }
    return exit_code;
}
