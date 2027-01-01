use super::file_eval::certify_and_gate_file_estimate;
use super::plots::{build_plot_bundle, export_plot_files, plot_family_for_estimates};
use super::render::{
    render_complexity_section, render_param_recommendation, EstimatePlotOptions,
};
use crate::common::{
    dedup_diagnostics, emit_io_error, estimate_outcome, metric_label, parse_and_lower_file,
    short_digest,
};
use crate::render::{render_card, render_diagnostics, RenderConfig};
use crate::sarif::build_sarif;
use proofoven_estimators::braille::render_braille_curve;
use proofoven_estimators::lwe::synthesize_mlwe_params_checked;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_prover::{prove_ir, ProverConfig, SecurityMetric};
use proofoven_syntax::Span;
use std::path::Path;

pub fn cmd_estimate(
    file: &Path,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
    synthesize_params: bool,
    plot_opts: &EstimatePlotOptions<'_>,
    cfg: &RenderConfig,
) -> i32 {
    cmd_estimate_explicit(
        file,
        target_bits,
        false,
        metric,
        quantum,
        synthesize_params,
        plot_opts,
        cfg,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn cmd_estimate_explicit(
    file: &Path,
    target_bits: f64,
    target_bits_explicit: bool,
    metric: SecurityMetric,
    quantum: bool,
    synthesize_params: bool,
    plot_opts: &EstimatePlotOptions<'_>,
    cfg: &RenderConfig,
) -> i32 {
    if !target_bits.is_finite() || target_bits < 0.0 || target_bits.is_sign_negative() {
        emit_io_error(
            &file.display().to_string(),
            &format!("invalid --target-bits `{target_bits}`: must be finite and non-negative"),
            cfg,
        );
        return 1;
    }
    let mut loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    loaded
        .diagnostics
        .extend(crate::bake::validate_claim_notion_resolution(
            &loaded.ast,
            &loaded.ir,
        ));
    loaded.diagnostics = dedup_diagnostics(loaded.diagnostics);

    let prover_cfg = ProverConfig {
        target_bits,
        target_bits_explicit,
        metric,
        quantum,
        strict_l3: false,
        cli_strict: false,
    };
    let mut prover_report = prove_ir(&loaded.ir, &prover_cfg);
    let (estimates, all_diags) = certify_and_gate_file_estimate(file, &loaded, &mut prover_report);
    let param_rec = if synthesize_params {
        match synthesize_mlwe_params_checked(target_bits, quantum) {
            Ok(rec) => Some(rec),
            Err(msg) => {
                emit_io_error(&loaded.path, &msg, cfg);
                return 1;
            }
        }
    } else {
        None
    };

    let (braille_plot, export_notes, plot_notes) = if plot_opts.wants_plot_data() {
        let plot_family = plot_family_for_estimates(&estimates);
        let bundle = plot_family
            .as_deref()
            .and_then(|key| build_plot_bundle(key, None, target_bits, metric, quantum, false));
        match bundle {
            Some((title, pts, spec)) => {
                let notes = match export_plot_files(&spec, plot_opts, cfg) {
                    Ok(n) => n,
                    Err(code) => return code,
                };
                let braille = if plot_opts.plot {
                    Some(render_braille_curve(&title, &pts, 48, 10, Some(target_bits)))
                } else {
                    None
                };
                (braille, notes, Vec::new())
            }
            None => (
                None,
                Vec::new(),
                vec![format!(
                    "no security curve available for family `{}`",
                    plot_family.as_deref().unwrap_or("none")
                )],
            ),
        }
    } else {
        (None, Vec::new(), Vec::new())
    };

    let any_weak = estimates.iter().any(|e| !e.meets_target);
    let conditional_on: Vec<String> = {
        let mut out: Vec<String> = Vec::new();
        for e in &estimates {
            for c in &e.conditional_on {
                if !out.iter().any(|x| x == c) {
                    out.push(c.clone());
                }
            }
        }
        out
    };
    let verdict_rank = |v: OvenVerdict| -> u8 {
        match v {
            OvenVerdict::Baked => 0,
            OvenVerdict::Proofed => 1,
            OvenVerdict::NoClaims => 2,
            OvenVerdict::ParBaked => 3,
            OvenVerdict::BurntWeak => 4,
            OvenVerdict::Underbaked => 5,
            OvenVerdict::Burnt => 6,
            OvenVerdict::Raw => 7,
        }
    };
    let stage1_error_verdict = loaded
        .diagnostics
        .iter()
        .filter(|d| {
            d.severity == proofoven_ir::Severity::Error
                && matches!(
                    d.verdict_impact,
                    OvenVerdict::Raw
                        | OvenVerdict::Underbaked
                        | OvenVerdict::BurntWeak
                        | OvenVerdict::Burnt
                )
        })
        .map(|d| d.verdict_impact)
        .max_by_key(|v| verdict_rank(*v));
    // RT-EST-01: Fold ALL `Severity::Error` diagnostics from `all_diags` (not just 5 hardcoded
    // codes) AND `prover_report.verdict` via worst-wins `verdict_rank` so a `Burnt` proof
    // can never return `ok: true` / `status: "MeetsTarget"`.
    let has_any_explicit_admit = prover_report.theorems.iter().any(|t| {
        t.hops.iter().any(|h| {
            matches!(h.status, proofoven_prover::HopStatus::Admitted)
                && h.strategy.to_ascii_lowercase().contains("admit")
        }) || (t.hops.is_empty() && t.admit_count > 0)
    });
    let prover_verdict_impact = if matches!(
        prover_report.verdict,
        OvenVerdict::Raw
            | OvenVerdict::Underbaked
            | OvenVerdict::BurntWeak
            | OvenVerdict::Burnt
    ) {
        Some(prover_report.verdict)
    } else if prover_report.verdict == OvenVerdict::ParBaked && has_any_explicit_admit {
        Some(OvenVerdict::Underbaked)
    } else {
        None
    };
    let error_verdict = all_diags
        .iter()
        .filter(|d| d.severity == proofoven_ir::Severity::Error)
        .map(|d| {
            if matches!(
                d.verdict_impact,
                OvenVerdict::Raw
                    | OvenVerdict::Underbaked
                    | OvenVerdict::BurntWeak
                    | OvenVerdict::Burnt
            ) {
                d.verdict_impact
            } else {
                OvenVerdict::Underbaked
            }
        })
        .chain(stage1_error_verdict)
        .chain(prover_verdict_impact)
        .max_by_key(|v| verdict_rank(*v));
    let mut verdict = match (error_verdict, any_weak) {
        (Some(v), true) => {
            if verdict_rank(OvenVerdict::BurntWeak) > verdict_rank(v) {
                OvenVerdict::BurntWeak
            } else {
                v
            }
        }
        (Some(v), false) => v,
        (None, true) => OvenVerdict::BurntWeak,
        (None, false) => OvenVerdict::Baked,
    };
    // RT-EST-02: Never report `status: "MeetsTarget"` when there are zero estimates.
    if estimates.is_empty() && verdict == OvenVerdict::Baked {
        verdict = OvenVerdict::NoClaims;
    }
    let (est_status, est_problem, est_badge, est_border) =
        estimate_outcome(verdict, &conditional_on, cfg);
    let est_status_json = match verdict {
        OvenVerdict::NoClaims => serde_json::Value::String("NoEstimates".to_string()),
        OvenVerdict::Underbaked | OvenVerdict::ParBaked => {
            serde_json::Value::String("Unverified".to_string())
        }
        OvenVerdict::Raw => serde_json::Value::String("Raw".to_string()),
        OvenVerdict::BurntWeak => serde_json::Value::String("BelowTarget".to_string()),
        OvenVerdict::Burnt => serde_json::Value::String("Failed".to_string()),
        OvenVerdict::Baked | OvenVerdict::Proofed => {
            serde_json::to_value(est_status).unwrap_or(serde_json::Value::Null)
        }
    };
    let (est_badge, est_border) = if verdict == OvenVerdict::NoClaims {
        (cfg.dim("○ NO ESTIMATES"), (148, 163, 184))
    } else {
        (est_badge, est_border)
    };
    let exit_code = if matches!(
        verdict,
        OvenVerdict::Raw
            | OvenVerdict::Underbaked
            | OvenVerdict::BurntWeak
            | OvenVerdict::Burnt
    ) {
        verdict.exit_code(false).max(1)
    } else {
        0
    };

    if cfg.is_sarif() {
        let mut diags: Vec<DiagnosticEnvelope> = all_diags
            .iter()
            .filter(|d| d.severity != proofoven_ir::Severity::Note)
            .cloned()
            .collect();
        for est in &estimates {
            if !est.meets_target
                && !(est.overall_provable_bits > 0.0
                    && est.overall_provable_bits + 1e-9 >= est.target_bits)
            {
                let mut d = DiagnosticEnvelope::error(
                    "E_COMPLEX_BELOW_TARGET",
                    OvenVerdict::BurntWeak,
                    Span::default(),
                    format!(
                        "{}: provable {:.1} b < target {:.1} b (metric: {}, bottleneck: {})",
                        est.target_name,
                        est.overall_provable_bits,
                        est.target_bits,
                        metric_label(est.metric),
                        est.bottleneck
                    ),
                );
                for tip in &est.param_fix_suggestions {
                    d = d.with_repair(tip.clone());
                }
                diags.push(d);
            }
        }
        let diags = dedup_diagnostics(diags);
        cfg.print_json(&build_sarif("estimate", &loaded.path, &loaded.source, &diags));
        return exit_code;
    }

    if cfg.is_json() {
        let plot_available = plot_notes.is_empty();
        let mut payload = serde_json::json!({
            "ok": exit_code == 0,
            "status": est_status_json,
            // Deprecated: problem verdict only (`null` when target met); use `status`.
            "verdict": est_problem,
            "exit_code": exit_code,
            "file": loaded.path,
            "blake3_digest": loaded.ir.blake3_digest,
            "target_bits": target_bits,
            "metric": metric_label(metric),
            "quantum": quantum,
            "estimates": estimates,
            "conditional_on": conditional_on,
            "diagnostics": all_diags,
            "synthesized_params": param_rec,
            "plot": braille_plot,
            "exported_svg": if plot_available { plot_opts.export_svg.map(|p| p.display().to_string()) } else { None },
            "exported_pgfplots": if plot_available { plot_opts.export_pgfplots.map(|p| p.display().to_string()) } else { None },
        });
        if !plot_notes.is_empty() {
            payload["plot_note"] = serde_json::Value::String(plot_notes.join("; "));
        }
        cfg.print_json(&payload);
        return exit_code;
    }

    let mut sections = vec![vec![
        format!("Target   {}", cfg.bold(&loaded.path)),
        format!(
            "Digest   {}  ·  Default Target: {:.1} b  ·  Metric: {}  ·  Quantum: {}",
            cfg.cyan(short_digest(&loaded.ir.blake3_digest)),
            target_bits,
            metric_label(metric),
            if quantum { "yes" } else { "no" }
        ),
    ]];

    if estimates.is_empty() {
        sections.push(vec![
            "No theorems or refined lemmas found for concrete bit-security estimation.".to_string(),
        ]);
    } else {
        for est in &estimates {
            sections.push(render_complexity_section(est, cfg));
        }
    }

    if let Some(ref rec) = param_rec {
        sections.push(render_param_recommendation(rec, cfg));
    }

    if let Some(ref p) = braille_plot {
        sections.push(p.lines().map(|l| l.to_string()).collect());
    }

    if !plot_notes.is_empty() {
        let mut psec = vec![cfg.amber("Plot")];
        for note in &plot_notes {
            psec.push(format!("  note: {note}"));
        }
        sections.push(psec);
    }

    if !all_diags.is_empty() {
        let mut dsec = vec![cfg.bold("Diagnostics")];
        dsec.extend(render_diagnostics(&loaded.path, &loaded.source, &all_diags, cfg));
        sections.push(dsec);
    }

    if !export_notes.is_empty() {
        let mut esec = vec![cfg.emerald("Plot Exports")];
        for note in export_notes {
            esec.push(format!("  ✓ {note}"));
        }
        sections.push(esec);
    }

    print!(
        "{}",
        render_card(
            "ProofOven Bit-Security Estimate",
            &est_badge,
            &sections,
            cfg,
            Some(est_border),
        )
    );
    exit_code
}
