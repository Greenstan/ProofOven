use crate::common::{
    emit_io_error, level_name, parse_and_lower_file, parse_level, short_digest,
    worst_diagnostic_verdict,
};
use crate::render::{render_card, render_diagnostics, render_source_snippet, RenderConfig};
use proofoven_cryptanalysis::{run_l1_falsifier, AnalysisReport, AttackWitness, EpistemicHorizonReceipt};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use std::path::Path;
use std::time::Instant;

fn format_witness_lines(
    filename: &str,
    source: &str,
    idx: usize,
    w: &AttackWitness,
    cfg: &RenderConfig,
) -> Vec<String> {
    let accent = cfg.verdict_border_rgb(w.diagnostic.verdict_impact);
    let mut lines = Vec::new();
    lines.push(format!(
        "{} {} target=`{}` ({})",
        cfg.crimson(&format!("Defect #{}: [{}]", idx + 1, w.attack_id)),
        cfg.bold(&w.attack_class),
        cfg.cyan(&w.target_name),
        if w.reexecuted_verified {
            cfg.emerald("VERIFIED re-executed")
        } else {
            cfg.amber("unverified")
        }
    ));
    lines.push(format!("  Code    : {}", w.diagnostic.code));
    lines.push(format!("  Summary : {}", w.summary));
    if let Some(hop) = &w.diagnostic.failing_hop {
        lines.push(format!("  Hop     : {hop}"));
    }
    if let Some(cause) = &w.diagnostic.burn_cause {
        lines.push(format!("  Cause   : {cause:?}"));
    }
    if let Some(sec) = &w.recovered_secret {
        lines.push(format!("  Secret  : {}", cfg.orange(sec)));
    }
    if let Some(adv) = w.observed_advantage {
        if let Some(bound) = w.claimed_bound {
            lines.push(format!(
                "  Adv     : {:.4} (claimed bound: {:.4})",
                adv, bound
            ));
        } else {
            lines.push(format!("  Adv     : {:.4}", adv));
        }
    }
    if w.diagnostic.primary_span.line > 0
        || w.diagnostic.primary_span.end > w.diagnostic.primary_span.start
    {
        lines.extend(render_source_snippet(
            filename,
            source,
            w.diagnostic.primary_span,
            &w.attack_id,
            cfg,
            accent,
        ));
    }
    if !w.trace_steps.is_empty() {
        lines.push(format!("  {}", cfg.bold("Re-Executed Witness Trace:")));
        for step in &w.trace_steps {
            lines.push(format!("    → {step}"));
        }
    }
    if !w.repair_recipe.is_empty() {
        lines.push(format!("  {}", cfg.gold("Repair Recipe:")));
        for (i, tip) in w.repair_recipe.iter().enumerate() {
            lines.push(format!("    {}. {tip}", i + 1));
        }
    }
    lines
}

fn format_horizon_lines(horizon: &EpistemicHorizonReceipt, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Epistemic Horizon Receipt"),
        format!("  Status  : {}", horizon.verdict_label),
        format!("  Bounds  : {}", horizon.horizon_bounds),
        format!("  Checked : {} attack class(es)", horizon.searched_attacks.len()),
        format!("  {}", cfg.dim("Unmodeled classes (NOT ruled out):")),
    ];
    for cls in &horizon.unmodeled_classes {
        lines.push(format!("    - {cls}"));
    }
    lines
}

fn render_burnt_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    let verdict = report.verdict;
    let header = vec![
        format!("Target   {}", cfg.bold(filename)),
        format!(
            "Verdict  {}  ({} verified witness(es), {:.1}ms)",
            cfg.verdict_badge(verdict),
            report.witnesses.len(),
            elapsed_ms
        ),
    ];
    let mut sections = vec![header];

    for (i, w) in report.witnesses.iter().enumerate() {
        sections.push(format_witness_lines(filename, source, i, w, cfg));
    }

    // Include any non-witness error/warning diagnostics not already printed.
    let extra_diags: Vec<&DiagnosticEnvelope> = report
        .diagnostics
        .iter()
        .filter(|d| {
            !report
                .witnesses
                .iter()
                .any(|w| w.diagnostic.code == d.code && w.diagnostic.message == d.message)
        })
        .collect();
    if !extra_diags.is_empty() {
        let owned: Vec<DiagnosticEnvelope> = extra_diags.into_iter().cloned().collect();
        let mut dsec = vec![cfg.bold("Additional Findings")];
        dsec.extend(render_diagnostics(filename, source, &owned, cfg));
        sections.push(dsec);
    }

    sections.push(format_horizon_lines(&report.horizon, cfg));
    render_card(
        title,
        &format!("{} [{:.0}ms]", cfg.verdict_badge(verdict), elapsed_ms),
        &sections,
        cfg,
        Some(cfg.verdict_border_rgb(verdict)),
    )
}

pub fn cmd_bake(
    file: &Path,
    level_opt: Option<&str>,
    strict: bool,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let requested_level = match level_opt {
        Some(l) => match parse_level(l) {
            Ok(lv) => Some(lv),
            Err(e) => {
                emit_io_error("bake", &e, cfg);
                return 1;
            }
        },
        None => None,
    };

    // Stage 1: Parse + lower_and_check + Adequacy Gate
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let ir = &loaded.ir;
    let eff_level = requested_level.unwrap_or(ir.level);

    if let Some(worst) = worst_diagnostic_verdict(&loaded.diagnostics)
        && (worst == OvenVerdict::Raw || worst == OvenVerdict::Underbaked)
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": "preheat",
                "verdict": worst,
                "exit_code": worst.exit_code(strict),
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "elapsed_ms": elapsed_ms,
                "diagnostics": loaded.diagnostics,
            }));
            return worst.exit_code(strict);
        }
        let stage_msg = if worst == OvenVerdict::Raw {
            "Stage 1 (Pre-Heat) failed: syntax/type/static errors."
        } else {
            "Stage 1 (Adequacy Gate) blocked: model inadequacy or missing assumptions."
        };
        let mut sections = vec![vec![
            format!("Target  {}", cfg.bold(&loaded.path)),
            format!("Level   {}  ·  BLAKE3: {}", level_name(eff_level), short_digest(&ir.blake3_digest)),
            format!("Status  {stage_msg}"),
        ]];
        sections.push(render_diagnostics(
            &loaded.path,
            &loaded.source,
            &loaded.diagnostics,
            cfg,
        ));
        print!(
            "{}",
            render_card(
                "ProofOven Bake",
                &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(worst))
            )
        );
        return worst.exit_code(strict);
    }

    // Stage 2: L1 falsifier & cryptanalysis
    let analysis = run_l1_falsifier(ir);
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;

    let has_burnt = analysis.verdict == OvenVerdict::Burnt
        || analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt);

    if has_burnt
        || analysis.verdict == OvenVerdict::BurntWeak
        || analysis.verdict == OvenVerdict::Underbaked
    {
        let final_verdict = if has_burnt {
            OvenVerdict::Burnt
        } else {
            analysis.verdict
        };
        let exit_code = final_verdict.exit_code(strict);
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": "falsifier",
                "verdict": final_verdict,
                "exit_code": exit_code,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "proof_pure_digest": ir.proof_pure_digest,
                "elapsed_ms": elapsed_ms,
                "report": analysis,
            }));
            return exit_code;
        }
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Bake — Burnt Forensics",
                &loaded.path,
                &loaded.source,
                &analysis,
                elapsed_ms,
                cfg,
            )
        );
        return exit_code;
    }

    // Stage 3: Evaluate rigor level & open admits
    let open_admits: usize = ir.theorem_items.iter().map(|t| t.admit_count).sum();
    let final_verdict = if open_admits > 0 || analysis.verdict == OvenVerdict::ParBaked {
        OvenVerdict::ParBaked
    } else {
        OvenVerdict::Baked
    };
    let exit_code = final_verdict.exit_code(strict);

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "stage": "certify",
            "verdict": final_verdict,
            "exit_code": exit_code,
            "strict": strict,
            "file": loaded.path,
            "level": level_name(eff_level),
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "open_admits": open_admits,
            "elapsed_ms": elapsed_ms,
            "diagnostics": loaded.diagnostics,
            "horizon": analysis.horizon,
        }));
        return exit_code;
    }

    let header = vec![
        format!(
            "Target   {}  ·  Level: {}",
            cfg.bold(&loaded.path),
            level_name(eff_level)
        ),
        format!(
            "Digest   IR {}  ·  Proof-Pure {}",
            cfg.cyan(short_digest(&ir.blake3_digest)),
            cfg.dim(short_digest(&ir.proof_pure_digest))
        ),
        format!(
            "Counts   {} proto(s), {} theorem(s), {} cipher/alg item(s), {} open admit(s)",
            ir.proto_items.len(),
            ir.theorem_items.len(),
            ir.bitword_items.len() + ir.alglatq_items.len(),
            open_admits
        ),
    ];

    let fine_print = vec![
        cfg.bold("Fine-Print Receipt"),
        "  • Stage 1: Syntax, Typecheck & Model Adequacy Gate (1–5) passed".to_string(),
        "  • Stage 2: L1 bounded falsifier found 0 verified attack witnesses".to_string(),
        if open_admits > 0 {
            format!(
                "  • Stage 3: {open_admits} open admit(s) remain → PAR-BAKED{}",
                if strict { " (exit 2 under --strict)" } else { "" }
            )
        } else {
            "  • Stage 3: 0 open admits in file (model-scoped, no Lean 4 L3 kernel invoked in Phase 1)"
                .to_string()
        },
        "  • Scope  : Bounded falsification does NOT claim unconditional security.".to_string(),
    ];

    let mut sections = vec![header, fine_print];

    let warnings: Vec<_> = loaded
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .cloned()
        .collect();
    if !warnings.is_empty() && !cfg.quiet {
        let mut wsec = vec![cfg.amber("Warnings")];
        wsec.extend(render_diagnostics(&loaded.path, &loaded.source, &warnings, cfg));
        sections.push(wsec);
    }

    sections.push(format_horizon_lines(&analysis.horizon, cfg));

    print!(
        "{}",
        render_card(
            "ProofOven Bake",
            &format!("{} [{:.0}ms]", cfg.verdict_badge(final_verdict), elapsed_ms),
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(final_verdict))
        )
    );
    exit_code
}

pub fn cmd_attack(file: &Path, cfg: &RenderConfig) -> i32 {
    let start = Instant::now();
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let report = run_l1_falsifier(&loaded.ir);
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = if !report.witnesses.is_empty() || report.verdict == OvenVerdict::Burnt {
        OvenVerdict::Burnt.exit_code(false)
    } else {
        0
    };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": loaded.path,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "report": report,
        }));
        return exit_code;
    }

    if !report.witnesses.is_empty() || report.verdict == OvenVerdict::Burnt {
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Attack",
                &loaded.path,
                &loaded.source,
                &report,
                elapsed_ms,
                cfg,
            )
        );
    } else {
        let sections = vec![
            vec![
                format!("Target  {}", cfg.bold(&loaded.path)),
                format!("Digest  {}", cfg.cyan(short_digest(&loaded.ir.blake3_digest))),
                format!("Result  {}", cfg.emerald(&report.horizon.verdict_label)),
            ],
            format_horizon_lines(&report.horizon, cfg),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Attack",
                &format!("NO WITNESS [{:.0}ms]", elapsed_ms),
                &sections,
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    exit_code
}
