use super::config::RenderConfig;
use super::dedup::deduplicate_witnesses;
use super::diagnostics::{render_diagnostics, render_source_snippet};
use super::layout::{render_card, wrap_labeled_text};
use proofoven_cryptanalysis::{AnalysisReport, EpistemicHorizonReceipt};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};

pub const FINDINGS_DETECTED_VERDICT_LABEL: &str = "FINDINGS DETECTED WITHIN MODEL";

/// Reconcile an `EpistemicHorizonReceipt::verdict_label` with the final verdict,
/// inconclusive status, and findings status so it never claims
/// `NO ATTACK FOUND WITHIN MODEL` alongside `Burnt` / findings / inconclusive exits.
pub fn reconcile_horizon_label(
    horizon: &mut EpistemicHorizonReceipt,
    final_verdict: OvenVerdict,
    has_inconclusive: bool,
    has_findings: bool,
) {
    use proofoven_cryptanalysis::witness::{
        ATTACK_FOUND_VERDICT_LABEL, INCONCLUSIVE_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL,
    };
    let findings_present = has_findings
        || matches!(
            final_verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Raw
        );
    if findings_present {
        if horizon.verdict_label == NO_ATTACK_VERDICT_LABEL
            || horizon.verdict_label == INCONCLUSIVE_VERDICT_LABEL
        {
            horizon.verdict_label = FINDINGS_DETECTED_VERDICT_LABEL.to_string();
        }
    } else if has_inconclusive {
        horizon.verdict_label = INCONCLUSIVE_VERDICT_LABEL.to_string();
    } else if horizon.verdict_label == INCONCLUSIVE_VERDICT_LABEL
        || horizon.verdict_label == ATTACK_FOUND_VERDICT_LABEL
        || horizon.verdict_label == FINDINGS_DETECTED_VERDICT_LABEL
    {
        horizon.verdict_label = NO_ATTACK_VERDICT_LABEL.to_string();
    }
}

/// Render a compact Epistemic Horizon Receipt section suitable for embedding inside a card.
pub fn render_horizon_section(
    horizon: &EpistemicHorizonReceipt,
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Epistemic Horizon Receipt"),
        format!("  {} {}", cfg.dim("Status :"), horizon.verdict_label),
    ];
    lines.extend(wrap_labeled_text(
        &format!("  {} ", cfg.dim("Bounds :")),
        11,
        &horizon.horizon_bounds,
        106,
    ));
    lines.push(format!(
        "  {} {} attack class(es)",
        cfg.dim("Checked:"),
        horizon.searched_attacks.len()
    ));
    lines.push(format!("  {}", cfg.dim("Unmodeled classes (NOT ruled out):")));
    for cls in &horizon.unmodeled_classes {
        lines.push(format!("    {}", cfg.dim(&format!("· {cls}"))));
    }
    lines
}

/// Render a rich (or plain/NO_COLOR-safe) attack forensics & horizon report card
/// with witness deduplication and grouped repair recipes.
pub fn render_attack_report_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    let dedup = deduplicate_witnesses(&report.witnesses);
    let is_clean = report.witnesses.is_empty() && report.verdict == OvenVerdict::Baked;
    let (status_pill, border_rgb) = if is_clean {
        (cfg.emerald("✓ CLEAN"), (52, 211, 153))
    } else {
        (
            cfg.verdict_badge(report.verdict),
            cfg.verdict_border_rgb(report.verdict),
        )
    };

    let verified_count = report
        .witnesses
        .iter()
        .filter(|w| w.reexecuted_verified)
        .count();
    let heuristic_count = report.witnesses.len().saturating_sub(verified_count);

    let verdict_detail = if is_clean {
        format!("{} · {:.1}ms", report.horizon.verdict_label, elapsed_ms)
    } else {
        let mut parts = vec![format!("{} verified witness(es)", verified_count)];
        if heuristic_count > 0 {
            parts.push(format!("{} heuristic", heuristic_count));
        }
        if dedup.folded_count > 0 {
            parts.push(format!("{} folded", dedup.folded_count));
        }
        parts.push(format!("{:.1}ms", elapsed_ms));
        parts.join(" · ")
    };

    let header = vec![
        format!("{}  {}", cfg.dim("Target "), cfg.bold(filename)),
        format!(
            "{}  {}  {}",
            cfg.dim("Verdict"),
            status_pill,
            cfg.dim(&format!("({verdict_detail})"))
        ),
    ];

    let mut sections = vec![header];

    for (idx, item) in dedup.items.iter().enumerate() {
        let w = item.primary;
        let accent = cfg.verdict_border_rgb(w.diagnostic.verdict_impact);
        let verify_badge = if w.reexecuted_verified {
            cfg.emerald("✓ VERIFIED (re-executed)")
        } else {
            cfg.amber("⚠ HEURISTIC (static)")
        };

        let mut lines = Vec::new();
        lines.push(format!(
            "{} {} · {} `{}` · {}",
            cfg.crimson(&format!("Defect #{} · [{}]", idx + 1, w.attack_id)),
            cfg.bold(&w.attack_class),
            cfg.dim("target"),
            cfg.cyan(&w.target_name),
            verify_badge,
        ));

        lines.extend(wrap_labeled_text(
            &format!("  {} ", cfg.dim("Summary:")),
            11,
            &w.summary,
            106,
        ));

        let mut attack_meta = Vec::new();
        if let Some(goal) = w.goal {
            attack_meta.push(format!("{} {goal}", cfg.dim("Goal:")));
        }
        if let Some(access) = w.access_model {
            attack_meta.push(format!("{} {access}", cfg.dim("Access:")));
        }
        if let Some(q) = w.queries {
            attack_meta.push(format!("{} {q}", cfg.dim("Queries:")));
        }
        if let Some(bytes) = w.data_bytes {
            attack_meta.push(format!("{} {bytes}B", cfg.dim("Data:")));
        }
        if !attack_meta.is_empty() {
            lines.push(format!(
                "  {}",
                attack_meta.join(&format!(" {} ", cfg.dim("·")))
            ));
        }

        let mut facts = vec![format!(
            "{} {}",
            cfg.dim("Code:"),
            cfg.cyan(&w.diagnostic.code)
        )];
        if let Some(sec) = &w.recovered_secret {
            facts.push(format!("{} {}", cfg.dim("Secret:"), cfg.orange(sec)));
        }
        if let Some(adv) = w.observed_advantage {
            if let Some(bound) = w.claimed_bound {
                facts.push(format!(
                    "{} {:.4} {}",
                    cfg.dim("Advantage:"),
                    adv,
                    cfg.dim(&format!("(bound: {bound:.4})"))
                ));
            } else {
                facts.push(format!("{} {:.4}", cfg.dim("Advantage:"), adv));
            }
        }
        lines.push(format!("  {}", facts.join(&format!(" {} ", cfg.dim("·")))));

        let mut meta_facts = Vec::new();
        if let Some(hop) = &w.diagnostic.failing_hop {
            meta_facts.push(format!("{} {hop}", cfg.dim("Hop:")));
        }
        if let Some(cause) = &w.diagnostic.burn_cause {
            meta_facts.push(format!("{} {cause:?}", cfg.dim("Cause:")));
        }
        if !meta_facts.is_empty() {
            lines.push(format!(
                "  {}",
                meta_facts.join(&format!(" {} ", cfg.dim("·")))
            ));
        }

        if !item.also_affected.is_empty() {
            let names: Vec<String> = item
                .also_affected
                .iter()
                .map(|n| cfg.cyan(n))
                .collect();
            lines.push(format!(
                "  {} {} {}",
                cfg.dim("Also affected:"),
                names.join(", "),
                cfg.dim("(folded inverse helper)")
            ));
        }

        if !source.is_empty()
            && (w.diagnostic.primary_span.line > 0
                || w.diagnostic.primary_span.end > w.diagnostic.primary_span.start)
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
            lines.push(format!("  {}", cfg.dim("Trace:")));
            for (si, step) in w.trace_steps.iter().enumerate() {
                let num = format!("{}.", si + 1);
                lines.extend(wrap_labeled_text(
                    &format!("    {} ", cfg.dim(&num)),
                    4 + num.len() + 1,
                    step,
                    106,
                ));
            }
        }

        if !item.has_grouped_repair && !w.repair_recipe.is_empty() {
            lines.push(format!("  {}", cfg.gold("Repair Recipe:")));
            for (ri, tip) in w.repair_recipe.iter().enumerate() {
                let num = format!("{}.", ri + 1);
                lines.extend(wrap_labeled_text(
                    &format!("    {} ", cfg.dim(&num)),
                    4 + num.len() + 1,
                    tip,
                    106,
                ));
            }
        }

        sections.push(lines);
    }

    if !dedup.grouped_repairs.is_empty() {
        let mut rsec = vec![cfg.gold("Grouped Repair Recipe")];
        for (targets, tips) in &dedup.grouped_repairs {
            rsec.extend(wrap_labeled_text(
                &format!("  {} ", cfg.dim("Applies to:")),
                14,
                &targets.join(", "),
                106,
            ));
            for (ri, tip) in tips.iter().enumerate() {
                let num = format!("{}.", ri + 1);
                rsec.extend(wrap_labeled_text(
                    &format!("    {} ", cfg.dim(&num)),
                    4 + num.len() + 1,
                    tip,
                    106,
                ));
            }
        }
        sections.push(rsec);
    }

    let extra_diags: Vec<DiagnosticEnvelope> = report
        .diagnostics
        .iter()
        .filter(|d| {
            !report
                .witnesses
                .iter()
                .any(|w| w.diagnostic.code == d.code && w.diagnostic.message == d.message)
        })
        .cloned()
        .collect();
    if !extra_diags.is_empty() {
        let mut dsec = vec![cfg.bold("Additional Findings")];
        dsec.extend(render_diagnostics(filename, source, &extra_diags, cfg));
        sections.push(dsec);
    }

    sections.push(render_horizon_section(&report.horizon, cfg));

    render_card(
        title,
        &format!("{status_pill} [{elapsed_ms:.0}ms]"),
        &sections,
        cfg,
        Some(border_rgb),
    )
}
