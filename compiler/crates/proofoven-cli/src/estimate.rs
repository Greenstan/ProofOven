use crate::common::{metric_label, parse_and_lower_file, short_digest};
use crate::render::{make_table, render_card, RenderConfig};
use crate::sarif::build_sarif;
use comfy_table::{Cell, Color};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_prover::{estimate_ir, ComplexityEstimate, ProverConfig, SecurityMetric, SecurityRegime};
use proofoven_syntax::Span;
use std::path::Path;

fn format_bits(v: f64) -> String {
    if v.is_infinite() {
        "∞ (IT)".to_string()
    } else {
        format!("{v:.1}")
    }
}

fn format_cq_pair(c: f64, q: Option<f64>) -> String {
    match q {
        Some(qv) => format!("{} / {}", format_bits(c), format_bits(qv)),
        None => format!("{} / n/a", format_bits(c)),
    }
}

pub fn render_complexity_section(est: &ComplexityEstimate, cfg: &RenderConfig) -> Vec<String> {
    let regime_label = match est.regime {
        SecurityRegime::PerfectIT => "Perfect-IT",
        SecurityRegime::StatisticalIT => "Statistical-IT",
        SecurityRegime::Computational => "Computational",
    };
    let meets_overall =
        est.regime == SecurityRegime::PerfectIT || est.overall_provable_bits + 1e-6 >= est.target_bits;
    let status_badge = if meets_overall {
        cfg.emerald("✓ MEETS TARGET")
    } else {
        cfg.orange("⚠ BELOW TARGET")
    };

    let mut lines = vec![
        format!(
            "{}  {}  ·  Regime: {}  ·  Metric: {}",
            cfg.bold(&est.target_name),
            status_badge,
            cfg.cyan(regime_label),
            cfg.bold(metric_label(est.metric))
        ),
        format!(
            "  Provable: {} b  ·  Target: {:.1} b  ·  Tightness Gap: {:.1} b  ·  Bottleneck: {}",
            format_bits(est.overall_provable_bits),
            est.target_bits,
            est.tightness_gap_bits,
            cfg.bold(&est.bottleneck)
        ),
    ];

    if !est.components.is_empty() {
        let mut table = make_table(
            &[
                "Component",
                "Estimator",
                "Direct C/Q Bits",
                "Tightness Loss",
                "Provable C/Q Bits",
                "Status",
            ],
            cfg,
        );
        for c in &est.components {
            let status_txt = if c.meets_target { "✓ OK" } else { "⚠ WEAK" };
            let status_cell = if cfg.use_color {
                let rgb = if c.meets_target {
                    Color::Rgb { r: 52, g: 211, b: 153 }
                } else {
                    Color::Rgb { r: 249, g: 115, b: 22 }
                };
                Cell::new(status_txt).fg(rgb)
            } else {
                Cell::new(status_txt)
            };
            table.add_row(vec![
                Cell::new(&c.assumption),
                Cell::new(&c.estimator),
                Cell::new(format_cq_pair(c.direct_classical_bits, c.direct_quantum_bits)),
                Cell::new(format!("{:.1} b", c.tightness_loss_bits)),
                Cell::new(format_cq_pair(c.provable_classical_bits, c.provable_quantum_bits)),
                status_cell,
            ]);
        }
        lines.extend(table.to_string().lines().map(|l| l.to_string()));
    }

    if !est.param_fix_suggestions.is_empty() {
        lines.push(format!("  {}", cfg.gold("Recommended Parameter Fixes:")));
        for (i, tip) in est.param_fix_suggestions.iter().enumerate() {
            lines.push(format!("    {}. {tip}", i + 1));
        }
    }

    lines
}

pub fn cmd_estimate(
    file: &Path,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
    cfg: &RenderConfig,
) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    let prover_cfg = ProverConfig {
        target_bits,
        metric,
        quantum,
        strict_l3: false,
    };
    let estimates = estimate_ir(&loaded.ir, &prover_cfg);

    let any_weak = estimates
        .iter()
        .any(|e| e.regime != SecurityRegime::PerfectIT && e.overall_provable_bits + 1e-6 < e.target_bits);
    let verdict = if any_weak {
        OvenVerdict::BurntWeak
    } else {
        OvenVerdict::Baked
    };
    let exit_code = if any_weak {
        OvenVerdict::BurntWeak.exit_code(false)
    } else {
        0
    };

    if cfg.is_sarif() {
        let mut diags = Vec::new();
        for est in &estimates {
            if est.regime != SecurityRegime::PerfectIT
                && est.overall_provable_bits + 1e-6 < est.target_bits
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
        cfg.print_json(&build_sarif("estimate", &loaded.path, &loaded.source, &diags));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": !any_weak,
            "verdict": verdict,
            "exit_code": exit_code,
            "file": loaded.path,
            "blake3_digest": loaded.ir.blake3_digest,
            "target_bits": target_bits,
            "metric": metric_label(metric),
            "quantum": quantum,
            "estimates": estimates,
        }));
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

    print!(
        "{}",
        render_card(
            "ProofOven Bit-Security Estimate",
            &cfg.verdict_badge(verdict),
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(verdict)),
        )
    );
    exit_code
}
