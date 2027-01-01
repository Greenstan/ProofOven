use crate::common::metric_label;
use crate::render::{make_table, RenderConfig};
use comfy_table::{Cell, Color};
use proofoven_estimators::{ParamRecommendation, SecurityMetric as EstMetric};
use proofoven_prover::{ComplexityEstimate, SecurityMetric, SecurityRegime};
use std::path::Path;

pub struct EstimatePlotOptions<'a> {
    pub plot: bool,
    pub export_svg: Option<&'a Path>,
    pub export_pgfplots: Option<&'a Path>,
}

impl EstimatePlotOptions<'_> {
    pub fn wants_plot_data(&self) -> bool {
        self.plot || self.export_svg.is_some() || self.export_pgfplots.is_some()
    }
}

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

pub(super) fn target_status_text(
    meets: bool,
    invalid_params: bool,
    conditional_on: &[String],
    cfg: &RenderConfig,
) -> String {
    if !conditional_on.is_empty() {
        if meets {
            cfg.amber(&format!("conditional on {}", conditional_on.join(", ")))
        } else if invalid_params {
            cfg.amber(&format!(
                "conditional on {} (invalid profile/params)",
                conditional_on.join(", ")
            ))
        } else {
            cfg.amber(&format!(
                "conditional on {} (below target)",
                conditional_on.join(", ")
            ))
        }
    } else if meets {
        cfg.emerald("✓ MEETS TARGET")
    } else if invalid_params {
        cfg.orange("⚠ INVALID PARAMS")
    } else {
        cfg.orange("⚠ BELOW TARGET")
    }
}

pub fn render_complexity_section(est: &ComplexityEstimate, cfg: &RenderConfig) -> Vec<String> {
    let regime_label = match est.regime {
        SecurityRegime::PerfectIT => "Perfect-IT",
        SecurityRegime::StatisticalIT => "Statistical-IT",
        SecurityRegime::Computational => "Computational",
    };
    let meets_overall = est.meets_target;
    let invalid_params = !meets_overall
        && est.overall_provable_bits > 0.0
        && est.overall_provable_bits + 1e-9 >= est.target_bits;
    let status_badge = target_status_text(meets_overall, invalid_params, &est.conditional_on, cfg);

    let has_unverified_component = est
        .components
        .iter()
        .any(|c| !c.conditional_on.is_empty());
    let provable_line = if has_unverified_component {
        format!(
            "  Provable: unverified (nominal {} b)  ·  Target: {:.1} b  ·  Tightness Gap: {:.1} b  ·  Bottleneck: {}",
            format_bits(est.overall_provable_bits),
            est.target_bits,
            est.tightness_gap_bits,
            cfg.bold(&est.bottleneck)
        )
    } else {
        format!(
            "  Provable: {} b  ·  Target: {:.1} b  ·  Tightness Gap: {:.1} b  ·  Bottleneck: {}",
            format_bits(est.overall_provable_bits),
            est.target_bits,
            est.tightness_gap_bits,
            cfg.bold(&est.bottleneck)
        )
    };
    let mut lines = vec![
        format!(
            "{}  {}  ·  Regime: {}  ·  Metric: {}",
            cfg.bold(&est.target_name),
            status_badge,
            cfg.cyan(regime_label),
            cfg.bold(metric_label(est.metric))
        ),
        provable_line,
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
            let is_cond = c.meets_target && !c.conditional_on.is_empty();
            let status_txt = if is_cond {
                "conditional"
            } else if c.meets_target {
                "✓ OK"
            } else {
                "⚠ WEAK"
            };
            let status_cell = if cfg.use_color {
                let rgb = if is_cond {
                    Color::Rgb { r: 245, g: 194, b: 66 }
                } else if c.meets_target {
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

pub(super) fn to_est_metric(m: SecurityMetric) -> EstMetric {
    match m {
        SecurityMetric::BrFixed => EstMetric::BrFixed,
        SecurityMetric::MwWorkfactor => EstMetric::MwWorkfactor,
    }
}

pub(super) fn render_param_recommendation(rec: &ParamRecommendation, cfg: &RenderConfig) -> Vec<String> {
    vec![
        cfg.bold("Synthesized MLWE Parameter Recommendation"),
        format!("  Scheme   : {}", cfg.cyan(&rec.scheme)),
        format!("  Params   : {}", cfg.bold(&rec.suggested_params)),
        format!(
            "  Achieved : {:.1} b classical / {:.1} b quantum (target: {:.1} b{})",
            rec.achieved_classical_bits,
            rec.achieved_quantum_bits,
            rec.target_bits,
            if rec.quantum { " quantum" } else { "" }
        ),
    ]
}
