use super::plots::{build_plot_bundle, export_plot_files, security_curve_for_plot_family};
use super::render::{render_param_recommendation, EstimatePlotOptions};
use crate::common::{emit_io_error, estimate_outcome, metric_label};
use crate::render::{make_table, render_card, RenderConfig};
use crate::sarif::build_sarif;
use comfy_table::Cell;
use proofoven_estimators::braille::render_braille_curve;
use proofoven_estimators::lwe::synthesize_mlwe_params_checked;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_prover::SecurityMetric;
use proofoven_syntax::Span;

pub fn cmd_estimate_family(
    family: &str,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
    synthesize_params: bool,
    plot_opts: &EstimatePlotOptions<'_>,
    cfg: &RenderConfig,
) -> i32 {
    if !target_bits.is_finite() || target_bits < 0.0 || target_bits.is_sign_negative() {
        emit_io_error(
            family,
            &format!("invalid --target-bits `{target_bits}`: must be finite and non-negative"),
            cfg,
        );
        return 1;
    }
    let (title, primary_pts, spec) =
        match build_plot_bundle(family, None, target_bits, metric, quantum, false) {
            Some(bundle) => bundle,
            None => {
                emit_io_error(
                    family,
                    &format!(
                        "unknown family `{family}` (try ml-kem|ml-dsa|slh-dsa|mceliece|sd|mq|lpn|mlwe|lwe|rsa|ddh|symmetric)"
                    ),
                    cfg,
                );
                return 1;
            }
        };

    let param_rec = if synthesize_params {
        match synthesize_mlwe_params_checked(target_bits, quantum) {
            Ok(rec) => Some(rec),
            Err(msg) => {
                emit_io_error(family, &msg, cfg);
                return 1;
            }
        }
    } else {
        None
    };

    let export_notes = match export_plot_files(&spec, plot_opts, cfg) {
        Ok(notes) => notes,
        Err(code) => return code,
    };

    let braille_plot = if plot_opts.plot {
        Some(render_braille_curve(
            &title,
            &primary_pts,
            48,
            10,
            Some(target_bits),
        ))
    } else {
        None
    };

    let classical_pts = security_curve_for_plot_family(family, metric, false);
    let quantum_pts = security_curve_for_plot_family(family, metric, true);
    let any_meets = primary_pts
        .iter()
        .any(|&(_, bits)| bits > 0.0 && bits + 1e-6 >= target_bits);
    let verdict = if any_meets {
        OvenVerdict::Baked
    } else {
        OvenVerdict::BurntWeak
    };
    let (est_status, est_problem, est_badge, est_border) = estimate_outcome(verdict, &[], cfg);
    let exit_code = if any_meets {
        0
    } else {
        OvenVerdict::BurntWeak.exit_code(false)
    };

    if cfg.is_sarif() {
        let mut diags = Vec::new();
        if !any_meets {
            diags.push(DiagnosticEnvelope::error(
                "E_COMPLEX_BELOW_TARGET",
                OvenVerdict::BurntWeak,
                Span::default(),
                format!(
                    "family `{family}` has no parameter set meeting target {:.1} b ({})",
                    target_bits,
                    if quantum { "quantum" } else { "classical" }
                ),
            ));
        }
        cfg.print_json(&build_sarif("estimate", family, "", &diags));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "status": est_status,
            // Deprecated: problem verdict only (`null` when target met); use `status`.
            "verdict": est_problem,
            "exit_code": exit_code,
            "family": family,
            "target_bits": target_bits,
            "metric": metric_label(metric),
            "quantum": quantum,
            "points": primary_pts,
            "plot_spec": spec,
            "synthesized_params": param_rec,
            "plot": braille_plot,
            "exported_svg": plot_opts.export_svg.map(|p| p.display().to_string()),
            "exported_pgfplots": plot_opts.export_pgfplots.map(|p| p.display().to_string()),
        }));
        return exit_code;
    }

    let min_bits = primary_pts
        .iter()
        .map(|(_, y)| *y)
        .fold(f64::INFINITY, f64::min);
    let max_bits = primary_pts
        .iter()
        .map(|(_, y)| *y)
        .fold(f64::NEG_INFINITY, f64::max);

    let mut sections = vec![vec![
        format!(
            "Family     {}  ({} curve points)",
            cfg.bold(&family.to_ascii_uppercase()),
            primary_pts.len()
        ),
        format!(
            "Range      {:.1} b .. {:.1} b {}  ·  Target: {:.1} b ({})",
            min_bits,
            max_bits,
            if quantum { "quantum" } else { "classical" },
            target_bits,
            metric_label(metric)
        ),
    ]];

    let mut tbl = make_table(
        &[spec.x_label.as_str(), "Classical Bits", "Quantum Bits", "Target"],
        cfg,
    );
    for (idx, &(x, c_bits)) in classical_pts.iter().enumerate() {
        let q_bits = quantum_pts.get(idx).map(|(_, q)| *q).unwrap_or(c_bits);
        let eff = if quantum { q_bits } else { c_bits };
        let ok = eff > 0.0 && eff + 1e-6 >= target_bits;
        tbl.add_row(vec![
            Cell::new(format!("{x:.0}")),
            Cell::new(format!("{c_bits:.1} b")),
            Cell::new(format!("{q_bits:.1} b")),
            Cell::new(if ok { "✓ OK" } else { "⚠ BELOW" }),
        ]);
    }
    sections.push(tbl.to_string().lines().map(|l| l.to_string()).collect());

    if let Some(ref rec) = param_rec {
        sections.push(render_param_recommendation(rec, cfg));
    }

    if let Some(ref p) = braille_plot {
        sections.push(p.lines().map(|l| l.to_string()).collect());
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
            "ProofOven Family Security Curve Estimator",
            &est_badge,
            &sections,
            cfg,
            Some(est_border),
        )
    );
    exit_code
}
