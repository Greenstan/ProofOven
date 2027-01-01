use super::classical::estimate_classical_fallback;
use super::plots::{build_plot_bundle, export_plot_files};
use super::render::{
    render_param_recommendation, target_status_text, to_est_metric, EstimatePlotOptions,
};
use crate::common::{emit_io_error, estimate_outcome, metric_label};
use crate::render::{make_table, render_card, RenderConfig};
use crate::sarif::build_sarif;
use comfy_table::Cell;
use proofoven_estimators::braille::render_braille_curve;
use proofoven_estimators::estimate_by_name;
use proofoven_estimators::lwe::synthesize_mlwe_params_checked;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_prover::SecurityMetric;
use proofoven_syntax::Span;

pub fn cmd_estimate_scheme(
    scheme: &str,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
    synthesize_params: bool,
    plot_opts: &EstimatePlotOptions<'_>,
    cfg: &RenderConfig,
) -> i32 {
    if !target_bits.is_finite() || target_bits < 0.0 || target_bits.is_sign_negative() {
        emit_io_error(
            scheme,
            &format!("invalid --target-bits `{target_bits}`: must be finite and non-negative"),
            cfg,
        );
        return 1;
    }
    let est_metric = to_est_metric(metric);
    let mut est = match estimate_by_name(scheme, target_bits, est_metric, quantum)
        .or_else(|| estimate_classical_fallback(scheme, target_bits, metric, quantum))
    {
        Some(e) => e,
        None => {
            emit_io_error(
                scheme,
                &format!(
                    "unknown scheme `{scheme}` (try ml-kem-512|ml-kem-768|ml-kem-1024|ml-dsa-44|ml-dsa-65|ml-dsa-87|slh-dsa-128|mceliece-348864|mq-128|lpn-128|lwe-toy|rsa-2048|ristretto255|p256|aes-128)"
                ),
                cfg,
            );
            return 1;
        }
    };
    let eff_bits = if quantum {
        est.quantum_bits
    } else {
        est.classical_bits
    };
    if !eff_bits.is_finite() || eff_bits <= 0.0 || eff_bits + 1e-6 < target_bits {
        est.meets_target = false;
    }

    let param_rec = if synthesize_params {
        match synthesize_mlwe_params_checked(target_bits, quantum) {
            Ok(rec) => Some(rec),
            Err(msg) => {
                emit_io_error(scheme, &msg, cfg);
                return 1;
            }
        }
    } else {
        None
    };

    let (braille_plot, export_notes, plot_notes) = if plot_opts.wants_plot_data() {
        match build_plot_bundle(&est.family, Some(scheme), target_bits, metric, quantum, false) {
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
                    est.family
                )],
            ),
        }
    } else {
        (None, Vec::new(), Vec::new())
    };

    let verdict = if est.meets_target {
        OvenVerdict::Baked
    } else {
        OvenVerdict::BurntWeak
    };
    let (est_status, est_problem, est_badge, est_border) = estimate_outcome(verdict, &[], cfg);
    let exit_code = if est.meets_target {
        0
    } else {
        OvenVerdict::BurntWeak.exit_code(false)
    };

    if cfg.is_sarif() {
        let mut diags = Vec::new();
        if !est.meets_target {
            diags.push(DiagnosticEnvelope::error(
                "E_COMPLEX_BELOW_TARGET",
                OvenVerdict::BurntWeak,
                Span::default(),
                format!(
                    "{}: effective {:.1} b < target {:.1} b (bottleneck: {})",
                    est.scheme, eff_bits, est.target_bits, est.bottleneck
                ),
            ));
        }
        cfg.print_json(&build_sarif("estimate", &est.scheme, "", &diags));
        return exit_code;
    }

    if cfg.is_json() {
        let plot_available = plot_notes.is_empty();
        let mut payload = serde_json::json!({
            "ok": exit_code == 0,
            "status": est_status,
            // Deprecated: problem verdict only (`null` when target met); use `status`.
            "verdict": est_problem,
            "exit_code": exit_code,
            "scheme": est.scheme,
            "family": est.family,
            "target_bits": target_bits,
            "metric": metric_label(metric),
            "quantum": quantum,
            "estimate": est,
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
        format!(
            "Scheme     {}  (family: {})",
            cfg.bold(&est.scheme),
            cfg.cyan(&est.family)
        ),
        format!(
            "Security   {:.1} b classical / {:.1} b quantum  ·  Target: {:.1} b ({})",
            est.classical_bits,
            est.quantum_bits,
            est.target_bits,
            metric_label(metric)
        ),
        format!(
            "Bottleneck {}  ·  Status: {}",
            cfg.bold(&est.bottleneck),
            target_status_text(est.meets_target, false, &[], cfg)
        ),
    ]];

    if !est.attacks.is_empty() {
        let mut tbl = make_table(&["Attack", "Classical Bits", "Quantum Bits", "Beta", "Notes"], cfg);
        for atk in &est.attacks {
            tbl.add_row(vec![
                Cell::new(&atk.attack),
                Cell::new(format!("{:.1} b", atk.classical_bits)),
                Cell::new(format!("{:.1} b", atk.quantum_bits)),
                Cell::new(
                    atk.block_size_beta
                        .map(|b| b.to_string())
                        .unwrap_or_else(|| "-".to_string()),
                ),
                Cell::new(&atk.notes),
            ]);
        }
        sections.push(tbl.to_string().lines().map(|l| l.to_string()).collect());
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
            "ProofOven PQC & Classical Security Estimator",
            &est_badge,
            &sections,
            cfg,
            Some(est_border),
        )
    );
    exit_code
}
