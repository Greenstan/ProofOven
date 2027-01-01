use crate::common::{
    dedup_diagnostics, emit_io_error, estimate_outcome, metric_label, parse_and_lower_file,
    short_digest,
};
use crate::render::render_diagnostics;
use crate::render::{make_table, render_card, RenderConfig};
use crate::sarif::build_sarif;
use comfy_table::{Cell, Color};
use proofoven_estimators::braille::render_braille_curve;
use proofoven_estimators::lwe::synthesize_mlwe_params_checked;
use proofoven_estimators::{
    estimate_by_name, security_curve_for_family_with_metric, AttackEstimate, ParamRecommendation,
    SchemeEstimate, SecurityMetric as EstMetric,
};
use proofoven_ir::assumptions::lookup_stdlib_primitive_name;
use proofoven_ir::primitives::{all_primitives, PrimitiveKind, PrimitiveStatus};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_latex::{render_plot_pgfplots, render_plot_svg, PlotSeries, PlotSpec};
use proofoven_prover::{
    estimate_gnfs, estimate_pollard_rho, estimate_symmetric, prove_ir, AssumptionBitSecurity,
    ComplexityEstimate, ProverConfig, SecurityMetric, SecurityRegime,
};
use proofoven_syntax::{Level, Span};
use std::fs;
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

fn target_status_text(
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

fn to_est_metric(m: SecurityMetric) -> EstMetric {
    match m {
        SecurityMetric::BrFixed => EstMetric::BrFixed,
        SecurityMetric::MwWorkfactor => EstMetric::MwWorkfactor,
    }
}

fn estimate_classical_fallback(
    scheme: &str,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> Option<SchemeEstimate> {
    let norm = scheme.trim().to_ascii_lowercase().replace('_', "-");
    let est_metric = to_est_metric(metric);

    if let Some(prim) =
        lookup_stdlib_primitive_name(&norm).and_then(|canon| all_primitives().iter().find(|p| p.name == canon))
    {
        if prim.status == PrimitiveStatus::Broken {
            let label = format!("Broken ({})", prim.name);
            return Some(SchemeEstimate {
                scheme: scheme.to_string(),
                family: "Broken".to_string(),
                classical_bits: 0.0,
                quantum_bits: 0.0,
                bottleneck: label.clone(),
                attacks: vec![AttackEstimate {
                    attack: label,
                    classical_bits: 0.0,
                    quantum_bits: 0.0,
                    block_size_beta: None,
                    notes: prim.broken_assumption.to_string(),
                }],
                metric: est_metric,
                target_bits,
                meets_target: false,
            });
        }
    }

    if let Some(bits_str) = norm.strip_prefix("rsa-")
        && !bits_str.is_empty()
        && bits_str.chars().all(|c| c.is_ascii_digit())
        && let Ok(mod_bits) = bits_str.parse::<f64>()
        && mod_bits.is_finite()
        && mod_bits >= 1.0
        && mod_bits <= 1_000_000.0
    {
        let (classical, q_bits) = estimate_gnfs(mod_bits);
        let eff = if quantum { q_bits } else { classical };
        return Some(SchemeEstimate {
            scheme: scheme.to_string(),
            family: "RSA/GNFS".to_string(),
            classical_bits: classical,
            quantum_bits: q_bits,
            bottleneck: if quantum {
                "Shor's algorithm".to_string()
            } else {
                "GNFS".to_string()
            },
            attacks: vec![AttackEstimate {
                attack: "GNFS / Shor".to_string(),
                classical_bits: classical,
                quantum_bits: q_bits,
                block_size_beta: None,
                notes: format!("RSA-{mod_bits:.0} modulus"),
            }],
            metric: est_metric,
            target_bits,
            meets_target: eff > 0.0 && eff + 1e-6 >= target_bits,
        });
    }

    if matches!(
        norm.as_str(),
        "ristretto255"
            | "curve25519"
            | "ed25519"
            | "p256"
            | "p-256"
            | "secp256r1"
            | "secp256k1"
            | "p384"
            | "p-384"
            | "p521"
            | "p-521"
            | "bls12-381"
            | "bn254"
    ) {
        let (classical, q_bits, label) = estimate_pollard_rho(&norm);
        let eff = if quantum { q_bits } else { classical };
        return Some(SchemeEstimate {
            scheme: scheme.to_string(),
            family: "EllipticCurve/DLog".to_string(),
            classical_bits: classical,
            quantum_bits: q_bits,
            bottleneck: if quantum {
                "Shor's ECDLP".to_string()
            } else {
                label.to_string()
            },
            attacks: vec![AttackEstimate {
                attack: label.to_string(),
                classical_bits: classical,
                quantum_bits: q_bits,
                block_size_beta: None,
                notes: format!("Generic group / Pollard rho on {scheme}"),
            }],
            metric: est_metric,
            target_bits,
            meets_target: eff > 0.0 && eff + 1e-6 >= target_bits,
        });
    }

    let is_symmetric_primitive = lookup_stdlib_primitive_name(&norm)
        .and_then(|canon| all_primitives().iter().find(|p| p.name == canon))
        .is_some_and(|p| {
            matches!(
                p.kind,
                PrimitiveKind::Aead
                    | PrimitiveKind::BlockCipher
                    | PrimitiveKind::StreamCipher
                    | PrimitiveKind::SymEncMode
                    | PrimitiveKind::Hash
                    | PrimitiveKind::Mac
                    | PrimitiveKind::Kdf
                    | PrimitiveKind::PuncturedPrf
            )
        });
    let is_explicit_symmetric_alias = matches!(
        norm.as_str(),
        "aes-128"
            | "aes128"
            | "aes-192"
            | "aes192"
            | "aes-256"
            | "aes256"
            | "chacha20"
            | "chacha20-poly1305"
            | "sha-256"
            | "sha256"
            | "sha-512"
            | "sha512"
            | "sha3-256"
            | "sha3-512"
            | "blake3"
            | "ascon"
    );
    if is_symmetric_primitive || is_explicit_symmetric_alias {
        let (classical, q_bits, label) = estimate_symmetric(&norm, None);
        let eff = if quantum { q_bits } else { classical };
        return Some(SchemeEstimate {
            scheme: scheme.to_string(),
            family: "Symmetric".to_string(),
            classical_bits: classical,
            quantum_bits: q_bits,
            bottleneck: if quantum {
                "Grover's search".to_string()
            } else {
                label.to_string()
            },
            attacks: vec![AttackEstimate {
                attack: label.to_string(),
                classical_bits: classical,
                quantum_bits: q_bits,
                block_size_beta: None,
                notes: format!("Symmetric primitive {scheme}"),
            }],
            metric: est_metric,
            target_bits,
            meets_target: eff > 0.0 && eff + 1e-6 >= target_bits,
        });
    }

    None
}

fn render_param_recommendation(rec: &ParamRecommendation, cfg: &RenderConfig) -> Vec<String> {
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

fn family_x_label(family_key: &str) -> &'static str {
    let norm = family_key
        .trim()
        .to_ascii_lowercase()
        .replace(['_', ' '], "-");
    match norm.as_str() {
        "lwe" | "mlwe" | "rlwe" | "ml-kem" | "kyber" | "lattice" | "ml-dsa" | "dilithium"
        | "sis" | "msis" => "Lattice Dimension n",
        "slh-dsa" | "sphincs" | "hash" | "crhf" | "cr" => "NIST Security Parameter",
        "sd" | "mceliece" | "code" | "isd" => "Code Length n",
        "mq" | "multivariate" => "Variables n",
        "lpn" => "Secret Dimension k",
        "ddh" | "cdh" | "dlog" | "ecdlp" | "group" | "elliptic" | "ellipticcurve/dlog"
        | "ristretto255" | "curve25519" | "ed25519" | "p256" | "curve.p256" | "p-256" => {
            "Group Order Bits (log2 p)"
        }
        "rsa" | "gnfs" | "factoring" | "strongrsa" | "rsa/gnfs" => "RSA Modulus Bits",
        "symmetric" | "prf" | "prp" | "sprp" | "aead" | "mac" | "ind_cpa" | "ind_cca"
        | "ind_cca2" | "euf_cma" | "suf_cma" => "Key Size (bits)",
        _ => "Parameter",
    }
}

/// Security curve for the family actually reported by an estimate component.
///
/// PQC families delegate to `proofoven-estimators::security_curve_for_family_with_metric`;
/// classical families use the same resolved-assumption family ids (`ddh`/`group`, `rsa`, `prf`/
/// symmetric) that the prover/estimator report in `AssumptionBitSecurity.family_id`.
fn security_curve_for_plot_family(
    family: &str,
    metric: SecurityMetric,
    quantum: bool,
) -> Vec<(f64, f64)> {
    let est_metric = to_est_metric(metric);
    let direct = security_curve_for_family_with_metric(family, est_metric, quantum);
    if !direct.is_empty() {
        return direct;
    }
    let norm = family
        .trim()
        .to_ascii_lowercase()
        .replace(['_', ' '], "-");
    let compact: String = norm.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '/').collect();
    if compact == "mlwe"
        || compact == "lwe"
        || compact == "rlwe"
        || compact == "lwe/mlwe"
        || compact == "ml-kem"
        || compact == "kyber"
        || compact == "lattice"
        || compact.contains("mlwe")
        || compact.contains("lwe")
        || compact.contains("ml-kem")
        || compact.contains("lattice")
    {
        return security_curve_for_family_with_metric("mlwe", est_metric, quantum);
    }
    if compact == "ml-dsa"
        || compact == "dilithium"
        || compact == "sis"
        || compact == "msis"
        || compact.contains("ml-dsa")
        || compact.contains("sis")
    {
        return security_curve_for_family_with_metric("ml-dsa", est_metric, quantum);
    }
    if compact == "hash"
        || compact == "crhf"
        || compact == "cr"
        || compact == "slh-dsa"
        || compact == "sphincs"
        || compact.contains("slh-dsa")
        || compact.contains("sphincs")
    {
        return security_curve_for_family_with_metric("slh-dsa", est_metric, quantum);
    }
    if matches!(
        compact.as_str(),
        "sd" | "mceliece" | "code" | "isd"
    ) {
        return security_curve_for_family_with_metric("sd", est_metric, quantum);
    }
    if matches!(compact.as_str(), "mq" | "multivariate") {
        return security_curve_for_family_with_metric("mq", est_metric, quantum);
    }
    if compact == "lpn" {
        return security_curve_for_family_with_metric("lpn", est_metric, quantum);
    }
    if matches!(
        compact.as_str(),
        "ddh"
            | "cdh"
            | "dlog"
            | "ecdlp"
            | "group"
            | "elliptic"
            | "ellipticcurve"
            | "ristretto255"
            | "curve25519"
            | "ed25519"
            | "p192"
            | "p256"
            | "p384"
            | "p521"
            | "curve.p192"
            | "curve.p256"
            | "curve.p384"
            | "curve.p521"
            | "p-256"
            | "p-384"
            | "p-521"
            | "secp256r1"
            | "secp256k1"
    ) {
        let xs = [128.0, 160.0, 192.0, 224.0, 256.0, 320.0, 384.0, 448.0, 521.0];
        return xs
            .into_iter()
            .map(|bits| {
                let classical = 0.5 * bits;
                let q = 0.0; // Shor breaks generic discrete log in polynomial time.
                (bits, if quantum { q } else { classical })
            })
            .collect();
    }
    if matches!(
        compact.as_str(),
        "rsa" | "gnfs" | "factor" | "factoring" | "strongrsa"
    ) {
        let xs = [1024.0, 1536.0, 2048.0, 3072.0, 4096.0];
        return xs
            .into_iter()
            .map(|bits| {
                let (classical, q) = estimate_gnfs(bits);
                (bits, if quantum { q } else { classical })
            })
            .collect();
    }
    if matches!(
        compact.as_str(),
        "symmetric"
            | "prf"
            | "prp"
            | "sprp"
            | "aead"
            | "mac"
            | "eufcma"
            | "sufcma"
            | "indcpa"
            | "indcca"
            | "indcca2"
            | "otind"
            | "grover"
    ) {
        let xs = [64.0, 96.0, 104.0, 112.0, 128.0, 160.0, 192.0, 224.0, 256.0];
        return xs
            .into_iter()
            .map(|bits| (bits, if quantum { 0.5 * bits } else { bits }))
            .collect();
    }
    Vec::new()
}

fn component_plot_family(component: &AssumptionBitSecurity) -> String {
    let fam = component
        .family_id
        .trim()
        .to_ascii_lowercase()
        .replace(['_', ' '], "-");
    if !fam.is_empty() && fam != "unknown" {
        return fam;
    }
    let est = component.estimator.to_ascii_lowercase();
    if est.contains("pollardrho")
        || est.contains("ggm")
        || est.contains("ecdlp")
        || est.contains("tnfs")
    {
        return "group".to_string();
    }
    if est.contains("gnfs") {
        return "rsa".to_string();
    }
    if est.contains("coresvp") || est.contains("bkz") || est.contains("sis") {
        if component.assumption.to_ascii_lowercase().contains("sis") {
            return "sis".to_string();
        }
        return "mlwe".to_string();
    }
    if est.contains("grover")
        || est.contains("symmetric")
        || est.contains("keysearch")
        || est.contains("collisionsearch")
        || est.contains("birthday")
    {
        return "symmetric".to_string();
    }
    String::new()
}

fn plot_family_for_estimates(estimates: &[ComplexityEstimate]) -> Option<String> {
    for est in estimates {
        if let Some(c) = est
            .components
            .iter()
            .find(|c| c.assumption == est.bottleneck && !c.family_id.trim().is_empty())
        {
            let fam = component_plot_family(c);
            if !fam.is_empty() {
                return Some(fam);
            }
        }
        if let Some(c) = est
            .components
            .iter()
            .find(|c| !c.family_id.trim().is_empty() || !c.estimator.trim().is_empty())
        {
            let fam = component_plot_family(c);
            if !fam.is_empty() {
                return Some(fam);
            }
        }
    }
    None
}

fn build_plot_bundle(
    family: &str,
    scheme_hint: Option<&str>,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
    allow_mlwe_fallback: bool,
) -> Option<(String, Vec<(f64, f64)>, PlotSpec)> {
    let mut key = family.to_string();
    let mut classical_pts = security_curve_for_plot_family(family, metric, false);
    let mut quantum_pts = security_curve_for_plot_family(family, metric, true);

    if classical_pts.is_empty()
        && let Some(sh) = scheme_hint
    {
        classical_pts = security_curve_for_plot_family(sh, metric, false);
        quantum_pts = security_curve_for_plot_family(sh, metric, true);
        if !classical_pts.is_empty() {
            key = sh.to_string();
        }
    }
    if classical_pts.is_empty() {
        if !allow_mlwe_fallback {
            return None;
        }
        let est_metric = to_est_metric(metric);
        classical_pts = security_curve_for_family_with_metric("mlwe", est_metric, false);
        quantum_pts = security_curve_for_family_with_metric("mlwe", est_metric, true);
        key = "MLWE".to_string();
    }

    let primary_pts = if quantum {
        quantum_pts.clone()
    } else {
        classical_pts.clone()
    };

    let display_label = key.to_ascii_uppercase();
    let title = format!(
        "{display_label} {} Bit-Security Curve",
        if quantum { "Quantum" } else { "Classical" }
    );

    let mut series = Vec::new();
    if !classical_pts.is_empty() {
        series.push(PlotSeries {
            label: format!("{display_label} Classical"),
            points: classical_pts.clone(),
            color_hex: Some("#2563eb".to_string()),
        });
    }
    if !quantum_pts.is_empty() {
        series.push(PlotSeries {
            label: format!("{display_label} Quantum"),
            points: quantum_pts,
            color_hex: Some("#dc2626".to_string()),
        });
    }
    if let (Some(&(x0, _)), Some(&(x1, _))) = (primary_pts.first(), primary_pts.last()) {
        series.push(PlotSeries {
            label: format!("Target ({target_bits:.0} b)"),
            points: vec![(x0, target_bits), (x1, target_bits)],
            color_hex: Some("#059669".to_string()),
        });
    }

    let spec = PlotSpec {
        title: title.clone(),
        x_label: family_x_label(&key).to_string(),
        y_label: "Bit Security (bits)".to_string(),
        series,
    };

    Some((title, primary_pts, spec))
}

fn export_plot_files(
    spec: &PlotSpec,
    plot_opts: &EstimatePlotOptions<'_>,
    cfg: &RenderConfig,
) -> Result<Vec<String>, i32> {
    let mut confirmations = Vec::new();
    if let Some(svg_path) = plot_opts.export_svg {
        if let Some(parent) = svg_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            emit_io_error(&svg_path.display().to_string(), &e.to_string(), cfg);
            return Err(1);
        }
        let svg_content = render_plot_svg(spec);
        if let Err(e) = fs::write(svg_path, svg_content) {
            emit_io_error(&svg_path.display().to_string(), &e.to_string(), cfg);
            return Err(1);
        }
        confirmations.push(format!("Exported SVG plot → {}", svg_path.display()));
    }
    if let Some(tex_path) = plot_opts.export_pgfplots {
        if let Some(parent) = tex_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            emit_io_error(&tex_path.display().to_string(), &e.to_string(), cfg);
            return Err(1);
        }
        let tex_content = render_plot_pgfplots(spec);
        if let Err(e) = fs::write(tex_path, tex_content) {
            emit_io_error(&tex_path.display().to_string(), &e.to_string(), cfg);
            return Err(1);
        }
        confirmations.push(format!("Exported PGFPlots LaTeX → {}", tex_path.display()));
    }
    Ok(confirmations)
}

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
    let mut stage4_diags = Vec::new();
    let mut v3_certified_indices = std::collections::BTreeSet::new();
    if loaded.ir.level == Level::L3 {
        let stage4_opts = crate::bake::Stage4CertOptions::default();
        let stem = file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("estimate");
        if let Ok(stage4) = crate::bake::certify_prover_report(
            &loaded.ir,
            &prover_report,
            loaded.ir.level,
            stem,
            &stage4_opts,
        ) {
            if !stage4.v3_failed_indices.is_empty() {
                for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
                    if stage4.v3_failed_indices.contains(&thm_idx) {
                        thm.verdict = OvenVerdict::Underbaked;
                    }
                }
                if matches!(
                    prover_report.verdict,
                    OvenVerdict::Baked
                        | OvenVerdict::Proofed
                        | OvenVerdict::NoClaims
                        | OvenVerdict::ParBaked
                ) {
                    prover_report.verdict = OvenVerdict::Underbaked;
                }
            }
            for o in &stage4.v3_outcomes {
                if o.outcome.rust_accepted
                    && o.outcome.certificate.is_some()
                    && !stage4.v3_failed_indices.contains(&o.theorem_index)
                {
                    v3_certified_indices.insert(o.theorem_index);
                }
            }
            crate::bake::apply_l3_cert_conditional_estimates(
                loaded.ir.level,
                stage4_opts.no_certify,
                &mut prover_report,
                &stage4.v3_outcomes,
                &stage4.v3_failed_indices,
            );
            stage4_diags = stage4.diagnostics;
        }
    }
    // GW5 FAM-05 (Kimi:RT-1-25): A theorem whose prover verdict is `Underbaked` / `Raw` /
    // `Burnt` / `BurntWeak`, or that retains an uncertified `HopStatus::Inconclusive` hop,
    // MUST NOT report `meets_target = true` or `status: "MeetsTarget"`.
    let level_label = match loaded.ir.level {
        Level::L0 => "L0",
        Level::L1 => "L1",
        Level::L2 => "L2",
        Level::L3 => "L3",
    };
    for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
        let is_v3_certified = v3_certified_indices.contains(&thm_idx);
        let has_unverified_inconc = thm
            .hops
            .iter()
            .any(|h| h.status == proofoven_prover::HopStatus::Inconclusive)
            && !is_v3_certified;
        // GW5 FAM-24 (Kimi:RT-4-11): Explicit `by admit(...)` or omitted/empty proofs
        // must never report `meets_target: true`, `"MeetsTarget"`, or exit 0.
        // Complete 0-admit proofs (and L2 opaque `by reduce` steps without explicit admits)
        // emit `W_ESTIMATE_CONDITIONAL` in all formats while keeping exit 0 when numeric
        // security meets target.
        let has_explicit_admit_hop = thm.hops.iter().any(|h| {
            matches!(h.status, proofoven_prover::HopStatus::Admitted)
                && h.strategy.to_ascii_lowercase().contains("admit")
        });
        let has_admit_or_omitted =
            has_explicit_admit_hop || (thm.hops.is_empty() && thm.admit_count > 0);
        let unverified_verdict = matches!(
            thm.verdict,
            OvenVerdict::Underbaked | OvenVerdict::Raw | OvenVerdict::Burnt | OvenVerdict::BurntWeak
        );
        if has_unverified_inconc || has_admit_or_omitted {
            if matches!(
                thm.verdict,
                OvenVerdict::Baked
                    | OvenVerdict::Proofed
                    | OvenVerdict::NoClaims
                    | OvenVerdict::ParBaked
            ) {
                thm.verdict = OvenVerdict::Underbaked;
            }
            if matches!(
                prover_report.verdict,
                OvenVerdict::Baked
                    | OvenVerdict::Proofed
                    | OvenVerdict::NoClaims
                    | OvenVerdict::ParBaked
            ) {
                prover_report.verdict = OvenVerdict::Underbaked;
            }
        }
        if has_unverified_inconc {
            let bt = format!("`{}`", thm.theorem_name);
            let sq = format!("'{}'", thm.theorem_name);
            let already_has_err = stage4_diags.iter().any(|d| {
                d.severity == proofoven_ir::Severity::Error
                    && (d.message.contains(&bt) || d.message.contains(&sq))
            });
            if !already_has_err {
                let msg = if loaded.ir.level != Level::L3 {
                    format!(
                        "Theorem `{}` defers hop verification to Stage 4 CoreV3, which is disabled below level L3 (current level {level_label}); hops remain unverified.",
                        thm.theorem_name
                    )
                } else {
                    format!(
                        "Theorem `{}` retains inconclusive hop(s) that were not certified by Stage 4 CoreV3; security estimate is unverified.",
                        thm.theorem_name
                    )
                };
                stage4_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        msg,
                    )
                    .with_cause(proofoven_ir::BurnCause::CapabilityGap),
                );
            }
        }
        if has_admit_or_omitted && thm.complexity.is_none() {
            let admit_msg = if thm.hops.is_empty() && thm.admit_count > 0 {
                format!(
                    "Theorem `{}` has an omitted/empty proof ({} open admit(s)); bit-security estimate is unverified.",
                    thm.theorem_name, thm.admit_count
                )
            } else if thm.admit_count > 0 {
                format!(
                    "Theorem `{}` contains {} open admit(s); bit-security estimate is unverified.",
                    thm.theorem_name, thm.admit_count
                )
            } else {
                format!(
                    "Theorem `{}` is unverified (ParBaked); bit-security estimate is unverified.",
                    thm.theorem_name
                )
            };
            stage4_diags.push(DiagnosticEnvelope::warning(
                "W_ESTIMATE_CONDITIONAL",
                Span::default(),
                admit_msg,
            ));
        }
        if (has_unverified_inconc || has_admit_or_omitted || unverified_verdict)
            && let Some(est) = thm.complexity.as_mut()
        {
            est.meets_target = false;
            if has_admit_or_omitted
                && !est
                    .conditional_on
                    .iter()
                    .any(|x| x.contains("admit") || x.contains("omitted") || x.contains("ParBaked"))
            {
                let label = if thm.hops.is_empty() && thm.admit_count > 0 {
                    format!("omitted/empty proof ({} open admit(s))", thm.admit_count)
                } else if thm.admit_count > 0 {
                    format!("{} open admit(s)", thm.admit_count)
                } else {
                    "unverified ParBaked theorem".to_string()
                };
                est.conditional_on.push(label);
            }
            if has_unverified_inconc {
                let label = if loaded.ir.level != Level::L3 {
                    format!(
                        "inconclusive hop(s) unverified (Stage 4 CoreV3 requires L3, current level {level_label})"
                    )
                } else {
                    "inconclusive hop(s) not certified by Stage 4 CoreV3".to_string()
                };
                if !est.conditional_on.iter().any(|x| x == &label) {
                    est.conditional_on.push(label);
                }
                if est.regime == SecurityRegime::PerfectIT {
                    est.regime = SecurityRegime::StatisticalIT;
                    est.overall_provable_bits = 0.0;
                    est.tightness_gap_bits = 0.0;
                    est.bottleneck = "Unestablished (unverified inconclusive hop)".to_string();
                }
            }
        }
    }
    let estimates: Vec<ComplexityEstimate> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();
    let mut all_diags = loaded.diagnostics.clone();
    all_diags.extend(prover_report.diagnostics.clone());
    all_diags.extend(stage4_diags);
    for thm in &prover_report.theorems {
        all_diags.extend(thm.diagnostics.clone());
    }
    // GW5 FAM-24 (Kimi:RT-4-11): Emit `W_ESTIMATE_CONDITIONAL` in shared `all_diags`
    // before all format branches so plain, JSON, and SARIF all surface conditionality.
    for est in &estimates {
        if !est.conditional_on.is_empty() {
            all_diags.push(DiagnosticEnvelope::warning(
                "W_ESTIMATE_CONDITIONAL",
                Span::default(),
                format!(
                    "{}: bit-security estimate ({:.1} b) is conditional/unverified on {}",
                    est.target_name,
                    est.overall_provable_bits,
                    est.conditional_on.join(", ")
                ),
            ));
        }
    }
    let all_diags = dedup_diagnostics(all_diags);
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
