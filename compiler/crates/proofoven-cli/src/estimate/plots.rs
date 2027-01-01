use super::render::{to_est_metric, EstimatePlotOptions};
use crate::common::emit_io_error;
use crate::render::RenderConfig;
use proofoven_estimators::security_curve_for_family_with_metric;
use proofoven_latex::{render_plot_pgfplots, render_plot_svg, PlotSeries, PlotSpec};
use proofoven_prover::{estimate_gnfs, AssumptionBitSecurity, ComplexityEstimate, SecurityMetric};
use std::fs;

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
pub(super) fn security_curve_for_plot_family(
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

pub(super) fn plot_family_for_estimates(estimates: &[ComplexityEstimate]) -> Option<String> {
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

pub(super) fn build_plot_bundle(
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

pub(super) fn export_plot_files(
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
