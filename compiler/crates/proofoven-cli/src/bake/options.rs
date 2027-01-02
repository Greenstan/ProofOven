use crate::common::{LoadedFile, level_name, parse_file_only};
use crate::render::{RenderConfig, render_attack_report_card, render_horizon_section};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::{AnalysisReport, EpistemicHorizonReceipt};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_lean_bridge::LeanCertResult;
use proofoven_pipeline::lower_and_check_with_level;
use proofoven_prover::{HopStatus, SecurityMetric};
use proofoven_syntax::{Level, Span};
use std::path::Path;
use std::time::Instant;

pub struct BakeOptions<'a> {
    pub level: Option<&'a str>,
    pub seed: Option<&'a str>,
    pub strict: bool,
    pub target_bits: f64,
    pub target_bits_explicit: bool,
    pub property_trials: Option<usize>,
    pub metric: SecurityMetric,
    pub quantum: bool,
    pub export_lean: Option<&'a Path>,
    pub no_lean: bool,
    pub synthesize_sim: bool,
    pub auto_resolve: bool,
    pub suggest_primitives: bool,
    pub certify_rust: bool,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub no_certify: bool,
    pub emit_cert: Option<&'a Path>,
    pub cert_v2: bool,
    pub engine: Option<&'a str>,
    pub shadow: bool,
}


pub(super) fn format_horizon_lines(horizon: &EpistemicHorizonReceipt, cfg: &RenderConfig) -> Vec<String> {
    render_horizon_section(horizon, cfg)
}

pub(super) fn render_burnt_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    // R2-UX-11: Never stamp `(warning · ✓ BAKED)` on diagnostics inside a Burnt/Underbaked card.
    let mut sanitized = report.clone();
    let cap = if sanitized.verdict == OvenVerdict::Baked {
        OvenVerdict::Burnt
    } else {
        sanitized.verdict
    };
    sanitized.diagnostics = sanitize_diags_for_display(&sanitized.diagnostics, cap);
    render_attack_report_card(title, filename, source, &sanitized, elapsed_ms, cfg)
}

pub(crate) fn emit_verify_cert_sarif(
    cert_path: &Path,
    code: &str,
    message: &str,
    accepted: bool,
    cfg: &RenderConfig,
) {
    let diags = if accepted {
        Vec::new()
    } else {
        vec![DiagnosticEnvelope::error(
            code,
            OvenVerdict::Burnt,
            Span::default(),
            message.to_string(),
        )]
    };
    cfg.print_json(&build_sarif(
        "verify-cert",
        &cert_path.display().to_string(),
        "",
        &diags,
    ));
}

/// Final certification gate for `oven bake`.
///
/// Earlier stages use `Baked` to mean "no obstruction found". A user-facing
/// `✓ BAKED` additionally requires:
///   1. an L3 run,
///   2. a verified V3 semantic certificate (`v3_semantic_certified == true`), and
///   3. live Lean 4 verification (`v3_live_lean_verified == true` or verified clean
///      `lean` cert with `0` forbidden axioms).
///
/// Pure-Rust `proofoven-certcheck` is a fast pre-filter only — without live Lean 4,
/// clean L3 runs downgrade to `OvenVerdict::Proofed` (`◌ PROOFED`).
/// Non-`Baked` verdicts pass through unchanged.
pub(super) fn certify_verdict(
    verdict: OvenVerdict,
    level: Level,
    lean: Option<&LeanCertResult>,
    rust_certified: bool,
    only_default_scheme_notions: bool,
    v3_semantic_certified: bool,
    v3_live_lean_verified: bool,
    no_certify: bool,
) -> (OvenVerdict, Option<String>) {
    if verdict != OvenVerdict::Baked {
        return (verdict, None);
    }
    if no_certify {
        return (
            OvenVerdict::Proofed,
            Some("Stage 4 certification skipped (--no-certify); result is uncertified".to_string()),
        );
    }
    if only_default_scheme_notions {
        return (
            OvenVerdict::Proofed,
            Some(
                "checked against default scheme notion(s); add an L3 theorem for certification"
                    .to_string(),
            ),
        );
    }
    let reason = if level != Level::L3 {
        format!(
            "{} run; certification requires L3 and a verified certificate",
            level_name(level)
        )
    } else if !v3_semantic_certified {
        if lean.is_some_and(|c| !c.verified || !c.axiom_audit_clean) {
            "Lean 4 certificate did not verify cleanly".to_string()
        } else {
            "structurally checked; Baked verdict is reserved for V3 semantic certificates (Spec 15 F1)"
                .to_string()
        }
    } else if v3_live_lean_verified {
        return (OvenVerdict::Baked, None);
    } else if rust_certified {
        "Rust-checked via proofoven-certcheck pre-filter only; live Lean 4 certification did not run (--certify-lean / --certify-both required for Baked)".to_string()
    } else {
        match lean {
            Some(c) if c.verified && c.axiom_audit_clean => return (OvenVerdict::Baked, None),
            Some(_) => "Lean 4 certificate did not verify cleanly".to_string(),
            None => "no Lean 4 certificate was verified in this run".to_string(),
        }
    };
    (OvenVerdict::Proofed, Some(reason))
}

/// Lower and statically check an `.oven` AST while applying Spec 15 F6 level enforcement:
pub(super) fn parse_and_lower_file_with_level(
    path: &Path,
    requested_level: Option<Level>,
    cfg: &RenderConfig,
) -> Result<LoadedFile, i32> {
    let start = Instant::now();
    let (display, source, ast) = parse_file_only(path, cfg)?;
    let compiled = lower_and_check_with_level(ast.clone(), requested_level);
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    Ok(LoadedFile {
        path: display,
        source,
        ast,
        ir: compiled.ir,
        diagnostics: compiled.diagnostics,
        elapsed_ms,
    })
}

/// Never render `(warning · ✓ BAKED)` (or a higher verdict badge than the actual bake verdict)
/// on diagnostic banners when the bake itself is not V3-certified `✓ BAKED`.
pub(super) fn sanitize_diags_for_display(
    diags: &[DiagnosticEnvelope],
    effective_verdict: OvenVerdict,
) -> Vec<DiagnosticEnvelope> {
    let cap = if effective_verdict == OvenVerdict::Baked {
        OvenVerdict::Baked
    } else {
        effective_verdict
    };
    diags
        .iter()
        .cloned()
        .map(|mut d| {
            if d.verdict_impact == OvenVerdict::Baked && cap != OvenVerdict::Baked {
                d.verdict_impact = cap;
            }
            d
        })
        .collect()
}

/// Extract a theorem's linkage note if present (either directly on `TheoremProofReport.linkage_note`
/// or via a `W_PROVER_UNLINKED_GAMES` diagnostic).
pub(super) fn theorem_linkage_note(
    thm: &proofoven_prover::TheoremProofReport,
    prover_diags: &[DiagnosticEnvelope],
    total_theorems: usize,
) -> Option<String> {
    if let Some(note) = thm
        .linkage_note
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return Some(note.to_string());
    }
    if let Some(d) = thm
        .diagnostics
        .iter()
        .find(|d| d.code == "W_PROVER_UNLINKED_GAMES")
    {
        return Some(d.message.clone());
    }
    prover_diags
        .iter()
        .find(|d| {
            d.code == "W_PROVER_UNLINKED_GAMES"
                && (d.message.contains(&thm.theorem_name) || total_theorems == 1)
        })
        .map(|d| d.message.clone())
}

/// Label for an intermediate stage verdict shown inside the bake card. A stage
/// result of `Baked` is shown as `◌ PROOFED` unless the whole run certified.
pub(super) fn stage_verdict_label(verdict: OvenVerdict, certified: bool) -> &'static str {
    if verdict == OvenVerdict::Baked && !certified {
        OvenVerdict::Proofed.label()
    } else {
        verdict.label()
    }
}

pub(super) fn hop_status_label(status: HopStatus) -> &'static str {
    match status {
        HopStatus::Verified => "✓ verified",
        HopStatus::Admitted => "◐ admitted",
        HopStatus::Failed => "✗ failed",
        HopStatus::Inconclusive => "? inconclusive",
    }
}
