use crate::bake::{certify_prover_report, Stage4CertOptions};
use crate::common::{
    build_eval_options, dedup_diagnostics, emit_io_error, is_valid_lean_root, level_name,
    parse_level,
};
use crate::kitchen::KitchenManifest;
use crate::mutate::run_soundness_mutant_suite;
use crate::render::{render_card, RenderConfig};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::{run_l1_falsifier, AttackOptions};
use proofoven_eval::EvalOptions;
use proofoven_ir::audit_types::{StageAudit, StageRunStatus};
use proofoven_ir::{check_adequacy, ClaimAuditRecord, OvenVerdict, Severity, ToolchainAudit};
use proofoven_lean_bridge::audit_axioms_and_bijection;
use proofoven_pipeline::{
    classify_theorem_provenance, collect_uncovered_security_target_diags, extract_security_claims,
    gate_analysis_against_claims, inject_legacy_primitive_protocol_witnesses,
    lower_and_check_with_level, run_zk_bake_checks,
};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::{Level, Spanned, TopDecl};
use rayon::prelude::*;
use serde::Serialize;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::time::Instant;

/// Deterministic default seed for inline `test` and `property` blocks during `verify-artifact`.
const DEFAULT_VERIFY_ARTIFACT_SEED: u64 = 0x5052_4F4F_464F_5645;

#[derive(Debug, Clone, Copy, Default)]
pub struct VerifyArtifactOptions<'a> {
    pub out_badge: Option<&'a Path>,
    pub strict: bool,
    pub lean_root: Option<&'a Path>,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub no_lean: bool,
    pub emit_certs: Option<&'a Path>,
    pub cert_v2: bool,
    pub seed: Option<&'a str>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ArtifactFileReport {
    pub path: String,
    pub blake3: String,
    pub level: String,
    pub verdict: OvenVerdict,
    pub theorems: usize,
    pub open_admits: usize,
    pub errors: usize,
    pub attack_witnesses: usize,
    pub tests_total: usize,
    pub tests_passed: usize,
    pub tests_failed: usize,
    pub cert_backend: String,
    pub v3_semantic_certified: bool,
    pub certificates_verified: usize,
    pub certificates_failed: usize,
    pub cert_blake3: Option<String>,
    pub emitted_cert_path: Option<String>,
    pub details: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stage_audits: Vec<StageAudit>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub claim_provenance: Vec<ClaimAuditRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub toolchain_audit: Option<ToolchainAudit>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StrictAuditSummary {
    pub mutation_suite: String,
    pub mutants_total: usize,
    pub mutants_killed: usize,
    pub mutation_kill_rate: f64,
    pub lean_root: Option<String>,
    pub lean_skipped: bool,
    pub lean_bijection_ok: Option<bool>,
    pub lean_axiom_hygiene_clean: Option<bool>,
    pub forbidden_axioms: Vec<String>,
    pub passed: bool,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ArtifactBadgeV1 {
    pub schema: &'static str,
    pub ok: bool,
    pub target: String,
    pub badge_tier: String,
    pub badge_label: String,
    pub verdict: OvenVerdict,
    pub rigor_level: String,
    pub artifact_blake3: String,
    pub short_blake3: String,
    pub kitchen_manifest_included: bool,
    pub lockfile_included: bool,
    pub hashed_files: Vec<String>,
    pub files_checked: usize,
    pub total_theorems: usize,
    pub open_admits: usize,
    pub total_errors: usize,
    pub attack_witnesses: usize,
    pub tests_total: usize,
    pub tests_passed: usize,
    pub tests_failed: usize,
    pub cert_backend: String,
    pub v3_semantic_certified: bool,
    pub certificates_verified: usize,
    pub certificates_failed: usize,
    pub strict_mode: bool,
    pub no_lean: bool,
    pub strict_audit: Option<StrictAuditSummary>,
    pub badge_svg_path: Option<String>,
    pub files: Vec<ArtifactFileReport>,
    pub elapsed_ms: f64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stage_audits: Vec<StageAudit>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub claim_provenance: Vec<ClaimAuditRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub toolchain_audit: Option<ToolchainAudit>,
}

fn xml_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            c => out.push(c),
        }
    }
    out
}

fn format_gold_backend_tag(cert_backend: &str, no_lean: bool) -> &'static str {
    match cert_backend {
        "Dual-Certified (Rust + Lean 4)" => "(Rust+Lean4)",
        "Lean-Certified (Lean 4)" => "(Lean4)",
        _ if no_lean => "(Rust, no-lean)",
        _ => "(Rust)",
    }
}

fn format_badge_status_text(
    badge_tier: &str,
    rigor_level: &str,
    cert_backend: &str,
    no_lean: bool,
    open_admits: usize,
    verdict: OvenVerdict,
    short_blake3: &str,
    structurally_checked_l3: bool,
) -> String {
    match badge_tier {
        "Gold / Certified" => {
            let tag = format_gold_backend_tag(cert_backend, no_lean);
            format!(
                "ProofOven Verified · {rigor_level} Certified {tag} · BLAKE3:{short_blake3}"
            )
        }
        "Silver / Functional" => {
            if open_admits > 0 || verdict == OvenVerdict::ParBaked {
                format!("ProofOven Functional · Par-Baked · BLAKE3:{short_blake3}")
            } else if structurally_checked_l3 {
                format!(
                    "ProofOven Functional · {rigor_level} Structurally Checked (V3 Pending) · BLAKE3:{short_blake3}"
                )
            } else {
                format!(
                    "ProofOven Functional · {rigor_level} Executable · BLAKE3:{short_blake3}"
                )
            }
        }
        _ => format!("ProofOven Unverified · Failed · BLAKE3:{short_blake3}"),
    }
}

/// Render an editorial charcoal-and-hearth SVG conference verification badge.
pub fn render_verification_badge_svg(badge: &ArtifactBadgeV1) -> String {
    let status_text = if !badge.badge_label.is_empty() {
        badge.badge_label.clone()
    } else {
        format_badge_status_text(
            &badge.badge_tier,
            &badge.rigor_level,
            &badge.cert_backend,
            badge.no_lean,
            badge.open_admits,
            badge.verdict,
            &badge.short_blake3,
            false,
        )
    };
    let (accent, seal_bg, seal_mark) = match badge.badge_tier.as_str() {
        "Gold / Certified" => ("#c9964a", "#252017", "✓"),
        "Silver / Functional" => ("#8c99ad", "#1c212b", "◐"),
        _ => ("#b85c5c", "#26191b", "✗"),
    };

    let width = (status_text.len() * 7 + 128).max(420);
    let escaped_text = xml_escape(&status_text);
    let escaped_tier = xml_escape(&badge.badge_tier);

    format!(
        r##"<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="34" viewBox="0 0 {width} 34" role="img" aria-label="{escaped_text}">
  <title>{escaped_text} ({escaped_tier})</title>
  <rect x="0.5" y="0.5" width="{w1}" height="33" rx="6" fill="#161922" stroke="#2b3245" stroke-width="1"/>
  <rect x="1" y="1" width="34" height="32" rx="5" fill="{seal_bg}"/>
  <line x1="35" y1="1" x2="35" y2="33" stroke="#2b3245" stroke-width="1"/>
  <circle cx="18" cy="17" r="9" fill="none" stroke="{accent}" stroke-width="1.5"/>
  <text x="18" y="21" text-anchor="middle" fill="{accent}" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="11" font-weight="700">{seal_mark}</text>
  <text x="48" y="21" fill="#e6eaf2" font-family="Inter, -apple-system, BlinkMacSystemFont, sans-serif" font-size="12" font-weight="600" letter-spacing="0.01em">{escaped_text}</text>
</svg>
"##,
        w1 = width - 1,
    )
}

fn normalize_posix_path(path: &Path) -> String {
    path.components()
        .filter_map(|c| match c {
            Component::Normal(os) => Some(os.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join("/")
}

fn collect_oven_files_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(name, "target" | ".git" | ".lake" | "node_modules") {
                continue;
            }
            collect_oven_files_recursive(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("oven") {
            out.push(path);
        }
    }
}

fn level_rank(level: Level) -> u8 {
    match level {
        Level::L0 => 0,
        Level::L1 => 1,
        Level::L2 => 2,
        Level::L3 => 3,
    }
}

fn verdict_rank(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::NoClaims => 2,
        OvenVerdict::ParBaked => 3,
        OvenVerdict::Underbaked => 4,
        OvenVerdict::BurntWeak => 5,
        OvenVerdict::Burnt => 6,
        OvenVerdict::Raw => 7,
    }
}

fn worst_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_rank(b) > verdict_rank(a) {
        b
    } else {
        a
    }
}

fn has_inline_tests(items: &[Spanned<TopDecl>]) -> bool {
    for item in items {
        match &item.node {
            TopDecl::Test { .. } | TopDecl::Property { .. } => return true,
            TopDecl::Module { body, .. } => {
                if has_inline_tests(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

#[derive(Debug, Clone, Copy)]
enum ArtifactCertMode {
    RustOnly,
    LeanOnly,
    Both,
}

fn resolve_cert_mode(opts: &VerifyArtifactOptions<'_>) -> ArtifactCertMode {
    if opts.no_lean {
        ArtifactCertMode::RustOnly
    } else if opts.certify_both || (opts.strict && !opts.certify_lean) {
        ArtifactCertMode::Both
    } else if opts.certify_lean {
        ArtifactCertMode::LeanOnly
    } else {
        ArtifactCertMode::RustOnly
    }
}

fn build_verify_eval_options(seed_raw: Option<&str>, file_path: &Path) -> Result<EvalOptions, String> {
    let mut opts = if let Some(s) = seed_raw {
        build_eval_options(Some(s), "cpu", &[])?
    } else {
        let mut o = EvalOptions::default();
        o.seed = DEFAULT_VERIFY_ARTIFACT_SEED;
        o
    };
    opts.base_dir = Some(
        file_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| ".".to_string()),
    );
    Ok(opts)
}

fn verify_single_oven_file(
    path: &Path,
    rel_posix: &str,
    source: &str,
    cert_mode: ArtifactCertMode,
    min_level: Option<Level>,
    opts: &VerifyArtifactOptions<'_>,
) -> Result<(Level, ArtifactFileReport), (String, String)> {
    let file_hash = blake3::hash(source.as_bytes()).to_hex().to_string();
    let mut details = Vec::new();

    let ast = match proofoven_syntax::parse(source) {
        Ok(a) => a,
        Err(errs) => {
            for e in errs.iter().take(3) {
                details.push(format!("parse error [{}]: {}", e.code, e.message));
            }
            return Ok((
                Level::L0,
                ArtifactFileReport {
                    path: rel_posix.to_string(),
                    blake3: file_hash.clone(),
                    level: "L0".to_string(),
                    verdict: OvenVerdict::Raw,
                    theorems: 0,
                    open_admits: 0,
                    errors: errs.len(),
                    attack_witnesses: 0,
                    tests_total: 0,
                    tests_passed: 0,
                    tests_failed: 0,
                    cert_backend: "None".to_string(),
                    v3_semantic_certified: false,
                    certificates_verified: 0,
                    certificates_failed: 0,
                    cert_blake3: None,
                    emitted_cert_path: None,
                    details,
                    stage_audits: vec![StageAudit {
                        stage: "stage1_parse_lower_check".to_string(),
                        status: StageRunStatus::Ran,
                        digest: Some(file_hash),
                        elapsed_ms: None,
                    }],
                    claim_provenance: Vec::new(),
                    toolchain_audit: None,
                },
            ));
        }
    };

    // Stage 1: Level-enforced lower, typecheck, Model Adequacy Gate, and plugin schema validation
    let compiled = lower_and_check_with_level(ast.clone(), min_level);
    let mut static_diags = compiled.diagnostics;
    static_diags.extend(check_adequacy(&compiled.ir));
    static_diags.extend(DetectorRegistry::validate_oven_plugins(&ast));
    if opts.strict && matches!(compiled.ir.level, Level::L2 | Level::L3) {
        for d in &mut static_diags {
            if d.code == "W_ADEQ_MISSING_PARTIES" {
                d.severity = Severity::Error;
                d.verdict_impact = OvenVerdict::Underbaked;
            }
        }
    }
    let static_diags = dedup_diagnostics(static_diags);
    let static_errors: Vec<_> = static_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    for d in static_errors.iter().take(3) {
        details.push(format!("[{}] {}", d.code, d.message));
    }

    // Stage 2: L1 Falsifier + Legacy/Broken Primitive Guardrail + ZK AC4 checks (claim-gated, shared with `oven bake`)
    let mut analysis = run_l1_falsifier(&compiled.ir);
    inject_legacy_primitive_protocol_witnesses(&ast, &compiled.ir, &mut analysis, opts.strict);
    let _ = run_zk_bake_checks(&ast, &compiled.ir, AttackOptions::default(), &mut analysis);
    let claims = extract_security_claims(&ast, &compiled.ir);
    let has_no_claims = claims.claims.is_empty();
    if has_no_claims {
        for w in &analysis.witnesses {
            details.push(format!(
                "unclaimed cryptanalysis witness (non-burning, run `oven attack`): {} ({})",
                w.attack_id, w.target_name
            ));
        }
        analysis.witnesses.clear();
        analysis.verdict = OvenVerdict::NoClaims;
    } else {
        gate_analysis_against_claims(&claims, rel_posix, &mut analysis);
        for w in analysis.witnesses.iter().take(8) {
            if w.reexecuted_verified || w.diagnostic.verdict_impact == OvenVerdict::Burnt {
                details.push(format!("attack witness: {} ({})", w.attack_id, w.summary));
            } else {
                details.push(format!(
                    "suspected static finding (non-burning, not re-executed): {} ({})",
                    w.attack_id, w.summary
                ));
            }
        }
    }

    // Inline `test` and `property` execution (only when present in AST)
    let mut tests_total = 0usize;
    let mut tests_passed = 0usize;
    let mut tests_failed = 0usize;
    if static_errors.is_empty() && has_inline_tests(&ast.items) {
        let eval_opts = build_verify_eval_options(opts.seed, path)
            .map_err(|e| ("seed".to_string(), e))?;
        if eval_opts.seed_bytes.is_none() {
            details.push(format!(
                "inline test/property checks use deterministic seed 0x{:016x} (pass `--seed os` for real randomness)",
                eval_opts.seed
            ));
        }
        match proofoven_eval::run_tests(&ast, eval_opts) {
            Ok(outcomes) => {
                tests_total = outcomes.len();
                for o in &outcomes {
                    if o.passed {
                        tests_passed += 1;
                    } else {
                        tests_failed += 1;
                        let err_msg = o.error.as_deref().unwrap_or("assertion failed");
                        if let Some(ref ce) = o.shrunk_counterexample {
                            details.push(format!(
                                "property `{}` failed: {} (counterexample: {})",
                                o.name, err_msg, ce
                            ));
                        } else {
                            details.push(format!("test `{}` failed: {}", o.name, err_msg));
                        }
                    }
                }
            }
            Err(e) => {
                tests_total = 1;
                tests_failed = 1;
                details.push(format!("inline test runner error: {e}"));
            }
        }
    }

    // Stage 2b: Information-flow check (parity with `oven bake` — RT-BAKE-01).
    let infoflow_report = proofoven_prover::check_infoflow(&compiled.ir.ast, &compiled.ir);
    let infoflow_errors: Vec<_> = infoflow_report
        .findings
        .iter()
        .filter(|f| f.code == "E_INFOFLOW_SECRET_LEAK")
        .collect();
    for f in &infoflow_errors {
        details.push(format!(
            "[E_INFOFLOW_SECRET_LEAK] protocol `{}` leaks secret `{}` to `{}`",
            f.protocol, f.variable, f.sink
        ));
    }

    // Stage 3: Game-Hop Prover & Bound Algebra
    let prover_cfg = ProverConfig {
        strict_l3: compiled.ir.level == Level::L3,
        cli_strict: opts.strict,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(&compiled.ir, &prover_cfg);
    let open_admits: usize = compiled
        .ir
        .theorem_items
        .iter()
        .map(|t| t.admit_count)
        .sum::<usize>()
        .max(prover_report.theorems.iter().map(|t| t.admit_count).sum());
    if open_admits > 0 {
        details.push(format!("{open_admits} open admit_hop(s) remaining"));
    }
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .take(3)
    {
        details.push(format!("[{}] {}", d.code, d.message));
    }

    // Shared uncovered-security-declaration gate (parity with `oven bake` — E_PROVER_EMPTY_PROOF).
    let empty_set: BTreeSet<usize> = BTreeSet::new();
    let empty_protos: BTreeSet<&str> = BTreeSet::new();
    let (uncovered_diags, uncovered_underbaked) = collect_uncovered_security_target_diags(
        &compiled.ir.ast,
        &compiled.ir,
        &prover_report,
        &empty_set,
        &empty_protos,
        &empty_protos,
    );
    for d in &uncovered_diags {
        details.push(format!("[{}] {}", d.code, d.message));
    }

    // Phase 11 Step 7 (Wave 7): L3 scheme correctness gate (same fail-closed rule as `oven bake`).
    let l3_correct = if compiled.ir.level == Level::L3 {
        let want_lean = !opts.no_lean && !matches!(cert_mode, ArtifactCertMode::RustOnly);
        let lean_root = if want_lean {
            crate::common::find_lean_root(opts.lean_root)
        } else {
            None
        };
        crate::scheme_correct::check_l3_scheme_correctness(
            &compiled.ir,
            want_lean,
            lean_root.as_deref(),
        )
    } else {
        crate::scheme_correct::L3SchemeCorrectness::default()
    };

    let mut verdict = if has_no_claims {
        OvenVerdict::NoClaims
    } else {
        OvenVerdict::Baked
    };
    for d in &l3_correct.diagnostics {
        details.push(format!("[{}] {}", d.code, d.message));
        if d.severity == Severity::Error {
            verdict = worst_verdict(verdict, d.verdict_impact);
        }
    }
    if !static_errors.is_empty() {
        let diag_worst = static_errors
            .iter()
            .map(|d| d.verdict_impact)
            .max()
            .unwrap_or(OvenVerdict::Burnt);
        verdict = worst_verdict(verdict, diag_worst);
    }
    if matches!(
        analysis.verdict,
        OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked | OvenVerdict::Raw
    ) || analysis
        .witnesses
        .iter()
        .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt)
    {
        verdict = worst_verdict(verdict, analysis.verdict);
        if analysis
            .witnesses
            .iter()
            .any(|w| w.reexecuted_verified && w.diagnostic.verdict_impact == OvenVerdict::Burnt)
        {
            verdict = worst_verdict(verdict, OvenVerdict::Burnt);
        }
    }
    verdict = worst_verdict(verdict, prover_report.verdict);
    if !infoflow_errors.is_empty() || uncovered_underbaked {
        verdict = worst_verdict(verdict, OvenVerdict::Underbaked);
    }
    if open_admits > 0 && verdict == OvenVerdict::Baked {
        verdict = OvenVerdict::ParBaked;
    }

    let mut total_errors = static_errors.len()
        + infoflow_errors.len()
        + uncovered_diags.len()
        + prover_report
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count()
        + l3_correct
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count();

    // Stage 4: Shared Kernel Certification (zero drift with `oven bake`)
    let mut cert_backend = "None".to_string();
    let mut v3_semantic_certified = false;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut cert_blake3: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut v3_live_lean_ok = false;
    let mut v3_core_digests: Vec<Option<String>> = vec![None; prover_report.theorems.len()];
    let mut stage4_ran = false;

    let stage12_clean = static_errors.is_empty()
        && !matches!(
            verdict,
            OvenVerdict::Raw | OvenVerdict::Underbaked | OvenVerdict::Burnt | OvenVerdict::BurntWeak
        );

    if !prover_report.theorems.is_empty() && stage12_clean {
        stage4_ran = true;
        let emit_cert_file: Option<PathBuf> = opts.emit_certs.map(|dir| {
            let rel_no_ext = rel_posix.strip_suffix(".oven").unwrap_or(rel_posix);
            dir.join(format!("{rel_no_ext}.cert.json"))
        });
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("module");
        let (certify_rust, certify_lean, certify_both) = match cert_mode {
            ArtifactCertMode::RustOnly => (true, false, false),
            ArtifactCertMode::LeanOnly => (false, true, false),
            ArtifactCertMode::Both => (false, false, true),
        };
        let s4_opts = Stage4CertOptions {
            export_lean: None,
            emit_cert: emit_cert_file.as_deref(),
            lean_root_override: opts.lean_root,
            certify_rust,
            certify_lean,
            certify_both,
            strict: opts.strict && !opts.no_lean,
            no_lean: false,
            no_certify: false,
            cert_v2: opts.cert_v2,
        };
        let s4 = certify_prover_report(
            &compiled.ir,
            &prover_report,
            compiled.ir.level,
            stem,
            &s4_opts,
        )?;
        cert_backend = s4.cert_backend.to_string();
        v3_semantic_certified = s4.v3_semantic_certified;
        certificates_verified = s4.certificates_verified;
        certificates_failed = s4.certificates_failed;
        cert_blake3 = s4.cert_blake3;
        emitted_cert_path = s4.emitted_cert_path;
        v3_live_lean_ok = !s4.v3_lean_results.is_empty()
            && s4
                .v3_lean_results
                .iter()
                .all(|r| r.accepted && r.forbidden_axioms.is_empty());
        for item in &s4.v3_outcomes {
            if item.outcome.rust_accepted
                && !s4.v3_failed_indices.contains(&item.theorem_index)
                && let Some(slot) = v3_core_digests.get_mut(item.theorem_index)
            {
                *slot = item
                    .outcome
                    .certificate
                    .as_ref()
                    .map(|c| c.core_blake3().to_string());
            }
        }
        for d in &s4.diagnostics {
            if d.severity == Severity::Error {
                total_errors += 1;
                details.push(format!("[{}] {}", d.code, d.message));
            }
        }
        if let Some(impact) = s4.verdict_impact {
            verdict = worst_verdict(verdict, impact);
        }
        if certificates_failed > 0 && !matches!(verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked)
        {
            verdict = worst_verdict(verdict, OvenVerdict::Underbaked);
        }
    } else if !prover_report.theorems.is_empty() {
        cert_backend = "Uncertified".to_string();
    }

    if tests_failed > 0
        && !matches!(
            verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked
        )
    {
        verdict = OvenVerdict::Raw;
    }

    // Spec 15 F1: `Baked` is strictly reserved for V3 semantic certificates.
    if verdict == OvenVerdict::Baked && !v3_semantic_certified {
        verdict = OvenVerdict::Proofed;
        details.push(
            "structurally checked; Baked verdict is reserved for V3 semantic certificates (Spec 15 F1)"
                .to_string(),
        );
    }

    let stage_audits = vec![
        StageAudit {
            stage: "stage1_parse_lower_check".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(file_hash.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage1b_infoflow".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(compiled.ir.blake3_digest.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage2_falsify_and_zk".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(compiled.ir.blake3_digest.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage3_prove_and_coverage".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(compiled.ir.blake3_digest.clone()),
            elapsed_ms: None,
        },
        if stage4_ran {
            StageAudit {
                stage: "stage4_certify".to_string(),
                status: StageRunStatus::Ran,
                digest: cert_blake3.clone(),
                elapsed_ms: None,
            }
        } else {
            StageAudit {
                stage: "stage4_certify".to_string(),
                status: StageRunStatus::Skipped {
                    reason: if prover_report.theorems.is_empty() {
                        "no theorems to certify".to_string()
                    } else {
                        "skipped due to earlier errors".to_string()
                    },
                },
                digest: None,
                elapsed_ms: None,
            }
        },
    ];
    let claim_provenance: Vec<ClaimAuditRecord> = prover_report
        .theorems
        .iter()
        .enumerate()
        .map(|(thm_idx, thm)| {
            let v3_digest = if v3_live_lean_ok {
                v3_core_digests.get(thm_idx).and_then(|d| d.as_deref())
            } else {
                None
            };
            ClaimAuditRecord {
                target: thm.theorem_name.clone(),
                claim: thm.claimed_bound.clone(),
                verdict: thm.verdict,
                provenance: classify_theorem_provenance(
                    &thm.theorem_name,
                    thm.verdict,
                    v3_digest,
                    None,
                ),
            }
        })
        .collect();

    Ok((
        compiled.ir.level,
        ArtifactFileReport {
            path: rel_posix.to_string(),
            blake3: file_hash,
            level: level_name(compiled.ir.level).to_string(),
            verdict,
            theorems: prover_report.theorems.len(),
            open_admits,
            errors: total_errors,
            attack_witnesses: analysis
                .witnesses
                .iter()
                .filter(|w| {
                    w.reexecuted_verified || w.diagnostic.verdict_impact == OvenVerdict::Burnt
                })
                .count(),
            tests_total,
            tests_passed,
            tests_failed,
            cert_backend,
            v3_semantic_certified,
            certificates_verified,
            certificates_failed,
            cert_blake3,
            emitted_cert_path,
            details,
            stage_audits,
            claim_provenance,
            toolchain_audit: None,
        },
    ))
}

fn run_strict_audit(lean_root_opt: Option<&Path>, no_lean: bool) -> StrictAuditSummary {
    let mut notes = Vec::new();
    let (rows, lean_root) = run_soundness_mutant_suite(lean_root_opt, !no_lean);

    let total_checked = rows.len();
    let killed = rows.iter().filter(|r| r.killed).count();
    let kill_rate = if total_checked > 0 {
        (killed as f64 / total_checked as f64) * 100.0
    } else {
        0.0
    };
    for r in rows.iter().filter(|r| !r.killed) {
        notes.push(format!(
            "Mutant {} survived (observed: {}, detail: {})",
            r.id, r.observed_code, r.detail
        ));
    }

    if no_lean {
        notes.push(
            "Lean 4 audit skipped (--no-lean); mutants verified via pure-Rust + proofoven-certcheck"
                .to_string(),
        );
        let passed = total_checked > 0 && killed == total_checked;
        return StrictAuditSummary {
            mutation_suite: "soundness".to_string(),
            mutants_total: total_checked,
            mutants_killed: killed,
            mutation_kill_rate: kill_rate,
            lean_root: None,
            lean_skipped: true,
            lean_bijection_ok: None,
            lean_axiom_hygiene_clean: None,
            forbidden_axioms: Vec::new(),
            passed,
            notes,
        };
    }

    // Strict mode WITHOUT --no-lean: NEVER silently skip Lean 4!
    let (lean_bijection_ok, lean_axiom_hygiene_clean, forbidden_axioms, lean_ok) = match &lean_root
    {
        Some(lr) if is_valid_lean_root(lr) => match audit_axioms_and_bijection(lr) {
            Ok(rep) => {
                if !rep.passed {
                    notes.push("Lean 4 axiom/bijection audit reported issues".to_string());
                }
                let axioms_clean = rep.forbidden_axioms.is_empty();
                let ok = rep.passed && rep.bijection_ok && axioms_clean;
                (Some(rep.bijection_ok), Some(axioms_clean), rep.forbidden_axioms, ok)
            }
            Err(e) => {
                notes.push(format!("Lean 4 axiom/bijection audit failed: {e}"));
                (None, None, Vec::new(), false)
            }
        },
        Some(lr) => {
            notes.push(format!(
                "Lean 4 workspace invalid (missing lakefile.toml/lakefile.lean): {}",
                lr.display()
            ));
            (None, None, Vec::new(), false)
        }
        None => {
            notes.push(
                "Lean 4 workspace (`lean/`) not found; --strict requires Lean 4 unless --no-lean is explicitly passed"
                    .to_string(),
            );
            (None, None, Vec::new(), false)
        }
    };

    let passed = total_checked > 0 && killed == total_checked && lean_ok;

    StrictAuditSummary {
        mutation_suite: "soundness".to_string(),
        mutants_total: total_checked,
        mutants_killed: killed,
        mutation_kill_rate: kill_rate,
        lean_root: lean_root.map(|p| p.display().to_string()),
        lean_skipped: false,
        lean_bijection_ok,
        lean_axiom_hygiene_clean,
        forbidden_axioms,
        passed,
        notes,
    }
}

pub fn cmd_verify_artifact(
    target: &Path,
    opts: &VerifyArtifactOptions<'_>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    if !target.exists() {
        emit_io_error(
            &target.display().to_string(),
            &format!("artifact path does not exist: {}", target.display()),
            cfg,
        );
        return 1;
    }

    let (oven_entries, kitchen_path, lock_path): (Vec<(String, PathBuf)>, Option<PathBuf>, Option<PathBuf>) =
        if target.is_file() {
            let parent = target
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."));
            let k = parent.join("ProofOven.kitchen");
            let l = parent.join("proofoven.lock");
            let norm_name = target
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| normalize_posix_path(target));
            (
                vec![(norm_name, target.to_path_buf())],
                k.is_file().then_some(k),
                l.is_file().then_some(l),
            )
        } else {
            let mut files = Vec::new();
            collect_oven_files_recursive(target, &mut files);
            let mut entries: Vec<(String, PathBuf)> = files
                .into_iter()
                .map(|p| {
                    let rel = p.strip_prefix(target).unwrap_or(&p);
                    (normalize_posix_path(rel), p)
                })
                .collect();
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            let k = target.join("ProofOven.kitchen");
            let l = target.join("proofoven.lock");
            (
                entries,
                k.is_file().then_some(k),
                l.is_file().then_some(l),
            )
        };

    if oven_entries.is_empty() {
        emit_io_error(
            &target.display().to_string(),
            &format!("no `.oven` files found in `{}`", target.display()),
            cfg,
        );
        return 1;
    }

    // Read all files up front and compute deterministic, path-normalized BLAKE3 digest
    let mut hash_items: Vec<(String, Vec<u8>)> = Vec::new();
    let mut kitchen_included = false;
    let mut kitchen_min_level: Option<Level> = None;
    if let Some(ref kp) = kitchen_path {
        match fs::read(kp) {
            Ok(bytes) => {
                if let Ok(raw_toml) = std::str::from_utf8(&bytes)
                    && let Ok(manifest) = KitchenManifest::parse_toml(raw_toml)
                    && let Some(ref lvl_raw) = manifest.project.level
                    && let Ok(lvl) = parse_level(lvl_raw)
                {
                    kitchen_min_level = Some(lvl);
                }
                hash_items.push(("ProofOven.kitchen".to_string(), bytes));
                kitchen_included = true;
            }
            Err(e) => {
                emit_io_error(&kp.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        }
    }
    let mut lockfile_included = false;
    if let Some(ref lp) = lock_path {
        match fs::read(lp) {
            Ok(bytes) => {
                hash_items.push(("proofoven.lock".to_string(), bytes));
                lockfile_included = true;
            }
            Err(e) => {
                emit_io_error(&lp.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        }
    }

    let mut oven_sources: Vec<(String, PathBuf, String)> = Vec::with_capacity(oven_entries.len());
    for (rel_posix, file_path) in oven_entries {
        let source = match fs::read_to_string(&file_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&file_path.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        };
        hash_items.push((rel_posix.clone(), source.as_bytes().to_vec()));
        oven_sources.push((rel_posix, file_path, source));
    }

    hash_items.sort_by(|a, b| a.0.cmp(&b.0));
    let mut hasher = blake3::Hasher::new();
    let mut hashed_files = Vec::with_capacity(hash_items.len());
    for (norm_name, bytes) in &hash_items {
        hasher.update(norm_name.as_bytes());
        hasher.update(b"\0");
        hasher.update(bytes);
        hasher.update(b"\0");
        hashed_files.push(norm_name.clone());
    }
    let artifact_blake3 = hasher.finalize().to_hex().to_string();
    let short_blake3 = artifact_blake3[..12.min(artifact_blake3.len())].to_string();

    let cert_mode = resolve_cert_mode(opts);

    let mut file_reports = Vec::with_capacity(oven_sources.len());
    let mut overall_verdict = OvenVerdict::Baked;
    let mut lowest_level = Level::L3;
    let mut total_theorems = 0usize;
    let mut open_admits = 0usize;
    let mut total_errors = 0usize;
    let mut attack_witnesses = 0usize;
    let mut tests_total = 0usize;
    let mut tests_passed = 0usize;
    let mut tests_failed = 0usize;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;

    let per_file_results: Vec<Result<(Level, ArtifactFileReport), (String, String)>> =
        if oven_sources.len() > 1 {
            oven_sources
                .par_iter()
                .map(|(rel_posix, file_path, source)| {
                    verify_single_oven_file(
                        file_path,
                        rel_posix,
                        source,
                        cert_mode,
                        kitchen_min_level,
                        opts,
                    )
                })
                .collect()
        } else {
            oven_sources
                .iter()
                .map(|(rel_posix, file_path, source)| {
                    verify_single_oven_file(
                        file_path,
                        rel_posix,
                        source,
                        cert_mode,
                        kitchen_min_level,
                        opts,
                    )
                })
                .collect()
        };

    // Collect in deterministic sorted order so the first Err matches sequential execution.
    let per_file_results = match per_file_results
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(v) => v,
        Err((err_target, err_msg)) => {
            emit_io_error(&err_target, &err_msg, cfg);
            return 1;
        }
    };

    for (lvl, rep) in per_file_results {
        if level_rank(lvl) < level_rank(lowest_level) {
            lowest_level = lvl;
        }
        overall_verdict = worst_verdict(overall_verdict, rep.verdict);
        total_theorems += rep.theorems;
        open_admits += rep.open_admits;
        total_errors += rep.errors;
        attack_witnesses += rep.attack_witnesses;
        tests_total += rep.tests_total;
        tests_passed += rep.tests_passed;
        tests_failed += rep.tests_failed;
        certificates_verified += rep.certificates_verified;
        certificates_failed += rep.certificates_failed;
        file_reports.push(rep);
    }

    let (strict_audit, toolchain_audit) = if opts.strict {
        (
            Some(run_strict_audit(opts.lean_root, opts.no_lean)),
            Some(proofoven_engines::EngineRegistry::default().build_toolchain_audit()),
        )
    } else {
        (None, None)
    };
    let strict_failed = strict_audit.as_ref().is_some_and(|s| !s.passed)
        || (opts.strict && open_admits > 0);

    let all_files_l3 = lowest_level == Level::L3;
    let rigor_level = level_name(lowest_level).to_string();

    let is_failed = strict_failed
        || total_errors > 0
        || tests_failed > 0
        || attack_witnesses > 0
        || certificates_failed > 0
        || matches!(
            overall_verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked | OvenVerdict::Raw
        );

    let all_theorem_files_certified = file_reports.iter().all(|f| {
        f.theorems == 0 || (f.certificates_verified >= f.theorems && f.certificates_failed == 0)
    });

    // Spec 15 F1: `Gold / Certified` (`L3 Certified`) is strictly reserved for V3 semantic
    // certificates (every theorem file must pass V3 Core certification, plus live Lean 4
    // when `--certify-lean`/`--certify-both`/`--strict` is active).
    let v3_semantic_certified = !file_reports.is_empty()
        && file_reports
            .iter()
            .filter(|f| f.theorems > 0)
            .all(|f| f.v3_semantic_certified)
        && file_reports.iter().any(|f| f.v3_semantic_certified);
    let structurally_checked_l3 = !is_failed
        && open_admits == 0
        && matches!(overall_verdict, OvenVerdict::Baked | OvenVerdict::Proofed)
        && all_files_l3
        && total_theorems >= 1
        && certificates_verified >= total_theorems
        && certificates_failed == 0
        && all_theorem_files_certified;

    let is_gold = v3_semantic_certified
        && overall_verdict == OvenVerdict::Baked
        && structurally_checked_l3;

    let cert_backend = if total_theorems == 0 {
        "None".to_string()
    } else if is_gold {
        match cert_mode {
            ArtifactCertMode::Both => "Dual-Certified (Rust + Lean 4)".to_string(),
            ArtifactCertMode::LeanOnly => "Lean-Certified (Lean 4)".to_string(),
            ArtifactCertMode::RustOnly => "Rust-Checked (proofoven-certcheck)".to_string(),
        }
    } else if structurally_checked_l3 {
        "Structurally Checked (V3 Pending)".to_string()
    } else {
        "Uncertified".to_string()
    };

    let (badge_tier, ok, exit_code) = if is_failed {
        let code = if matches!(overall_verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked) {
            3
        } else {
            1
        };
        ("Failed".to_string(), false, code)
    } else if is_gold {
        ("Gold / Certified".to_string(), true, 0)
    } else {
        ("Silver / Functional".to_string(), true, 0)
    };

    let badge_label = format_badge_status_text(
        &badge_tier,
        &rigor_level,
        &cert_backend,
        opts.no_lean,
        open_admits,
        overall_verdict,
        &short_blake3,
        structurally_checked_l3,
    );

    let any_stage_ran = |stage: &str| {
        file_reports.iter().any(|f| {
            f.stage_audits
                .iter()
                .any(|a| a.stage == stage && a.status == StageRunStatus::Ran)
        })
    };
    let badge_stage_audits = vec![
        StageAudit {
            stage: "stage1_parse_lower_check".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(artifact_blake3.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage1b_infoflow".to_string(),
            status: if any_stage_ran("stage1b_infoflow") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "skipped due to parse errors".to_string(),
                }
            },
            digest: any_stage_ran("stage1b_infoflow").then(|| artifact_blake3.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage2_falsify_and_zk".to_string(),
            status: if any_stage_ran("stage2_falsify_and_zk") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "skipped due to parse errors".to_string(),
                }
            },
            digest: any_stage_ran("stage2_falsify_and_zk").then(|| artifact_blake3.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage3_prove_and_coverage".to_string(),
            status: if any_stage_ran("stage3_prove_and_coverage") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "skipped due to parse errors".to_string(),
                }
            },
            digest: any_stage_ran("stage3_prove_and_coverage").then(|| artifact_blake3.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "stage4_certify".to_string(),
            status: if any_stage_ran("stage4_certify") {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "no eligible theorems to certify".to_string(),
                }
            },
            digest: any_stage_ran("stage4_certify").then(|| artifact_blake3.clone()),
            elapsed_ms: None,
        },
        StageAudit {
            stage: "strict_audit".to_string(),
            status: if opts.strict {
                StageRunStatus::Ran
            } else {
                StageRunStatus::Skipped {
                    reason: "strict mode not enabled".to_string(),
                }
            },
            digest: opts.strict.then(|| artifact_blake3.clone()),
            elapsed_ms: None,
        },
    ];
    let badge_claim_provenance: Vec<ClaimAuditRecord> = file_reports
        .iter()
        .flat_map(|f| f.claim_provenance.iter().cloned())
        .collect();

    let mut receipt = ArtifactBadgeV1 {
        schema: "ArtifactBadgeV1",
        ok,
        target: target.display().to_string(),
        badge_tier,
        badge_label,
        verdict: overall_verdict,
        rigor_level,
        artifact_blake3,
        short_blake3,
        kitchen_manifest_included: kitchen_included,
        lockfile_included,
        hashed_files,
        files_checked: file_reports.len(),
        total_theorems,
        open_admits,
        total_errors,
        attack_witnesses,
        tests_total,
        tests_passed,
        tests_failed,
        cert_backend,
        v3_semantic_certified,
        certificates_verified,
        certificates_failed,
        strict_mode: opts.strict,
        no_lean: opts.no_lean,
        strict_audit,
        badge_svg_path: None,
        files: file_reports,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
        stage_audits: badge_stage_audits,
        claim_provenance: badge_claim_provenance,
        toolchain_audit,
    };

    if let Some(svg_path) = opts.out_badge {
        if let Some(parent) = svg_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            emit_io_error(
                &parent.display().to_string(),
                &format!("failed to create badge output dir: {e}"),
                cfg,
            );
            return 1;
        }
        let svg = render_verification_badge_svg(&receipt);
        if let Err(e) = fs::write(svg_path, svg) {
            emit_io_error(&svg_path.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
        receipt.badge_svg_path = Some(svg_path.display().to_string());
    }

    if cfg.is_json() {
        cfg.print_json(&receipt);
        return exit_code;
    }

    let mut sec_meta = vec![
        format!("Target   {}", cfg.bold(&receipt.target)),
        format!(
            "BLAKE3   {} (kitchen: {}, lockfile: {})",
            cfg.cyan(&receipt.artifact_blake3),
            if receipt.kitchen_manifest_included { "yes" } else { "no" },
            if receipt.lockfile_included { "yes" } else { "no" }
        ),
        format!(
            "Summary  {} file(s) · {} theorem(s) ({} certified, {} failed) · {} test(s) ({} passed, {} failed) · {} admit(s) · {} witness(es)",
            receipt.files_checked,
            receipt.total_theorems,
            receipt.certificates_verified,
            receipt.certificates_failed,
            receipt.tests_total,
            receipt.tests_passed,
            receipt.tests_failed,
            receipt.open_admits,
            receipt.attack_witnesses
        ),
        format!(
            "Backend  {}{}",
            cfg.bold(&receipt.cert_backend),
            if receipt.no_lean { " (no-lean)" } else { "" }
        ),
        format!("Badge    {}", cfg.bold(&receipt.badge_label)),
    ];
    if let Some(ref svg) = receipt.badge_svg_path {
        sec_meta.push(format!("SVG      → {svg}"));
    }

    let mut sec_files = Vec::new();
    for f in &receipt.files {
        sec_files.push(format!(
            "  {}  [{}]  {}  (theorems={}, certs={}/{}, tests={}/{}, admits={}, witnesses={})",
            f.path,
            f.level,
            f.verdict.label(),
            f.theorems,
            f.certificates_verified,
            f.theorems,
            f.tests_passed,
            f.tests_total,
            f.open_admits,
            f.attack_witnesses
        ));
        for d in &f.details {
            sec_files.push(format!("    · {d}"));
        }
    }

    let mut sections = vec![sec_meta, sec_files];
    if let Some(ref sa) = receipt.strict_audit {
        let mut s = vec![
            cfg.bold("Strict Soundness & Hygiene Audit"),
            format!(
                "  Mutants  {}/{} killed ({:.1}%)",
                sa.mutants_killed, sa.mutants_total, sa.mutation_kill_rate
            ),
        ];
        if sa.lean_skipped {
            s.push("  Lean 4   skipped (no-lean)".to_string());
        } else if let (Some(b), Some(a)) = (sa.lean_bijection_ok, sa.lean_axiom_hygiene_clean) {
            s.push(format!("  Lean 4   bijection={}  axioms_clean={}", b, a));
        } else {
            s.push("  Lean 4   FAILED / UNAVAILABLE".to_string());
        }
        for n in &sa.notes {
            s.push(format!("  Note     {n}"));
        }
        sections.push(s);
    }

    let (badge_str, accent) = match receipt.badge_tier.as_str() {
        "Gold / Certified" => (cfg.emerald("★ GOLD / CERTIFIED"), (52, 211, 153)),
        "Silver / Functional" => (cfg.amber("◐ SILVER / FUNCTIONAL"), (245, 194, 66)),
        _ => (cfg.crimson("✗ FAILED"), (239, 68, 68)),
    };

    print!(
        "{}",
        render_card(
            "ProofOven Conference Artifact Verification",
            &badge_str,
            &sections,
            cfg,
            Some(accent),
        )
    );
    exit_code
}
