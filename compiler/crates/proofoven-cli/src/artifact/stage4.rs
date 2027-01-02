use super::badge::VerifyArtifactOptions;
use crate::bake::{certify_prover_report, Stage4CertOptions};
use crate::common::build_eval_options;
use proofoven_eval::EvalOptions;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_prover::ProverReport;
use proofoven_syntax::{SourceFile, Spanned, TopDecl};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Deterministic default seed for inline `test` and `property` blocks during `verify-artifact`.
const DEFAULT_VERIFY_ARTIFACT_SEED: u64 = 0x5052_4F4F_464F_5645;

#[derive(Debug, Clone, Copy)]
pub(super) enum ArtifactCertMode {
    RustOnly,
    LeanOnly,
    Both,
}

pub(super) fn resolve_cert_mode(opts: &VerifyArtifactOptions<'_>) -> ArtifactCertMode {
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

pub(super) fn has_inline_tests(items: &[Spanned<TopDecl>]) -> bool {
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

fn build_verify_eval_options(seed_raw: Option<&str>, file_path: &Path) -> Result<EvalOptions, String> {
    let mut opts = if let Some(s) = seed_raw {
        build_eval_options(Some(s), "cpu", &[])?
    } else {
        let mut o = EvalOptions::default();
        o.seed = DEFAULT_VERIFY_ARTIFACT_SEED;
        o
    };
    crate::common::apply_discovered_io_sandbox(&mut opts, Some(file_path));
    Ok(opts)
}

pub(super) fn run_inline_tests(
    path: &Path,
    ast: &SourceFile,
    seed: Option<&str>,
    details: &mut Vec<String>,
) -> Result<(usize, usize, usize), (String, String)> {
    let eval_opts =
        build_verify_eval_options(seed, path).map_err(|e| ("seed".to_string(), e))?;
    if eval_opts.seed_bytes.is_none() {
        details.push(format!(
            "inline test/property checks use deterministic seed 0x{:016x} (pass `--seed os` for real randomness)",
            eval_opts.seed
        ));
    }
    let tests_total;
    let mut tests_passed = 0usize;
    let mut tests_failed = 0usize;
    match proofoven_eval::run_tests(ast, eval_opts) {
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
    Ok((tests_total, tests_passed, tests_failed))
}

pub(super) struct ArtifactStage4Result {
    pub(super) cert_backend: String,
    pub(super) v3_semantic_certified: bool,
    pub(super) certificates_verified: usize,
    pub(super) certificates_failed: usize,
    pub(super) cert_blake3: Option<String>,
    pub(super) emitted_cert_path: Option<String>,
    pub(super) v3_lean_verified_indices: BTreeSet<usize>,
    pub(super) v3_certified_indices: BTreeSet<usize>,
    pub(super) sim_certified_protocols: BTreeSet<String>,
    pub(super) v3_core_digests: Vec<Option<String>>,
    pub(super) diagnostics: Vec<DiagnosticEnvelope>,
    pub(super) verdict_impact: Option<OvenVerdict>,
}

pub(super) fn run_artifact_stage4(
    ir: &TypedIr,
    prover_report: &ProverReport,
    path: &Path,
    rel_posix: &str,
    cert_mode: ArtifactCertMode,
    opts: &VerifyArtifactOptions<'_>,
) -> Result<ArtifactStage4Result, (String, String)> {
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
    let s4 = certify_prover_report(ir, prover_report, ir.level, stem, &s4_opts)?;
    let mut v3_core_digests: Vec<Option<String>> = vec![None; prover_report.theorems.len()];
    let mut v3_certified_indices: BTreeSet<usize> = BTreeSet::new();
    let mut sim_certified_protocols: BTreeSet<String> = BTreeSet::new();
    for item in &s4.v3_outcomes {
        if item.outcome.rust_accepted
            && item.outcome.certificate.is_some()
            && !s4.v3_failed_indices.contains(&item.theorem_index)
        {
            v3_certified_indices.insert(item.theorem_index);
            if let Some(proofoven_lean_bridge::V3AnyCert::Simulation(c)) =
                item.outcome.certificate.as_ref()
            {
                sim_certified_protocols.insert(crate::bake::qualify_sim_cert_protocol(
                    ir,
                    &item.theorem_name,
                    &c.protocol_name,
                ));
            }
            if let Some(slot) = v3_core_digests.get_mut(item.theorem_index) {
                *slot = item
                    .outcome
                    .certificate
                    .as_ref()
                    .map(|c| c.core_blake3().to_string());
            }
        }
    }
    let error_diags = s4
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    Ok(ArtifactStage4Result {
        cert_backend: s4.cert_backend.to_string(),
        v3_semantic_certified: s4.v3_semantic_certified,
        certificates_verified: s4.certificates_verified,
        certificates_failed: s4.certificates_failed,
        cert_blake3: s4.cert_blake3,
        emitted_cert_path: s4.emitted_cert_path,
        v3_lean_verified_indices: s4.v3_lean_verified_indices,
        v3_certified_indices,
        sim_certified_protocols,
        v3_core_digests,
        diagnostics: error_diags,
        verdict_impact: s4.verdict_impact,
    })
}
