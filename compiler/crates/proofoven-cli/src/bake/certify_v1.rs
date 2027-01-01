use crate::common::{find_lean_root, level_name};
use proofoven_certcheck::{
    CertCheckResult,
    CheckLimits,
    ProofCertificateV1,
    VerifiedSourceBinding,
    check_certificate_with_source_binding,
};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_lean_bridge::{
    DifferentialCertReport,
    LeanCertResult,
    emit_certcheck_v1_with_errors,
    emit_lean_certificate,
    theorem_targets_v3,
};
use proofoven_pipeline::combine_verdict;
use proofoven_syntax::{Level, Span};
use std::fs;
use std::collections::BTreeSet;
use std::time::Instant;
use super::certify_types::{
    Stage4CertOptions,
    Stage4CertOutcome,
    cert_covers_theorem,
    compute_aggregate_cert_blake3,
};
use super::certify_v1_lean::{V1LeanState, run_v1_certify_both, run_v1_certify_lean_only};
use super::certify_v2::certify_prover_report_v2;
use super::certify_v3::certify_prover_report_v3;
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;

/// Shared Stage 4 certificate emission + kernel verification helper used by BOTH
/// `oven bake` and `oven verify-artifact` to guarantee zero verification drift.
pub(crate) fn certify_prover_report(
    ir: &TypedIr,
    prover_report: &proofoven_prover::ProverReport,
    eff_level: Level,
    stem: &str,
    opts: &Stage4CertOptions<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    if !opts.cert_v2 && prover_report.theorems.iter().any(theorem_targets_v3) {
        return certify_prover_report_v3(ir, prover_report, eff_level, stem, opts);
    }
    if opts.cert_v2 {
        return certify_prover_report_v2(ir, prover_report, eff_level, stem, opts);
    }
    let lean_root = find_lean_root(opts.lean_root_override);
    let mut emitted_lean_path: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut rust_cert_results: Vec<CertCheckResult> = Vec::new();
    let mut differential_reports: Vec<DifferentialCertReport> = Vec::new();
    let mut rust_certified = false;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut diagnostics: Vec<DiagnosticEnvelope> = Vec::new();
    let mut verdict_impact: Option<OvenVerdict> = None;
    let mut lean_stage_note: String;

    let certify_both = opts.certify_both || (opts.certify_rust && opts.certify_lean);
    let certify_lean_only = opts.certify_lean && !certify_both;
    // `--no-lean` skips ONLY live Lean; pure-Rust proofoven-certcheck still runs unless `--no-certify`.
    let certify_rust_only = !opts.no_certify && !certify_both && !certify_lean_only;

    // Emit canonical `ProofCertificateV1` structs whenever requested by flags.
    let (canonical_certs, synthesis_errors): (Vec<ProofCertificateV1>, Vec<(String, String)>) =
        if !opts.no_certify && (opts.emit_cert.is_some() || certify_rust_only || certify_both) {
            emit_certcheck_v1_with_errors(ir, prover_report, eff_level == Level::L3)
        } else {
            (Vec::new(), Vec::new())
        };

    if !opts.no_certify
        && let Some(cert_out) = opts.emit_cert
        && !canonical_certs.is_empty()
    {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            return Err((
                parent.display().to_string(),
                format!("failed to create --emit-cert directory: {e}"),
            ));
        }
        let json_payload = if canonical_certs.len() == 1 {
            serde_json::to_string_pretty(&canonical_certs[0])
        } else {
            serde_json::to_string_pretty(&canonical_certs)
        };
        match json_payload {
            Ok(s) => {
                if let Err(e) = fs::write(cert_out, s) {
                    return Err((cert_out.display().to_string(), e.to_string()));
                }
                emitted_cert_path = Some(cert_out.display().to_string());
            }
            Err(e) => {
                return Err((
                    "emit-cert".to_string(),
                    format!("failed to serialize certificate: {e}"),
                ));
            }
        }
    }

    let should_emit_lean = !opts.no_certify
        && !prover_report.theorems.is_empty()
        && (eff_level >= Level::L2 || opts.export_lean.is_some());
    if should_emit_lean {
        if opts.export_lean.is_some() {
            let cert_source = emit_lean_certificate(ir, prover_report);
            if let Some(dir) = opts.export_lean {
                if let Err(e) = fs::create_dir_all(dir) {
                    return Err((
                        dir.display().to_string(),
                        format!("failed to create --export-lean directory: {e}"),
                    ));
                }
                let out_file = dir.join(format!("{stem}.lean"));
                if let Err(e) = fs::write(&out_file, &cert_source) {
                    return Err((out_file.display().to_string(), e.to_string()));
                }
                emitted_lean_path = Some(out_file.display().to_string());
            }
        }

        if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_rust_only
        {
            let t0 = Instant::now();
            let mut all_ok = !canonical_certs.is_empty();
            match VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest) {
                Ok(source_binding) => {
                    let limits = CheckLimits::default();
                    for (idx, cert) in canonical_certs.iter().enumerate() {
                        let res = check_certificate_with_source_binding(
                            cert,
                            &limits,
                            &source_binding,
                        );
                        if res.accepted {
                            certificates_verified += 1;
                        } else {
                            all_ok = false;
                            certificates_failed += 1;
                            let code = res
                                .diagnostic_code
                                .as_deref()
                                .unwrap_or("E_CERT_REJECTED");
                            let detail = res
                                .reject_reason
                                .as_ref()
                                .map(|r| r.to_string())
                                .unwrap_or_else(|| "certificate rejected".to_string());
                            diagnostics.push(DiagnosticEnvelope::error(
                                code,
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "pure-Rust proofoven-certcheck rejected certificate #{idx} (`{}`): {detail}",
                                    cert.theorem_name
                                ),
                            ));
                            verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                combine_verdict(v, OvenVerdict::Burnt)
                            }));
                        }
                        rust_cert_results.push(res);
                    }
                }
                Err(err) => {
                    all_ok = false;
                    certificates_failed += canonical_certs.len().max(1);
                    diagnostics.push(DiagnosticEnvelope::error(
                        E_CERT_SOURCE_MISMATCH,
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "source binding attestation failed for in-memory V1 certificate(s): {err}"
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                        combine_verdict(v, OvenVerdict::Burnt)
                    }));
                }
            }
            // W1-P2-28: Never swallow failed/omitted L3 theorem certifications in multi-theorem files.
            let mut reported_missing: BTreeSet<String> = BTreeSet::new();
            for (thm_name, err) in &synthesis_errors {
                all_ok = false;
                certificates_failed += 1;
                reported_missing.insert(thm_name.clone());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "ProofCertificateV1 synthesis failed for theorem `{thm_name}`: {err}"
                    ),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
            }
            for thm in &prover_report.theorems {
                if !reported_missing.contains(&thm.theorem_name)
                    && !canonical_certs
                        .iter()
                        .any(|c| cert_covers_theorem(&c.theorem_name, &thm.theorem_name))
                {
                    all_ok = false;
                    certificates_failed += 1;
                    reported_missing.insert(thm.theorem_name.clone());
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_CERT_REJECTED",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "ProofCertificateV1 synthesis omitted declared L3 theorem `{}`",
                            thm.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                }
            }
            if canonical_certs.is_empty()
                && !prover_report.theorems.is_empty()
                && reported_missing.is_empty()
            {
                all_ok = false;
                certificates_failed = prover_report.theorems.len();
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "ProofCertificateV1 synthesis failed: zero certificates could be produced for declared L3 theorem(s)".to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
            }
            let elapsed_us = t0.elapsed().as_micros();
            if all_ok {
                rust_certified = true;
                lean_stage_note = format!(
                    "Rust-Checked (proofoven-certcheck) — verified {} certificate(s) in {elapsed_us} µs (no Lean required)",
                    rust_cert_results.len()
                );
            } else {
                lean_stage_note = format!(
                    "Rust-Checked (proofoven-certcheck) REJECTED certificate(s) ({elapsed_us} µs)"
                );
            }
        } else if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_both
        {
            lean_stage_note = run_v1_certify_both(V1LeanState {
                ir,
                canonical_certs: &canonical_certs,
                synthesis_errors: &synthesis_errors,
                prover_report,
                lean_root: lean_root.as_deref(),
                lean_cert: &mut lean_cert,
                differential_reports: &mut differential_reports,
                rust_certified: &mut rust_certified,
                certificates_verified: &mut certificates_verified,
                certificates_failed: &mut certificates_failed,
                diagnostics: &mut diagnostics,
                verdict_impact: &mut verdict_impact,
            });
        } else if eff_level == Level::L3
            && certify_lean_only
            && prover_report.verdict == OvenVerdict::Baked
        {
            lean_stage_note = run_v1_certify_lean_only(V1LeanState {
                ir,
                canonical_certs: &canonical_certs,
                synthesis_errors: &synthesis_errors,
                prover_report,
                lean_root: lean_root.as_deref(),
                lean_cert: &mut lean_cert,
                differential_reports: &mut differential_reports,
                rust_certified: &mut rust_certified,
                certificates_verified: &mut certificates_verified,
                certificates_failed: &mut certificates_failed,
                diagnostics: &mut diagnostics,
                verdict_impact: &mut verdict_impact,
            });
        } else if opts.no_lean {
            lean_stage_note = "Skipped live Lean 4 check (--no-lean); Rust certificate check unavailable".to_string();
        } else if eff_level == Level::L3 && prover_report.verdict != OvenVerdict::Baked {
            lean_stage_note =
                "Skipped live Lean 4 check (Stage 3 did not reach BAKED)".to_string();
        } else {
            lean_stage_note = format!(
                "Lean 4 ProofCertificateV1 emitted (live kernel runs at L3; current level {})",
                level_name(eff_level)
            );
        }
    } else if opts.no_certify {
        lean_stage_note = "Skipped Stage 4 certification (--no-certify); result is uncertified".to_string();
    } else if opts.export_lean.is_some() {
        lean_stage_note = "No theorems in file to emit Lean 4 certificate".to_string();
    } else {
        lean_stage_note = "No Lean 4 certificate required for this level/file".to_string();
    }

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }
    if let Some(ref p) = emitted_cert_path {
        lean_stage_note.push_str(&format!(" [cert: {p}]"));
    }

    let cert_backend: &'static str = if prover_report.theorems.is_empty() {
        "None"
    } else if eff_level == Level::L3 && prover_report.verdict == OvenVerdict::Baked {
        if certify_both && rust_certified {
            "Dual-Certified (Rust + Lean 4)"
        } else if certify_rust_only && rust_certified {
            "Rust-Checked (proofoven-certcheck)"
        } else if lean_cert
            .as_ref()
            .is_some_and(|c| c.verified && c.axiom_audit_clean)
        {
            "Lean-Certified (Lean 4)"
        } else {
            "Uncertified"
        }
    } else {
        "Uncertified"
    };

    let cert_blake3 = compute_aggregate_cert_blake3(&canonical_certs).or_else(|| {
        lean_cert
            .as_ref()
            .filter(|c| c.verified && c.axiom_audit_clean)
            .map(|c| blake3::hash(c.lean_source.as_bytes()).to_hex().to_string())
    });

    Ok(Stage4CertOutcome {
        emitted_lean_path,
        emitted_cert_path,
        lean_cert,
        rust_cert_results,
        differential_reports,
        rust_certified,
        v3_semantic_certified: false,
        v3_outcomes: Vec::new(),
        v3_lean_results: Vec::new(),
        v3_lean_verified_indices: BTreeSet::new(),
        v3_failed_indices: BTreeSet::new(),
        certificates_verified,
        certificates_failed,
        cert_backend,
        cert_schema_version: 1,
        cert_blake3,
        lean_stage_note,
        diagnostics,
        verdict_impact,
    })
}
