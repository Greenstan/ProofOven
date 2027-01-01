use crate::common::find_lean_root;
use proofoven_certcheck::{
    CertCheckResult,
    CheckLimits,
    ProofCertificateV1,
    VerifiedSourceBinding,
    check_certificate_with_source_binding,
};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_lean_bridge::{
    E_CERTCHECK_LEAN_DIVERGENCE,
    LeanCertResult,
    LeanV3CertResult,
    V3AnyCert,
    certify_any_v3_with_lean,
    emit_certcheck_v1_with_errors,
    emit_lean_certificate,
    synthesize_any_v3_for_theorem,
    theorem_targets_v3,
    verify_with_certcheck_and_lean_bound,
};
use proofoven_pipeline::combine_verdict;
use proofoven_prover::ProverReport;
use proofoven_syntax::{Level, Span};
use std::collections::BTreeSet;
use std::path::PathBuf;
use super::certify_types::{
    Stage4CertOptions,
    Stage4CertOutcome,
    V3TheoremOutcome,
    format_v3_adversary_name,
};
use super::certify_v3_emit::{V3CertFinalizeArgs, finalize_v3_cert_outcome};
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;

pub(super) fn certify_prover_report_v3(
    ir: &TypedIr,
    prover_report: &proofoven_prover::ProverReport,
    eff_level: Level,
    stem: &str,
    opts: &Stage4CertOptions<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut v3_outcomes: Vec<V3TheoremOutcome> = Vec::new();
    let mut v3_lean_results: Vec<LeanV3CertResult> = Vec::new();
    let mut v3_lean_verified_indices: BTreeSet<usize> = BTreeSet::new();
    let mut v3_failed_indices: BTreeSet<usize> = BTreeSet::new();
    let mut v3_certs: Vec<V3AnyCert> = Vec::new();
    let mut rust_cert_results: Vec<CertCheckResult> = Vec::new();
    let mut mixed_v1_lean_sources: Vec<String> = Vec::new();
    let mut mixed_v1_certs: Vec<ProofCertificateV1> = Vec::new();
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut diagnostics: Vec<DiagnosticEnvelope> = Vec::new();
    let mut verdict_impact: Option<OvenVerdict> = None;

    let certify_both = opts.certify_both || (opts.certify_rust && opts.certify_lean);
    let want_lean = !opts.no_lean && (opts.certify_lean || certify_both || opts.strict);
    let skip_stage4 = opts.no_certify;

    let mut all_theorems_v3_certified = !prover_report.theorems.is_empty();
    let mut total_lean_ms = 0u128;
    let mut lean_axioms: BTreeSet<String> = BTreeSet::new();

    if eff_level == Level::L3 && prover_report.verdict == OvenVerdict::Baked && !skip_stage4 {
        let resolved_lean_root: Option<PathBuf> = if let Some(explicit) = opts.lean_root_override {
            Some(explicit.to_path_buf())
        } else {
            find_lean_root(None)
        };

        for (thm_idx, thm) in prover_report.theorems.iter().enumerate() {
            if !theorem_targets_v3(thm) {
                all_theorems_v3_certified = false;
                // W1-P2-28: Never swallow non-V3 theorems in a mixed L3 file; certify them
                // through V1 and fail closed if synthesis or checking fails.
                let single_report = ProverReport {
                    verdict: prover_report.verdict,
                    theorems: vec![thm.clone()],
                    diagnostics: Vec::new(),
                };
                let (v1_certs, v1_errs) = emit_certcheck_v1_with_errors(ir, &single_report, true);
                let mut non_v3_ok = v1_errs.is_empty() && !v1_certs.is_empty();
                let mut non_v3_rejected_code: Option<String> = None;
                let mut non_v3_rejected_burnt = false;
                let mut non_v3_err = v1_errs
                    .first()
                    .map(|(_, e)| e.clone())
                    .unwrap_or_else(|| "no certificate could be synthesized".to_string());
                if non_v3_ok {
                    match VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest) {
                        Ok(source_binding) => {
                            let limits = CheckLimits::default();
                            for cert in &v1_certs {
                                let res = check_certificate_with_source_binding(
                                    cert,
                                    &limits,
                                    &source_binding,
                                );
                                let accepted = res.accepted;
                                let rej_code = res.diagnostic_code.clone();
                                let rej_reason = res.reject_reason.as_ref().map(|r| r.to_string());
                                rust_cert_results.push(res);
                                if !accepted {
                                    non_v3_ok = false;
                                    non_v3_rejected_burnt = true;
                                    non_v3_rejected_code = rej_code;
                                    non_v3_err = rej_reason
                                        .unwrap_or_else(|| "V1 certificate rejected".to_string());
                                    break;
                                }
                                if want_lean {
                                    if let Some(ref root) = resolved_lean_root {
                                        match verify_with_certcheck_and_lean_bound(
                                            cert,
                                            root,
                                            Some(&source_binding),
                                        ) {
                                            Ok(diff) if diff.agreed && diff.rust_ok => {
                                                total_lean_ms = total_lean_ms
                                                    .saturating_add(diff.lean_elapsed_ms as u128);
                                            }
                                            Ok(diff) => {
                                                non_v3_ok = false;
                                                non_v3_rejected_burnt = true;
                                                non_v3_rejected_code = Some(if !diff.agreed {
                                                    E_CERTCHECK_LEAN_DIVERGENCE.to_string()
                                                } else {
                                                    "E_CERT_REJECTED".to_string()
                                                });
                                                non_v3_err = format!(
                                                    "live Lean 4 rejected non-V3 certificate `{}` (rust_ok={}, lean_ok={}): {}",
                                                    cert.theorem_name,
                                                    diff.rust_ok,
                                                    diff.lean_ok,
                                                    diff.lean_stderr.trim()
                                                );
                                                break;
                                            }
                                            Err(err) => {
                                                non_v3_ok = false;
                                                non_v3_err = format!("Lean 4 bridge error: {err}");
                                                break;
                                            }
                                        }
                                    } else {
                                        non_v3_ok = false;
                                        non_v3_err =
                                            "Lean 4 workspace (`lean/`) not found for non-V3 theorem"
                                                .to_string();
                                        break;
                                    }
                                }
                            }
                        }
                        Err(err) => {
                            non_v3_ok = false;
                            non_v3_rejected_burnt = true;
                            non_v3_rejected_code = Some(E_CERT_SOURCE_MISMATCH.to_string());
                            non_v3_err = err;
                        }
                    }
                }
                if opts.export_lean.is_some() {
                    mixed_v1_lean_sources.push(emit_lean_certificate(ir, &single_report));
                }
                if non_v3_ok {
                    certificates_verified += 1;
                    mixed_v1_certs.extend(v1_certs.iter().cloned());
                } else {
                    certificates_failed += 1;
                    v3_failed_indices.insert(thm_idx);
                    let fail_code = non_v3_rejected_code
                        .as_deref()
                        .unwrap_or("E_CERT_REJECTED");
                    let fail_verdict = if non_v3_rejected_burnt {
                        OvenVerdict::Burnt
                    } else {
                        OvenVerdict::Underbaked
                    };
                    diagnostics.push(DiagnosticEnvelope::error(
                        fail_code,
                        fail_verdict,
                        Span::default(),
                        format!(
                            "Stage 4 certification failed for non-V3 theorem `{}`: {non_v3_err}",
                            thm.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(fail_verdict, |v| {
                        combine_verdict(v, fail_verdict)
                    }));
                }
                continue;
            }
            let outcome = synthesize_any_v3_for_theorem(ir, thm);
            let rust_ok = outcome.rust_accepted && outcome.certificate.is_some();

            if !rust_ok {
                all_theorems_v3_certified = false;
                certificates_failed += 1;
                v3_failed_indices.insert(thm_idx);

                let reason = outcome
                    .failure_reason
                    .as_deref()
                    .unwrap_or("CoreV3 synthesis/verification failed");
                let mut msg = format!(
                    "V3 semantic certification failed for theorem `{}`: {reason}",
                    thm.theorem_name
                );
                if let Some(ref s1) = outcome.slice1_outcome {
                    if let Some(ref curve) = s1.advantage_curve
                        && curve.non_shrinking_attack
                        && !curve.points.is_empty()
                    {
                        let adv_label = format_v3_adversary_name(&curve.adversary);
                        let qs = curve
                            .points
                            .iter()
                            .map(|p| p.q.to_string())
                            .collect::<Vec<_>>()
                            .join(", ");
                        let advs = curve
                            .points
                            .iter()
                            .map(|p| format!("{:.3}", p.advantage))
                            .collect::<Vec<_>>()
                            .join(", ");
                        msg.push_str(&format!(
                            "; small-instance counterexample: distinguisher '{adv_label}' advantage across q=[{qs}]: {advs}"
                        ));
                    }
                } else if let Some(ref cex) = outcome.counterexample_summary {
                    let reason_lower = reason.to_ascii_lowercase();
                    let is_lowering_failure = reason_lower.contains("lowering failed")
                        || reason_lower.contains("type/scope check")
                        || reason_lower.contains("wrongop");
                    if !is_lowering_failure {
                        msg.push_str(&format!("; counterexample: {cex}"));
                    }
                }
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    msg,
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
                v3_outcomes.push(V3TheoremOutcome {
                    theorem_index: thm_idx,
                    theorem_name: thm.theorem_name.clone(),
                    outcome,
                });
                continue;
            }

            let cert = outcome.certificate.as_ref().expect("checked rust_ok").clone();
            if want_lean {
                let lean_res = certify_any_v3_with_lean(&cert, resolved_lean_root.as_deref());
                total_lean_ms = total_lean_ms.saturating_add(lean_res.elapsed_ms);
                for ax in &lean_res.axioms {
                    lean_axioms.insert(ax.clone());
                }
                let lean_ok = lean_res.accepted && lean_res.forbidden_axioms.is_empty();
                if lean_ok {
                    certificates_verified += 1;
                    v3_lean_verified_indices.insert(thm_idx);
                    lean_cert = Some(LeanCertResult {
                        module_name: format!("ProofOven.Cert.V3.{}", thm.theorem_name),
                        lean_source: lean_res.lean_source.clone(),
                        verified: true,
                        axioms_used: lean_res.axioms.clone(),
                        axiom_audit_clean: true,
                        elapsed_ms: lean_res.elapsed_ms as u64,
                        stderr: lean_res.stderr.clone(),
                    });
                    v3_certs.push(cert);
                } else {
                    all_theorems_v3_certified = false;
                    certificates_failed += 1;
                    v3_failed_indices.insert(thm_idx);
                    let code = if !lean_res.forbidden_axioms.is_empty() {
                        "E_LEAN_AXIOM_AUDIT_FAIL"
                    } else if lean_res
                        .error
                        .as_deref()
                        .is_some_and(|e| {
                            e.contains("E_LEAN_ROOT_INVALID")
                                || e.to_ascii_lowercase().contains("lean_root")
                        })
                    {
                        "E_LEAN_ROOT_INVALID"
                    } else if lean_res.error.as_deref().is_some_and(|e| {
                        e.contains("E_LEAN_SPAWN_FAILED")
                            || e.contains("E_LEAN_TOOLCHAIN_MISSING")
                            || e.to_ascii_lowercase().contains("lake")
                    }) {
                        "E_LEAN_BRIDGE_ERROR"
                    } else {
                        "E_LEAN_KERNEL_REJECT"
                    };
                    let detail = lean_res
                        .error
                        .as_deref()
                        .unwrap_or("Lean 4 ProofOven.Kernel.CoreV3 rejected certificate");
                    diagnostics.push(DiagnosticEnvelope::error(
                        code,
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "Live Lean 4 V3 certification failed for theorem `{}`: {detail}",
                            thm.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                    lean_cert = Some(LeanCertResult {
                        module_name: format!("ProofOven.Cert.V3.{}", thm.theorem_name),
                        lean_source: lean_res.lean_source.clone(),
                        verified: false,
                        axioms_used: lean_res.axioms.clone(),
                        axiom_audit_clean: lean_res.forbidden_axioms.is_empty(),
                        elapsed_ms: lean_res.elapsed_ms as u64,
                        stderr: lean_res.stderr.clone(),
                    });
                }
                v3_lean_results.push(lean_res);
            } else {
                certificates_verified += 1;
                v3_certs.push(cert);
            }
            v3_outcomes.push(V3TheoremOutcome {
                theorem_index: thm_idx,
                theorem_name: thm.theorem_name.clone(),
                outcome,
            });
        }
    } else {
        all_theorems_v3_certified = false;
    }

    finalize_v3_cert_outcome(V3CertFinalizeArgs {
        ir_theorems_len: prover_report.theorems.len(),
        prover_verdict: prover_report.verdict,
        eff_level,
        stem,
        opts,
        all_theorems_v3_certified,
        skip_stage4,
        want_lean,
        certify_both,
        total_lean_ms,
        lean_axioms,
        v3_certs,
        mixed_v1_certs,
        mixed_v1_lean_sources,
        lean_cert,
        rust_cert_results,
        v3_outcomes,
        v3_lean_results,
        v3_lean_verified_indices,
        v3_failed_indices,
        certificates_verified,
        certificates_failed,
        diagnostics,
        verdict_impact,
    })
}
