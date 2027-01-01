use proofoven_certcheck::{ProofCertificateV1, VerifiedSourceBinding};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_lean_bridge::{
    DifferentialCertReport,
    E_CERTCHECK_LEAN_DIVERGENCE,
    LeanCertResult,
    verify_with_certcheck_and_lean_bound,
    verify_with_lean,
};
use proofoven_pipeline::combine_verdict;
use proofoven_syntax::Span;
use std::collections::BTreeSet;
use std::path::Path;
use super::certify_types::cert_covers_theorem;

pub(super) struct V1LeanState<'a> {
    pub(super) ir: &'a TypedIr,
    pub(super) canonical_certs: &'a [ProofCertificateV1],
    pub(super) synthesis_errors: &'a [(String, String)],
    pub(super) prover_report: &'a proofoven_prover::ProverReport,
    pub(super) lean_root: Option<&'a Path>,
    pub(super) lean_cert: &'a mut Option<LeanCertResult>,
    pub(super) differential_reports: &'a mut Vec<DifferentialCertReport>,
    pub(super) rust_certified: &'a mut bool,
    pub(super) certificates_verified: &'a mut usize,
    pub(super) certificates_failed: &'a mut usize,
    pub(super) diagnostics: &'a mut Vec<DiagnosticEnvelope>,
    pub(super) verdict_impact: &'a mut Option<OvenVerdict>,
}

pub(super) fn run_v1_certify_both(st: V1LeanState<'_>) -> String {
    let V1LeanState {
        ir,
        canonical_certs,
        synthesis_errors,
        prover_report,
        lean_root,
        differential_reports,
        rust_certified,
        certificates_verified,
        certificates_failed,
        diagnostics,
        verdict_impact,
        ..
    } = st;
    let lean_stage_note: String;
if let Some(root) = lean_root {
    let mut all_agreed = true;
    let mut all_accepted = !canonical_certs.is_empty();
    let mut total_rust_us = 0u64;
    let mut total_lean_ms = 0u64;
    let mut bridge_err: Option<String> = None;
    let v1_binding = VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest).ok();

    for (idx, cert) in canonical_certs.iter().enumerate() {
        match verify_with_certcheck_and_lean_bound(cert, root, v1_binding.as_ref()) {
            Ok(diff) => {
                total_rust_us = total_rust_us.saturating_add(diff.rust_elapsed_us);
                total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms);
                if !diff.agreed {
                    all_agreed = false;
                    all_accepted = false;
                    diagnostics.push(DiagnosticEnvelope::error(
                        E_CERTCHECK_LEAN_DIVERGENCE,
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "{E_CERTCHECK_LEAN_DIVERGENCE}: certificate #{idx} (`{}`) diverged between proofoven-certcheck (rust_ok={}) and live Lean 4 (lean_ok={}): {:?} | {}",
                            cert.theorem_name,
                            diff.rust_ok,
                            diff.lean_ok,
                            diff.rust_reasons,
                            diff.lean_stderr.trim()
                        ),
                    ));
                    *verdict_impact =
                        Some((*verdict_impact).map_or(OvenVerdict::Burnt, |v| {
                            combine_verdict(v, OvenVerdict::Burnt)
                        }));
                } else if !diff.rust_ok {
                    all_accepted = false;
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_CERT_REJECTED",
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "Both proofoven-certcheck and live Lean 4 rejected certificate #{idx} (`{}`): {:?}",
                            cert.theorem_name, diff.rust_reasons
                        ),
                    ));
                    *verdict_impact =
                        Some((*verdict_impact).map_or(OvenVerdict::Burnt, |v| {
                            combine_verdict(v, OvenVerdict::Burnt)
                        }));
                } else {
                    *certificates_verified += 1;
                }
                differential_reports.push(diff);
            }
            Err(err) => {
                all_accepted = false;
                bridge_err = Some(err);
                break;
            }
        }
    }
    if bridge_err.is_none() {
        let mut reported_missing: BTreeSet<String> = BTreeSet::new();
        for (thm_name, err) in synthesis_errors {
            all_accepted = false;
            reported_missing.insert(thm_name.clone());
            diagnostics.push(DiagnosticEnvelope::error(
                "E_CERT_REJECTED",
                OvenVerdict::Underbaked,
                Span::default(),
                format!(
                    "ProofCertificateV1 synthesis failed for theorem `{thm_name}`: {err}"
                ),
            ));
            *verdict_impact =
                Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
        }
        for thm in &prover_report.theorems {
            if !reported_missing.contains(&thm.theorem_name)
                && !canonical_certs
                    .iter()
                    .any(|c| cert_covers_theorem(&c.theorem_name, &thm.theorem_name))
            {
                all_accepted = false;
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
                *verdict_impact =
                    Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
            }
        }
    }
    *certificates_failed = canonical_certs
        .len()
        .max(prover_report.theorems.len())
        .saturating_sub(*certificates_verified);

    if let Some(err) = bridge_err {
        diagnostics.push(DiagnosticEnvelope::error(
            "E_LEAN_BRIDGE_ERROR",
            OvenVerdict::Underbaked,
            Span::default(),
            format!(
                "--certify-both requires live Lean 4, which could not be run: {err}"
            ),
        ));
        *verdict_impact = Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
            combine_verdict(v, OvenVerdict::Underbaked)
        }));
        lean_stage_note = format!("--certify-both failed: Lean 4 unavailable ({err})");
    } else if !all_agreed {
        lean_stage_note = format!(
            "{E_CERTCHECK_LEAN_DIVERGENCE}: Rust <-> Lean 4 disagreement detected!"
        );
    } else if all_accepted {
        *rust_certified = true;
        lean_stage_note = format!(
            "Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified {} cert(s) (proofoven-certcheck: {total_rust_us} µs, live Lean 4: {total_lean_ms} ms)",
            differential_reports.len()
        );
    } else {
        lean_stage_note =
            "ProofCertificateV1 (--certify-both) incomplete or rejected"
                .to_string();
    }
} else {
    *certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
    diagnostics.push(DiagnosticEnvelope::error(
        "E_LEAN_ROOT_INVALID",
        OvenVerdict::Underbaked,
        Span::default(),
        "--certify-both requires the Lean 4 workspace (`lean/`), which was not found"
            .to_string(),
    ));
    *verdict_impact = Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
        combine_verdict(v, OvenVerdict::Underbaked)
    }));
    lean_stage_note =
        "--certify-both failed: Lean 4 workspace (`lean/`) not found".to_string();
}
    lean_stage_note
}

pub(super) fn run_v1_certify_lean_only(st: V1LeanState<'_>) -> String {
    let V1LeanState {
        ir,
        canonical_certs,
        prover_report,
        lean_root,
        lean_cert,
        certificates_verified,
        certificates_failed,
        diagnostics,
        verdict_impact,
        ..
    } = st;
    let lean_stage_note: String;
if let Some(root) = lean_root {
    match verify_with_lean(ir, prover_report, root) {
        Ok(res) => {
            if res.verified && res.axiom_audit_clean {
                *certificates_verified = prover_report.theorems.len();
                lean_stage_note = format!(
                    "Lean-Certified (Lean 4): Live Lean 4 kernel verified `{}` ({}ms, axioms: [{}])",
                    res.module_name,
                    res.elapsed_ms,
                    res.axioms_used.join(", ")
                );
            } else {
                *certificates_failed = prover_report.theorems.len();
                let code = if !res.axiom_audit_clean {
                    "E_LEAN_AXIOM_AUDIT_FAIL"
                } else {
                    "E_LEAN_KERNEL_REJECT"
                };
                diagnostics.push(DiagnosticEnvelope::error(
                    code,
                    OvenVerdict::Burnt,
                    Span::default(),
                    format!(
                        "Lean 4 certificate `{}` failed verification: {}",
                        res.module_name,
                        res.stderr.trim()
                    ),
                ));
                *verdict_impact =
                    Some((*verdict_impact).map_or(OvenVerdict::Burnt, |v| {
                        combine_verdict(v, OvenVerdict::Burnt)
                    }));
                lean_stage_note =
                    format!("Live Lean 4 verification FAILED ({code})");
            }
            *lean_cert = Some(res);
        }
        // The bridge only returns `Err` when the Lean 4 runtime could not be
        // run at all (toolchain missing, bad `lean/` root, spawn/IO failure).
        // That says nothing about the protocol, so it must not burn it: the
        // run is simply left uncertified (`◌ PROOFED`, exit 2 under
        // `--strict`). Kernel rejections arrive as `Ok` and still burn above.
        Err(err) => {
            *certificates_failed = prover_report.theorems.len();
            diagnostics.push(DiagnosticEnvelope::warning(
                "E_LEAN_BRIDGE_ERROR",
                Span::default(),
                format!(
                    "Lean 4 kernel could not be run, so this bake is not certified: {err} \
                     (run `oven doctor` and `oven pantry install @pack/lean`)"
                ),
            ));
            lean_stage_note = format!(
                "Lean 4 kernel unavailable ({err}); certificate not checked"
            );
        }
    }
} else {
    *certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
    lean_stage_note =
        "Lean 4 workspace (`lean/`) not found; certificate emitted without live check"
            .to_string();
}
    lean_stage_note
}
