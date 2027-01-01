use proofoven_certcheck::ProofCertificateV2;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_lean_bridge::{
    DifferentialCertReport,
    E_CERTCHECK_LEAN_DIVERGENCE,
    LeanCertResult,
    emit_lean_from_cert_v2,
    verify_cert_v2_differential,
};
use proofoven_pipeline::combine_verdict;
use proofoven_syntax::Span;
use std::collections::BTreeSet;
use std::path::Path;
use super::certify_types::cert_covers_theorem;

pub(super) struct V2LeanState<'a> {
    pub(super) canonical_certs: &'a [ProofCertificateV2],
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

pub(super) fn run_v2_certify_both(st: V2LeanState<'_>) -> String {
    let V2LeanState {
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

    for (idx, cert) in canonical_certs.iter().enumerate() {
        match verify_cert_v2_differential(cert, root) {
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
                            "{E_CERTCHECK_LEAN_DIVERGENCE}: V2 certificate #{idx} (`{}`) diverged between proofoven-certcheck (rust_ok={}) and live Lean 4 (lean_ok={}): {:?} | {}",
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
                            "Both proofoven-certcheck V2 and live Lean 4 rejected certificate #{idx} (`{}`): {:?}",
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
                    "ProofCertificateV2 (--cert-v2) synthesis failed for theorem `{thm_name}`: {err}"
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
                        "ProofCertificateV2 (--cert-v2) synthesis omitted declared L3 theorem `{}`",
                        thm.theorem_name
                    ),
                ));
                *verdict_impact =
                    Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
            }
        }
        if canonical_certs.is_empty()
            && !prover_report.theorems.is_empty()
            && reported_missing.is_empty()
        {
            all_accepted = false;
            diagnostics.push(DiagnosticEnvelope::error(
                "E_CERT_REJECTED",
                OvenVerdict::Underbaked,
                Span::default(),
                "ProofCertificateV2 (--cert-v2) synthesis failed: zero V2 certificates could be produced for declared L3 theorem(s)".to_string(),
            ));
            *verdict_impact =
                Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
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
                "--cert-v2 --certify-both requires live Lean 4, which could not be run: {err}"
            ),
        ));
        *verdict_impact = Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
            combine_verdict(v, OvenVerdict::Underbaked)
        }));
        lean_stage_note =
            format!("--cert-v2 --certify-both failed: Lean 4 unavailable ({err})");
    } else if !all_agreed {
        lean_stage_note = format!(
            "{E_CERTCHECK_LEAN_DIVERGENCE}: ProofCertificateV2 Rust <-> Lean 4 disagreement detected!"
        );
    } else if all_accepted {
        *rust_certified = true;
        lean_stage_note = format!(
            "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified {} cert(s) (proofoven-certcheck: {total_rust_us} µs, live Lean 4: {total_lean_ms} ms)",
            differential_reports.len()
        );
    } else {
        lean_stage_note =
            "ProofCertificateV2 (--cert-v2 --certify-both) incomplete or rejected"
                .to_string();
    }
} else {
    *certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
    diagnostics.push(DiagnosticEnvelope::error(
        "E_LEAN_ROOT_INVALID",
        OvenVerdict::Underbaked,
        Span::default(),
        "--cert-v2 --certify-both requires the Lean 4 workspace (`lean/`), which was not found"
            .to_string(),
    ));
    *verdict_impact = Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
        combine_verdict(v, OvenVerdict::Underbaked)
    }));
    lean_stage_note =
        "--cert-v2 --certify-both failed: Lean 4 workspace (`lean/`) not found"
            .to_string();
}
    lean_stage_note
}

pub(super) fn run_v2_certify_lean_only(st: V2LeanState<'_>) -> String {
    let V2LeanState {
        canonical_certs,
        synthesis_errors,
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
    let mut total_ms = 0u64;
    let mut all_ok = !canonical_certs.is_empty();
    let mut bridge_err: Option<String> = None;
    let mut last_res: Option<LeanCertResult> = None;
    let mut all_axioms: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();

    for (idx, cert) in canonical_certs.iter().enumerate() {
        let lean_src = emit_lean_from_cert_v2(cert);
        let mod_name = format!(
            "ProofOven.Cert.V2.{}",
            proofoven_lean_bridge::emit::sanitize_module_name(&format!(
                "{}_{}",
                cert.protocol_name, cert.theorem_name
            ))
        );
        match proofoven_lean_bridge::runner::verify_lean_source(
            &mod_name, &lean_src, root,
        ) {
            Ok(res) => {
                total_ms = total_ms.saturating_add(res.elapsed_ms);
                for ax in &res.axioms_used {
                    all_axioms.insert(ax.clone());
                }
                if res.verified && res.axiom_audit_clean {
                    *certificates_verified += 1;
                    last_res = Some(res);
                } else {
                    all_ok = false;
                    *certificates_failed += 1;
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
                            "Lean 4 V2 certificate #{idx} (`{}`) failed verification: {}",
                            res.module_name,
                            res.stderr.trim()
                        ),
                    ));
                    *verdict_impact =
                        Some((*verdict_impact).map_or(OvenVerdict::Burnt, |v| {
                            combine_verdict(v, OvenVerdict::Burnt)
                        }));
                    last_res = Some(res);
                    break;
                }
            }
            Err(err) => {
                all_ok = false;
                bridge_err = Some(err);
                break;
            }
        }
    }

    if bridge_err.is_none() {
        let mut reported_missing: BTreeSet<String> = BTreeSet::new();
        for (thm_name, err) in synthesis_errors {
            all_ok = false;
            *certificates_failed += 1;
            reported_missing.insert(thm_name.clone());
            diagnostics.push(DiagnosticEnvelope::error(
                "E_CERT_REJECTED",
                OvenVerdict::Underbaked,
                Span::default(),
                format!(
                    "ProofCertificateV2 (--cert-v2) synthesis failed for theorem `{thm_name}`: {err}"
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
                all_ok = false;
                *certificates_failed += 1;
                reported_missing.insert(thm.theorem_name.clone());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_CERT_REJECTED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "ProofCertificateV2 (--cert-v2) synthesis omitted declared L3 theorem `{}`",
                        thm.theorem_name
                    ),
                ));
                *verdict_impact =
                    Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
            }
        }
        if canonical_certs.is_empty()
            && !prover_report.theorems.is_empty()
            && reported_missing.is_empty()
        {
            all_ok = false;
            *certificates_failed = prover_report.theorems.len();
            diagnostics.push(DiagnosticEnvelope::error(
                "E_CERT_REJECTED",
                OvenVerdict::Underbaked,
                Span::default(),
                "ProofCertificateV2 (--cert-v2) synthesis failed: zero V2 certificates could be produced for declared L3 theorem(s)".to_string(),
            ));
            *verdict_impact =
                Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
        }
    }

    if let Some(err) = bridge_err {
        *certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
        diagnostics.push(DiagnosticEnvelope::error(
            "E_LEAN_BRIDGE_ERROR",
            OvenVerdict::Underbaked,
            Span::default(),
            format!(
                "Lean 4 kernel could not be run for ProofCertificateV2, so this bake is not certified: {err}"
            ),
        ));
        *verdict_impact = Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
            combine_verdict(v, OvenVerdict::Underbaked)
        }));
        lean_stage_note = format!(
            "Lean 4 kernel unavailable ({err}); ProofCertificateV2 not checked"
        );
    } else if all_ok {
        let axioms_joined: Vec<String> = all_axioms.into_iter().collect();
        lean_stage_note = format!(
            "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Lean-Certified (Lean 4): Live Lean 4 kernel verified {} cert(s) ({total_ms} ms, axioms: [{}])",
            *certificates_verified,
            axioms_joined.join(", ")
        );
        *lean_cert = last_res;
    } else {
        lean_stage_note =
            "ProofCertificateV2 Live Lean 4 verification FAILED".to_string();
        *lean_cert = last_res;
    }
} else {
    *certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
    diagnostics.push(DiagnosticEnvelope::error(
        "E_LEAN_ROOT_INVALID",
        OvenVerdict::Underbaked,
        Span::default(),
        "--cert-v2 --certify-lean requires the Lean 4 workspace (`lean/`), which was not found".to_string(),
    ));
    *verdict_impact = Some((*verdict_impact).map_or(OvenVerdict::Underbaked, |v| {
        combine_verdict(v, OvenVerdict::Underbaked)
    }));
    lean_stage_note =
        "Lean 4 workspace (`lean/`) not found; ProofCertificateV2 emitted without live check"
            .to_string();
}
    lean_stage_note
}
