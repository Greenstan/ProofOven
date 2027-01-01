use crate::common::{emit_io_error, find_lean_root, short_digest};
use crate::render::{RenderConfig, render_card};
use proofoven_certcheck::{
    CertCheckResult,
    CheckLimits,
    ProofCertificateV1,
    RejectReason,
    VerifiedSourceBinding,
    check_certificate,
    check_certificate_with_source_binding,
};
use proofoven_ir::OvenVerdict;
use proofoven_lean_bridge::{
    DifferentialCertReport,
    E_CERTCHECK_LEAN_DIVERGENCE,
    verify_with_certcheck_and_lean_bound,
};
use proofoven_lean_bridge::emit::sanitize_module_name;
use proofoven_lean_bridge::runner::verify_lean_source;
use std::path::Path;
use super::options::emit_verify_cert_sarif;
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;
use super::source_bind_hops::{check_cert_axioms_metadata, check_v1_v2_lean_axioms_consistency};
use super::verify_mixed_detect::{V1_UNBOUND_REDUCTION_MSG, cert_v1_requires_source_binding};

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_v1_lean_or_both(
    cert_path: &Path,
    certs: &[ProofCertificateV1],
    source_path: Option<&Path>,
    source_typed_ir_blake3: Option<String>,
    source_binding: Option<&VerifiedSourceBinding>,
    lean_root_override: Option<&Path>,
    eff_both: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    let root = match find_lean_root(lean_root_override) {
        Some(r) => r,
        None => {
            emit_io_error(
                "verify-cert",
                "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)",
                cfg,
            );
            return 1;
        }
    };

    let mut reports: Vec<DifferentialCertReport> = Vec::with_capacity(certs.len());
    let mut rust_results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
    let v1_limits = CheckLimits::default();
    for cert in certs {
        let r_res = match source_binding {
            Some(binding) => check_certificate_with_source_binding(cert, &v1_limits, binding),
            None => check_certificate(cert, &v1_limits),
        };
        match verify_with_certcheck_and_lean_bound(cert, &root, source_binding) {
            Ok(diff) => {
                rust_results.push(r_res);
                reports.push(diff);
            }
            Err(err) => {
                emit_io_error("verify-cert", &err, cfg);
                return 1;
            }
        }
    }

    let all_agreed = reports
        .iter()
        .zip(rust_results.iter())
        .all(|(r, rr)| r.agreed && r.rust_ok == rr.accepted);
    let all_accepted = reports
        .iter()
        .zip(rust_results.iter())
        .all(|(r, rr)| rr.accepted && r.lean_ok);
    let total_rust_us: u64 = reports.iter().map(|r| r.rust_elapsed_us).sum();
    let total_lean_ms: u64 = reports.iter().map(|r| r.lean_elapsed_ms).sum();
    let first = &reports[0];
    let first_rust = &rust_results[0];

    if all_agreed
        && all_accepted
        && source_path.is_none()
        && certs.iter().any(cert_v1_requires_source_binding)
    {
        if cfg.is_sarif() {
            emit_verify_cert_sarif(
                cert_path,
                E_CERT_SOURCE_MISMATCH,
                V1_UNBOUND_REDUCTION_MSG,
                false,
                cfg,
            );
        } else if as_json {
            let payload = serde_json::json!({
                "ok": false,
                "accepted": false,
                "both": eff_both,
                "source_bound": false,
                "source_matched": false,
                "rust_ok": false,
                "lean_ok": true,
                "agreed": false,
                "parity_status": "UNBOUND_V1_REDUCTION",
                "cert_blake3": first.cert_blake3,
                "rust_elapsed_us": total_rust_us,
                "lean_elapsed_ms": total_lean_ms,
                "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                "reject_reason": V1_UNBOUND_REDUCTION_MSG,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            );
        } else {
            let lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
                format!(
                    "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                    cfg.crimson("✗ REJECTED")
                ),
                format!("Reason   {V1_UNBOUND_REDUCTION_MSG}"),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert — Unbound V1 Reduction Rejected",
                    E_CERT_SOURCE_MISMATCH,
                    &[lines],
                    cfg,
                    Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                )
            );
        }
        return 3;
    }

    // Opus:RT-2-2: Verify declared `cert.axioms` is valid and covers actual live Lean
    // `#print axioms` output unconditionally under `--lean` / `--both` (fail closed on errors).
    if all_agreed && all_accepted {
        let mut axiom_mismatches = Vec::new();
        for (idx, cert) in certs.iter().enumerate() {
            check_cert_axioms_metadata(
                idx,
                &cert.theorem_name,
                &cert.axioms,
                &mut axiom_mismatches,
            );
            let lean_src = proofoven_lean_bridge::emit_lean_from_cert_v1(cert);
            let mod_name = format!(
                "ProofOven.Cert.V1.{}",
                sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name))
            );
            match verify_lean_source(&mod_name, &lean_src, &root) {
                Ok(lean_res) if lean_res.verified && lean_res.axiom_audit_clean => {
                    check_v1_v2_lean_axioms_consistency(
                        idx,
                        &cert.theorem_name,
                        &cert.axioms,
                        &lean_res,
                        &mut axiom_mismatches,
                    );
                }
                Ok(lean_res) => {
                    axiom_mismatches.push(format!(
                        "cert[{idx}] (`{}`): live Lean axiom verification failed (verified={}, axiom_audit_clean={})",
                        cert.theorem_name, lean_res.verified, lean_res.axiom_audit_clean
                    ));
                }
                Err(err) => {
                    axiom_mismatches.push(format!(
                        "cert[{idx}] (`{}`): live Lean axiom verification error: {err}",
                        cert.theorem_name
                    ));
                }
            }
        }
        if !axiom_mismatches.is_empty() {
            let src_label = source_path.map(|p| p.display().to_string());
            if cfg.is_sarif() {
                emit_verify_cert_sarif(
                    cert_path,
                    E_CERT_SOURCE_MISMATCH,
                    &axiom_mismatches.join("; "),
                    false,
                    cfg,
                );
            } else if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "both": eff_both,
                    "source_bound": source_path.is_some(),
                    "source_matched": false,
                    "source_path": src_label,
                    "source_typed_ir_blake3": source_typed_ir_blake3,
                    "cert_blake3": first.cert_blake3,
                    "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                    "source_mismatch_reasons": axiom_mismatches,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                let mut lines = vec![
                    format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                    format!(
                        "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                        cfg.crimson("✗ REJECTED")
                    ),
                ];
                if let Some(sp) = src_label.as_deref() {
                    lines.insert(1, format!("Source   {}", cfg.bold(sp)));
                }
                for reason in &axiom_mismatches {
                    lines.push(format!("  mismatch: {reason}"));
                }
                print!(
                    "{}",
                    render_card(
                        "ProofOven Verify-Cert — Axiom Binding Rejected",
                        E_CERT_SOURCE_MISMATCH,
                        &[lines],
                        cfg,
                        Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                    )
                );
            }
            return 1;
        }
    }

    let has_unbound_v1 = rust_results.iter().any(|r| {
        matches!(
            r.reject_reason,
            Some(RejectReason::UnboundV1Reduction { .. })
        )
    });
    let exit_code = if has_unbound_v1 {
        3
    } else if !all_agreed {
        4
    } else if all_accepted {
        0
    } else {
        1
    };

    if cfg.is_sarif() {
        let code = if has_unbound_v1 {
            E_CERT_SOURCE_MISMATCH
        } else if !all_agreed {
            E_CERTCHECK_LEAN_DIVERGENCE
        } else {
            first_rust
                .diagnostic_code
                .as_deref()
                .unwrap_or("E_CERT_REJECTED")
        };
        let msg = if has_unbound_v1 {
            V1_UNBOUND_REDUCTION_MSG.to_string()
        } else if !all_agreed {
            format!("{E_CERTCHECK_LEAN_DIVERGENCE}: Rust/Lean disagreement")
        } else {
            first.rust_reasons.join("; ")
        };
        emit_verify_cert_sarif(cert_path, code, &msg, all_agreed && all_accepted, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": all_agreed && all_accepted,
            "accepted": all_accepted,
            "both": eff_both,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "rust_ok": reports.iter().all(|r| r.rust_ok),
            "lean_ok": reports.iter().all(|r| r.lean_ok),
            "agreed": all_agreed,
            "parity_status": if has_unbound_v1 {
                "UNBOUND_V1_REDUCTION"
            } else if all_agreed {
                "PARITY_OK"
            } else {
                E_CERTCHECK_LEAN_DIVERGENCE
            },
            "cert_blake3": first.cert_blake3,
            "rust_elapsed_us": total_rust_us,
            "lean_elapsed_ms": total_lean_ms,
            "diagnostic_code": if has_unbound_v1 {
                Some(E_CERT_SOURCE_MISMATCH.to_string())
            } else if !all_agreed {
                Some(E_CERTCHECK_LEAN_DIVERGENCE.to_string())
            } else {
                first_rust.diagnostic_code.clone()
            },
            "reject_reason": first_rust.reject_reason,
            "differential": reports,
            "results": rust_results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let status_label = if has_unbound_v1 {
            cfg.crimson(&format!("✗ REJECTED ({E_CERT_SOURCE_MISMATCH})"))
        } else if !all_agreed {
            cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
        } else if all_accepted {
            cfg.emerald("✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)")
        } else {
            cfg.crimson("✗ REJECTED (1-to-1 PARITY)")
        };
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
            format!("Verdict  {status_label}"),
            format!(
                "Latency  proofoven-certcheck: {total_rust_us} µs  ·  live Lean 4: {total_lean_ms} ms"
            ),
        ];
        if has_unbound_v1 {
            lines.push(format!("Reason   {V1_UNBOUND_REDUCTION_MSG}"));
        }
        if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
            lines.push(format!(
                "Source   {} (✓ bound to TypedIR {})",
                cfg.bold(&sp.display().to_string()),
                cfg.cyan(short_digest(sb))
            ));
        } else {
            lines.push(
                "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                    .to_string(),
            );
        }
        for (idx, diff) in reports.iter().enumerate() {
            lines.push(format!(
                "  cert[{idx}] rust_ok={} lean_ok={} agreed={} blake3={}",
                diff.rust_ok,
                diff.lean_ok,
                diff.agreed,
                short_digest(&diff.cert_blake3)
            ));
            for r in &diff.rust_reasons {
                lines.push(format!("    reason: {r}"));
            }
        }
        let border = if all_agreed && all_accepted {
            (52, 211, 153)
        } else {
            cfg.verdict_border_rgb(OvenVerdict::Burnt)
        };
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4)",
                if has_unbound_v1 {
                    E_CERT_SOURCE_MISMATCH
                } else if all_agreed && all_accepted {
                    "✓ PARITY ACCEPTED"
                } else if !all_agreed {
                    E_CERTCHECK_LEAN_DIVERGENCE
                } else {
                    "✗ PARITY REJECTED"
                },
                &[lines],
                cfg,
                Some(border),
            )
        );
    }
    return exit_code;
}
