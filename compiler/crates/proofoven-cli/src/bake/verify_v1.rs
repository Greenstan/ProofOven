use crate::common::{emit_io_error, short_digest};
use crate::render::{RenderConfig, render_card};
use proofoven_certcheck::{
    CertCheckResult,
    CheckLimits,
    ProofCertificateV1,
    RejectReason,
    check_certificate,
    check_certificate_json,
    check_certificate_with_source_binding,
};
use proofoven_ir::OvenVerdict;
use std::fs;
use std::path::Path;
use std::time::Instant;
use super::options::emit_verify_cert_sarif;
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;
use super::source_bind_v2::detect_schema_version_v3;
use super::verify_mixed::cmd_verify_cert_mixed;
use super::verify_mixed_detect::{
    V1_UNBOUND_REDUCTION_MSG,
    cert_v1_requires_source_binding,
    detect_mixed_cert_array,
};
use super::verify_v1_lean::verify_v1_lean_or_both;
use super::verify_v1_source::bind_v1_source;
use super::verify_v2::{cmd_verify_cert_v2, detect_schema_version_v2};
use super::verify_v3::cmd_verify_cert_v3;

/// Standalone `oven verify-cert <cert.json> [--source <file.oven>] [--lean-root <dir>] [--rust|--lean|--both]`:
/// auto-detects `schema_version == 1` (`ProofCertificateV1`) or `schema_version == 2`
/// (`ProofCertificateV2`), verifies using pure-Rust `proofoven-certcheck`, optionally
/// enforces pre-checker header binding against `<file.oven>`, and optionally cross-checks
/// 1-to-1 against live `lake env lean`. JSON output is selected with global `--format json`.
pub fn cmd_verify_cert(
    cert_path: &Path,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    rust_flag: bool,
    lean_flag: bool,
    both: bool,
    cfg: &RenderConfig,
) -> i32 {
    let as_json = cfg.is_json();
    // RT4-W1-05: Enforce `MAX_JSON_BYTES` (16 MiB) BEFORE reading/parsing any V1/V2/V3/V3Correct
    // single or array certificate payload, preventing oversized-payload pre-scan bypass.
    if let Ok(meta) = fs::metadata(cert_path) {
        if meta.len() as usize > proofoven_certcheck::MAX_JSON_BYTES {
            let msg = format!(
                "JSON payload size {} bytes exceeds maximum allowed limit {} bytes",
                meta.len(),
                proofoven_certcheck::MAX_JSON_BYTES
            );
            if cfg.is_sarif() {
                emit_verify_cert_sarif(cert_path, "E_CERT_MALFORMED_JSON", &msg, false, cfg);
            } else if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "diagnostic_code": "E_CERT_MALFORMED_JSON",
                    "reject_reason": msg,
                });
                println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
            } else {
                eprintln!("[E_CERT_MALFORMED_JSON] {msg}");
            }
            return 1;
        }
    }
    let raw = match fs::read_to_string(cert_path) {
        Ok(s) => s,
        Err(e) => {
            emit_io_error(&cert_path.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
    };

    let eff_both = both || (rust_flag && lean_flag);
    let use_lean_or_both = eff_both || lean_flag;

    // DS:EXT-GW5-143: Mixed-schema JSON arrays (e.g. `[V3, V1]` emitted by `bake --emit-cert`)
    // MUST dispatch per element and aggregate fail-closed across all schemas.
    if detect_mixed_cert_array(&raw) {
        return cmd_verify_cert_mixed(
            cert_path,
            &raw,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Auto-detect Phase 11 Step 7 `ProofCertificateV3Correct` (`kind: "correctness"`)
    if let Some(is_array) = crate::scheme_correct::detect_correctness_cert(&raw) {
        return crate::scheme_correct::cmd_verify_correct_cert(
            cert_path,
            &raw,
            is_array,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Auto-detect `schema_version == 3` (single V3 cert or JSON array of V3 certs)
    if let Some(is_array) = detect_schema_version_v3(&raw) {
        return cmd_verify_cert_v3(
            cert_path,
            &raw,
            is_array,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Auto-detect `schema_version == 2` (single V2 cert or JSON array of V2 certs)
    if let Some(is_array) = detect_schema_version_v2(&raw) {
        return cmd_verify_cert_v2(
            cert_path,
            &raw,
            is_array,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    // Accept either a single canonical `ProofCertificateV1` or a JSON array of certificates.
    let certs: Vec<ProofCertificateV1> = match serde_json::from_str::<ProofCertificateV1>(&raw) {
        Ok(single) => vec![single],
        Err(_) => match serde_json::from_str::<Vec<ProofCertificateV1>>(&raw) {
            Ok(list) if !list.is_empty() => list,
            _ => {
                // Delegate directly to `check_certificate_json` so malformed JSON yields
                // the canonical `E_CERT_MALFORMED_JSON` verdict & `cert_blake3`.
                let t0 = Instant::now();
                let res = check_certificate_json(&raw);
                let elapsed_us = t0.elapsed().as_micros() as u64;
                if cfg.is_sarif() {
                    let code = res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_MALFORMED_JSON");
                    let msg = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed certificate JSON".to_string());
                    emit_verify_cert_sarif(cert_path, code, &msg, false, cfg);
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": res.accepted,
                        "both": eff_both,
                        "agreed": !use_lean_or_both,
                        "cert_blake3": res.cert_blake3,
                        "rust_elapsed_us": elapsed_us,
                        "hops_checked": res.hops_checked,
                        "lrat_proofs_checked": res.lrat_proofs_checked,
                        "diagnostic_code": res.diagnostic_code,
                        "reject_reason": res.reject_reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let msg = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed certificate JSON".to_string());
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        format!("Digest   {}", cfg.cyan(&res.cert_blake3)),
                        format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {msg}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 1;
            }
        },
    };

    // Optional Pre-Checker Boundary Lock (`--source <file.oven>`):
    // Independently parse & lower `<file.oven>` to `TypedIR` and enforce header binding
    // (`typed_ir_blake3`, theorem name, declared assumptions, and claimed bound).
    let (source_typed_ir_blake3, source_binding) = if let Some(src_path) = source_path {
        match bind_v1_source(cert_path, &certs, src_path, eff_both, as_json, cfg) {
            Ok((sb, b)) => (Some(sb), Some(b)),
            Err(rc) => return rc,
        }
    } else {
        (None, None)
    };

    if use_lean_or_both {
        return verify_v1_lean_or_both(
            cert_path,
            &certs,
            source_path,
            source_typed_ir_blake3,
            source_binding.as_ref(),
            lean_root_override,
            eff_both,
            as_json,
            cfg,
        );
    }
    // Pure-Rust `proofoven-certcheck` verification (sub-millisecond, zero Lean required)
    let mut results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
    let mut latencies_us: Vec<u64> = Vec::with_capacity(certs.len());
    let v1_limits = CheckLimits::default();
    for cert in &certs {
        let t0 = Instant::now();
        let res = match source_binding.as_ref() {
            Some(binding) => check_certificate_with_source_binding(cert, &v1_limits, binding),
            None => check_certificate(cert, &v1_limits),
        };
        latencies_us.push(t0.elapsed().as_micros() as u64);
        results.push(res);
    }

    let all_accepted = results.iter().all(|r| r.accepted);
    let total_us: u64 = latencies_us.iter().sum();
    let first = &results[0];

    if all_accepted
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
                "both": false,
                "source_bound": false,
                "source_matched": false,
                "cert_blake3": first.cert_blake3,
                "rust_elapsed_us": total_us,
                "hops_checked": results.iter().map(|r| r.hops_checked).sum::<usize>(),
                "lrat_proofs_checked": results.iter().map(|r| r.lrat_proofs_checked).sum::<usize>(),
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

    if cfg.is_sarif() {
        let code = results
            .iter()
            .find_map(|r| r.diagnostic_code.as_deref())
            .unwrap_or("E_CERT_REJECTED");
        let msg = results
            .iter()
            .filter_map(|r| r.reject_reason.as_ref().map(|x| x.to_string()))
            .collect::<Vec<_>>()
            .join("; ");
        emit_verify_cert_sarif(cert_path, code, &msg, all_accepted, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": all_accepted,
            "accepted": all_accepted,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "cert_blake3": first.cert_blake3,
            "rust_elapsed_us": total_us,
            "hops_checked": results.iter().map(|r| r.hops_checked).sum::<usize>(),
            "lrat_proofs_checked": results.iter().map(|r| r.lrat_proofs_checked).sum::<usize>(),
            "diagnostic_code": results.iter().find_map(|r| r.diagnostic_code.clone()),
            "reject_reason": results.iter().find_map(|r| r.reject_reason.clone()),
            "results": results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
            format!(
                "Verdict  {} ({total_us} µs, {} cert(s))",
                if all_accepted {
                    cfg.emerald("✓ ACCEPTED (Rust-Checked)")
                } else {
                    cfg.crimson("✗ REJECTED")
                },
                results.len()
            ),
        ];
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
        for (idx, res) in results.iter().enumerate() {
            if let Some(reason) = &res.reject_reason {
                lines.push(format!("  cert[{idx}] rejected: {reason}"));
            } else {
                lines.push(format!(
                    "  cert[{idx}] accepted ({} hop(s), {} LRAT proof(s))",
                    res.hops_checked, res.lrat_proofs_checked
                ));
            }
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (Rust-Checked: proofoven-certcheck)",
                if all_accepted {
                    "✓ ACCEPTED"
                } else {
                    "✗ REJECTED"
                },
                &[lines],
                cfg,
                Some(if all_accepted {
                    (52, 211, 153)
                } else {
                    cfg.verdict_border_rgb(OvenVerdict::Burnt)
                }),
            )
        );
    }

    let has_unbound_v1 = results.iter().any(|r| {
        matches!(
            r.reject_reason,
            Some(RejectReason::UnboundV1Reduction { .. })
        )
    });
    if all_accepted {
        0
    } else if has_unbound_v1 {
        3
    } else {
        1
    }
}
