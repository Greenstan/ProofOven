use crate::common::{emit_io_error, short_digest};
use crate::render::{RenderConfig, render_card};
use proofoven_certcheck::{
    CertCheckResult,
    CheckLimits,
    ProofCertificateV2,
    RejectReason,
    check_certificate_v2_json_with_limits,
    compute_cert_v2_blake3,
};
use proofoven_ir::{OvenVerdict, lower_and_check};
use std::fs;
use std::path::Path;
use std::time::Instant;
use super::options::emit_verify_cert_sarif;
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;
use super::source_bind_v2::{check_cert_v2_source_binding, find_duplicate_json_key};
use super::verify_v2_output::{verify_v2_lean_or_both, verify_v2_rust_only};

pub(super) fn detect_schema_version_v2(raw: &str) -> Option<bool> {
    let val: serde_json::Value = serde_json::from_str(raw).ok()?;
    match &val {
        serde_json::Value::Object(map) => {
            if map.get("schema_version").and_then(|v| v.as_u64()) == Some(2) {
                Some(false) // single V2 object
            } else {
                None
            }
        }
        serde_json::Value::Array(items) if !items.is_empty() => {
            if items
                .first()
                .and_then(|v| v.as_object())
                .and_then(|m| m.get("schema_version"))
                .and_then(|v| v.as_u64())
                == Some(2)
            {
                Some(true) // array of V2 objects
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn cmd_verify_cert_v2(
    cert_path: &Path,
    raw: &str,
    is_array: bool,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    use_lean_or_both: bool,
    both_flag: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    let limits = CheckLimits::default();

    // 1) Strict JSON pre-scan & parsing (catches duplicate JSON keys, oversized/deep JSON, unknown fields)
    let (certs, prechecked_single): (Vec<ProofCertificateV2>, Option<(CertCheckResult, u64)>) =
        if !is_array {
            let t0 = Instant::now();
            let single_res = check_certificate_v2_json_with_limits(raw, &limits);
            let elapsed_us = t0.elapsed().as_micros() as u64;
            if matches!(
                single_res.reject_reason,
                Some(
                    RejectReason::DuplicateJsonKey { .. }
                        | RejectReason::MalformedJson { .. }
                        | RejectReason::ResourceLimitExceeded { .. }
                )
            ) {
                if cfg.is_sarif() {
                    let code = single_res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_MALFORMED_JSON");
                    let msg = single_res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed V2 certificate JSON".to_string());
                    emit_verify_cert_sarif(cert_path, code, &msg, false, cfg);
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 2,
                        "both": both_flag,
                        "agreed": !use_lean_or_both,
                        "cert_blake3": single_res.cert_blake3,
                        "rust_elapsed_us": elapsed_us,
                        "hops_checked": single_res.hops_checked,
                        "lrat_proofs_checked": single_res.lrat_proofs_checked,
                        "diagnostic_code": single_res.diagnostic_code,
                        "reject_reason": single_res.reject_reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let msg = single_res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed V2 certificate JSON".to_string());
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                        format!("Digest   {}", cfg.cyan(&single_res.cert_blake3)),
                        format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {msg}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (ProofCertificateV2)",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            match serde_json::from_str::<ProofCertificateV2>(raw) {
                Ok(c) => (vec![c], Some((single_res, elapsed_us))),
                Err(err) => {
                    if cfg.is_sarif() {
                        emit_verify_cert_sarif(
                            cert_path,
                            "E_CERT_MALFORMED_JSON",
                            &err.to_string(),
                            false,
                            cfg,
                        );
                    } else if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson { detail: err.to_string() },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                    }
                    return 3;
                }
            }
        } else {
            if let Some(dup_key) = find_duplicate_json_key(raw) {
                let raw_hash = blake3::hash(raw.as_bytes()).to_hex().to_string();
                let reason = RejectReason::DuplicateJsonKey { key: dup_key };
                if cfg.is_sarif() {
                    emit_verify_cert_sarif(
                        cert_path,
                        reason.diagnostic_code(),
                        &reason.to_string(),
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 2,
                        "both": both_flag,
                        "cert_blake3": raw_hash,
                        "diagnostic_code": reason.diagnostic_code(),
                        "reject_reason": reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                        format!("Verdict  {}", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {reason}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (ProofCertificateV2)",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            match serde_json::from_str::<Vec<ProofCertificateV2>>(raw) {
                Ok(list) if !list.is_empty() => (list, None),
                Ok(_) => {
                    if cfg.is_sarif() {
                        emit_verify_cert_sarif(
                            cert_path,
                            "E_CERT_MALFORMED_JSON",
                            "empty V2 certificate array",
                            false,
                            cfg,
                        );
                    } else if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson {
                                detail: "empty V2 certificate array".to_string(),
                            },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(
                            &cert_path.display().to_string(),
                            "empty ProofCertificateV2 array",
                            cfg,
                        );
                    }
                    return 3;
                }
                Err(err) => {
                    if cfg.is_sarif() {
                        emit_verify_cert_sarif(
                            cert_path,
                            "E_CERT_MALFORMED_JSON",
                            &err.to_string(),
                            false,
                            cfg,
                        );
                    } else if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson { detail: err.to_string() },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                    }
                    return 3;
                }
            }
        };

    // 2) Optional Pre-Checker Source Binding (`--source <file.oven>`)
    let mut source_typed_ir_blake3: Option<String> = None;
    if let Some(src_path) = source_path {
        let src_text = match fs::read_to_string(src_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&src_path.display().to_string(), &e.to_string(), cfg);
                return 3;
            }
        };
        let ast = match proofoven_syntax::parse(&src_text) {
            Ok(a) => a,
            Err(errs) => {
                let joined = errs
                    .iter()
                    .map(|e| e.message.clone())
                    .collect::<Vec<_>>()
                    .join("; ");
                emit_io_error(
                    &src_path.display().to_string(),
                    &format!("failed to parse `--source` file: {joined}"),
                    cfg,
                );
                return 3;
            }
        };
        let compiled = lower_and_check(ast);
        let ir = &compiled.ir;
        source_typed_ir_blake3 = Some(ir.blake3_digest.clone());
        let mismatches = check_cert_v2_source_binding(&certs, &compiled, src_path);
        if !mismatches.is_empty() {
            let first_blake3 = compute_cert_v2_blake3(&certs[0]);
            if cfg.is_sarif() {
                emit_verify_cert_sarif(
                    cert_path,
                    E_CERT_SOURCE_MISMATCH,
                    &mismatches.join("; "),
                    false,
                    cfg,
                );
            } else if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "schema_version": 2,
                    "both": both_flag,
                    "source_bound": true,
                    "source_matched": false,
                    "source_path": src_path.display().to_string(),
                    "source_typed_ir_blake3": ir.blake3_digest,
                    "cert_blake3": first_blake3,
                    "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                    "source_mismatch_reasons": mismatches,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).unwrap_or_default()
                );
            } else {
                let mut lines = vec![
                    format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                    "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                    format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                    format!(
                        "Digest   cert {}  ·  source IR {}",
                        cfg.cyan(&first_blake3),
                        cfg.cyan(short_digest(&ir.blake3_digest))
                    ),
                    format!(
                        "Verdict  {} ({E_CERT_SOURCE_MISMATCH})",
                        cfg.crimson("✗ REJECTED")
                    ),
                ];
                for reason in &mismatches {
                    lines.push(format!("  mismatch: {reason}"));
                }
                print!(
                    "{}",
                    render_card(
                        "ProofOven Verify-Cert (V2) — Source Binding Rejected",
                        E_CERT_SOURCE_MISMATCH,
                        &[lines],
                        cfg,
                        Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                    )
                );
            }
            return 3;
        }
    }

    if use_lean_or_both {
        return verify_v2_lean_or_both(
            cert_path,
            &certs,
            &limits,
            source_path,
            source_typed_ir_blake3,
            lean_root_override,
            both_flag,
            as_json,
            cfg,
        );
    }
    verify_v2_rust_only(
        cert_path,
        &certs,
        prechecked_single,
        &limits,
        source_path,
        source_typed_ir_blake3,
        as_json,
        cfg,
    )
}
