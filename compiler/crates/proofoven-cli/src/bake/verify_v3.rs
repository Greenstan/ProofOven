use crate::common::{emit_io_error, short_digest};
use crate::render::{RenderConfig, render_card};
use proofoven_certcheck::MAX_JSON_BYTES;
use proofoven_ir::OvenVerdict;
use proofoven_lean_bridge::V3AnyCert;
use std::path::Path;
use std::time::Instant;
use super::options::emit_verify_cert_sarif;
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;
use super::source_bind_v2::find_duplicate_json_key;
use super::source_bind_v3::check_cert_v3_source_binding;
use super::verify_v3_lean::{emit_v3_rust_accepted, verify_v3_lean_or_both};
use super::verify_v3_parse::{
    ParsedV3CertEntry,
    emit_v3_parse_or_rust_reject,
    parse_v3_any_cert_with_rust_result,
};

pub(super) fn cmd_verify_cert_v3(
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
    // 1) Strict JSON parsing & Rust CoreV3 verification across all Spec 15 Slices 1-4
    let t0 = Instant::now();
    if raw.len() > MAX_JSON_BYTES {
        let err_msg = format!(
            "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
            raw.len()
        );
        return emit_v3_parse_or_rust_reject(
            cert_path,
            &err_msg,
            t0.elapsed().as_micros() as u64,
            both_flag,
            as_json,
            cfg,
        );
    }
    if let Some(dup_key) = find_duplicate_json_key(raw) {
        let err_msg = format!("duplicate JSON object key `{dup_key}`");
        return emit_v3_parse_or_rust_reject(
            cert_path,
            &err_msg,
            t0.elapsed().as_micros() as u64,
            both_flag,
            as_json,
            cfg,
        );
    }

    let entries: Vec<ParsedV3CertEntry> = if !is_array {
        match parse_v3_any_cert_with_rust_result(raw) {
            Ok(entry) => vec![entry],
            Err(err_msg) => {
                return emit_v3_parse_or_rust_reject(
                    cert_path,
                    &err_msg,
                    t0.elapsed().as_micros() as u64,
                    both_flag,
                    as_json,
                    cfg,
                );
            }
        }
    } else {
        let items = match serde_json::from_str::<Vec<serde_json::Value>>(raw) {
            Ok(l) if !l.is_empty() => l,
            Ok(_) => {
                emit_io_error(
                    &cert_path.display().to_string(),
                    "empty ProofCertificateV3 array",
                    cfg,
                );
                return 3;
            }
            Err(err) => {
                emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                return 3;
            }
        };
        let mut parsed = Vec::with_capacity(items.len());
        for (idx, item) in items.iter().enumerate() {
            let item_raw = match serde_json::to_string(item) {
                Ok(s) => s,
                Err(e) => {
                    emit_io_error(&cert_path.display().to_string(), &e.to_string(), cfg);
                    return 3;
                }
            };
            match parse_v3_any_cert_with_rust_result(&item_raw) {
                Ok(entry) => parsed.push(entry),
                Err(err_msg) => {
                    let msg = format!("cert[{idx}]: {err_msg}");
                    return emit_v3_parse_or_rust_reject(
                        cert_path,
                        &msg,
                        t0.elapsed().as_micros() as u64,
                        both_flag,
                        as_json,
                        cfg,
                    );
                }
            }
        }
        parsed
    };
    let rust_elapsed_us = t0.elapsed().as_micros() as u64;

    // In pure-Rust mode (`--rust` / default), reject immediately on any Rust rejection.
    // Under `--lean` / `--both` (`use_lean_or_both`), DO NOT return early so Lean still
    // executes independently and bidirectional parity (`E_CERTCHECK_LEAN_DIVERGENCE`) holds.
    if !use_lean_or_both {
        for (idx, entry) in entries.iter().enumerate() {
            if !entry.rust_ok {
                let raw_err = entry
                    .rust_error
                    .as_deref()
                    .unwrap_or("ProofCertificateV3 rejected");
                let msg = if is_array {
                    format!("cert[{idx}]: {raw_err}")
                } else {
                    raw_err.to_string()
                };
                return emit_v3_parse_or_rust_reject(
                    cert_path,
                    &msg,
                    rust_elapsed_us,
                    both_flag,
                    as_json,
                    cfg,
                );
            }
        }
    }

    let certs: Vec<V3AnyCert> = entries.iter().map(|e| e.cert.clone()).collect();
    let rust_results: Vec<serde_json::Value> = entries
        .iter()
        .map(|e| {
            let mut obj = serde_json::json!({
                "accepted": e.rust_ok,
                "kind": e.cert.kind_label(),
                "theorem_name": e.cert.theorem_name(),
                "core_blake3": e.cert.core_blake3(),
            });
            if let Some(ref err) = e.rust_error {
                obj["error"] = serde_json::json!(err);
            }
            obj
        })
        .collect();
    let first_core = certs[0].core_blake3().to_string();
    let first_kind = certs[0].kind_label();

    // 2) Optional Source Recompilation & CoreV3 Digest Binding (`--source <file.oven>`)
    let mut source_typed_ir_blake3: Option<String> = None;
    if let Some(src_path) = source_path {
        match check_cert_v3_source_binding(&certs, src_path) {
            Ok((ir_digest, mismatches)) => {
                source_typed_ir_blake3 = Some(ir_digest.clone());
                if !mismatches.is_empty() {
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
                            "schema_version": 3,
                            "kind": first_kind,
                            "both": both_flag,
                            "source_bound": true,
                            "source_matched": false,
                            "source_path": src_path.display().to_string(),
                            "source_typed_ir_blake3": ir_digest,
                            "core_blake3": first_core,
                            "cert_blake3": first_core,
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
                            format!(
                                "Schema   ProofCertificateV3 (schema_version = 3, kind = {first_kind})"
                            ),
                            format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                            format!(
                                "Digest   core {}  ·  source IR {}",
                                cfg.cyan(&first_core),
                                cfg.cyan(short_digest(&ir_digest))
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
                                "ProofOven Verify-Cert (V3) — Source Binding Rejected",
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
            Err(err) => {
                if cfg.is_sarif() {
                    emit_verify_cert_sarif(cert_path, E_CERT_SOURCE_MISMATCH, &err, false, cfg);
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 3,
                        "kind": first_kind,
                        "both": both_flag,
                        "source_bound": true,
                        "source_matched": false,
                        "source_path": src_path.display().to_string(),
                        "core_blake3": first_core,
                        "diagnostic_code": E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": vec![err],
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    emit_io_error(&src_path.display().to_string(), &err, cfg);
                }
                return 3;
            }
        }
    }

    if use_lean_or_both {
        return verify_v3_lean_or_both(
            cert_path,
            &certs,
            &entries,
            &rust_results,
            first_kind,
            &first_core,
            source_path,
            source_typed_ir_blake3,
            lean_root_override,
            both_flag,
            rust_elapsed_us,
            as_json,
            cfg,
        );
    }
    emit_v3_rust_accepted(
        cert_path,
        &certs,
        &rust_results,
        first_kind,
        &first_core,
        source_path,
        source_typed_ir_blake3,
        rust_elapsed_us,
        as_json,
        cfg,
    )
}
