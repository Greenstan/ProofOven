use crate::common::{emit_io_error, short_digest};
use crate::render::{RenderConfig, render_card};
use proofoven_certcheck::{ProofCertificateV1, VerifiedSourceBinding, compute_cert_blake3};
use proofoven_ir::{OvenVerdict, lower_and_check};
use std::fs;
use std::path::Path;
use super::options::emit_verify_cert_sarif;
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;
use super::source_bind_v1::check_cert_source_binding;

pub(super) fn bind_v1_source(
    cert_path: &Path,
    certs: &[ProofCertificateV1],
    src_path: &Path,
    eff_both: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> Result<(String, VerifiedSourceBinding), i32> {
    let src_text = match fs::read_to_string(src_path) {
        Ok(s) => s,
        Err(e) => {
            emit_io_error(&src_path.display().to_string(), &e.to_string(), cfg);
            return Err(1);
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
            return Err(1);
        }
    };
    let compiled = lower_and_check(ast);
    let ir = &compiled.ir;
    let source_typed_ir_blake3 = ir.blake3_digest.clone();
    let mismatches = check_cert_source_binding(certs, &compiled, src_path);
    if !mismatches.is_empty() {
        let first_blake3 = compute_cert_blake3(&certs[0]);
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
                "both": eff_both,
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
                format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                format!("Digest   cert {}  ·  source IR {}", cfg.cyan(&first_blake3), cfg.cyan(short_digest(&ir.blake3_digest))),
                format!("Verdict  {} ({E_CERT_SOURCE_MISMATCH})", cfg.crimson("✗ REJECTED")),
            ];
            for reason in &mismatches {
                lines.push(format!("  mismatch: {reason}"));
            }
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert — Source Binding Rejected",
                    E_CERT_SOURCE_MISMATCH,
                    &[lines],
                    cfg,
                    Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                )
            );
        }
        return Err(1);
    }
    let source_binding = 
        match VerifiedSourceBinding::attest_verified_source(&ir.blake3_digest) {
            Ok(b) => b,
            Err(err) => {
                emit_io_error("verify-cert", &err, cfg);
                return Err(1);
            }
        };
    Ok((source_typed_ir_blake3, source_binding))
}
