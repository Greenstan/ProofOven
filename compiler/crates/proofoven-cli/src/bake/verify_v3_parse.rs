use crate::render::{RenderConfig, render_card};
use proofoven_certcheck::MAX_JSON_BYTES;
use proofoven_certcheck::core_v3::{ProofCertificateV3, check_cert_v3_json};
use proofoven_certcheck::core_v3_hybrid::{ProofCertificateV3Hybrid, check_hybrid_cert_v3_json};
use proofoven_certcheck::core_v3_mac::{ProofCertificateV3Mac, check_mac_cert_v3_json};
use proofoven_certcheck::core_v3_sim::{ProofCertificateV3Sim, check_sim_cert_v3_json};
use proofoven_ir::OvenVerdict;
use proofoven_lean_bridge::V3AnyCert;
use std::path::Path;
use super::options::emit_verify_cert_sarif;
use super::source_bind_v2::find_duplicate_json_key;

pub(super) struct ParsedV3CertEntry {
    pub(super) cert: V3AnyCert,
    pub(super) rust_ok: bool,
    pub(super) rust_error: Option<String>,
}

pub(super) fn is_json_parse_or_prescan_error(err: &str) -> bool {
    err.starts_with("strict JSON prescan rejected payload:") || err.starts_with("malformed ")
}

/// Parse a V3 certificate JSON payload strictly (`MAX_JSON_BYTES`, duplicate keys,
/// `deny_unknown_fields`) while preserving semantic Rust rejection status so `--both`
/// can still execute Lean independently for bidirectional parity (Opus:RT-4-7).
pub(super) fn parse_v3_any_cert_with_rust_result(raw: &str) -> Result<ParsedV3CertEntry, String> {
    if raw.len() > MAX_JSON_BYTES {
        return Err(format!(
            "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
            raw.len()
        ));
    }
    if let Some(dup_key) = find_duplicate_json_key(raw) {
        return Err(format!("duplicate JSON object key `{dup_key}`"));
    }
    let val: serde_json::Value =
        serde_json::from_str(raw).map_err(|e| format!("malformed V3 certificate JSON: {e}"))?;
    let kind = val.get("kind").and_then(|v| v.as_str());

    match kind {
        Some("euf_cma") => {
            let check = check_mac_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3Mac rejected".to_string()));
            }
            let cert: ProofCertificateV3Mac = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3Mac JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::EufCmaMac(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
        Some("simulation") => {
            let check = check_sim_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3Sim rejected".to_string()));
            }
            let cert: ProofCertificateV3Sim = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3Sim JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::Simulation(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
        Some("hybrid_kem_dem") => {
            let check = check_hybrid_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3Hybrid rejected".to_string()));
            }
            let cert: ProofCertificateV3Hybrid = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3Hybrid JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::HybridKemDem(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
        _ => {
            let check = check_cert_v3_json(raw);
            if !check.accepted
                && check
                    .error
                    .as_deref()
                    .is_some_and(is_json_parse_or_prescan_error)
            {
                return Err(check
                    .error
                    .unwrap_or_else(|| "ProofCertificateV3 rejected".to_string()));
            }
            let cert: ProofCertificateV3 = serde_json::from_str(raw)
                .map_err(|e| format!("malformed ProofCertificateV3 JSON: {e}"))?;
            Ok(ParsedV3CertEntry {
                cert: V3AnyCert::IndCpaDdh(cert),
                rust_ok: check.accepted,
                rust_error: check.error,
            })
        }
    }
}

pub(super) fn emit_v3_parse_or_rust_reject(
    cert_path: &Path,
    err_msg: &str,
    elapsed_us: u64,
    both_flag: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    if cfg.is_sarif() {
        let code = if err_msg.starts_with("duplicate JSON object key") {
            "E_CERT_DUPLICATE_JSON_KEY"
        } else {
            "E_CERT_MALFORMED_JSON"
        };
        emit_verify_cert_sarif(cert_path, code, err_msg, false, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": false,
            "accepted": false,
            "schema_version": 3,
            "both": both_flag,
            "rust_elapsed_us": elapsed_us,
            "error": err_msg,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let sections = vec![vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            "Schema   ProofCertificateV3 (schema_version = 3, CoreV3 semantic kernel)".to_string(),
            format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
            format!("Reason   {err_msg}"),
        ]];
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (ProofCertificateV3)",
                "✗ REJECTED",
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
            )
        );
    }
    3
}
