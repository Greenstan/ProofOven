use crate::render::RenderConfig;
use proofoven_certcheck::{
    CheckLimits,
    MAX_JSON_BYTES,
    ProofCertificateV1,
    ProofCertificateV2,
    RejectReason,
    check_certificate,
    check_certificate_v2_json_with_limits,
    compute_cert_v2_blake3,
};
use std::path::Path;
use std::time::Instant;
use super::source_bind_v2::find_duplicate_json_key;
use super::verify_mixed_bind::{MixedCertPayload, MixedElem, bind_mixed_source};
use super::verify_mixed_detect::{
    MixedCertElemKind,
    cert_v1_requires_source_binding,
    classify_cert_element,
};
use super::verify_mixed_emit::{emit_mixed_cert_outcome, emit_mixed_reject_early};
use super::verify_v3_parse::parse_v3_any_cert_with_rust_result;

#[allow(clippy::too_many_arguments)]
pub(super) fn cmd_verify_cert_mixed(
    cert_path: &Path,
    raw: &str,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    use_lean_or_both: bool,
    eff_both: bool,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    let t0 = Instant::now();
    let reject_early = |code: &str, msg: &str, rc: i32| -> i32 {
        emit_mixed_reject_early(cert_path, code, msg, eff_both, as_json, cfg, rc)
    };

    if raw.len() > MAX_JSON_BYTES {
        return reject_early(
            "E_CERT_MALFORMED_JSON",
            &format!(
                "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
                raw.len()
            ),
            3,
        );
    }
    if let Some(dup_key) = find_duplicate_json_key(raw) {
        return reject_early(
            "E_CERT_DUPLICATE_JSON_KEY",
            &format!("duplicate JSON object key `{dup_key}`"),
            3,
        );
    }
    let items: Vec<serde_json::Value> = match serde_json::from_str(raw) {
        Ok(list) => list,
        Err(e) => {
            return reject_early(
                "E_CERT_MALFORMED_JSON",
                &format!("malformed mixed certificate bundle JSON: {e}"),
                3,
            );
        }
    };
    let limits = CheckLimits::default();
    let mut elems: Vec<MixedElem> = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let Some(kind) = classify_cert_element(item) else {
            return reject_early(
                "E_CERT_MALFORMED_JSON",
                &format!("cert[{idx}]: unrecognized certificate schema_version"),
                3,
            );
        };
        let item_raw = match serde_json::to_string(item) {
            Ok(s) => s,
            Err(e) => {
                return reject_early(
                    "E_CERT_MALFORMED_JSON",
                    &format!("cert[{idx}]: serialization error: {e}"),
                    3,
                );
            }
        };
        match kind {
            MixedCertElemKind::V3Correct => {
                match crate::scheme_correct::parse_correct_cert_for_mixed(&item_raw) {
                    Ok((cert, rust_ok, rust_error)) => elems.push(MixedElem {
                        idx,
                        schema_label: "v3_correct",
                        name: cert.theorem_name.clone(),
                        digest: cert.core_blake3.clone(),
                        payload: MixedCertPayload::V3Correct(cert),
                        rust_ok,
                        rust_error,
                        diag_code: if rust_ok {
                            None
                        } else {
                            Some("E_CERT_REJECTED".to_string())
                        },
                        unbound_v1_reduction: false,
                        lean_ok: None,
                        lean_error: None,
                    }),
                    Err(e) => {
                        return reject_early(
                            "E_CERT_MALFORMED_JSON",
                            &format!("cert[{idx}]: {e}"),
                            3,
                        );
                    }
                }
            }
            MixedCertElemKind::V3 => match parse_v3_any_cert_with_rust_result(&item_raw) {
                Ok(entry) => elems.push(MixedElem {
                    idx,
                    schema_label: "v3",
                    name: entry.cert.theorem_name().to_string(),
                    digest: entry.cert.core_blake3().to_string(),
                    payload: MixedCertPayload::V3(entry.cert),
                    rust_ok: entry.rust_ok,
                    rust_error: entry.rust_error,
                    diag_code: if entry.rust_ok {
                        None
                    } else {
                        Some("E_CERT_REJECTED".to_string())
                    },
                    unbound_v1_reduction: false,
                    lean_ok: None,
                    lean_error: None,
                }),
                Err(e) => {
                    return reject_early(
                        "E_CERT_MALFORMED_JSON",
                        &format!("cert[{idx}]: {e}"),
                        3,
                    );
                }
            },
            MixedCertElemKind::V2 => {
                let res = check_certificate_v2_json_with_limits(&item_raw, &limits);
                if matches!(
                    res.reject_reason,
                    Some(
                        RejectReason::DuplicateJsonKey { .. }
                            | RejectReason::MalformedJson { .. }
                            | RejectReason::ResourceLimitExceeded { .. }
                    )
                ) {
                    let code = res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_MALFORMED_JSON");
                    let msg = res
                        .reject_reason
                        .as_ref()
                        .map(ToString::to_string)
                        .unwrap_or_else(|| "malformed V2 certificate JSON".to_string());
                    return reject_early(code, &format!("cert[{idx}]: {msg}"), 3);
                }
                let cert: ProofCertificateV2 = match serde_json::from_str(&item_raw) {
                    Ok(c) => c,
                    Err(e) => {
                        return reject_early(
                            "E_CERT_MALFORMED_JSON",
                            &format!("cert[{idx}]: malformed ProofCertificateV2 JSON: {e}"),
                            3,
                        );
                    }
                };
                let digest = compute_cert_v2_blake3(&cert);
                elems.push(MixedElem {
                    idx,
                    schema_label: "v2",
                    name: cert.theorem_name.clone(),
                    digest,
                    payload: MixedCertPayload::V2(cert),
                    rust_ok: res.accepted,
                    rust_error: res.reject_reason.as_ref().map(ToString::to_string),
                    diag_code: res.diagnostic_code,
                    unbound_v1_reduction: false,
                    lean_ok: None,
                    lean_error: None,
                });
            }
            MixedCertElemKind::V1 => {
                let cert: ProofCertificateV1 = match serde_json::from_str(&item_raw) {
                    Ok(c) => c,
                    Err(e) => {
                        return reject_early(
                            "E_CERT_MALFORMED_JSON",
                            &format!("cert[{idx}]: malformed ProofCertificateV1 JSON: {e}"),
                            1,
                        );
                    }
                };
                let res = check_certificate(&cert, &limits);
                let unbound_v1_reduction = matches!(
                    res.reject_reason,
                    Some(RejectReason::UnboundV1Reduction { .. })
                ) || (res.accepted
                    && source_path.is_none()
                    && cert_v1_requires_source_binding(&cert));
                elems.push(MixedElem {
                    idx,
                    schema_label: "v1",
                    name: cert.theorem_name.clone(),
                    digest: res.cert_blake3,
                    payload: MixedCertPayload::V1(cert),
                    rust_ok: res.accepted,
                    rust_error: res.reject_reason.as_ref().map(ToString::to_string),
                    diag_code: res.diagnostic_code,
                    unbound_v1_reduction,
                    lean_ok: None,
                    lean_error: None,
                });
            }
        }
    }
    let rust_elapsed_us = t0.elapsed().as_micros() as u64;

    let (source_typed_ir_blake3, source_mismatches, mixed_source_binding) =
        if let Some(src_path) = source_path {
            match bind_mixed_source(src_path, &mut elems) {
                Ok(v) => v,
                Err((code, msg, rc)) => return reject_early(&code, &msg, rc),
            }
        } else {
            (None, Vec::new(), None)
        };
    emit_mixed_cert_outcome(
        cert_path,
        &mut elems,
        source_path,
        source_typed_ir_blake3,
        source_mismatches,
        mixed_source_binding.as_ref(),
        lean_root_override,
        use_lean_or_both,
        eff_both,
        rust_elapsed_us,
        as_json,
        cfg,
    )
}
