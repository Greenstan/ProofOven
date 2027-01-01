use crate::common::find_lean_root;
use crate::render::{RenderConfig, render_card};
use proofoven_certcheck::VerifiedSourceBinding;
use proofoven_ir::OvenVerdict;
use proofoven_lean_bridge::{
    E_CERTCHECK_LEAN_DIVERGENCE,
    certify_any_v3_with_lean,
    verify_cert_v2_differential,
    verify_with_certcheck_and_lean_bound,
};
use std::path::Path;
use super::options::emit_verify_cert_sarif;
use super::source_bind_common::E_CERT_SOURCE_MISMATCH;
use super::verify_mixed_bind::{MixedCertPayload, MixedElem};
use super::verify_mixed_detect::V1_UNBOUND_REDUCTION_MSG;

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_mixed_cert_outcome(
    cert_path: &Path,
    elems: &mut [MixedElem],
    source_path: Option<&Path>,
    source_typed_ir_blake3: Option<String>,
    source_mismatches: Vec<String>,
    mixed_source_binding: Option<&VerifiedSourceBinding>,
    lean_root_override: Option<&Path>,
    use_lean_or_both: bool,
    eff_both: bool,
    rust_elapsed_us: u64,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    let reject_early = |code: &str, msg: &str, rc: i32| -> i32 {
        emit_mixed_reject_early(cert_path, code, msg, eff_both, as_json, cfg, rc)
    };
    // Optional live Lean verification per element (even if Rust rejected, for parity).
    let mut total_lean_ms: u128 = 0;
    if use_lean_or_both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                return reject_early(
                    "E_LEAN_ROOT_INVALID",
                    "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)",
                    3,
                );
            }
        };
        for elem in elems.iter_mut() {
            match &elem.payload {
                MixedCertPayload::V3(cert) => {
                    let lr = certify_any_v3_with_lean(cert, Some(&root));
                    total_lean_ms = total_lean_ms.saturating_add(lr.elapsed_ms);
                    let ok = lr.accepted && lr.forbidden_axioms.is_empty();
                    elem.lean_ok = Some(ok);
                    elem.lean_error = lr.error;
                }
                MixedCertPayload::V3Correct(cert) => {
                    let lr = proofoven_lean_bridge::certify_correct_v3_with_lean(cert, Some(&root));
                    total_lean_ms = total_lean_ms.saturating_add(lr.elapsed_ms);
                    let ok = lr.accepted && lr.forbidden_axioms.is_empty();
                    elem.lean_ok = Some(ok);
                    elem.lean_error = lr.error;
                }
                MixedCertPayload::V2(cert) => match verify_cert_v2_differential(cert, &root) {
                    Ok(diff) => {
                        total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms as u128);
                        elem.lean_ok = Some(diff.lean_ok);
                        if !diff.lean_ok {
                            elem.lean_error = Some(diff.lean_stderr.trim().to_string());
                        }
                    }
                    Err(e) => {
                        elem.lean_ok = Some(false);
                        elem.lean_error = Some(e);
                    }
                },
                MixedCertPayload::V1(cert) => {
                    match verify_with_certcheck_and_lean_bound(
                        cert,
                        &root,
                        mixed_source_binding,
                    ) {
                    Ok(diff) => {
                        total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms as u128);
                        elem.lean_ok = Some(diff.lean_ok);
                        if !diff.lean_ok {
                            elem.lean_error = Some(diff.lean_stderr.trim().to_string());
                        }
                    }
                    Err(e) => {
                        elem.lean_ok = Some(false);
                        elem.lean_error = Some(e);
                    }
                    }
                },
            }
        }
    }

    let source_ok = source_mismatches.is_empty();
    let has_unbound_v1_reduction = elems.iter().any(|e| e.unbound_v1_reduction);
    if has_unbound_v1_reduction {
        for e in elems.iter_mut() {
            if e.unbound_v1_reduction {
                e.rust_ok = false;
                e.rust_error = Some(V1_UNBOUND_REDUCTION_MSG.to_string());
                e.diag_code = Some(E_CERT_SOURCE_MISMATCH.to_string());
            }
        }
    }
    let all_agreed = if use_lean_or_both {
        elems
            .iter()
            .all(|e| e.lean_ok.is_some_and(|l_ok| l_ok == e.rust_ok))
    } else {
        true
    };
    let all_rust_ok = elems.iter().all(|e| e.rust_ok);
    let all_lean_ok = if use_lean_or_both {
        elems.iter().all(|e| e.lean_ok == Some(true))
    } else {
        true
    };
    let all_accepted =
        all_rust_ok && all_lean_ok && source_ok && all_agreed && !has_unbound_v1_reduction;
    let only_v1_failed = source_ok
        && all_agreed
        && !has_unbound_v1_reduction
        && !all_accepted
        && elems
            .iter()
            .filter(|e| !e.rust_ok || (use_lean_or_both && e.lean_ok != Some(true)))
            .all(|e| e.schema_label == "v1");
    let exit_code = if has_unbound_v1_reduction || !source_ok {
        3
    } else if !all_agreed {
        4
    } else if all_accepted {
        0
    } else if only_v1_failed {
        1
    } else {
        3
    };
    let diag_code: Option<&str> = if has_unbound_v1_reduction || !source_ok {
        Some(E_CERT_SOURCE_MISMATCH)
    } else if !all_agreed {
        Some(E_CERTCHECK_LEAN_DIVERGENCE)
    } else if !all_accepted {
        elems
            .iter()
            .find_map(|e| e.diag_code.as_deref())
            .or(Some("E_CERT_REJECTED"))
    } else {
        None
    };

    if cfg.is_sarif() {
        let code = diag_code.unwrap_or("E_CERT_REJECTED");
        let msg = if !source_ok {
            source_mismatches.join("; ")
        } else if has_unbound_v1_reduction {
            V1_UNBOUND_REDUCTION_MSG.to_string()
        } else if !all_agreed {
            format!("{E_CERTCHECK_LEAN_DIVERGENCE}: mixed certificate bundle Rust/Lean disagreement")
        } else {
            elems
                .iter()
                .filter_map(|e| e.rust_error.clone().or_else(|| e.lean_error.clone()))
                .collect::<Vec<_>>()
                .join("; ")
        };
        emit_verify_cert_sarif(cert_path, code, &msg, all_accepted, cfg);
    } else if as_json {
        let parity_status = if has_unbound_v1_reduction {
            "UNBOUND_V1_REDUCTION"
        } else if all_agreed {
            "PARITY_OK"
        } else {
            E_CERTCHECK_LEAN_DIVERGENCE
        };
        let results_json: Vec<serde_json::Value> = elems
            .iter()
            .map(|e| {
                let elem_agreed = if use_lean_or_both {
                    e.lean_ok.is_some_and(|l| l == e.rust_ok)
                } else {
                    true
                };
                serde_json::json!({
                    "index": e.idx,
                    "schema": e.schema_label,
                    "theorem_name": e.name,
                    "digest": e.digest,
                    "accepted": e.rust_ok
                        && !e.unbound_v1_reduction
                        && (!use_lean_or_both || e.lean_ok == Some(true)),
                    "rust_ok": e.rust_ok && !e.unbound_v1_reduction,
                    "rust_error": e.rust_error,
                    "lean_ok": e.lean_ok,
                    "lean_error": e.lean_error,
                    "agreed": elem_agreed,
                    "diagnostic_code": e.diag_code,
                })
            })
            .collect();
        let payload = serde_json::json!({
            "ok": all_accepted,
            "accepted": all_accepted,
            "schema_version": "mixed",
            "mixed_bundle": true,
            "both": eff_both,
            "agreed": all_agreed,
            "parity_status": parity_status,
            "rust_ok": all_rust_ok && !has_unbound_v1_reduction,
            "lean_ok": if use_lean_or_both { serde_json::Value::Bool(all_lean_ok) } else { serde_json::Value::Null },
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some() && source_ok,
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "source_mismatch_reasons": source_mismatches,
            "diagnostic_code": diag_code,
            "rust_elapsed_us": rust_elapsed_us,
            "lean_elapsed_ms": total_lean_ms,
            "results": results_json,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        let verdict_label = if !source_ok || has_unbound_v1_reduction {
            cfg.crimson(&format!("✗ REJECTED ({E_CERT_SOURCE_MISMATCH})"))
        } else if !all_agreed {
            cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
        } else if all_accepted {
            cfg.emerald(&format!(
                "✓ ACCEPTED (Mixed Bundle · {} cert(s))",
                elems.len()
            ))
        } else {
            cfg.crimson("✗ REJECTED (Mixed Bundle)")
        };
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Schema   Mixed ProofCertificate bundle ({} element(s))", elems.len()),
            format!("Verdict  {verdict_label}"),
            format!("Latency  proofoven-certcheck: {rust_elapsed_us} µs"),
        ];
        for e in elems.iter() {
            let status = if e.rust_ok && (!use_lean_or_both || e.lean_ok == Some(true)) {
                "✓"
            } else {
                "✗"
            };
            lines.push(format!(
                "  cert[{}] [{status}] schema={} name={} rust_ok={} lean_ok={:?}",
                e.idx, e.schema_label, e.name, e.rust_ok, e.lean_ok
            ));
            if let Some(ref err) = e.rust_error {
                lines.push(format!("    rust error: {err}"));
            }
            if let Some(ref err) = e.lean_error {
                lines.push(format!("    lean error: {err}"));
            }
        }
        for m in &source_mismatches {
            lines.push(format!("  mismatch: {m}"));
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (Mixed Bundle)",
                if !source_ok || has_unbound_v1_reduction {
                    E_CERT_SOURCE_MISMATCH
                } else if !all_agreed {
                    E_CERTCHECK_LEAN_DIVERGENCE
                } else if all_accepted {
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
    exit_code
}

pub(super) fn emit_mixed_reject_early(
    cert_path: &Path,
    code: &str,
    msg: &str,
    eff_both: bool,
    as_json: bool,
    cfg: &RenderConfig,
    rc: i32,
) -> i32 {
    if cfg.is_sarif() {
        emit_verify_cert_sarif(cert_path, code, msg, false, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": false,
            "accepted": false,
            "schema_version": "mixed",
            "mixed_bundle": true,
            "both": eff_both,
            "diagnostic_code": code,
            "error": msg,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        let sections = vec![vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            "Schema   Mixed ProofCertificate bundle".to_string(),
            format!("Verdict  {} ({code})", cfg.crimson("✗ REJECTED")),
            format!("Reason   {msg}"),
        ]];
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (Mixed Bundle)",
                "✗ REJECTED",
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
            )
        );
    }
    rc
}
