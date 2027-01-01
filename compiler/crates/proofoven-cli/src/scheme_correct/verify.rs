use super::source_binding::{
    find_duplicate_json_key, parse_correct_cert_with_rust_result, reject_correct_cert,
    verify_correct_source_binding, ParsedCorrectCertEntry,
};
use crate::common::{emit_io_error, find_lean_root};
use crate::render::{render_card, RenderConfig};
use proofoven_certcheck::core_v3_correct::{ProofCertificateV3Correct, CORE_V3_CORRECT_KIND};
use proofoven_certcheck::MAX_JSON_BYTES;
use proofoven_ir::OvenVerdict;
use proofoven_lean_bridge::certify_correct_v3_with_lean;
use std::collections::BTreeSet;
use std::path::Path;
use std::time::Instant;

#[allow(clippy::too_many_arguments)]
pub(crate) fn cmd_verify_correct_cert(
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
    let t0 = Instant::now();
    if raw.len() > MAX_JSON_BYTES {
        return reject_correct_cert(
            cert_path,
            &format!(
                "strict JSON prescan rejected payload: size {} exceeds MAX_JSON_BYTES ({MAX_JSON_BYTES})",
                raw.len()
            ),
            as_json,
            cfg,
        );
    }
    if let Some(dup) = find_duplicate_json_key(raw) {
        return reject_correct_cert(
            cert_path,
            &format!("duplicate JSON object key `{dup}`"),
            as_json,
            cfg,
        );
    }

    let entries: Vec<ParsedCorrectCertEntry> = if !is_array {
        match parse_correct_cert_with_rust_result(raw) {
            Ok(entry) => vec![entry],
            Err(e) => return reject_correct_cert(cert_path, &e, as_json, cfg),
        }
    } else {
        let items = match serde_json::from_str::<Vec<serde_json::Value>>(raw) {
            Ok(l) if !l.is_empty() => l,
            Ok(_) => return reject_correct_cert(cert_path, "empty correctness certificate array", as_json, cfg),
            Err(e) => return reject_correct_cert(cert_path, &format!("malformed certificate JSON: {e}"), as_json, cfg),
        };
        let mut parsed = Vec::with_capacity(items.len());
        for (idx, item) in items.iter().enumerate() {
            let item_raw = serde_json::to_string(item).unwrap_or_default();
            match parse_correct_cert_with_rust_result(&item_raw) {
                Ok(entry) => parsed.push(entry),
                Err(e) => {
                    return reject_correct_cert(
                        cert_path,
                        &format!("cert[{idx}]: {e}"),
                        as_json,
                        cfg,
                    )
                }
            }
        }
        parsed
    };
    let rust_elapsed_us = t0.elapsed().as_micros() as u64;

    // In pure-Rust mode, reject immediately on Rust rejection.
    // Under `--lean` / `--both` (`use_lean_or_both`), execute Lean independently so
    // bidirectional parity (`E_CERTCHECK_LEAN_DIVERGENCE`) is enforced (Opus:RT-4-7).
    if !use_lean_or_both {
        for (idx, entry) in entries.iter().enumerate() {
            if !entry.rust_ok {
                let raw_err = entry
                    .rust_error
                    .as_deref()
                    .unwrap_or("ProofCertificateV3Correct rejected");
                let msg = if is_array {
                    format!("cert[{idx}]: {raw_err}")
                } else {
                    raw_err.to_string()
                };
                return reject_correct_cert(cert_path, &msg, as_json, cfg);
            }
        }
    }

    let certs: Vec<ProofCertificateV3Correct> = entries.iter().map(|e| e.cert.clone()).collect();

    if let Some(src_path) = source_path {
        match verify_correct_source_binding(&certs, src_path) {
            Ok(mismatches) if mismatches.is_empty() => {}
            Ok(mismatches) => {
                let first = &certs[0];
                if cfg.is_sarif() {
                    crate::bake::emit_verify_cert_sarif(
                        cert_path,
                        crate::bake::E_CERT_SOURCE_MISMATCH,
                        &mismatches.join("; "),
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 3,
                        "kind": CORE_V3_CORRECT_KIND,
                        "both": both_flag,
                        "source_bound": true,
                        "source_matched": false,
                        "source_path": src_path.display().to_string(),
                        "core_blake3": first.core_blake3,
                        "diagnostic_code": crate::bake::E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": mismatches,
                    });
                    println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
                } else {
                    let mut lines = vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness)".to_string(),
                        format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                        format!("Verdict  {}", cfg.crimson(&format!("✗ REJECTED ({})", crate::bake::E_CERT_SOURCE_MISMATCH))),
                    ];
                    for m in &mismatches {
                        lines.push(format!("  mismatch: {m}"));
                    }
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (Correctness) — Source Binding Rejected",
                            crate::bake::E_CERT_SOURCE_MISMATCH,
                            &[lines],
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            Err(err) => {
                if cfg.is_sarif() {
                    crate::bake::emit_verify_cert_sarif(
                        cert_path,
                        crate::bake::E_CERT_SOURCE_MISMATCH,
                        &err,
                        false,
                        cfg,
                    );
                } else if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 3,
                        "kind": CORE_V3_CORRECT_KIND,
                        "both": both_flag,
                        "source_bound": true,
                        "source_matched": false,
                        "source_path": src_path.display().to_string(),
                        "diagnostic_code": crate::bake::E_CERT_SOURCE_MISMATCH,
                        "source_mismatch_reasons": vec![err],
                    });
                    println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
                } else {
                    emit_io_error(&src_path.display().to_string(), &err, cfg);
                }
                return 3;
            }
        }
    }

    let rust_results: Vec<serde_json::Value> = entries
        .iter()
        .map(|e| {
            let mut obj = serde_json::json!({
                "accepted": e.rust_ok,
                "kind": e.cert.proof.kind_label(),
                "theorem_name": e.cert.theorem_name,
                "core_blake3": e.cert.core_blake3,
            });
            if let Some(ref err) = e.rust_error {
                obj["error"] = serde_json::json!(err);
            }
            obj
        })
        .collect();
    let first_core = certs[0].core_blake3.clone();
    let first_kind = certs[0].proof.kind_label();

    if use_lean_or_both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                let msg = "E_LEAN_ROOT_INVALID: `--lean` / `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)";
                if cfg.is_sarif() {
                    crate::bake::emit_verify_cert_sarif(
                        cert_path,
                        "E_LEAN_ROOT_INVALID",
                        msg,
                        false,
                        cfg,
                    );
                } else {
                    emit_io_error("verify-cert", msg, cfg);
                }
                return 3;
            }
        };
        let mut lean_results = Vec::with_capacity(certs.len());
        for cert in &certs {
            lean_results.push(certify_correct_v3_with_lean(cert, Some(&root)));
        }
        let rust_ok = entries.iter().all(|e| e.rust_ok);
        let lean_ok = lean_results
            .iter()
            .all(|r| r.accepted && r.forbidden_axioms.is_empty());
        let agreed = entries.iter().zip(lean_results.iter()).all(|(e, lr)| {
            let l_ok = lr.accepted && lr.forbidden_axioms.is_empty();
            e.rust_ok == l_ok
        });
        let accepted = rust_ok && lean_ok;
        let total_lean_ms: u128 = lean_results.iter().map(|r| r.elapsed_ms).sum();
        let all_axioms: Vec<String> = lean_results
            .iter()
            .flat_map(|r| r.axioms.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let forbidden_axioms: Vec<String> = lean_results
            .iter()
            .flat_map(|r| r.forbidden_axioms.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let exit_code = if !agreed {
            4
        } else if accepted {
            0
        } else {
            3
        };
        if cfg.is_sarif() {
            let code = if !agreed {
                proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
            } else if !forbidden_axioms.is_empty() {
                "E_LEAN_AXIOM_AUDIT_FAIL"
            } else {
                "E_CERT_REJECTED"
            };
            let msg = if !agreed {
                format!(
                    "{}: ProofCertificateV3Correct Rust/Lean disagreement",
                    proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
                )
            } else {
                entries
                    .iter()
                    .filter_map(|e| e.rust_error.clone())
                    .chain(lean_results.iter().filter_map(|r| r.error.clone()))
                    .collect::<Vec<_>>()
                    .join("; ")
            };
            crate::bake::emit_verify_cert_sarif(cert_path, code, &msg, accepted && agreed, cfg);
        } else if as_json {
            let lean_json: Vec<serde_json::Value> = lean_results
                .iter()
                .map(|r| {
                    serde_json::json!({
                        "accepted": r.accepted,
                        "elapsed_ms": r.elapsed_ms,
                        "axioms": r.axioms,
                        "forbidden_axioms": r.forbidden_axioms,
                        "error": r.error,
                    })
                })
                .collect();
            let first_err = if !agreed {
                Some(format!(
                    "{}: ProofCertificateV3Correct Rust/Lean disagreement",
                    proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
                ))
            } else {
                entries
                    .iter()
                    .filter_map(|e| e.rust_error.clone())
                    .chain(lean_results.iter().filter_map(|r| r.error.clone()))
                    .next()
            };
            let payload = serde_json::json!({
                "ok": accepted && agreed,
                "accepted": accepted && agreed,
                "error": first_err,
                "schema_version": 3,
                "kind": CORE_V3_CORRECT_KIND,
                "both": both_flag,
                "source_bound": source_path.is_some(),
                "source_matched": source_path.is_some(),
                "source_path": source_path.map(|p| p.display().to_string()),
                "core_blake3": first_core,
                "cert_blake3": first_core,
                "rust_ok": rust_ok,
                "lean_ok": lean_ok,
                "agreed": agreed,
                "parity_status": if agreed { "PARITY_OK" } else { proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE },
                "diagnostic_code": if !agreed { Some(proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE) } else { None },
                "axioms": all_axioms,
                "forbidden_axioms": forbidden_axioms,
                "rust_elapsed_us": rust_elapsed_us,
                "lean_elapsed_ms": total_lean_ms,
                "results": rust_results,
                "lean_results": lean_json,
            });
            println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
        } else {
            let verdict_label = if !agreed {
                cfg.crimson(proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE)
            } else if accepted {
                cfg.emerald("✓ ACCEPTED (ProofCertificateV3Correct · Dual-Certified: Rust + Lean 4)")
            } else {
                cfg.crimson("✗ REJECTED (ProofCertificateV3Correct)")
            };
            let mut lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                "Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, ProofOven.Kernel.CoreV3Correct)".to_string(),
                format!("Digest   {}", cfg.cyan(&first_core)),
                format!("Verdict  {verdict_label}"),
                format!("Axioms   [{}] (forbidden: {})", all_axioms.join(", "), forbidden_axioms.len()),
                format!("Latency  proofoven-certcheck: {rust_elapsed_us} µs  ·  live Lean 4: {total_lean_ms} ms"),
            ];
            if let Some(sp) = source_path {
                lines.push(format!("Source   {} (✓ recompiled correctness digest matched)", cfg.bold(&sp.display().to_string())));
            } else {
                lines.push("Source   (unbound — pass --source <file.oven> to bind claims to source)".to_string());
            }
            for (idx, (e, lr)) in entries.iter().zip(lean_results.iter()).enumerate() {
                let l_ok = lr.accepted && lr.forbidden_axioms.is_empty();
                lines.push(format!(
                    "  cert[{idx}] rust_ok={} lean_ok={} agreed={}",
                    e.rust_ok,
                    l_ok,
                    e.rust_ok == l_ok
                ));
                if let Some(ref err) = e.rust_error {
                    lines.push(format!("  cert[{idx}] Rust error: {err}"));
                }
                if let Some(ref err) = lr.error {
                    lines.push(format!("  cert[{idx}] Lean error: {err}"));
                }
            }
            let badge = if !agreed {
                proofoven_lean_bridge::E_CERTCHECK_LEAN_DIVERGENCE
            } else if accepted {
                "✓ ACCEPTED"
            } else {
                "✗ REJECTED"
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert V3Correct",
                    badge,
                    &[lines],
                    cfg,
                    Some(if accepted && agreed { (52, 211, 153) } else { cfg.verdict_border_rgb(OvenVerdict::Burnt) }),
                )
            );
        }
        return exit_code;
    }

    if cfg.is_sarif() {
        crate::bake::emit_verify_cert_sarif(cert_path, "", "", true, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": true,
            "accepted": true,
            "schema_version": 3,
            "kind": CORE_V3_CORRECT_KIND,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "core_blake3": first_core,
            "cert_blake3": first_core,
            "rust_elapsed_us": rust_elapsed_us,
            "results": rust_results,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Schema   ProofCertificateV3Correct (schema_version = 3, kind = correctness, proof = {first_kind})"),
            format!("Digest   {}", cfg.cyan(&first_core)),
            format!(
                "Verdict  {} ({rust_elapsed_us} µs, {} cert(s))",
                cfg.emerald("✓ ACCEPTED (ProofCertificateV3Correct · Rust-Checked)"),
                certs.len()
            ),
        ];
        if let Some(sp) = source_path {
            lines.push(format!("Source   {} (✓ recompiled correctness digest matched)", cfg.bold(&sp.display().to_string())));
        } else {
            lines.push("Source   (unbound — pass --source <file.oven> to bind claims to source)".to_string());
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert V3Correct (Rust-Checked)",
                "✓ ACCEPTED",
                &[lines],
                cfg,
                Some((52, 211, 153)),
            )
        );
    }
    0
}
