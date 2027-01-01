use crate::common::{emit_io_error, find_lean_root};
use crate::render::{RenderConfig, render_card};
use proofoven_ir::OvenVerdict;
use proofoven_lean_bridge::{
    E_CERTCHECK_LEAN_DIVERGENCE,
    LeanV3CertResult,
    V3AnyCert,
    certify_any_v3_with_lean,
};
use std::collections::BTreeSet;
use std::path::Path;
use super::options::emit_verify_cert_sarif;
use super::verify_v3_parse::ParsedV3CertEntry;

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_v3_lean_or_both(
    cert_path: &Path,
    certs: &[V3AnyCert],
    entries: &[ParsedV3CertEntry],
    rust_results: &[serde_json::Value],
    first_kind: &str,
    first_core: &str,
    source_path: Option<&Path>,
    source_typed_ir_blake3: Option<String>,
    lean_root_override: Option<&Path>,
    both_flag: bool,
    rust_elapsed_us: u64,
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
            return 3;
        }
    };

    let mut lean_results: Vec<LeanV3CertResult> = Vec::with_capacity(certs.len());
    for cert in certs {
        lean_results.push(certify_any_v3_with_lean(cert, Some(&root)));
    }
    let rust_ok = entries.iter().all(|e| e.rust_ok);
    let lean_ok = lean_results
        .iter()
        .all(|r| r.accepted && r.forbidden_axioms.is_empty());
    let all_agreed = entries.iter().zip(lean_results.iter()).all(|(e, lr)| {
        let l_ok = lr.accepted && lr.forbidden_axioms.is_empty();
        e.rust_ok == l_ok
    });
    let all_accepted = rust_ok && lean_ok;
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
    let exit_code = if !all_agreed {
        4
    } else if all_accepted {
        0
    } else {
        3
    };

    if cfg.is_sarif() {
        let code = if !all_agreed {
            E_CERTCHECK_LEAN_DIVERGENCE
        } else if !forbidden_axioms.is_empty() {
            "E_LEAN_AXIOM_AUDIT_FAIL"
        } else {
            "E_CERT_REJECTED"
        };
        let msg = if !all_agreed {
            format!("{E_CERTCHECK_LEAN_DIVERGENCE}: ProofCertificateV3 Rust/Lean disagreement")
        } else {
            entries
                .iter()
                .filter_map(|e| e.rust_error.clone())
                .chain(lean_results.iter().filter_map(|r| r.error.clone()))
                .collect::<Vec<_>>()
                .join("; ")
        };
        emit_verify_cert_sarif(cert_path, code, &msg, all_accepted && all_agreed, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": all_accepted && all_agreed,
            "accepted": all_accepted && all_agreed,
            "schema_version": 3,
            "kind": first_kind,
            "both": both_flag,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "core_blake3": first_core,
            "cert_blake3": first_core,
            "rust_ok": rust_ok,
            "lean_ok": lean_ok,
            "agreed": all_agreed,
            "parity_status": if all_agreed { "PARITY_OK" } else { E_CERTCHECK_LEAN_DIVERGENCE },
            "diagnostic_code": if !all_agreed { Some(E_CERTCHECK_LEAN_DIVERGENCE) } else { None },
            "axioms": all_axioms,
            "forbidden_axioms": forbidden_axioms,
            "rust_elapsed_us": rust_elapsed_us,
            "lean_elapsed_ms": total_lean_ms,
            "results": rust_results,
            "lean_results": lean_results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let status_label = if !all_agreed {
            cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
        } else if all_accepted {
            cfg.emerald("✓ ACCEPTED (ProofCertificateV3 · Dual-Certified: Rust + Lean 4 CoreV3)")
        } else {
            cfg.crimson("✗ REJECTED (ProofCertificateV3 · Rust + Lean 4 CoreV3)")
        };
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!(
                "Schema   ProofCertificateV3 (schema_version = 3, kind = {first_kind}, ProofOven.Kernel.CoreV3)"
            ),
            format!("Digest   {}", cfg.cyan(&first_core)),
            format!("Verdict  {status_label}"),
            format!(
                "Axioms   [{}] (forbidden: {})",
                all_axioms.join(", "),
                forbidden_axioms.len()
            ),
            format!(
                "Latency  proofoven-certcheck V3: {rust_elapsed_us} µs  ·  live Lean 4: {total_lean_ms} ms"
            ),
        ];
        if let Some(sp) = source_path {
            lines.push(format!(
                "Source   {} (✓ recompiled CoreV3 digest matched)",
                cfg.bold(&sp.display().to_string())
            ));
        } else {
            lines.push(
                "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                    .to_string(),
            );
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
        let border = if all_accepted && all_agreed {
            (52, 211, 153)
        } else {
            cfg.verdict_border_rgb(OvenVerdict::Burnt)
        };
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert V3 (ProofOven.Kernel.CoreV3)",
                if !all_agreed {
                    E_CERTCHECK_LEAN_DIVERGENCE
                } else if all_accepted {
                    "✓ ACCEPTED"
                } else {
                    "✗ REJECTED"
                },
                &[lines],
                cfg,
                Some(border),
            )
        );
    }
    return exit_code;
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_v3_rust_accepted(
    cert_path: &Path,
    certs: &[V3AnyCert],
    rust_results: &[serde_json::Value],
    first_kind: &str,
    first_core: &str,
    source_path: Option<&Path>,
    source_typed_ir_blake3: Option<String>,
    rust_elapsed_us: u64,
    as_json: bool,
    cfg: &RenderConfig,
) -> i32 {
    // 4) Pure-Rust CoreV3 Verification (`--rust` / default)
    if cfg.is_sarif() {
        emit_verify_cert_sarif(cert_path, "", "", true, cfg);
    } else if as_json {
        let payload = serde_json::json!({
            "ok": true,
            "accepted": true,
            "schema_version": 3,
            "kind": first_kind,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "core_blake3": first_core,
            "cert_blake3": first_core,
            "rust_elapsed_us": rust_elapsed_us,
            "results": rust_results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Schema   ProofCertificateV3 (schema_version = 3, kind = {first_kind})"),
            format!("Digest   {}", cfg.cyan(&first_core)),
            format!(
                "Verdict  {} ({rust_elapsed_us} µs, {} cert(s))",
                cfg.emerald("✓ ACCEPTED (ProofCertificateV3 · Rust-Checked)"),
                certs.len()
            ),
        ];
        if let Some(sp) = source_path {
            lines.push(format!(
                "Source   {} (✓ recompiled CoreV3 digest matched)",
                cfg.bold(&sp.display().to_string())
            ));
        } else {
            lines.push(
                "Source   (unbound — pass --source <file.oven> to bind claims to source)"
                    .to_string(),
            );
        }
        for (idx, cert) in certs.iter().enumerate() {
            lines.push(format!(
                "  cert[{idx}] accepted (kind={}, name={})",
                cert.kind_label(),
                cert.theorem_name()
            ));
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert V3 (Rust-Checked: proofoven-certcheck)",
                "✓ ACCEPTED",
                &[lines],
                cfg,
                Some((52, 211, 153)),
            )
        );
    }
    0
}
