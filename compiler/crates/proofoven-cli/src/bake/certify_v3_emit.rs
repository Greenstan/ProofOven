use crate::common::level_name;
use proofoven_certcheck::{CertCheckResult, ProofCertificateV1};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_lean_bridge::{LeanCertResult, LeanV3CertResult, V3AnyCert};
use proofoven_syntax::Level;
use std::fs;
use std::collections::BTreeSet;
use super::certify_types::{
    Stage4CertOptions,
    Stage4CertOutcome,
    V3TheoremOutcome,
    combine_lean_modules,
    compute_aggregate_cert_v3_blake3,
    emit_lean_v3_any_module,
    v3_cert_theorem_name,
};

pub(super) struct V3CertFinalizeArgs<'a> {
    pub(super) ir_theorems_len: usize,
    pub(super) prover_verdict: OvenVerdict,
    pub(super) eff_level: Level,
    pub(super) stem: &'a str,
    pub(super) opts: &'a Stage4CertOptions<'a>,
    pub(super) all_theorems_v3_certified: bool,
    pub(super) skip_stage4: bool,
    pub(super) want_lean: bool,
    pub(super) certify_both: bool,
    pub(super) total_lean_ms: u128,
    pub(super) lean_axioms: BTreeSet<String>,
    pub(super) v3_certs: Vec<V3AnyCert>,
    pub(super) mixed_v1_certs: Vec<ProofCertificateV1>,
    pub(super) mixed_v1_lean_sources: Vec<String>,
    pub(super) lean_cert: Option<LeanCertResult>,
    pub(super) rust_cert_results: Vec<CertCheckResult>,
    pub(super) v3_outcomes: Vec<V3TheoremOutcome>,
    pub(super) v3_lean_results: Vec<LeanV3CertResult>,
    pub(super) v3_lean_verified_indices: BTreeSet<usize>,
    pub(super) v3_failed_indices: BTreeSet<usize>,
    pub(super) certificates_verified: usize,
    pub(super) certificates_failed: usize,
    pub(super) diagnostics: Vec<DiagnosticEnvelope>,
    pub(super) verdict_impact: Option<OvenVerdict>,
}

pub(super) fn finalize_v3_cert_outcome(
    args: V3CertFinalizeArgs<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    let V3CertFinalizeArgs {
        ir_theorems_len,
        prover_verdict,
        eff_level,
        stem,
        opts,
        all_theorems_v3_certified,
        skip_stage4,
        want_lean,
        certify_both,
        total_lean_ms,
        lean_axioms,
        v3_certs,
        mixed_v1_certs,
        mixed_v1_lean_sources,
        lean_cert,
        rust_cert_results,
        v3_outcomes,
        v3_lean_results,
        v3_lean_verified_indices,
        v3_failed_indices,
        certificates_verified,
        certificates_failed,
        diagnostics,
        verdict_impact,
    } = args;
    let mut emitted_lean_path: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let v3_semantic_certified = all_theorems_v3_certified
        && certificates_failed == 0
        && ir_theorems_len > 0
        && certificates_verified == ir_theorems_len;

    if let Some(cert_out) = opts.emit_cert
        && (!v3_certs.is_empty() || !mixed_v1_certs.is_empty())
    {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            return Err((
                parent.display().to_string(),
                format!("failed to create --emit-cert directory: {e}"),
            ));
        }
        let json_payload = if !v3_certs.is_empty() && mixed_v1_certs.is_empty() {
            if v3_certs.len() == 1 {
                v3_certs[0].to_json_pretty()
            } else {
                serde_json::to_string_pretty(&v3_certs)
                    .map_err(|e| format!("failed to serialize ProofCertificateV3: {e}"))
            }
        } else if v3_certs.is_empty() {
            if mixed_v1_certs.len() == 1 {
                serde_json::to_string_pretty(&mixed_v1_certs[0])
                    .map_err(|e| format!("failed to serialize ProofCertificateV1: {e}"))
            } else {
                serde_json::to_string_pretty(&mixed_v1_certs)
                    .map_err(|e| format!("failed to serialize ProofCertificateV1: {e}"))
            }
        } else {
            // Preserve both V3 and V1 certificates in a single JSON bundle array.
            let mut bundle: Vec<serde_json::Value> =
                Vec::with_capacity(v3_certs.len() + mixed_v1_certs.len());
            for c in &v3_certs {
                bundle.push(serde_json::to_value(c).map_err(|e| {
                    (
                        "emit-cert".to_string(),
                        format!("failed to serialize ProofCertificateV3: {e}"),
                    )
                })?);
            }
            for c in &mixed_v1_certs {
                bundle.push(serde_json::to_value(c).map_err(|e| {
                    (
                        "emit-cert".to_string(),
                        format!("failed to serialize ProofCertificateV1: {e}"),
                    )
                })?);
            }
            serde_json::to_string_pretty(&bundle)
                .map_err(|e| format!("failed to serialize mixed V3+V1 certificate bundle: {e}"))
        };
        match json_payload {
            Ok(s) => {
                if let Err(e) = fs::write(cert_out, s) {
                    return Err((cert_out.display().to_string(), e.to_string()));
                }
                emitted_cert_path = Some(cert_out.display().to_string());
            }
            Err(e) => {
                return Err(("emit-cert".to_string(), e));
            }
        }
    }

    if let Some(dir) = opts.export_lean
        && (!v3_certs.is_empty() || !mixed_v1_lean_sources.is_empty())
    {
        if let Err(e) = fs::create_dir_all(dir) {
            return Err((
                dir.display().to_string(),
                format!("failed to create --export-lean directory: {e}"),
            ));
        }
        // R3-BRG-08 / AUD-CLI-1: Export ALL theorems in multi-theorem V3/mixed files
        // rather than only `v3_certs.first()`.
        let mut all_sources: Vec<String> = Vec::new();
        for cert in &v3_certs {
            let src = emit_lean_v3_any_module(cert);
            if v3_certs.len() + mixed_v1_lean_sources.len() > 1 {
                let thm_seg = proofoven_lean_bridge::emit::sanitize_module_name(
                    v3_cert_theorem_name(cert),
                );
                let per_thm_file = dir.join(format!("{stem}_{thm_seg}.v3.lean"));
                if let Err(e) = fs::write(&per_thm_file, &src) {
                    return Err((per_thm_file.display().to_string(), e.to_string()));
                }
            }
            all_sources.push(src);
        }
        all_sources.extend(mixed_v1_lean_sources.iter().cloned());
        let out_file = dir.join(format!("{stem}.v3.lean"));
        let lean_src = combine_lean_modules(&all_sources);
        if let Err(e) = fs::write(&out_file, lean_src) {
            return Err((out_file.display().to_string(), e.to_string()));
        }
        emitted_lean_path = Some(out_file.display().to_string());
    }

    let mut lean_stage_note = if skip_stage4 {
        "Skipped Stage 4 certification (--no-certify); result is uncertified".to_string()
    } else if eff_level != Level::L3 {
        format!(
            "ProofCertificateV3 requires L3 (current level {})",
            level_name(eff_level)
        )
    } else if prover_verdict != OvenVerdict::Baked {
        "Skipped ProofCertificateV3 check (Stage 3 did not reach BAKED)".to_string()
    } else if v3_semantic_certified {
        if want_lean {
            let ax_list: Vec<String> = lean_axioms.into_iter().collect();
            format!(
                "ProofCertificateV3 (schema_version = 3, ProofOven.Kernel.CoreV3) Dual-Certified (Rust + Lean 4) — verified {} cert(s) ({total_lean_ms} ms, axioms: [{}])",
                certificates_verified,
                ax_list.join(", ")
            )
        } else {
            format!(
                "ProofCertificateV3 (schema_version = 3, CoreV3 semantic kernel) Rust-Checked (proofoven-certcheck) — verified {} cert(s)",
                certificates_verified
            )
        }
    } else if certificates_failed > 0 {
        format!(
            "ProofCertificateV3 (CoreV3 semantic kernel) REJECTED {} theorem(s)",
            certificates_failed
        )
    } else {
        "Not all theorems in file have V3 semantic certificates (Spec 15 F1)".to_string()
    };

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }
    if let Some(ref p) = emitted_cert_path {
        lean_stage_note.push_str(&format!(" [cert-v3: {p}]"));
    }

    let cert_backend: &'static str = if v3_semantic_certified {
        if want_lean {
            if opts.certify_lean && !certify_both && !opts.strict {
                "Lean-Certified (Lean 4)"
            } else {
                "Dual-Certified (Rust + Lean 4)"
            }
        } else {
            "Rust-Checked (proofoven-certcheck)"
        }
    } else {
        "Uncertified"
    };

    let cert_blake3 = compute_aggregate_cert_v3_blake3(&v3_certs);

    Ok(Stage4CertOutcome {
        emitted_lean_path,
        emitted_cert_path,
        lean_cert,
        rust_cert_results,
        differential_reports: Vec::new(),
        rust_certified: v3_semantic_certified,
        v3_semantic_certified,
        v3_outcomes,
        v3_lean_results,
        v3_lean_verified_indices,
        v3_failed_indices,
        certificates_verified,
        certificates_failed,
        cert_backend,
        cert_schema_version: 3,
        cert_blake3,
        lean_stage_note,
        diagnostics,
        verdict_impact,
    })
}
