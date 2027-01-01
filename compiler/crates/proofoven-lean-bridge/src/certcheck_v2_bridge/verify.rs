//! Dual Rust + live Lean 4 V2 differential verifiers.

use super::build_cert::try_emit_certcheck_v2;
use super::lean_emit::{emit_lean_from_cert_v2, serialize_cert_v2_struct, LEAN_V2_HELPERS};
use super::lean_terms::lean_string_list;
use crate::certcheck_bridge::{DifferentialCertReport, E_CERTCHECK_LEAN_DIVERGENCE};
use crate::emit::{lean_string, sanitize_module_name};
use crate::runner;
use proofoven_certcheck::{check_certificate_v2, CheckLimits, ProofCertificateV2};
use proofoven_ir::TypedIr;
use proofoven_prover::ProverReport;
use std::collections::BTreeMap;
use std::path::Path;
use std::time::Instant;

/// Feed the EXACT same `ProofCertificateV2` to BOTH pure-Rust `check_certificate_v2`
/// AND live `lake env lean` (via `emit_lean_from_cert_v2`), flagging any disagreement
/// with `E_CERTCHECK_LEAN_DIVERGENCE`.
pub fn verify_cert_v2_differential(
    cert: &ProofCertificateV2,
    lean_root: &Path,
) -> Result<DifferentialCertReport, String> {
    let rust_start = Instant::now();
    let rust_res = check_certificate_v2(cert, &CheckLimits::default());
    let rust_elapsed_us = rust_start.elapsed().as_micros() as u64;

    let lean_source = emit_lean_from_cert_v2(cert);
    let mod_name = format!(
        "ProofOven.Cert.V2.{}",
        sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name))
    );
    let lean_res = runner::verify_lean_source(&mod_name, &lean_source, lean_root)?;

    let rust_ok = rust_res.accepted;
    let lean_ok = lean_res.verified && lean_res.axiom_audit_clean;
    let agreed = rust_ok == lean_ok;

    let mut rust_reasons = Vec::new();
    if let Some(reason) = rust_res.reject_reason {
        rust_reasons.push(reason.to_string());
    }
    if !agreed {
        rust_reasons.push(format!(
            "{E_CERTCHECK_LEAN_DIVERGENCE}: pure-Rust check_certificate_v2 returned rust_ok={rust_ok} while live Lean 4 returned lean_ok={lean_ok} for V2 cert {}",
            rust_res.cert_blake3
        ));
    }

    Ok(DifferentialCertReport {
        rust_ok,
        lean_ok,
        agreed,
        rust_elapsed_us,
        lean_elapsed_ms: lean_res.elapsed_ms,
        cert_blake3: rust_res.cert_blake3,
        rust_reasons,
        lean_stderr: lean_res.stderr,
    })
}

/// Emit `ProofCertificateV2` certificates from `(TypedIr, ProverReport)` and verify every
/// certificate differentially against BOTH pure-Rust `proofoven-certcheck` and live Lean 4.
/// Returns `Err(...)` whenever real non-fabricated V2 evidence cannot be emitted (PRF-17).
pub fn verify_with_certcheck_v2_and_lean(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
    lean_root: &Path,
) -> Result<Vec<DifferentialCertReport>, String> {
    let certs = try_emit_certcheck_v2(ir, report, strict_l3)?;
    let mut reports = Vec::with_capacity(certs.len());
    for cert in &certs {
        reports.push(verify_cert_v2_differential(cert, lean_root)?);
    }
    Ok(reports)
}

/// High-throughput batch differential verifier: evaluates `ProofCertificateV2.check`
/// (plus full metadata/digest/axiom/binder-freshness parity checks) on N certificates in a
/// SINGLE live `lake env lean --stdin` invocation, returning `(label, rust_ok, lean_ok)`
/// for every certificate!
pub fn verify_cert_v2_batch_differential(
    certs: &[(&str, ProofCertificateV2)],
    lean_root: &Path,
) -> Result<Vec<(String, bool, bool)>, String> {
    if certs.is_empty() {
        return Ok(Vec::new());
    }

    let limits = CheckLimits::default();
    let mut rust_outcomes = Vec::with_capacity(certs.len());

    let mut lean_src = String::new();
    lean_src.push_str("import ProofOven.Kernel.HopProofV2\n\n");
    lean_src.push_str("open ProofOven.Kernel\n\n");
    lean_src.push_str("namespace ProofOven.Cert.V2.BatchDiff\n\n");
    lean_src.push_str(LEAN_V2_HELPERS);

    for (idx, (_, cert)) in certs.iter().enumerate() {
        let rust_ok = check_certificate_v2(cert, &limits).accepted;
        rust_outcomes.push(rust_ok);

        let mut extra_checks = Vec::new();
        let mut live_witnesses = Vec::new();
        let cert_struct = serialize_cert_v2_struct(cert, &mut extra_checks, &mut live_witnesses);
        if !live_witnesses.is_empty() {
            // PC-05: the batch differential path checks only the boolean certificate
            // kernel and does not elaborate witness theorem statements, so fail closed
            // for LeanWitnessV2 certs here; use `verify_cert_v2_differential` for the
            // statement-bound live Lean witness check.
            extra_checks.push("false".to_string());
        }
        let expected_pure = cert.compute_pure_digest();
        let extra_expr = if extra_checks.is_empty() {
            "true".to_string()
        } else {
            extra_checks.join(" && ")
        };

        lean_src.push_str(&format!(
            "def cert_{idx} : ProofCertificateV2 := {cert_struct}\n\
             def ok_{idx} : Bool :=\n\
               ProofCertificateV2.check cert_{idx} &&\n\
               isValidBlake3Hex {} &&\n\
               isValidBlake3Hex {} &&\n\
               ({} == {}) &&\n\
               ({}).all isAllowedAxiom &&\n\
               ({extra_expr})\n\n",
            lean_string(&cert.typed_ir_blake3),
            lean_string(&cert.proof_pure_digest),
            lean_string(&cert.proof_pure_digest),
            lean_string(&expected_pure),
            lean_string_list(&cert.axioms),
        ));
    }

    lean_src.push_str("def runBatch : IO Unit := do\n");
    for idx in 0..certs.len() {
        lean_src.push_str(&format!(
            "  IO.println s!\"BATCH_RESULT:{idx}:{{ok_{idx}}}\"\n"
        ));
    }
    lean_src.push_str("\n#eval runBatch\n\n");
    lean_src.push_str("end ProofOven.Cert.V2.BatchDiff\n");

    let (exit_ok, stdout, stderr, _elapsed_ms) =
        runner::run_lake_env_lean_stdin(lean_root, &lean_src)?;
    if !exit_ok {
        return Err(format!(
            "batch Lean V2 differential module failed to elaborate:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        ));
    }

    let mut lean_map: BTreeMap<usize, bool> = BTreeMap::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("BATCH_RESULT:") {
            if let Some((idx_s, val_s)) = rest.split_once(':') {
                if let Ok(idx) = idx_s.parse::<usize>() {
                    match val_s.trim() {
                        "true" => {
                            lean_map.insert(idx, true);
                        }
                        "false" => {
                            lean_map.insert(idx, false);
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    let mut results = Vec::with_capacity(certs.len());
    for (idx, (label, _)) in certs.iter().enumerate() {
        let Some(&lean_ok) = lean_map.get(&idx) else {
            return Err(format!(
                "missing BATCH_RESULT for index {idx} (`{label}`) in Lean output:\n{stdout}"
            ));
        };
        results.push(((*label).to_string(), rust_outcomes[idx], lean_ok));
    }

    Ok(results)
}
