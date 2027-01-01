use crate::common::{
    cap_wasm_verdict, env_diags_to_wasm, fold_error_diagnostics, invalid_target_bits_diag,
    is_failing_verdict, parse_errors_to_diags, to_json, validate_target_bits, wasm_level_name,
    wasm_provenance, WasmDiag,
};
use crate::stage_gate::{collect_s17_a_06_inconclusive_diags, run_wasm_stage1_stage2_gate};
use proofoven_certcheck::{
    check_certificate, check_certificate_json, CertCheckResult, CheckLimits, ProofCertificateV1,
};
use proofoven_ir::{lower_and_check, ClaimProvenance, DiagnosticEnvelope, OvenVerdict};
use proofoven_lean_bridge::{emit_certcheck_v1, emit_lean_certificate};
use proofoven_pipeline::{
    dedup_diagnostics, run_pure_stage3_prove_and_coverage, PurePipelineConfig,
};
use proofoven_prover::ProverConfig;
use proofoven_syntax::{parse, Level};
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Serialize)]
struct BakeResponse {
    ok: bool,
    verdict: String,
    pub provenance: ClaimProvenance,
    diagnostics: Vec<WasmDiag>,
    report: serde_json::Value,
    lean_code: Option<String>,
    error: Option<String>,
}

pub(crate) fn bake_l2(source: &str, target_bits: f64, quantum: bool) -> String {
    let target_bits = match validate_target_bits(target_bits) {
        Ok(v) => v,
        Err(msg) => {
            return to_json(&BakeResponse {
                ok: false,
                verdict: "Raw".to_string(),
                provenance: wasm_provenance(),
                diagnostics: vec![invalid_target_bits_diag(&msg)],
                report: serde_json::Value::Null,
                lean_code: None,
                error: Some(msg),
            });
        }
    };

    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&BakeResponse {
                ok: false,
                verdict: "Raw".to_string(),
                provenance: wasm_provenance(),
                diagnostics: parse_errors_to_diags(source, &errs),
                report: serde_json::Value::Null,
                lean_code: None,
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let gate = run_wasm_stage1_stage2_gate(source, &compiled);
    let mut all_diags = gate.diagnostics;
    if gate.failed {
        return to_json(&BakeResponse {
            ok: false,
            verdict: format!("{:?}", gate.verdict),
            provenance: wasm_provenance(),
            diagnostics: all_diags,
            report: gate.stage2_report.unwrap_or(serde_json::Value::Null),
            lean_code: None,
            error: None,
        });
    }

    let mut cfg = ProverConfig::default();
    cfg.target_bits = target_bits;
    cfg.quantum = quantum;

    let pipeline_cfg = PurePipelineConfig {
        strict: false,
        prover_config_override: Some(cfg),
        ..PurePipelineConfig::default()
    };
    let empty_usize = BTreeSet::new();
    let empty_strs = BTreeSet::new();
    let mut stage_audits = Vec::new();
    let (report_opt, uncovered_diags, _, _) = run_pure_stage3_prove_and_coverage(
        &compiled.ir.ast,
        &compiled.ir,
        &[],
        &empty_usize,
        &empty_strs,
        &empty_strs,
        &pipeline_cfg,
        &mut stage_audits,
    );
    let report = match report_opt {
        Some(r) => r,
        None => {
            return to_json(&BakeResponse {
                ok: false,
                verdict: "Raw".to_string(),
                provenance: wasm_provenance(),
                diagnostics: all_diags,
                report: serde_json::Value::Null,
                lean_code: None,
                error: Some("Stage 3 prover did not run".to_string()),
            });
        }
    };
    let mut stage3_env = report.diagnostics.clone();
    stage3_env.extend(collect_s17_a_06_inconclusive_diags(&report));
    stage3_env.extend(uncovered_diags);
    stage3_env = dedup_diagnostics(stage3_env);
    all_diags.extend(env_diags_to_wasm(source, &stage3_env));

    let (folded_verdict, stage3_has_errors) =
        fold_error_diagnostics(report.verdict, &stage3_env);
    let has_claims =
        !compiled.ir.theorem_items.is_empty() || !compiled.ir.proto_items.is_empty();
    let final_verdict = cap_wasm_verdict(folded_verdict, has_claims);
    let ok = !stage3_has_errors && !is_failing_verdict(final_verdict);
    let lean_code = if ok {
        Some(emit_lean_certificate(&compiled.ir, &report))
    } else {
        None
    };

    to_json(&BakeResponse {
        ok,
        verdict: format!("{final_verdict:?}"),
        provenance: wasm_provenance(),
        diagnostics: all_diags,
        report: serde_json::to_value(&report).unwrap_or(serde_json::Value::Null),
        lean_code,
        error: None,
    })
}

// ===========================================================================
// Phase 7 Pure-Rust L3 Certificate Verification in WebAssembly (`verify_cert`,
// `bake_and_certify_rust`)
// ===========================================================================

/// Verify a canonical `ProofCertificateV1` JSON string in WebAssembly using pure-Rust
/// `proofoven-certcheck`, returning byte-identical deterministic JSON `CertCheckResult`.
pub(crate) fn verify_cert(cert_json: &str) -> String {
    let result = check_certificate_json(cert_json);
    to_json(&result)
}

#[derive(Serialize)]
struct BakeCertifyRustResponse {
    ok: bool,
    verdict: String,
    pub provenance: ClaimProvenance,
    certified_rust: bool,
    level: String,
    blake3_digest: Option<String>,
    proof_pure_digest: Option<String>,
    certificates: Vec<ProofCertificateV1>,
    cert_results: Vec<CertCheckResult>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

/// Run the full ProofOven bake pipeline (`parse` -> `lower_and_check` -> L1 falsifier ->
/// game-hop prover -> `emit_certcheck_v1` -> pure-Rust `proofoven-certcheck`) in WebAssembly!
pub(crate) fn bake_and_certify_rust(src: &str, quantum: bool) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&BakeCertifyRustResponse {
                ok: false,
                verdict: "Raw".to_string(),
                provenance: wasm_provenance(),
                certified_rust: false,
                level: "L0".to_string(),
                blake3_digest: None,
                proof_pure_digest: None,
                certificates: Vec::new(),
                cert_results: Vec::new(),
                diagnostics: parse_errors_to_diags(src, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let level = compiled.ir.level;
    let level_str = wasm_level_name(level).to_string();
    let blake3_digest = Some(compiled.ir.blake3_digest.clone());
    let proof_pure_digest = Some(compiled.ir.proof_pure_digest.clone());

    // Stages 1 + 2: shared fail-closed preheat/typecheck + L1 falsifier gate (`S17-A-05`).
    let gate = run_wasm_stage1_stage2_gate(src, &compiled);
    let mut all_diags = gate.diagnostics;
    if gate.failed {
        return to_json(&BakeCertifyRustResponse {
            ok: false,
            verdict: format!("{:?}", gate.verdict),
            provenance: wasm_provenance(),
            certified_rust: false,
            level: level_str,
            blake3_digest,
            proof_pure_digest,
            certificates: Vec::new(),
            cert_results: Vec::new(),
            diagnostics: all_diags,
            error: None,
        });
    }

    // Stage 3: Prover & coverage check via shared pipeline stage
    let cfg = ProverConfig {
        target_bits: 128.0,
        quantum,
        strict_l3: level == Level::L3,
        ..ProverConfig::default()
    };
    let pipeline_cfg = PurePipelineConfig {
        strict: false,
        prover_config_override: Some(cfg),
        ..PurePipelineConfig::default()
    };
    let empty_usize = BTreeSet::new();
    let empty_strs = BTreeSet::new();
    let mut stage_audits = Vec::new();
    let (report_opt, uncovered_diags, _, _) = run_pure_stage3_prove_and_coverage(
        &compiled.ir.ast,
        &compiled.ir,
        &[],
        &empty_usize,
        &empty_strs,
        &empty_strs,
        &pipeline_cfg,
        &mut stage_audits,
    );
    let report = match report_opt {
        Some(r) => r,
        None => {
            return to_json(&BakeCertifyRustResponse {
                ok: false,
                verdict: "Raw".to_string(),
                provenance: wasm_provenance(),
                certified_rust: false,
                level: level_str,
                blake3_digest,
                proof_pure_digest,
                certificates: Vec::new(),
                cert_results: Vec::new(),
                diagnostics: all_diags,
                error: Some("Stage 3 prover did not run".to_string()),
            });
        }
    };
    let mut stage3_env = report.diagnostics.clone();
    stage3_env.extend(collect_s17_a_06_inconclusive_diags(&report));
    stage3_env.extend(uncovered_diags);
    stage3_env = dedup_diagnostics(stage3_env);
    all_diags.extend(env_diags_to_wasm(src, &stage3_env));

    let (folded_verdict, stage3_has_errors) =
        fold_error_diagnostics(report.verdict, &stage3_env);

    // Stage 4: Pure-Rust `proofoven-certcheck` certification
    let certificates = emit_certcheck_v1(&compiled.ir, &report, level == Level::L3);
    let limits = CheckLimits::default();
    let cert_results: Vec<CertCheckResult> = certificates
        .iter()
        .map(|c| check_certificate(c, &limits))
        .collect();

    let all_certs_accepted =
        !cert_results.is_empty() && cert_results.iter().all(|r| r.accepted);
    let has_claims =
        !compiled.ir.theorem_items.is_empty() || !compiled.ir.proto_items.is_empty();

    let (verdict, certified_rust, ok) = if stage3_has_errors || is_failing_verdict(folded_verdict) {
        (format!("{folded_verdict:?}"), false, false)
    } else if folded_verdict != OvenVerdict::Baked {
        (format!("{folded_verdict:?}"), false, true)
    } else if level == Level::L3 {
        // Spec 15 §6 (F1): `Baked` / `certified_rust = true` is reserved for V3 semantic
        // certificates (Slice 1). Structural V1 certificates remain checked via `cert_results`
        // but cap the interim verdict at `Proofed` (or `NoClaims` if claimless).
        // Fail closed when L3 produces 0 certificates (matching CLI Stage 4 semantics).
        if cert_results.is_empty() {
            let missing_diag = DiagnosticEnvelope::error(
                "E_CERT_MISSING",
                OvenVerdict::Underbaked,
                proofoven_syntax::Span::default(),
                "L3 certification produced 0 certificates; failing closed as Underbaked.",
            );
            all_diags.extend(env_diags_to_wasm(src, &[missing_diag]));
            ("Underbaked".to_string(), false, false)
        } else if !all_certs_accepted {
            ("Burnt".to_string(), false, false)
        } else {
            let capped = cap_wasm_verdict(OvenVerdict::Baked, has_claims);
            (format!("{capped:?}"), false, true)
        }
    } else {
        let capped = cap_wasm_verdict(OvenVerdict::Baked, has_claims);
        (format!("{capped:?}"), false, true)
    };

    to_json(&BakeCertifyRustResponse {
        ok,
        verdict,
        provenance: wasm_provenance(),
        certified_rust,
        level: level_str,
        blake3_digest,
        proof_pure_digest,
        certificates,
        cert_results,
        diagnostics: all_diags,
        error: None,
    })
}
