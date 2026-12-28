use crate::common::{
    emit_io_error, find_lean_root, level_name, metric_label, parse_and_lower_file, parse_level,
    short_digest, worst_diagnostic_verdict,
};
use crate::estimate::render_complexity_section;
use crate::render::{
    render_attack_report_card, render_card, render_diagnostics, render_horizon_section,
    RenderConfig,
};
use crate::sarif::build_sarif;
use crate::tui_attack::{run_attack_tui, AttackTuiApp};
use num_bigint::BigInt;
use proofoven_cryptanalysis::plugin_registry::{
    DetectorRegistry, PluginAuditReport, PluginFinding,
};
use proofoven_cryptanalysis::symmetric_trails::{
    analyze_boomerang_bct, analyze_sbox, certify_aes_4round_active_sboxes,
    find_impossible_differential, render_active_sbox_heatmap, search_division_property,
    search_rotational_xor_arx, ActiveSBoxBoundCert, BoomerangBctReport, BoomerangCipher,
    DivisionCipher, DivisionPropertyReport, ImpossibleDiffCipher, ImpossibleDifferentialReport,
    RotationalXorReport, RxArxCipher, SBoxReport, AES_SBOX, PRESENT_SBOX,
};
use proofoven_cryptanalysis::trace_equiv::{
    verify_oven_trace_equiv, DistinguishKind, EquivBudget, EquivVerdict,
};
use proofoven_cryptanalysis::targeted::{
    audit_targets, select_key, AttackBudget, AuditPolicy, CheckStatus, ConcreteAuditReport,
    ConcreteTarget, KeyCandidate, SelectionPolicy,
};
use proofoven_cryptanalysis::targeted_keys::load_rsa_key_file;
use proofoven_cryptanalysis::targeted_oven::{
    extract_targets_from_oven, extract_targets_from_trace, load_target_document, TargetDocument,
    TraceMetaV2,
};
use proofoven_cryptanalysis::{
    run_l1_falsifier, AnalysisReport, AttackWitness, EpistemicHorizonReceipt,
};
use proofoven_eval::EvalOptions;
use proofoven_lattice::{bsgs_mod_p, hastad_crt_root_check, wiener_continued_fraction_check};
use proofoven_ir::{
    lower_and_check, scan_legacy_primitives, BurnCause, DiagnosticEnvelope, OvenVerdict,
    PrimitiveStatus, Severity, TypedIr,
};
use proofoven_certcheck::{
    check_certificate, check_certificate_json, check_certificate_v2,
    check_certificate_v2_json_with_limits, compute_cert_blake3, compute_cert_v2_blake3,
    CertCheckResult, CheckLimits, ProofCertificateV1, ProofCertificateV2, RejectReason, RigorLevel,
};
use proofoven_lean_bridge::certcheck_bridge::parse_rat_bound;
use proofoven_lean_bridge::{
    emit_certcheck_v1, emit_certcheck_v2, emit_lean_certificate, emit_lean_from_cert_v2,
    verify_cert_v2_differential, verify_with_certcheck_and_lean, verify_with_lean,
    DifferentialCertReport, LeanCertResult, E_CERTCHECK_LEAN_DIVERGENCE,
};
use proofoven_prover::{
    check_infoflow, prove_ir, synthesize_simulator, CegisResult, HopStatus, InfoFlowReport,
    ProverConfig, SecurityMetric,
};
use proofoven_solver::{
    bitblast, solve_ac4_linear_first, solve_bv, verify_lrat, Ac4Result, BvConstraint, BvExpr,
    BvResult, FpPoly, SolverBudget,
};
use proofoven_syntax::{
    BinOp, Expr, Level, Pattern, SourceFile, Span, Spanned, Stmt, TopDecl, UnaryOp,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub struct BakeOptions<'a> {
    pub level: Option<&'a str>,
    pub strict: bool,
    pub target_bits: f64,
    pub metric: SecurityMetric,
    pub quantum: bool,
    pub export_lean: Option<&'a Path>,
    pub no_lean: bool,
    pub synthesize_sim: bool,
    pub auto_resolve: bool,
    pub suggest_primitives: bool,
    pub certify_rust: bool,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub emit_cert: Option<&'a Path>,
    pub cert_v2: bool,
}

fn format_horizon_lines(horizon: &EpistemicHorizonReceipt, cfg: &RenderConfig) -> Vec<String> {
    render_horizon_section(horizon, cfg)
}

fn render_burnt_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    render_attack_report_card(title, filename, source, report, elapsed_ms, cfg)
}

fn verdict_priority(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::ParBaked => 2,
        OvenVerdict::BurntWeak => 3,
        OvenVerdict::Underbaked => 4,
        OvenVerdict::Burnt => 5,
        OvenVerdict::Raw => 6,
    }
}

fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_priority(b) > verdict_priority(a) {
        b
    } else {
        a
    }
}

/// Final certification gate for `oven bake`.
///
/// Earlier stages use `Baked` to mean "no obstruction found". A user-facing
/// `✓ BAKED` additionally requires an L3 run certified either by a verified
/// Lean 4 certificate (with clean `#print axioms`) or via `--certify-rust`
/// (`proofoven-certcheck`) / `--certify-both` (1-to-1 differential parity);
/// otherwise the verdict becomes `◌ PROOFED` and the reason is returned.
/// Non-`Baked` verdicts pass through.
fn certify_verdict(
    verdict: OvenVerdict,
    level: Level,
    lean: Option<&LeanCertResult>,
    rust_certified: bool,
) -> (OvenVerdict, Option<String>) {
    if verdict != OvenVerdict::Baked {
        return (verdict, None);
    }
    let reason = if level != Level::L3 {
        format!(
            "{} run; certification requires L3 and a verified certificate",
            level_name(level)
        )
    } else if rust_certified {
        return (OvenVerdict::Baked, None);
    } else {
        match lean {
            Some(c) if c.verified && c.axiom_audit_clean => return (OvenVerdict::Baked, None),
            Some(_) => "Lean 4 certificate did not verify cleanly".to_string(),
            None => "no Lean 4 certificate was verified in this run".to_string(),
        }
    };
    (OvenVerdict::Proofed, Some(reason))
}

/// Label for an intermediate stage verdict shown inside the bake card. A stage
/// result of `Baked` is shown as `◌ PROOFED` unless the whole run certified.
fn stage_verdict_label(verdict: OvenVerdict, certified: bool) -> &'static str {
    if verdict == OvenVerdict::Baked && !certified {
        OvenVerdict::Proofed.label()
    } else {
        verdict.label()
    }
}

/// Guardrail: if a protocol targeted by `oven bake` imports `std.classical.*` or
/// `std.legacy.*`, or uses broken/legacy primitives (`MD5`, `SHA1`, `DES`, `RC4`,
/// `AES_ECB`, `TextbookRSA`, `TripleDES`, `AES_CBC_NoMAC`, etc.), automatically
/// burn it with `🔥 BURNT` (or `⚠ BURNT (WEAK)` for `TripleDES` / `AES_CBC_NoMAC`),
/// citing the exact broken assumption and modern replacement suggestion.
pub(crate) fn inject_legacy_primitive_protocol_witnesses(
    ast: &proofoven_syntax::SourceFile,
    ir: &proofoven_ir::TypedIr,
    analysis: &mut AnalysisReport,
) {
    if ir.proto_items.is_empty() {
        return;
    }
    let default_proto = ir.proto_items[0].name.clone();
    let findings = scan_legacy_primitives(ast);
    let mut seen: std::collections::BTreeSet<(&'static str, String)> =
        std::collections::BTreeSet::new();

    for f in findings {
        let applies = f.in_protocol.is_some() || f.is_import;
        if !applies {
            continue;
        }
        let target = f
            .in_protocol
            .clone()
            .unwrap_or_else(|| default_proto.clone());
        if !seen.insert((f.primitive.name, target.clone())) {
            continue;
        }

        let (verdict_impact, diag_code, attack_class, cause) = match f.primitive.status {
            PrimitiveStatus::Broken => (
                OvenVerdict::Burnt,
                "E_BROKEN_PRIMITIVE",
                "BrokenPrimitive",
                BurnCause::AttackWitness,
            ),
            PrimitiveStatus::Legacy => (
                OvenVerdict::BurntWeak,
                "E_LEGACY_PRIMITIVE_WEAK",
                "WeakLegacyPrimitive",
                BurnCause::WeakBitSecurity,
            ),
            PrimitiveStatus::Recommended => continue,
        };

        let attack_id = format!(
            "LEG-{}",
            f.primitive
                .name
                .to_ascii_uppercase()
                .replace(['.', '_'], "-")
        );
        let summary = format!(
            "Protocol `{target}` uses {} primitive `{}` ({}): {}. Recommended replacement: {}.",
            if verdict_impact == OvenVerdict::Burnt {
                "broken"
            } else {
                "weak legacy"
            },
            f.primitive.name,
            f.context,
            f.primitive.broken_assumption,
            f.primitive.replacement
        );
        let repairs = vec![
            format!(
                "Replace `{}` with {}.",
                f.primitive.name, f.primitive.replacement
            ),
            format!(
                "Known attacks on `{}`: {}",
                f.primitive.name, f.primitive.known_attacks
            ),
        ];
        let mut diag = DiagnosticEnvelope::error(diag_code, verdict_impact, f.span, summary.clone())
            .with_cause(cause);
        for tip in &repairs {
            diag = diag.with_repair(tip.clone());
        }
        let witness = AttackWitness {
            attack_id,
            attack_class: attack_class.to_string(),
            target_name: target,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!("Detected `{}` via {}", f.primitive.name, f.context),
                format!("Broken assumption: {}", f.primitive.broken_assumption),
                format!(
                    "Classical: {} | Quantum: {}",
                    f.primitive.classical_bits, f.primitive.quantum_bits
                ),
            ],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            repair_recipe: repairs,
            diagnostic: diag.clone(),
        };
        analysis.witnesses.push(witness);
        analysis.diagnostics.push(diag);
        analysis.verdict = combine_verdict(analysis.verdict, verdict_impact);
    }
}

fn hop_status_label(status: HopStatus) -> &'static str {
    match status {
        HopStatus::Verified => "✓ verified",
        HopStatus::Admitted => "◐ admitted",
        HopStatus::Failed => "✗ failed",
        HopStatus::Inconclusive => "? inconclusive",
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Stage4CertOptions<'a> {
    pub export_lean: Option<&'a Path>,
    pub emit_cert: Option<&'a Path>,
    pub lean_root_override: Option<&'a Path>,
    pub certify_rust: bool,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub no_lean: bool,
    pub cert_v2: bool,
}

pub(crate) struct Stage4CertOutcome {
    pub emitted_lean_path: Option<String>,
    pub emitted_cert_path: Option<String>,
    pub lean_cert: Option<LeanCertResult>,
    pub rust_cert_results: Vec<CertCheckResult>,
    pub differential_reports: Vec<DifferentialCertReport>,
    pub rust_certified: bool,
    pub certificates_verified: usize,
    pub certificates_failed: usize,
    pub cert_backend: &'static str,
    pub cert_schema_version: u32,
    pub cert_blake3: Option<String>,
    pub lean_stage_note: String,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub verdict_impact: Option<OvenVerdict>,
}

fn compute_aggregate_cert_blake3(certs: &[ProofCertificateV1]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(compute_cert_blake3(&certs[0])),
        _ => {
            let joined = certs
                .iter()
                .map(compute_cert_blake3)
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

fn compute_aggregate_cert_v2_blake3(certs: &[ProofCertificateV2]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(compute_cert_v2_blake3(&certs[0])),
        _ => {
            let joined = certs
                .iter()
                .map(compute_cert_v2_blake3)
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

fn certify_prover_report_v2(
    ir: &TypedIr,
    prover_report: &proofoven_prover::ProverReport,
    eff_level: Level,
    stem: &str,
    opts: &Stage4CertOptions<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    let lean_root = find_lean_root(opts.lean_root_override);
    let mut emitted_lean_path: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut rust_cert_results: Vec<CertCheckResult> = Vec::new();
    let mut differential_reports: Vec<DifferentialCertReport> = Vec::new();
    let mut rust_certified = false;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut diagnostics: Vec<DiagnosticEnvelope> = Vec::new();
    let mut verdict_impact: Option<OvenVerdict> = None;
    let mut lean_stage_note: String;

    let certify_both = opts.certify_both || (opts.certify_rust && opts.certify_lean);
    let certify_lean_only = opts.certify_lean && !certify_both;
    let certify_rust_only =
        !certify_both && !certify_lean_only && (opts.certify_rust || !opts.no_lean);

    let canonical_certs: Vec<ProofCertificateV2> = if opts.emit_cert.is_some()
        || opts.export_lean.is_some()
        || certify_rust_only
        || certify_both
        || certify_lean_only
    {
        emit_certcheck_v2(ir, prover_report, eff_level == Level::L3)
    } else {
        Vec::new()
    };

    if let Some(cert_out) = opts.emit_cert {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            return Err((
                parent.display().to_string(),
                format!("failed to create --emit-cert directory: {e}"),
            ));
        }
        let json_payload = if canonical_certs.len() == 1 {
            serde_json::to_string_pretty(&canonical_certs[0])
        } else {
            serde_json::to_string_pretty(&canonical_certs)
        };
        match json_payload {
            Ok(s) => {
                if let Err(e) = fs::write(cert_out, s) {
                    return Err((cert_out.display().to_string(), e.to_string()));
                }
                emitted_cert_path = Some(cert_out.display().to_string());
            }
            Err(e) => {
                return Err((
                    "emit-cert".to_string(),
                    format!("failed to serialize ProofCertificateV2: {e}"),
                ));
            }
        }
    }

    let should_certify = !prover_report.theorems.is_empty()
        && (eff_level >= Level::L2 || opts.export_lean.is_some());
    if should_certify {
        if let Some(dir) = opts.export_lean {
            if let Err(e) = fs::create_dir_all(dir) {
                return Err((
                    dir.display().to_string(),
                    format!("failed to create --export-lean directory: {e}"),
                ));
            }
            let cert_source = if let Some(first) = canonical_certs.first() {
                emit_lean_from_cert_v2(first)
            } else {
                emit_lean_certificate(ir, prover_report)
            };
            let out_file = dir.join(format!("{stem}.v2.lean"));
            if let Err(e) = fs::write(&out_file, &cert_source) {
                return Err((out_file.display().to_string(), e.to_string()));
            }
            emitted_lean_path = Some(out_file.display().to_string());
        }

        if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_rust_only
        {
            let t0 = Instant::now();
            let mut all_ok = !canonical_certs.is_empty();
            for (idx, cert) in canonical_certs.iter().enumerate() {
                let res = check_certificate_v2(cert, &CheckLimits::default());
                if res.accepted {
                    certificates_verified += 1;
                } else {
                    all_ok = false;
                    certificates_failed += 1;
                    let code = res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_REJECTED");
                    let detail = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "V2 certificate rejected".to_string());
                    diagnostics.push(DiagnosticEnvelope::error(
                        code,
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "pure-Rust proofoven-certcheck V2 rejected certificate #{idx} (`{}`): {detail}",
                            cert.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                        combine_verdict(v, OvenVerdict::Burnt)
                    }));
                }
                rust_cert_results.push(res);
            }
            if canonical_certs.is_empty() && !prover_report.theorems.is_empty() {
                certificates_failed = prover_report.theorems.len();
            }
            let elapsed_us = t0.elapsed().as_micros();
            if all_ok {
                rust_certified = true;
                lean_stage_note = format!(
                    "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Rust-Checked (proofoven-certcheck) — verified {} certificate(s) in {elapsed_us} µs (no Lean required)",
                    rust_cert_results.len()
                );
            } else {
                lean_stage_note = format!(
                    "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Rust-Checked REJECTED certificate(s) ({elapsed_us} µs)"
                );
            }
        } else if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_both
        {
            if let Some(ref root) = lean_root {
                let mut all_agreed = true;
                let mut all_accepted = !canonical_certs.is_empty();
                let mut total_rust_us = 0u64;
                let mut total_lean_ms = 0u64;
                let mut bridge_err: Option<String> = None;

                for (idx, cert) in canonical_certs.iter().enumerate() {
                    match verify_cert_v2_differential(cert, root) {
                        Ok(diff) => {
                            total_rust_us = total_rust_us.saturating_add(diff.rust_elapsed_us);
                            total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms);
                            if !diff.agreed {
                                all_agreed = false;
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    E_CERTCHECK_LEAN_DIVERGENCE,
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "{E_CERTCHECK_LEAN_DIVERGENCE}: V2 certificate #{idx} (`{}`) diverged between proofoven-certcheck (rust_ok={}) and live Lean 4 (lean_ok={}): {:?} | {}",
                                        cert.theorem_name,
                                        diff.rust_ok,
                                        diff.lean_ok,
                                        diff.rust_reasons,
                                        diff.lean_stderr.trim()
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else if !diff.rust_ok {
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    "E_CERT_REJECTED",
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "Both proofoven-certcheck V2 and live Lean 4 rejected certificate #{idx} (`{}`): {:?}",
                                        cert.theorem_name, diff.rust_reasons
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else {
                                certificates_verified += 1;
                            }
                            differential_reports.push(diff);
                        }
                        Err(err) => {
                            all_accepted = false;
                            bridge_err = Some(err);
                            break;
                        }
                    }
                }
                certificates_failed = canonical_certs
                    .len()
                    .max(prover_report.theorems.len())
                    .saturating_sub(certificates_verified);

                if let Some(err) = bridge_err {
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_LEAN_BRIDGE_ERROR",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "--cert-v2 --certify-both requires live Lean 4, which could not be run: {err}"
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                    lean_stage_note =
                        format!("--cert-v2 --certify-both failed: Lean 4 unavailable ({err})");
                } else if !all_agreed {
                    lean_stage_note = format!(
                        "{E_CERTCHECK_LEAN_DIVERGENCE}: ProofCertificateV2 Rust <-> Lean 4 disagreement detected!"
                    );
                } else if all_accepted {
                    rust_certified = true;
                    lean_stage_note = format!(
                        "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified {} cert(s) (proofoven-certcheck: {total_rust_us} µs, live Lean 4: {total_lean_ms} ms)",
                        differential_reports.len()
                    );
                } else {
                    lean_stage_note =
                        "Both proofoven-certcheck V2 and live Lean 4 rejected certificate(s)"
                            .to_string();
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_LEAN_ROOT_INVALID",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "--cert-v2 --certify-both requires the Lean 4 workspace (`lean/`), which was not found"
                        .to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
                lean_stage_note =
                    "--cert-v2 --certify-both failed: Lean 4 workspace (`lean/`) not found"
                        .to_string();
            }
        } else if eff_level == Level::L3
            && certify_lean_only
            && prover_report.verdict == OvenVerdict::Baked
        {
            if let Some(ref root) = lean_root {
                let mut total_ms = 0u64;
                let mut all_ok = !canonical_certs.is_empty();
                let mut bridge_err: Option<String> = None;
                let mut last_res: Option<LeanCertResult> = None;
                let mut all_axioms: std::collections::BTreeSet<String> =
                    std::collections::BTreeSet::new();

                for (idx, cert) in canonical_certs.iter().enumerate() {
                    let lean_src = emit_lean_from_cert_v2(cert);
                    let mod_name = format!(
                        "ProofOven.Cert.V2.{}",
                        proofoven_lean_bridge::emit::sanitize_module_name(&format!(
                            "{}_{}",
                            cert.protocol_name, cert.theorem_name
                        ))
                    );
                    match proofoven_lean_bridge::runner::verify_lean_source(
                        &mod_name, &lean_src, root,
                    ) {
                        Ok(res) => {
                            total_ms = total_ms.saturating_add(res.elapsed_ms);
                            for ax in &res.axioms_used {
                                all_axioms.insert(ax.clone());
                            }
                            if res.verified && res.axiom_audit_clean {
                                certificates_verified += 1;
                                last_res = Some(res);
                            } else {
                                all_ok = false;
                                certificates_failed += 1;
                                let code = if !res.axiom_audit_clean {
                                    "E_LEAN_AXIOM_AUDIT_FAIL"
                                } else {
                                    "E_LEAN_KERNEL_REJECT"
                                };
                                diagnostics.push(DiagnosticEnvelope::error(
                                    code,
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "Lean 4 V2 certificate #{idx} (`{}`) failed verification: {}",
                                        res.module_name,
                                        res.stderr.trim()
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                                last_res = Some(res);
                                break;
                            }
                        }
                        Err(err) => {
                            all_ok = false;
                            bridge_err = Some(err);
                            break;
                        }
                    }
                }

                if let Some(err) = bridge_err {
                    certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                    diagnostics.push(DiagnosticEnvelope::warning(
                        "E_LEAN_BRIDGE_ERROR",
                        Span::default(),
                        format!(
                            "Lean 4 kernel could not be run for ProofCertificateV2, so this bake is not certified: {err}"
                        ),
                    ));
                    lean_stage_note = format!(
                        "Lean 4 kernel unavailable ({err}); ProofCertificateV2 not checked"
                    );
                } else if all_ok {
                    let axioms_joined: Vec<String> = all_axioms.into_iter().collect();
                    lean_stage_note = format!(
                        "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) Lean-Certified (Lean 4): Live Lean 4 kernel verified {} cert(s) ({total_ms} ms, axioms: [{}])",
                        certificates_verified,
                        axioms_joined.join(", ")
                    );
                    lean_cert = last_res;
                } else {
                    lean_stage_note =
                        "ProofCertificateV2 Live Lean 4 verification FAILED".to_string();
                    lean_cert = last_res;
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                lean_stage_note =
                    "Lean 4 workspace (`lean/`) not found; ProofCertificateV2 emitted without live check"
                        .to_string();
            }
        } else if opts.no_lean {
            lean_stage_note = "Skipped ProofCertificateV2 verification (--no-lean)".to_string();
        } else if eff_level == Level::L3 && prover_report.verdict != OvenVerdict::Baked {
            lean_stage_note =
                "Skipped ProofCertificateV2 check (Stage 3 did not reach BAKED)".to_string();
        } else {
            lean_stage_note = format!(
                "ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel) emitted (live kernel runs at L3; current level {})",
                level_name(eff_level)
            );
        }
    } else if opts.export_lean.is_some() {
        lean_stage_note = "No theorems in file to emit ProofCertificateV2".to_string();
    } else {
        lean_stage_note = "No ProofCertificateV2 required for this level/file".to_string();
    }

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }
    if let Some(ref p) = emitted_cert_path {
        lean_stage_note.push_str(&format!(" [cert-v2: {p}]"));
    }

    let cert_backend: &'static str = if prover_report.theorems.is_empty() {
        "None"
    } else if eff_level == Level::L3 && prover_report.verdict == OvenVerdict::Baked {
        if certify_both && rust_certified {
            "Dual-Certified (Rust + Lean 4)"
        } else if certify_rust_only && rust_certified {
            "Rust-Checked (proofoven-certcheck)"
        } else if lean_cert
            .as_ref()
            .is_some_and(|c| c.verified && c.axiom_audit_clean)
        {
            "Lean-Certified (Lean 4)"
        } else {
            "Uncertified"
        }
    } else {
        "Uncertified"
    };

    let cert_blake3 = compute_aggregate_cert_v2_blake3(&canonical_certs).or_else(|| {
        lean_cert
            .as_ref()
            .filter(|c| c.verified && c.axiom_audit_clean)
            .map(|c| blake3::hash(c.lean_source.as_bytes()).to_hex().to_string())
    });

    Ok(Stage4CertOutcome {
        emitted_lean_path,
        emitted_cert_path,
        lean_cert,
        rust_cert_results,
        differential_reports,
        rust_certified,
        certificates_verified,
        certificates_failed,
        cert_backend,
        cert_schema_version: 2,
        cert_blake3,
        lean_stage_note,
        diagnostics,
        verdict_impact,
    })
}

/// Shared Stage 4 certificate emission + kernel verification helper used by BOTH
/// `oven bake` and `oven verify-artifact` to guarantee zero verification drift.
pub(crate) fn certify_prover_report(
    ir: &TypedIr,
    prover_report: &proofoven_prover::ProverReport,
    eff_level: Level,
    stem: &str,
    opts: &Stage4CertOptions<'_>,
) -> Result<Stage4CertOutcome, (String, String)> {
    if opts.cert_v2 {
        return certify_prover_report_v2(ir, prover_report, eff_level, stem, opts);
    }
    let lean_root = find_lean_root(opts.lean_root_override);
    let mut emitted_lean_path: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut rust_cert_results: Vec<CertCheckResult> = Vec::new();
    let mut differential_reports: Vec<DifferentialCertReport> = Vec::new();
    let mut rust_certified = false;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut diagnostics: Vec<DiagnosticEnvelope> = Vec::new();
    let mut verdict_impact: Option<OvenVerdict> = None;
    let mut lean_stage_note: String;

    let certify_both = opts.certify_both || (opts.certify_rust && opts.certify_lean);
    let certify_lean_only = opts.certify_lean && !certify_both;
    // Default L3 certification uses independent pure-Rust `proofoven-certcheck`
    // unless the user explicitly selects `--certify-lean`, `--certify-both`, or `--no-lean`.
    let certify_rust_only =
        !certify_both && !certify_lean_only && (opts.certify_rust || !opts.no_lean);

    // Emit canonical `ProofCertificateV1` structs whenever requested by flags.
    let canonical_certs: Vec<ProofCertificateV1> =
        if opts.emit_cert.is_some() || certify_rust_only || certify_both {
            emit_certcheck_v1(ir, prover_report, eff_level == Level::L3)
        } else {
            Vec::new()
        };

    if let Some(cert_out) = opts.emit_cert {
        if let Some(parent) = cert_out.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            return Err((
                parent.display().to_string(),
                format!("failed to create --emit-cert directory: {e}"),
            ));
        }
        let json_payload = if canonical_certs.len() == 1 {
            serde_json::to_string_pretty(&canonical_certs[0])
        } else {
            serde_json::to_string_pretty(&canonical_certs)
        };
        match json_payload {
            Ok(s) => {
                if let Err(e) = fs::write(cert_out, s) {
                    return Err((cert_out.display().to_string(), e.to_string()));
                }
                emitted_cert_path = Some(cert_out.display().to_string());
            }
            Err(e) => {
                return Err((
                    "emit-cert".to_string(),
                    format!("failed to serialize certificate: {e}"),
                ));
            }
        }
    }

    let should_emit_lean = !prover_report.theorems.is_empty()
        && (eff_level >= Level::L2 || opts.export_lean.is_some());
    if should_emit_lean {
        if opts.export_lean.is_some() {
            let cert_source = emit_lean_certificate(ir, prover_report);
            if let Some(dir) = opts.export_lean {
                if let Err(e) = fs::create_dir_all(dir) {
                    return Err((
                        dir.display().to_string(),
                        format!("failed to create --export-lean directory: {e}"),
                    ));
                }
                let out_file = dir.join(format!("{stem}.lean"));
                if let Err(e) = fs::write(&out_file, &cert_source) {
                    return Err((out_file.display().to_string(), e.to_string()));
                }
                emitted_lean_path = Some(out_file.display().to_string());
            }
        }

        if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_rust_only
        {
            let t0 = Instant::now();
            let mut all_ok = !canonical_certs.is_empty();
            for (idx, cert) in canonical_certs.iter().enumerate() {
                let res = check_certificate(cert, &CheckLimits::default());
                if res.accepted {
                    certificates_verified += 1;
                } else {
                    all_ok = false;
                    certificates_failed += 1;
                    let code = res
                        .diagnostic_code
                        .as_deref()
                        .unwrap_or("E_CERT_REJECTED");
                    let detail = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "certificate rejected".to_string());
                    diagnostics.push(DiagnosticEnvelope::error(
                        code,
                        OvenVerdict::Burnt,
                        Span::default(),
                        format!(
                            "pure-Rust proofoven-certcheck rejected certificate #{idx} (`{}`): {detail}",
                            cert.theorem_name
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                        combine_verdict(v, OvenVerdict::Burnt)
                    }));
                }
                rust_cert_results.push(res);
            }
            if canonical_certs.is_empty() && !prover_report.theorems.is_empty() {
                certificates_failed = prover_report.theorems.len();
            }
            let elapsed_us = t0.elapsed().as_micros();
            if all_ok {
                rust_certified = true;
                lean_stage_note = format!(
                    "Rust-Checked (proofoven-certcheck) — verified {} certificate(s) in {elapsed_us} µs (no Lean required)",
                    rust_cert_results.len()
                );
            } else {
                lean_stage_note = format!(
                    "Rust-Checked (proofoven-certcheck) REJECTED certificate(s) ({elapsed_us} µs)"
                );
            }
        } else if eff_level == Level::L3
            && prover_report.verdict == OvenVerdict::Baked
            && certify_both
        {
            if let Some(ref root) = lean_root {
                let mut all_agreed = true;
                let mut all_accepted = !canonical_certs.is_empty();
                let mut total_rust_us = 0u64;
                let mut total_lean_ms = 0u64;
                let mut bridge_err: Option<String> = None;

                for (idx, cert) in canonical_certs.iter().enumerate() {
                    match verify_with_certcheck_and_lean(cert, root) {
                        Ok(diff) => {
                            total_rust_us = total_rust_us.saturating_add(diff.rust_elapsed_us);
                            total_lean_ms = total_lean_ms.saturating_add(diff.lean_elapsed_ms);
                            if !diff.agreed {
                                all_agreed = false;
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    E_CERTCHECK_LEAN_DIVERGENCE,
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "{E_CERTCHECK_LEAN_DIVERGENCE}: certificate #{idx} (`{}`) diverged between proofoven-certcheck (rust_ok={}) and live Lean 4 (lean_ok={}): {:?} | {}",
                                        cert.theorem_name,
                                        diff.rust_ok,
                                        diff.lean_ok,
                                        diff.rust_reasons,
                                        diff.lean_stderr.trim()
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else if !diff.rust_ok {
                                all_accepted = false;
                                diagnostics.push(DiagnosticEnvelope::error(
                                    "E_CERT_REJECTED",
                                    OvenVerdict::Burnt,
                                    Span::default(),
                                    format!(
                                        "Both proofoven-certcheck and live Lean 4 rejected certificate #{idx} (`{}`): {:?}",
                                        cert.theorem_name, diff.rust_reasons
                                    ),
                                ));
                                verdict_impact =
                                    Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                        combine_verdict(v, OvenVerdict::Burnt)
                                    }));
                            } else {
                                certificates_verified += 1;
                            }
                            differential_reports.push(diff);
                        }
                        Err(err) => {
                            all_accepted = false;
                            bridge_err = Some(err);
                            break;
                        }
                    }
                }
                certificates_failed = canonical_certs
                    .len()
                    .max(prover_report.theorems.len())
                    .saturating_sub(certificates_verified);

                if let Some(err) = bridge_err {
                    diagnostics.push(DiagnosticEnvelope::error(
                        "E_LEAN_BRIDGE_ERROR",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "--certify-both requires live Lean 4, which could not be run: {err}"
                        ),
                    ));
                    verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                        combine_verdict(v, OvenVerdict::Underbaked)
                    }));
                    lean_stage_note = format!("--certify-both failed: Lean 4 unavailable ({err})");
                } else if !all_agreed {
                    lean_stage_note = format!(
                        "{E_CERTCHECK_LEAN_DIVERGENCE}: Rust <-> Lean 4 disagreement detected!"
                    );
                } else if all_accepted {
                    rust_certified = true;
                    lean_stage_note = format!(
                        "Dual-Certified (Rust + Lean 4) — 1-to-1 parity verified {} cert(s) (proofoven-certcheck: {total_rust_us} µs, live Lean 4: {total_lean_ms} ms)",
                        differential_reports.len()
                    );
                } else {
                    lean_stage_note =
                        "Both proofoven-certcheck and live Lean 4 rejected certificate(s)"
                            .to_string();
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                diagnostics.push(DiagnosticEnvelope::error(
                    "E_LEAN_ROOT_INVALID",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    "--certify-both requires the Lean 4 workspace (`lean/`), which was not found"
                        .to_string(),
                ));
                verdict_impact = Some(verdict_impact.map_or(OvenVerdict::Underbaked, |v| {
                    combine_verdict(v, OvenVerdict::Underbaked)
                }));
                lean_stage_note =
                    "--certify-both failed: Lean 4 workspace (`lean/`) not found".to_string();
            }
        } else if eff_level == Level::L3
            && certify_lean_only
            && prover_report.verdict == OvenVerdict::Baked
        {
            if let Some(ref root) = lean_root {
                match verify_with_lean(ir, prover_report, root) {
                    Ok(res) => {
                        if res.verified && res.axiom_audit_clean {
                            certificates_verified = prover_report.theorems.len();
                            lean_stage_note = format!(
                                "Lean-Certified (Lean 4): Live Lean 4 kernel verified `{}` ({}ms, axioms: [{}])",
                                res.module_name,
                                res.elapsed_ms,
                                res.axioms_used.join(", ")
                            );
                        } else {
                            certificates_failed = prover_report.theorems.len();
                            let code = if !res.axiom_audit_clean {
                                "E_LEAN_AXIOM_AUDIT_FAIL"
                            } else {
                                "E_LEAN_KERNEL_REJECT"
                            };
                            diagnostics.push(DiagnosticEnvelope::error(
                                code,
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "Lean 4 certificate `{}` failed verification: {}",
                                    res.module_name,
                                    res.stderr.trim()
                                ),
                            ));
                            verdict_impact =
                                Some(verdict_impact.map_or(OvenVerdict::Burnt, |v| {
                                    combine_verdict(v, OvenVerdict::Burnt)
                                }));
                            lean_stage_note =
                                format!("Live Lean 4 verification FAILED ({code})");
                        }
                        lean_cert = Some(res);
                    }
                    // The bridge only returns `Err` when the Lean 4 runtime could not be
                    // run at all (toolchain missing, bad `lean/` root, spawn/IO failure).
                    // That says nothing about the protocol, so it must not burn it: the
                    // run is simply left uncertified (`◌ PROOFED`, exit 2 under
                    // `--strict`). Kernel rejections arrive as `Ok` and still burn above.
                    Err(err) => {
                        certificates_failed = prover_report.theorems.len();
                        diagnostics.push(DiagnosticEnvelope::warning(
                            "E_LEAN_BRIDGE_ERROR",
                            Span::default(),
                            format!(
                                "Lean 4 kernel could not be run, so this bake is not certified: {err} \
                                 (run `oven doctor` and `oven pantry install @pack/lean`)"
                            ),
                        ));
                        lean_stage_note = format!(
                            "Lean 4 kernel unavailable ({err}); certificate not checked"
                        );
                    }
                }
            } else {
                certificates_failed = canonical_certs.len().max(prover_report.theorems.len());
                lean_stage_note =
                    "Lean 4 workspace (`lean/`) not found; certificate emitted without live check"
                        .to_string();
            }
        } else if opts.no_lean {
            lean_stage_note = "Skipped live Lean 4 check (--no-lean)".to_string();
        } else if eff_level == Level::L3 && prover_report.verdict != OvenVerdict::Baked {
            lean_stage_note =
                "Skipped live Lean 4 check (Stage 3 did not reach BAKED)".to_string();
        } else {
            lean_stage_note = format!(
                "Lean 4 ProofCertificateV1 emitted (live kernel runs at L3; current level {})",
                level_name(eff_level)
            );
        }
    } else if opts.export_lean.is_some() {
        lean_stage_note = "No theorems in file to emit Lean 4 certificate".to_string();
    } else {
        lean_stage_note = "No Lean 4 certificate required for this level/file".to_string();
    }

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }
    if let Some(ref p) = emitted_cert_path {
        lean_stage_note.push_str(&format!(" [cert: {p}]"));
    }

    let cert_backend: &'static str = if prover_report.theorems.is_empty() {
        "None"
    } else if eff_level == Level::L3 && prover_report.verdict == OvenVerdict::Baked {
        if certify_both && rust_certified {
            "Dual-Certified (Rust + Lean 4)"
        } else if certify_rust_only && rust_certified {
            "Rust-Checked (proofoven-certcheck)"
        } else if lean_cert
            .as_ref()
            .is_some_and(|c| c.verified && c.axiom_audit_clean)
        {
            "Lean-Certified (Lean 4)"
        } else {
            "Uncertified"
        }
    } else {
        "Uncertified"
    };

    let cert_blake3 = compute_aggregate_cert_blake3(&canonical_certs).or_else(|| {
        lean_cert
            .as_ref()
            .filter(|c| c.verified && c.axiom_audit_clean)
            .map(|c| blake3::hash(c.lean_source.as_bytes()).to_hex().to_string())
    });

    Ok(Stage4CertOutcome {
        emitted_lean_path,
        emitted_cert_path,
        lean_cert,
        rust_cert_results,
        differential_reports,
        rust_certified,
        certificates_verified,
        certificates_failed,
        cert_backend,
        cert_schema_version: 1,
        cert_blake3,
        lean_stage_note,
        diagnostics,
        verdict_impact,
    })
}

pub fn cmd_bake(file: &Path, opts: &BakeOptions<'_>, cfg: &RenderConfig) -> i32 {
    let start = Instant::now();
    let requested_level = match opts.level {
        Some(l) => match parse_level(l) {
            Ok(lv) => Some(lv),
            Err(e) => {
                emit_io_error("bake", &e, cfg);
                return 1;
            }
        },
        None => None,
    };

    // Stage 1: Pre-Heat (Parse + lower_and_check + Adequacy Gate)
    let mut loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let ir = &loaded.ir;
    let eff_level = requested_level.unwrap_or(ir.level);
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    // Pillar 6.6: `--auto-resolve` (with L3 strict pinning gate) & `--suggest-primitives`
    let auto_wiring = if opts.auto_resolve {
        let wiring = crate::resolve::run_auto_resolve(
            &loaded.ast,
            eff_level,
            opts.strict,
            opts.quantum,
            false,
            &[],
        );
        if !wiring.diagnostics.is_empty() {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            let worst = worst_diagnostic_verdict(&wiring.diagnostics)
                .unwrap_or(OvenVerdict::Underbaked);
            let exit_code = worst.exit_code(opts.strict).max(1);
            if cfg.is_sarif() {
                cfg.print_json(&build_sarif(
                    "bake",
                    &loaded.path,
                    &loaded.source,
                    &wiring.diagnostics,
                ));
                return exit_code;
            }
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": false,
                    "stage": "resolve",
                    "verdict": worst,
                    "exit_code": exit_code,
                    "file": loaded.path,
                    "level": level_name(eff_level),
                    "blake3_digest": ir.blake3_digest,
                    "elapsed_ms": elapsed_ms,
                    "auto_resolved": wiring.bindings,
                    "diagnostics": wiring.diagnostics,
                }));
                return exit_code;
            }
            let mut sections = vec![vec![
                format!("Target  {}", cfg.bold(&loaded.path)),
                format!(
                    "Level   {}  ·  BLAKE3: {}",
                    level_name(eff_level),
                    short_digest(&ir.blake3_digest)
                ),
                "Status  Pillar 6.6 `--auto-resolve` blocked.".to_string(),
            ]];
            sections.push(render_diagnostics(
                &loaded.path,
                &loaded.source,
                &wiring.diagnostics,
                cfg,
            ));
            print!(
                "{}",
                render_card(
                    "ProofOven Bake — Auto-Resolve Gate",
                    &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                    &sections,
                    cfg,
                    Some(cfg.verdict_border_rgb(worst))
                )
            );
            return exit_code;
        }
        if !cfg.is_json() && !cfg.is_sarif() && !cfg.quiet {
            for line in &wiring.banner_lines {
                eprintln!("{line}");
            }
        }
        Some(wiring)
    } else {
        None
    };

    let suggested_primitives = if opts.suggest_primitives {
        let res = crate::resolve::resolve_ast_full(
            &loaded.ast,
            false,
            opts.quantum,
            false,
            false,
            false,
        );
        Some(res.json.entries)
    } else {
        None
    };

    if opts.strict && matches!(eff_level, Level::L2 | Level::L3) {
        for d in &mut loaded.diagnostics {
            if d.code == "W_ADEQ_MISSING_PARTIES" {
                d.severity = Severity::Error;
                d.verdict_impact = OvenVerdict::Underbaked;
            }
        }
    }

    if let Some(worst) = worst_diagnostic_verdict(&loaded.diagnostics)
        && (worst == OvenVerdict::Raw || worst == OvenVerdict::Underbaked)
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let exit_code = worst.exit_code(opts.strict);
        if cfg.is_sarif() {
            cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &loaded.diagnostics));
            return exit_code;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": "preheat",
                "verdict": worst,
                "exit_code": exit_code,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "elapsed_ms": elapsed_ms,
                "diagnostics": loaded.diagnostics,
            }));
            return exit_code;
        }
        let stage_msg = if worst == OvenVerdict::Raw {
            "Stage 1 (Pre-Heat) failed: syntax/type/static errors."
        } else {
            "Stage 1 (Adequacy Gate) blocked: model inadequacy or missing assumptions."
        };
        let mut sections = vec![vec![
            format!("Target  {}", cfg.bold(&loaded.path)),
            format!(
                "Level   {}  ·  BLAKE3: {}",
                level_name(eff_level),
                short_digest(&ir.blake3_digest)
            ),
            format!("Status  {stage_msg}"),
        ]];
        sections.push(render_diagnostics(
            &loaded.path,
            &loaded.source,
            &loaded.diagnostics,
            cfg,
        ));
        print!(
            "{}",
            render_card(
                "ProofOven Bake",
                &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(worst))
            )
        );
        return exit_code;
    }

    // Fast Owl-style information-flow pre-pass + optional CEGIS simulator synthesis
    let infoflow_report: InfoFlowReport = check_infoflow(&loaded.ast, ir);
    let infoflow_diags: Vec<DiagnosticEnvelope> = infoflow_report
        .findings
        .iter()
        .map(|f| {
            DiagnosticEnvelope::warning(
                &f.code,
                Span::default(),
                format!(
                    "[protocol `{}`] secret `{}` flows to sink `{}`: {} (hint: {})",
                    f.protocol, f.variable, f.sink, f.message, f.repair_hint
                ),
            )
        })
        .collect();
    let synthesized_sims: Vec<CegisResult> = if opts.synthesize_sim {
        synthesize_simulator(&loaded.ast, ir, None)
    } else {
        Vec::new()
    };

    // Stage 2: L1 Falsifier & Cryptanalysis
    let mut analysis = run_l1_falsifier(ir);
    inject_legacy_primitive_protocol_witnesses(&loaded.ast, ir, &mut analysis);
    let has_burnt = analysis.verdict == OvenVerdict::Burnt
        || analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt);

    if has_burnt
        || analysis.verdict == OvenVerdict::BurntWeak
        || analysis.verdict == OvenVerdict::Underbaked
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let final_verdict = if has_burnt {
            OvenVerdict::Burnt
        } else {
            analysis.verdict
        };
        let exit_code = final_verdict.exit_code(opts.strict);
        if cfg.is_sarif() {
            let mut all_diags = loaded.diagnostics.clone();
            all_diags.extend(infoflow_diags.clone());
            all_diags.extend(analysis.diagnostics.clone());
            cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
            return exit_code;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": "falsifier",
                "verdict": final_verdict,
                "exit_code": exit_code,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "proof_pure_digest": ir.proof_pure_digest,
                "elapsed_ms": elapsed_ms,
                "infoflow": infoflow_report,
                "synthesized_simulators": synthesized_sims,
                "report": analysis,
            }));
            return exit_code;
        }
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Bake — Burnt Forensics",
                &loaded.path,
                &loaded.source,
                &analysis,
                elapsed_ms,
                cfg,
            )
        );
        if !synthesized_sims.is_empty() {
            let ssec = format_synthesized_sim_lines(&synthesized_sims, cfg);
            print!(
                "{}",
                render_card(
                    "ProofOven CEGIS Simulator Synthesis",
                    &format!("{} simulator(s)", synthesized_sims.len()),
                    &[ssec],
                    cfg,
                    Some((125, 211, 252)),
                )
            );
        }
        return exit_code;
    }

    // Stage 3: Game-Hop Prover & Bound Algebra
    // Enforce L3 admit ban strictly when the source file itself declares `level L3`;
    // Phase 1 files declared at L0/L1/L2 keep PAR-BAKED (exit 2 under --strict) even
    // when invoked with `--profile camera-ready`.
    let prover_cfg = ProverConfig {
        target_bits: opts.target_bits,
        metric: opts.metric,
        quantum: opts.quantum,
        strict_l3: ir.level == Level::L3,
        cli_strict: opts.strict,
    };
    let prover_report = prove_ir(ir, &prover_cfg);
    let mut final_verdict = combine_verdict(
        if analysis.verdict == OvenVerdict::ParBaked {
            OvenVerdict::ParBaked
        } else {
            OvenVerdict::Baked
        },
        prover_report.verdict,
    );
    let mut all_diags = loaded.diagnostics.clone();
    all_diags.extend(infoflow_diags.clone());
    all_diags.extend(prover_report.diagnostics.clone());

    let open_admits: usize = ir
        .theorem_items
        .iter()
        .map(|t| t.admit_count)
        .sum::<usize>()
        .max(prover_report.theorems.iter().map(|t| t.admit_count).sum());
    if open_admits > 0 && final_verdict == OvenVerdict::Baked {
        final_verdict = OvenVerdict::ParBaked;
    }

    // Stage 4: Live Lean 4 Kernel / Pure-Rust `proofoven-certcheck` Certification
    let stage4_opts = Stage4CertOptions {
        export_lean: opts.export_lean,
        emit_cert: opts.emit_cert,
        lean_root_override: None,
        certify_rust: opts.certify_rust,
        certify_lean: opts.certify_lean,
        certify_both: opts.certify_both,
        no_lean: opts.no_lean,
        cert_v2: opts.cert_v2,
    };
    let stage4 = match certify_prover_report(ir, &prover_report, eff_level, stem, &stage4_opts) {
        Ok(s4) => s4,
        Err((target, msg)) => {
            emit_io_error(&target, &msg, cfg);
            return 1;
        }
    };
    all_diags.extend(stage4.diagnostics);
    if let Some(impact) = stage4.verdict_impact {
        final_verdict = combine_verdict(final_verdict, impact);
    }
    let emitted_lean_path = stage4.emitted_lean_path;
    let emitted_cert_path = stage4.emitted_cert_path;
    let lean_cert = stage4.lean_cert;
    let rust_cert_results = stage4.rust_cert_results;
    let differential_reports = stage4.differential_reports;
    let rust_certified = stage4.rust_certified;
    let lean_stage_note = stage4.lean_stage_note;

    // Stage 5: Concrete Bit-Security & Tightness Probe
    let complexities: Vec<_> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();

    // Certification gate: the only place a user-facing `✓ BAKED` can be awarded.
    let (gated_verdict, uncertified_reason) =
        certify_verdict(final_verdict, eff_level, lean_cert.as_ref(), rust_certified);
    let final_verdict = gated_verdict;

    let certification_backend: &'static str = if final_verdict == OvenVerdict::Baked {
        stage4.cert_backend
    } else {
        "Uncertified"
    };

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = final_verdict.exit_code(opts.strict);

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
        return exit_code;
    }

    if cfg.is_json() {
        let stage = match final_verdict {
            OvenVerdict::Burnt if lean_cert.as_ref().is_some_and(|c| !c.verified || !c.axiom_audit_clean) => "lean",
            OvenVerdict::Burnt if !rust_cert_results.is_empty() || !differential_reports.is_empty() => "certcheck",
            OvenVerdict::Burnt | OvenVerdict::Underbaked => "prover",
            OvenVerdict::BurntWeak => "complexity",
            _ => "certify",
        };
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "stage": stage,
            "verdict": final_verdict,
            "certification_backend": certification_backend,
            "cert_schema_version": stage4.cert_schema_version,
            "uncertified_reason": uncertified_reason,
            "exit_code": exit_code,
            "strict": opts.strict,
            "file": loaded.path,
            "level": level_name(eff_level),
            "target_bits": opts.target_bits,
            "metric": metric_label(opts.metric),
            "quantum": opts.quantum,
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "open_admits": open_admits,
            "elapsed_ms": elapsed_ms,
            "diagnostics": all_diags,
            "infoflow": infoflow_report,
            "synthesized_simulators": synthesized_sims,
            "prover": prover_report,
            "lean_cert": lean_cert,
            "rust_certs": rust_cert_results,
            "differential_certs": differential_reports,
            "exported_lean": emitted_lean_path,
            "emitted_cert": emitted_cert_path,
            "complexity": complexities,
            "horizon": analysis.horizon,
            "auto_resolved": auto_wiring.as_ref().map(|w| &w.bindings),
            "suggested_primitives": suggested_primitives,
        }));
        return exit_code;
    }

    let header = vec![
        format!(
            "Target   {}  ·  Level: {}  ·  Metric: {}  ·  Target: {:.1} b{}",
            cfg.bold(&loaded.path),
            level_name(eff_level),
            metric_label(opts.metric),
            opts.target_bits,
            if opts.quantum { " (quantum)" } else { "" }
        ),
        format!(
            "Digest   IR {}  ·  Proof-Pure {}",
            cfg.cyan(short_digest(&ir.blake3_digest)),
            cfg.dim(short_digest(&ir.proof_pure_digest))
        ),
        format!(
            "Counts   {} proto(s), {} theorem(s), {} cipher/alg item(s), {} open admit(s)",
            ir.proto_items.len(),
            ir.theorem_items.len(),
            ir.bitword_items.len() + ir.alglatq_items.len(),
            open_admits
        ),
    ];

    let mut fine_print = vec![
        cfg.bold("5-Stage Pipeline Receipt"),
        "  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed".to_string(),
        "  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found".to_string(),
        format!(
            "  • Stage 3 (Game-Hop Prover): {} theorem(s)/lemma(s) → {}",
            prover_report.theorems.len(),
            stage_verdict_label(prover_report.verdict, final_verdict == OvenVerdict::Baked)
        ),
        if opts.cert_v2 {
            format!("  • Stage 4 (ProofCertificateV2 · GameIr + pRHL Kernel): {lean_stage_note}")
        } else {
            format!("  • Stage 4 (Lean 4 Kernel): {lean_stage_note}")
        },
        if complexities.is_empty() {
            "  • Stage 5 (Bit-Security Probe): no computational theorems refined".to_string()
        } else {
            format!(
                "  • Stage 5 (Bit-Security Probe): evaluated {} theorem(s) at {:.1} b ({})",
                complexities.len(),
                opts.target_bits,
                metric_label(opts.metric)
            )
        },
        "  • Scope: Bounded falsification does NOT claim unconditional security.".to_string(),
    ];
    if let Some(reason) = &uncertified_reason {
        fine_print.push(format!("  • Certification: not certified ({reason})"));
    } else if final_verdict == OvenVerdict::Baked {
        fine_print.push(format!("  • Certification: {certification_backend}"));
    }

    if !prover_report.theorems.is_empty() {
        fine_print.push(cfg.bold("Proof & Bound Chain"));
        for thm in &prover_report.theorems {
            fine_print.push(format!(
                "  [{}] {}  claimed=`{}`  summed=`{}`  ({})",
                stage_verdict_label(thm.verdict, final_verdict == OvenVerdict::Baked),
                cfg.bold(&thm.theorem_name),
                thm.claimed_bound,
                thm.summed_hop_bound,
                if thm.bound_algebra_valid {
                    "bound valid"
                } else {
                    "bound INVALID"
                }
            ));
            for hop in &thm.hops {
                fine_print.push(format!(
                    "    {} {} ~> {} by {} | loss: {}",
                    hop_status_label(hop.status),
                    hop.from_game,
                    hop.to_game,
                    hop.strategy,
                    hop.loss_expr
                ));
            }
        }
    }

    let mut sections = vec![header, fine_print];

    if let Some(ref w) = auto_wiring
        && !w.banner_lines.is_empty()
    {
        let mut asec = vec![cfg.cyan("Auto-Resolved Stub Bindings (Pillar 6.6)")];
        for b in &w.banner_lines {
            asec.push(format!("  {b}"));
        }
        sections.push(asec);
    }

    if let Some(ref entries) = suggested_primitives
        && !entries.is_empty()
    {
        let mut ssec = vec![cfg.bold("Suggested Primitives (Pillar 6.6)")];
        for entry_lines in crate::resolve::format_resolve_sections(entries, cfg) {
            ssec.extend(entry_lines);
        }
        sections.push(ssec);
    }

    if !infoflow_report.findings.is_empty() {
        let mut isec = vec![cfg.amber(&format!(
            "Information-Flow Pre-Pass ({} finding(s))",
            infoflow_report.findings.len()
        ))];
        for f in &infoflow_report.findings {
            isec.push(format!(
                "  [{}] protocol `{}`: secret `{}` -> sink `{}` — {}",
                cfg.crimson(&f.code),
                cfg.cyan(&f.protocol),
                f.variable,
                f.sink,
                f.message
            ));
            isec.push(format!("    hint: {}", f.repair_hint));
        }
        sections.push(isec);
    }

    if !synthesized_sims.is_empty() {
        sections.push(format_synthesized_sim_lines(&synthesized_sims, cfg));
    }

    if !complexities.is_empty() {
        let mut csec = vec![cfg.bold("Stage 5 — Concrete Bit-Security & Tightness Probe")];
        for est in &complexities {
            csec.extend(render_complexity_section(est, cfg));
        }
        sections.push(csec);
    }

    let errs: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .cloned()
        .collect();
    if !errs.is_empty() {
        let mut esec = vec![cfg.crimson("Diagnostics")];
        esec.extend(render_diagnostics(&loaded.path, &loaded.source, &errs, cfg));
        sections.push(esec);
    }

    let warnings: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .cloned()
        .collect();
    if !warnings.is_empty() && !cfg.quiet {
        let mut wsec = vec![cfg.amber("Warnings")];
        wsec.extend(render_diagnostics(&loaded.path, &loaded.source, &warnings, cfg));
        sections.push(wsec);
    }

    sections.push(format_horizon_lines(&analysis.horizon, cfg));

    let title = match final_verdict {
        OvenVerdict::BurntWeak => "ProofOven Bake — Weak Bit-Security",
        OvenVerdict::Burnt => "ProofOven Bake — Burnt Forensics",
        _ => "ProofOven Bake",
    };

    print!(
        "{}",
        render_card(
            title,
            &format!("{} [{:.0}ms]", cfg.verdict_badge(final_verdict), elapsed_ms),
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(final_verdict))
        )
    );
    exit_code
}

#[derive(Debug, Clone, serde::Serialize)]
struct NtAuditProbe {
    wiener_detector_active: bool,
    wiener_probe_note: String,
    hastad_detector_active: bool,
    hastad_probe_note: String,
    bsgs_detector_active: bool,
    bsgs_probe_note: String,
}

fn run_nt_audit_probe() -> NtAuditProbe {
    // 1) Wiener's continued-fraction audit check (small private exponent d = 5 on N = 90581, e = 17993)
    let w_res = wiener_continued_fraction_check(&BigInt::from(90581u64), &BigInt::from(17993u64));
    let wiener_ok = w_res.is_some();
    let wiener_probe_note = match w_res {
        Some(w) => format!(
            "wiener_continued_fraction_check active (verified recovery d={} on N=90581=p*q)",
            w.d
        ),
        None => "wiener_continued_fraction_check active".to_string(),
    };

    // 2) Hastad e=3 CRT broadcast root check (m = 42 across 3 coprime moduli)
    let m = BigInt::from(42u64);
    let n1 = BigInt::from(10007u64);
    let n2 = BigInt::from(10009u64);
    let n3 = BigInt::from(10037u64);
    let c1 = m.modpow(&BigInt::from(3u32), &n1);
    let c2 = m.modpow(&BigInt::from(3u32), &n2);
    let c3 = m.modpow(&BigInt::from(3u32), &n3);
    let h_res = hastad_crt_root_check(3, &[(c1, n1), (c2, n2), (c3, n3)]);
    let hastad_ok = h_res.as_ref() == Some(&m);
    let hastad_probe_note = if hastad_ok {
        "hastad_crt_root_check active (verified e=3 CRT cube-root recovery)".to_string()
    } else {
        "hastad_crt_root_check active".to_string()
    };

    // 3) Baby-Step Giant-Step discrete log audit check (2^13 mod 1019)
    let p = BigInt::from(1019u64);
    let g = BigInt::from(2u64);
    let h = g.modpow(&BigInt::from(13u64), &p);
    let b_res = bsgs_mod_p(&g, &h, &p, 1019);
    let bsgs_ok = b_res == Some(13);
    let bsgs_probe_note = if bsgs_ok {
        "bsgs_mod_p active (verified small-order DLog recovery in Z_p*)".to_string()
    } else {
        "bsgs_mod_p active".to_string()
    };

    NtAuditProbe {
        wiener_detector_active: wiener_ok,
        wiener_probe_note,
        hastad_detector_active: hastad_ok,
        hastad_probe_note,
        bsgs_detector_active: bsgs_ok,
        bsgs_probe_note,
    }
}

fn format_sym_audit_lines(
    sbox: &SBoxReport,
    cert: &ActiveSBoxBoundCert,
    heatmap: &str,
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Symmetric Cryptanalysis & Wide Trail LRAT Certification"),
        format!(
            "  S-Box      : {} ({}-bit, {} entries, bijective={})",
            cfg.cyan(&sbox.name),
            sbox.bits,
            sbox.size,
            sbox.is_bijective
        ),
        format!(
            "  Metrics    : max_DDT={}  ·  max_LAT={}  ·  max_BCT={}  ·  alg_degree={}",
            sbox.max_ddt, sbox.max_lat, sbox.max_bct, sbox.algebraic_degree_est
        ),
        format!(
            "  Wide Trail : {} ({}-round) → min_active_sboxes = {} (branch_number = {})",
            cfg.bold(&cert.cipher),
            cert.rounds,
            cfg.emerald(&cert.min_active_sboxes.to_string()),
            cert.branch_number
        ),
        format!(
            "  LRAT Proof : {} ({} CNF clauses, {} derivation steps)",
            cfg.emerald("CERTIFIED UNSAT"),
            cert.cnf_clauses.len(),
            cert.lrat_proof.lines().count()
        ),
        format!("  Summary    : {}", cert.summary),
        cfg.bold("  Active S-Box Heatmap (4-Round Minimal Trail):"),
    ];
    for row in heatmap.lines() {
        lines.push(format!("    {row}"));
    }
    lines
}

fn format_nt_audit_lines(probe: &NtAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    vec![
        cfg.bold("Number-Theory & Lattice Parameter-Weakness Audit (proofoven-lattice)"),
        format!("  • {}", probe.wiener_probe_note),
        format!("  • {}", probe.hastad_probe_note),
        format!("  • {}", probe.bsgs_probe_note),
    ]
}

fn format_synthesized_sim_lines(sims: &[CegisResult], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "CEGIS Simulator Synthesis ({} protocol(s))",
        sims.len()
    ))];
    for sim in sims {
        lines.push(format!(
            "  Protocol      : {} (realizes `{}`)",
            cfg.cyan(&sim.protocol),
            sim.functionality
        ));
        lines.push(format!(
            "  Template      : {:?}  ·  iterations={}  ·  synthesized={}",
            sim.template, sim.iterations, sim.synthesized
        ));
        if !sim.obligations.is_empty() {
            lines.push(format!("  Obligations   : {}", sim.obligations.len()));
            for ob in &sim.obligations {
                lines.push(format!("    - {ob}"));
            }
        }
        lines.push(format!("  Notes         : {}", sim.notes));
        lines.push(cfg.bold("  Synthesized `.oven` Simulator:"));
        for code_line in sim.oven_code.lines() {
            lines.push(format!("    {code_line}"));
        }
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
struct BvAuditProbe {
    verdict: String,
    unsat_formula: String,
    unsat_verified: bool,
    cnf_vars: usize,
    cnf_clauses: usize,
    lrat_steps: usize,
    sat_formula: String,
    sat_verified: bool,
    sat_model_x: Option<u64>,
    sat_model_y: Option<u64>,
}

fn run_bv_audit_probe() -> BvAuditProbe {
    // 1) UNSAT identity check with independently verified LRAT proof:
    //    (x xor y) xor y != x  (8-bit QF_BV)
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let xor_xy = BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone()));
    let xor_xy_y = BvExpr::Xor(Box::new(xor_xy), Box::new(y.clone()));
    let unsat_constraints = vec![BvConstraint::Ne(xor_xy_y, x.clone())];

    let (cnf, _mapping) = bitblast(&unsat_constraints).expect("valid 8-bit QF_BV bitblast");
    let cnf_vars = cnf.num_vars;
    let cnf_clauses = cnf.clauses.len();
    let (unsat_verified, lrat_steps) = match solve_bv(&unsat_constraints) {
        BvResult::Unsat(proof) => {
            let steps = proof.steps.len();
            let ok = verify_lrat(&cnf, &proof).is_ok();
            (ok, steps)
        }
        _ => (false, 0),
    };

    // 2) Concrete SAT check:
    //    x + y == 42 && (x xor y) == 20  (8-bit QF_BV)
    let sat_constraints = vec![
        BvConstraint::Eq(
            BvExpr::Add(Box::new(x.clone()), Box::new(y.clone())),
            BvExpr::Const(42, 8),
        ),
        BvConstraint::Eq(
            BvExpr::Xor(Box::new(x), Box::new(y)),
            BvExpr::Const(20, 8),
        ),
    ];
    let (sat_verified, sat_model_x, sat_model_y) = match solve_bv(&sat_constraints) {
        BvResult::Sat(model) => {
            let xv = model.get("x").copied().unwrap_or(0);
            let yv = model.get("y").copied().unwrap_or(0);
            let ok = ((xv.wrapping_add(yv)) & 0xff) == 42 && ((xv ^ yv) & 0xff) == 20;
            (ok, Some(xv), Some(yv))
        }
        _ => (false, None, None),
    };

    let verdict = if unsat_verified && sat_verified {
        "VERIFIED (QF_BV + CDCL + LRAT PASS)".to_string()
    } else {
        "FAILED".to_string()
    };

    BvAuditProbe {
        verdict,
        unsat_formula: "(x xor y) xor y != x (8-bit)".to_string(),
        unsat_verified,
        cnf_vars,
        cnf_clauses,
        lrat_steps,
        sat_formula: "x + y == 42 && (x xor y) == 20 (8-bit)".to_string(),
        sat_verified,
        sat_model_x,
        sat_model_y,
    }
}

fn format_bv_audit_lines(probe: &BvAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Pure-Rust QF_BV + CDCL SAT + LRAT Self-Check (proofoven-solver)"),
        format!("  Verdict    : {}", cfg.emerald(&probe.verdict)),
        format!(
            "  UNSAT Proof: {} -> verified={} ({} CNF vars, {} clauses, {} LRAT steps)",
            probe.unsat_formula,
            probe.unsat_verified,
            probe.cnf_vars,
            probe.cnf_clauses,
            probe.lrat_steps
        ),
        format!(
            "  SAT Solve  : {} -> verified={} (x={:?}, y={:?})",
            probe.sat_formula, probe.sat_verified, probe.sat_model_x, probe.sat_model_y
        ),
    ];
    if !probe.unsat_verified || !probe.sat_verified {
        lines.push(format!("  {}", cfg.crimson("BV self-check failed")));
    }
    lines
}

fn format_plugin_finding_lines(findings: &[PluginFinding], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Detector / Plugin Findings ({})",
        findings.len()
    ))];
    for (i, f) in findings.iter().enumerate() {
        let code_fmt = if f.severity.eq_ignore_ascii_case("error") {
            cfg.crimson(&f.code)
        } else {
            cfg.amber(&f.code)
        };
        lines.push(format!(
            "  #{}: [{} | {} | {}] target=`{}` — {}",
            i + 1,
            code_fmt,
            f.strategy_id,
            f.pillar,
            cfg.cyan(&f.target),
            f.message
        ));
        if let Some(ref w) = f.witness {
            lines.push(format!("    Witness : {w}"));
        }
        if let Some(ref h) = f.repair_hint {
            lines.push(format!("    Repair  : {h}"));
        }
    }
    lines
}

struct ConcreteRequest {
    targets: Vec<ConcreteTarget>,
    candidates: Option<Vec<KeyCandidate>>,
    source_label: String,
    source_kind: &'static str,
    trace_meta: Option<TraceMetaV2>,
}

fn parse_param_overrides(raw: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    for item in raw {
        let Some((k, v)) = item.split_once('=') else {
            return Err(format!(
                "invalid --param `{item}` (expected KEY=VALUE)"
            ));
        };
        let key = k.trim();
        if key.is_empty() {
            return Err(format!("invalid --param `{item}` (empty key)"));
        }
        out.insert(key.to_string(), v.trim().to_string());
    }
    Ok(out)
}

fn extract_from_oven_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    seed_raw: Option<&str>,
) -> Result<proofoven_cryptanalysis::targeted_oven::OvenExtraction, String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `.oven` file `{}`: {e}", path.display()))?;
    let ast = proofoven_syntax::parse(&source).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse `{}`: {joined}", path.display())
    })?;
    let seed = crate::common::parse_seed(seed_raw)?;
    let base_dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    let opts = EvalOptions {
        seed,
        base_dir,
        ..EvalOptions::default()
    };
    extract_targets_from_oven(&ast, opts, selector, params)
}

fn load_target_json_request(path: &Path, params: &BTreeMap<String, String>) -> Result<ConcreteRequest, String> {
    let doc: TargetDocument = load_target_document(path, params)?;
    if doc.targets.is_empty() {
        return Err(format!("target file `{}` contains no targets", path.display()));
    }
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "target_json",
        trace_meta: None,
    })
}

fn load_key_file_request(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let doc = load_rsa_key_file(path, params)?;
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "key_file",
        trace_meta: None,
    })
}

fn trace_request_from_path(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let (extraction, meta) = extract_targets_from_trace(path, params)?;
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: "trace",
        trace_meta: meta,
    })
}

fn oven_request_from_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    seed: Option<&str>,
) -> Result<ConcreteRequest, String> {
    let extraction = extract_from_oven_path(path, selector, params, seed)?;
    if extraction.targets.is_empty() {
        return Err(format!(
            "no concrete Mode-B target found in `{}`",
            path.display()
        ));
    }
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: if selector.is_some() { "oven_selector" } else { "oven" },
        trace_meta: None,
    })
}

fn auto_target_json(file: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = file {
        let parent = p.parent().unwrap_or_else(|| Path::new(""));
        let candidate = if parent.as_os_str().is_empty() {
            PathBuf::from("target.json")
        } else {
            parent.join("target.json")
        };
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    let cwd = PathBuf::from("target.json");
    if cwd.is_file() {
        return Some(cwd);
    }
    None
}

fn is_json_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "json"
    )
}

fn is_trace_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "jsonl"
    )
}

fn resolve_concrete_request(
    file: Option<&Path>,
    target: Option<&str>,
    from_trace: Option<&Path>,
    params: &BTreeMap<String, String>,
    select_key_requested: bool,
    seed: Option<&str>,
) -> Result<Option<ConcreteRequest>, String> {
    if let Some(trace_path) = from_trace {
        if target.is_some() {
            return Err("`--target` and `--from-trace` cannot be combined".to_string());
        }
        return Ok(Some(trace_request_from_path(trace_path, params)?));
    }

    if let Some(target_raw) = target {
        let target_path = Path::new(target_raw);
        if target_path.is_file() {
            if is_json_path(target_path) {
                return Ok(Some(load_target_json_request(target_path, params)?));
            }
            if is_trace_path(target_path) {
                return Ok(Some(trace_request_from_path(target_path, params)?));
            }
            if target_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    target_path,
                    None,
                    params,
                    seed,
                )?));
            }
            return Ok(Some(load_key_file_request(target_path, params)?));
        }
        if is_json_path(target_path) {
            return Err(format!(
                "target file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        if is_trace_path(target_path) {
            return Err(format!(
                "trace file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        let Some(oven_path) = file else {
            return Err(format!(
                "`--target {target_raw}` is a `.oven` symbol/scenario selector, but no `.oven` file was supplied"
            ));
        };
        return Ok(Some(oven_request_from_path(
            oven_path,
            Some(target_raw),
            params,
            seed,
        )?));
    }

    if let Some(f) = file {
        if f.is_file() && is_json_path(f) {
            return Ok(Some(load_target_json_request(f, params)?));
        }
        if f.is_file() && is_trace_path(f) {
            return Ok(Some(trace_request_from_path(f, params)?));
        }
        if f.is_file()
            && !f
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
        {
            return Ok(Some(load_key_file_request(f, params)?));
        }
    }

    if let Some(auto) = auto_target_json(file) {
        return Ok(Some(load_target_json_request(&auto, params)?));
    }

    if select_key_requested {
        if let Some(oven_path) = file {
            if oven_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    oven_path,
                    None,
                    params,
                    seed,
                )?));
            }
        }
        return Err(
            "`--select-key` requires a target.json with `candidates`, a `--target`, a `--from-trace`, or an `.oven` file with concrete key targets"
                .to_string(),
        );
    }

    if !params.is_empty() {
        return Err(
            "`--param` requires a concrete target source (`--target`, `--from-trace`, positional target.json, or target.json next to the `.oven`/cwd)"
                .to_string(),
        );
    }

    Ok(None)
}

fn concrete_exit_code(report: &ConcreteAuditReport) -> i32 {
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);
    if has_verified_break {
        5
    } else if report.verdict == OvenVerdict::Burnt {
        5
    } else if report.verdict == OvenVerdict::BurntWeak {
        4
    } else {
        0
    }
}

fn render_concrete_report_lines(report: &ConcreteAuditReport, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = Vec::new();
    for target in &report.targets {
        lines.push(format!(
            "{}  {}  {}",
            cfg.bold("Target"),
            cfg.cyan(&target.target_name),
            cfg.dim(&format!("({})", target.target_kind))
        ));
        for check in &target.checks {
            match &check.status {
                CheckStatus::Broken { attack_id } => lines.push(format!(
                    "  {} {} {}",
                    cfg.crimson("✗"),
                    cfg.crimson(&format!("[{attack_id}]")),
                    check.detail
                )),
                CheckStatus::Passed => lines.push(format!(
                    "  {} {}",
                    cfg.emerald("✓"),
                    check.detail
                )),
                CheckStatus::Warning { code } => lines.push(format!(
                    "  {} {} {}",
                    cfg.orange("⚠"),
                    cfg.orange(&format!("[{code}]")),
                    check.detail
                )),
                CheckStatus::Skipped { reason } => {
                    lines.push(format!("  {} {} — {}", cfg.dim("…"), check.name, reason))
                }
            }
        }
    }
    if !report.witnesses.is_empty() {
        lines.push(cfg.bold(&format!(
            "Verified Attack Witnesses ({})",
            report.witnesses.len()
        )));
        for (i, w) in report.witnesses.iter().enumerate() {
            lines.push(format!(
                "  #{} [{} | {}] target=`{}` (reexecuted_verified={})",
                i + 1,
                w.attack_id,
                w.attack_class,
                w.target_name,
                w.reexecuted_verified
            ));
            lines.push(format!("     {}", w.summary));
            if let Some(sec) = &w.recovered_secret {
                lines.push(format!("     recovered: {sec}"));
            }
            for step in &w.trace_steps {
                lines.push(format!("     -> {step}"));
            }
            for tip in &w.repair_recipe {
                lines.push(format!("     repair: {tip}"));
            }
        }
    }
    if let Some(sel) = &report.selection {
        lines.push(cfg.bold("Deterministic Key Selection"));
        lines.push(format!(
            "  selected: {}",
            sel.selected.as_deref().unwrap_or("NONE")
        ));
        lines.push(format!("  rationale: {}", sel.rationale));
        if !sel.eligible.is_empty() {
            lines.push(format!("  eligible: {}", sel.eligible.join(", ")));
        }
        for rej in &sel.rejected {
            lines.push(format!("  rejected `{}`: {}", rej.id, rej.reasons.join("; ")));
        }
        for rec in &sel.recommendations {
            lines.push(format!("  recommendation: {rec}"));
        }
    }
    lines.extend(format_horizon_lines(&report.horizon, cfg));
    lines
}

fn emit_concrete_attack(
    req: ConcreteRequest,
    select_key_requested: bool,
    pillar_norm: &str,
    plugin: Option<&str>,
    certify_lrat: bool,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let mut budget = AttackBudget::default();
    let policy = AuditPolicy::default();
    let selection_mode = select_key_requested || req.candidates.is_some();
    let report = if selection_mode {
        let candidates: Vec<KeyCandidate> = match &req.candidates {
            Some(c) if !c.is_empty() => c.clone(),
            _ => req
                .targets
                .iter()
                .enumerate()
                .map(|(i, t)| KeyCandidate {
                    id: t.target_name(&format!("candidate-{i}")),
                    target: t.clone(),
                })
                .collect(),
        };
        let selection_policy = SelectionPolicy {
            audit: policy,
            require_parity: false,
        };
        select_key(&candidates, &selection_policy, &mut budget).0
    } else {
        audit_targets(&req.targets, &policy, &mut budget)
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = concrete_exit_code(&report);
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif(
            "attack",
            &req.source_label,
            "",
            &report.diagnostics,
        ));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": req.source_label,
            "target_source": req.source_label,
            "target_source_kind": req.source_kind,
            "trace_meta": req.trace_meta,
            "pillar": pillar_norm,
            "plugin": plugin,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "report": serde_json::Value::Null,
            "plugin_audit": serde_json::Value::Null,
            "bv_audit": serde_json::Value::Null,
            "symmetric": serde_json::Value::Null,
            "number_theory": serde_json::Value::Null,
            "concrete_audit": report,
        }));
        return exit_code;
    }

    let mut sections = Vec::new();
    sections.push(vec![
        format!(
            "Target  {}  ({}{})",
            cfg.bold(&req.source_label),
            req.source_kind,
            if selection_mode { ", key selection" } else { ", concrete audit" }
        ),
        format!(
            "Result  {}",
            match report.verdict {
                OvenVerdict::Burnt => cfg.crimson(&report.horizon.verdict_label),
                OvenVerdict::BurntWeak => cfg.orange("WEAK KEY / POLICY WARNING"),
                _ => cfg.emerald(&report.horizon.verdict_label),
            }
        ),
    ]);
    sections.push(render_concrete_report_lines(&report, cfg));

    let (badge, border_rgb) = if has_verified_break {
        (
            format!("ATTACK FOUND & VERIFIED [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if report.verdict == OvenVerdict::BurntWeak {
        (
            format!("WEAK KEY / POLICY WARNING [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else {
        (
            format!("NO ATTACK FOUND WITHIN MODEL [{elapsed_ms:.0}ms]"),
            (52, 211, 153),
        )
    };
    print!(
        "{}",
        render_card(
            "ProofOven Targeted Cryptanalysis",
            &badge,
            &sections,
            cfg,
            Some(border_rgb)
        )
    );
    exit_code
}

#[derive(Debug, Clone, serde::Serialize)]
struct SymEnginesReport {
    mode: String,
    impossible_diffs: Vec<ImpossibleDifferentialReport>,
    boomerangs: Vec<BoomerangBctReport>,
    rotational_xors: Vec<RotationalXorReport>,
    division_properties: Vec<DivisionPropertyReport>,
}

fn run_sym_engines(mode: &str) -> Result<SymEnginesReport, String> {
    let mut impossible_diffs = Vec::new();
    let mut boomerangs = Vec::new();
    let mut rotational_xors = Vec::new();
    let mut division_properties = Vec::new();

    let run_impossible = matches!(mode, "impossible" | "impossible-diff" | "all");
    let run_boomerang = matches!(mode, "boomerang" | "bct" | "all");
    let run_rot_xor = matches!(mode, "rot-xor" | "rx" | "all");
    let run_division = matches!(mode, "division" | "integral" | "all");

    if run_impossible {
        impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Aes {
            rounds: 4,
        })?);
        impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Feistel {
            rounds: 5,
            sbox: None,
        })?);
    }
    if run_boomerang {
        boomerangs.push(analyze_boomerang_bct(BoomerangCipher::Aes {
            upper_rounds: 2,
            lower_rounds: 2,
        })?);
        boomerangs.push(analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
            name: "PRESENT-16".to_string(),
            sbox: PRESENT_SBOX.to_vec(),
            upper_rounds: 1,
            lower_rounds: 1,
        })?);
    }
    if run_rot_xor {
        rotational_xors.push(search_rotational_xor_arx(RxArxCipher::Speck32 {
            rounds: 3,
            rot: 1,
        })?);
        rotational_xors.push(search_rotational_xor_arx(RxArxCipher::ChaChaQuarterRound {
            rounds: 1,
            rot: 1,
        })?);
    }
    if run_division {
        division_properties.push(search_division_property(DivisionCipher::Aes {
            rounds: 3,
            active_bytes: 1,
        })?);
        division_properties.push(search_division_property(DivisionCipher::Present {
            rounds: 2,
            active_nibbles: 1,
        })?);
    }

    Ok(SymEnginesReport {
        mode: mode.to_string(),
        impossible_diffs,
        boomerangs,
        rotational_xors,
        division_properties,
    })
}

fn format_sym_engines_lines(rep: &SymEnginesReport, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.4c Symmetric Cryptanalysis Engines (mode: {})",
        rep.mode
    ))];
    for imp in &rep.impossible_diffs {
        lines.push(format!(
            "  [Impossible-Diff] {} ({}r) -> found={} lrat_verified={} ({} steps) concrete={}/{}",
            cfg.cyan(&imp.cipher),
            imp.rounds,
            imp.impossible_found,
            imp.lrat_verified,
            imp.lrat_proof_steps,
            imp.concrete_hits,
            imp.concrete_trials
        ));
        lines.push(format!("    {}", imp.summary));
    }
    for boom in &rep.boomerangs {
        lines.push(format!(
            "  [Boomerang/BCT]   {} ({}+{}r) -> max_BCT={} weight={:.2} prob={:.3e} quartets={}/{} verified={}",
            cfg.cyan(&boom.cipher),
            boom.upper_rounds,
            boom.lower_rounds,
            boom.max_bct,
            boom.total_boomerang_weight,
            boom.predicted_boomerang_prob,
            boom.quartet_hits,
            boom.quartet_trials,
            boom.verified
        ));
        lines.push(format!("    {}", boom.summary));
    }
    for rx in &rep.rotational_xors {
        lines.push(format!(
            "  [Rotational-XOR]  {} ({}r, rot={}) -> pred={:.5} empirical={}/{} ({:.5}) verified={}",
            cfg.cyan(&rx.cipher),
            rx.rounds,
            rx.rotation,
            rx.predicted_rx_prob,
            rx.empirical_hits,
            rx.empirical_trials,
            rx.empirical_prob,
            rx.verified
        ));
        lines.push(format!("    {}", rx.summary));
    }
    for div in &rep.division_properties {
        lines.push(format!(
            "  [Division-Prop]   {} ({}r) -> integral_found={} balanced_count={} lrat_verified={} xor_sum_zero={} verified={}",
            cfg.cyan(&div.cipher),
            div.rounds,
            div.integral_distinguisher_found,
            div.balanced_outputs.len(),
            div.lrat_verified,
            div.concrete_xor_sum_zero,
            div.verified
        ));
        lines.push(format!("    {}", div.summary));
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
struct TraceEquivItemReport {
    protocol: String,
    status: String,
    verdict: EquivVerdict,
}

fn format_trace_equiv_lines(items: &[TraceEquivItemReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.2 Observational / Trace Equivalence ({} protocol(s))",
        items.len()
    ))];
    for item in items {
        match &item.verdict {
            EquivVerdict::Equivalent {
                nodes_explored,
                max_depth_reached,
                states_pruned_por,
                static_checks,
            } => {
                lines.push(format!(
                    "  {} `{}` — EQUIVALENT (nodes={nodes_explored}, depth={max_depth_reached}, por_pruned={states_pruned_por}, static_checks={static_checks})",
                    cfg.emerald("✓"),
                    cfg.cyan(&item.protocol)
                ));
            }
            EquivVerdict::Distinguished(trace) => {
                lines.push(format!(
                    "  {} `{}` — DISTINGUISHED (reexecuted_verified={}, nodes={})",
                    cfg.crimson("✗"),
                    cfg.cyan(&item.protocol),
                    trace.reexecuted_verified,
                    trace.nodes_explored
                ));
                lines.push(format!("    Summary : {}", trace.summary));
                match &trace.kind {
                    DistinguishKind::StaticEquivalence(w) => {
                        lines.push(format!(
                            "    Test    : {} (L: {} | R: {})",
                            w.test, w.left_outcome, w.right_outcome
                        ));
                    }
                    DistinguishKind::BranchDivergence {
                        thread_id,
                        reason,
                        left_passed,
                        right_passed,
                    } => {
                        lines.push(format!(
                            "    Branch  : thread `{thread_id}` {reason} (L={left_passed}, R={right_passed})"
                        ));
                    }
                    DistinguishKind::InputPatternDivergence {
                        thread_id,
                        recipe,
                        left_matched,
                        right_matched,
                    } => {
                        lines.push(format!(
                            "    Input   : thread `{thread_id}` recipe `{recipe}` (L={left_matched}, R={right_matched})"
                        ));
                    }
                }
                for (i, step) in trace.steps.iter().enumerate() {
                    lines.push(format!(
                        "    Step #{}: [{} | {}] {}",
                        i + 1,
                        step.thread_id,
                        step.action_kind,
                        step.detail
                    ));
                }
            }
            EquivVerdict::Inconclusive {
                reason,
                nodes_explored,
            } => {
                lines.push(format!(
                    "  {} `{}` — INCONCLUSIVE (nodes={nodes_explored}): {reason}",
                    cfg.amber("?"),
                    cfg.cyan(&item.protocol)
                ));
            }
        }
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
struct Ac4CircuitReport {
    target: String,
    prime: String,
    constraint_count: usize,
    private_vars: Vec<String>,
    status: String,
    linear_eliminated_count: Option<usize>,
    nonlinear_core_size: Option<usize>,
    free_vars: Vec<String>,
    witness_1: Option<BTreeMap<String, String>>,
    witness_2: Option<BTreeMap<String, String>>,
    unsat_row_indices: Vec<usize>,
    detail: String,
}

fn expr_to_fp_poly(expr: &Expr, prime: &BigInt) -> Option<FpPoly> {
    match expr {
        Expr::Int(n) => Some(FpPoly::constant(BigInt::from(*n), prime.clone())),
        Expr::BigInt(s) => {
            let cleaned = s.replace('_', "");
            let val = if let Some(hex) = cleaned
                .strip_prefix("0x")
                .or_else(|| cleaned.strip_prefix("0X"))
            {
                BigInt::parse_bytes(hex.as_bytes(), 16)?
            } else {
                BigInt::parse_bytes(cleaned.as_bytes(), 10)?
            };
            Some(FpPoly::constant(val, prime.clone()))
        }
        Expr::Ident(name) => Some(FpPoly::var(name.clone(), prime.clone())),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(expr_to_fp_poly(&expr.node, prime)?.neg()),
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_fp_poly(&lhs.node, prime)?;
            let r = expr_to_fp_poly(&rhs.node, prime)?;
            match op {
                BinOp::Add => Some(l.add(&r)),
                BinOp::Sub => Some(l.sub(&r)),
                BinOp::Mul => Some(l.mul(&r)),
                BinOp::Pow => {
                    if let Expr::Int(e) = rhs.node
                        && (0..=8).contains(&e)
                    {
                        Some(l.pow(e as u32))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn extract_circuit_polys(
    stmts: &[Spanned<Stmt>],
    prime: &BigInt,
    polys: &mut Vec<FpPoly>,
) -> usize {
    let mut non_poly_stmts = 0usize;
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Expr(cond) => {
                if let Expr::Binary {
                    op: BinOp::Eq,
                    lhs,
                    rhs,
                } = &cond.node
                    && let (Some(lp), Some(rp)) = (
                        expr_to_fp_poly(&lhs.node, prime),
                        expr_to_fp_poly(&rhs.node, prime),
                    )
                {
                    polys.push(lp.sub(&rp));
                } else {
                    non_poly_stmts += 1;
                }
            }
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if let Some(vp) = expr_to_fp_poly(&value.node, prime) {
                    polys.push(FpPoly::var(var.clone(), prime.clone()).sub(&vp));
                } else {
                    non_poly_stmts += 1;
                }
            }
            _ => {
                non_poly_stmts += 1;
            }
        }
    }
    non_poly_stmts
}

fn collect_ac4_top_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_ac4_top_decls(body, out),
            _ => {}
        }
    }
}

fn run_ac4_zk_audit(ast: &SourceFile) -> Vec<Ac4CircuitReport> {
    let mut decls = Vec::new();
    collect_ac4_top_decls(&ast.items, &mut decls);
    let default_prime = BigInt::from(65_537u64);
    let mut reports = Vec::new();

    for decl in decls {
        let (target, pub_names, priv_names, stmts, prime) = match &decl.node {
            TopDecl::ZkTx {
                name,
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let mut p = default_prime.clone();
                for (k, v) in state {
                    if matches!(
                        k.to_ascii_lowercase().as_str(),
                        "p" | "prime" | "modulus" | "field_prime"
                    ) && let Expr::Int(n) = v.node
                        && n > 2
                    {
                        p = BigInt::from(n);
                    }
                }
                (
                    name.clone(),
                    public_params.iter().map(|x| x.name.clone()).collect::<Vec<_>>(),
                    private_params.iter().map(|x| x.name.clone()).collect::<Vec<_>>(),
                    requires.as_slice(),
                    p,
                )
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                body,
                ..
            } if attrs.iter().any(|a| {
                matches!(
                    a.name.to_ascii_lowercase().as_str(),
                    "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
                )
            }) =>
            {
                let mut pubs = Vec::new();
                let mut privs = Vec::new();
                for param in params {
                    let l = param.name.to_ascii_lowercase();
                    if l.starts_with("priv_") || l.starts_with("wit_") || l.starts_with("secret") {
                        privs.push(param.name.clone());
                    } else {
                        pubs.push(param.name.clone());
                    }
                }
                (name.clone(), pubs, privs, body.as_slice(), default_prime.clone())
            }
            _ => continue,
        };

        let mut polys = Vec::new();
        let non_poly_stmts = extract_circuit_polys(stmts, &prime, &mut polys);
        // Zero False-Positive Contract: only run exact F_p AC4 uniqueness when the circuit
        // has at least one polynomial constraint AND no unmodeled opaque/hash constraints.
        if polys.is_empty() || non_poly_stmts > 0 {
            continue;
        }

        let mut public_assign = BTreeMap::new();
        for (idx, pname) in pub_names.iter().enumerate() {
            public_assign.insert(pname.clone(), BigInt::from((idx as u64) + 3));
        }

        let ac4_res = solve_ac4_linear_first(
            &polys,
            &public_assign,
            &priv_names,
            &prime,
            SolverBudget::default(),
        );

        let rec = match ac4_res {
            Ac4Result::UniquelyDetermined {
                solved_vars,
                linear_eliminated_count,
                nonlinear_core_size,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "uniquely_determined".to_string(),
                linear_eliminated_count: Some(linear_eliminated_count),
                nonlinear_core_size: Some(nonlinear_core_size),
                free_vars: Vec::new(),
                witness_1: Some(
                    solved_vars
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first verified unique witness over F_{prime} (linear_eliminated={linear_eliminated_count}, nonlinear_core={nonlinear_core_size})"
                ),
            },
            Ac4Result::UnderConstrained {
                free_vars,
                witness_1,
                witness_2,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "under_constrained".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: free_vars.clone(),
                witness_1: Some(
                    witness_1
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                witness_2: Some(
                    witness_2
                        .into_iter()
                        .map(|(k, v)| (k, v.to_string()))
                        .collect(),
                ),
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first certified UNDER-CONSTRAINED over F_{prime} (free_vars=[{}]) with concretely verified dual witnesses w1 != w2",
                    free_vars.join(", ")
                ),
            },
            Ac4Result::OverConstrainedUnsat {
                unsat_row_indices,
                proof_summary,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "over_constrained_unsat".to_string(),
                linear_eliminated_count: None,
                nonlinear_core_size: None,
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices,
                detail: format!("AC4 linear-first certified OVER-CONSTRAINED UNSAT: {proof_summary}"),
            },
            Ac4Result::Unknown {
                reason,
                linear_eliminated_count,
                nonlinear_core_size,
            } => Ac4CircuitReport {
                target,
                prime: prime.to_string(),
                constraint_count: polys.len(),
                private_vars: priv_names,
                status: "unknown".to_string(),
                linear_eliminated_count: Some(linear_eliminated_count),
                nonlinear_core_size: Some(nonlinear_core_size),
                free_vars: Vec::new(),
                witness_1: None,
                witness_2: None,
                unsat_row_indices: Vec::new(),
                detail: format!(
                    "AC4 linear-first reduced {linear_eliminated_count} linear var(s) (nonlinear_core={nonlinear_core_size}): {reason}"
                ),
            },
        };
        reports.push(rec);
    }
    reports
}

fn format_ac4_lines(reports: &[Ac4CircuitReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.4b Linear-First AC4 F_p Verifier ({} circuit(s))",
        reports.len()
    ))];
    for rep in reports {
        let icon = match rep.status.as_str() {
            "uniquely_determined" => cfg.emerald("✓"),
            "under_constrained" | "over_constrained_unsat" => cfg.crimson("✗"),
            _ => cfg.amber("?"),
        };
        lines.push(format!(
            "  {icon} `{}` (F_{}, {} constraint(s)) — {}",
            cfg.cyan(&rep.target),
            rep.prime,
            rep.constraint_count,
            rep.detail
        ));
        if let (Some(w1), Some(w2)) = (&rep.witness_1, &rep.witness_2) {
            lines.push(format!("    w1: {w1:?}"));
            lines.push(format!("    w2: {w2:?}"));
        }
    }
    lines
}

#[allow(clippy::too_many_arguments)]
pub fn cmd_attack(
    file: Option<&Path>,
    pillar: Option<&str>,
    sym_mode: Option<&str>,
    plugin: Option<&str>,
    certify_lrat: bool,
    tui: bool,
    target: Option<&str>,
    from_trace: Option<&Path>,
    params_raw: &[String],
    select_key_requested: bool,
    seed: Option<&str>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let pillar_norm = pillar.unwrap_or("all").trim().to_ascii_lowercase();
    if !matches!(
        pillar_norm.as_str(),
        "all"
            | "sym"
            | "symmetric"
            | "nt"
            | "number-theory"
            | "proto"
            | "protocol"
            | "equiv"
            | "equivalence"
            | "trace-equiv"
            | "reduction"
            | "zk"
            | "ros"
            | "bv"
            | "bitvector"
    ) {
        emit_io_error(
            &pillar_norm,
            "invalid --pillar value (expected all|sym|nt|proto|equiv|reduction|zk|ros|bv)",
            cfg,
        );
        return 1;
    }

    let sym_mode_norm = sym_mode.map(|m| m.trim().to_ascii_lowercase());
    if let Some(ref sm) = sym_mode_norm
        && !matches!(
            sm.as_str(),
            "impossible" | "impossible-diff" | "boomerang" | "bct" | "rot-xor" | "rx" | "division" | "integral" | "all"
        )
    {
        emit_io_error(
            sm,
            "invalid --sym-mode value (expected impossible|boomerang|rot-xor|division|all)",
            cfg,
        );
        return 1;
    }

    let param_overrides = match parse_param_overrides(params_raw) {
        Ok(p) => p,
        Err(msg) => {
            emit_io_error("--param", &msg, cfg);
            return 1;
        }
    };
    let concrete_req = match resolve_concrete_request(
        file,
        target,
        from_trace,
        &param_overrides,
        select_key_requested,
        seed,
    ) {
        Ok(req) => req,
        Err(msg) => {
            emit_io_error(
                target
                    .or_else(|| from_trace.map(|p| p.to_str()).flatten())
                    .or_else(|| file.and_then(|p| p.to_str()))
                    .unwrap_or("target"),
                &msg,
                cfg,
            );
            return 1;
        }
    };
    if let Some(req) = concrete_req {
        return emit_concrete_attack(
            req,
            select_key_requested,
            &pillar_norm,
            plugin,
            certify_lrat,
            cfg,
        );
    }

    let run_sym = certify_lrat
        || sym_mode_norm.is_some()
        || (plugin.is_none() && matches!(pillar_norm.as_str(), "sym" | "symmetric" | "all"));
    let run_nt = plugin.is_none() && matches!(pillar_norm.as_str(), "nt" | "number-theory" | "all");
    let run_bv = matches!(pillar_norm.as_str(), "bv" | "bitvector");
    let run_equiv = matches!(pillar_norm.as_str(), "equiv" | "equivalence" | "trace-equiv");
    let run_l1_proto = plugin.is_none()
        && matches!(pillar_norm.as_str(), "all" | "proto" | "protocol" | "reduction");
    let run_plugins = plugin.is_some() || matches!(pillar_norm.as_str(), "zk" | "ros" | "all");
    let run_ac4 = matches!(pillar_norm.as_str(), "zk" | "all");

    let loaded = match file {
        Some(path) => match parse_and_lower_file(path, cfg) {
            Ok(l) => Some(l),
            Err(code) => return code,
        },
        None => None,
    };

    let equiv_results: Option<Vec<TraceEquivItemReport>> = if run_equiv {
        let Some(ref l) = loaded else {
            emit_io_error(
                "attack",
                "`--pillar equiv` requires a `.oven` protocol file",
                cfg,
            );
            return 1;
        };
        match verify_oven_trace_equiv(&l.ir, &EquivBudget::default()) {
            Ok(pairs) => Some(
                pairs
                    .into_iter()
                    .map(|(protocol, verdict)| {
                        let status = match &verdict {
                            EquivVerdict::Equivalent { .. } => "equivalent",
                            EquivVerdict::Distinguished(_) => "distinguished",
                            EquivVerdict::Inconclusive { .. } => "inconclusive",
                        }
                        .to_string();
                        TraceEquivItemReport {
                            protocol,
                            status,
                            verdict,
                        }
                    })
                    .collect(),
            ),
            Err(e) => {
                emit_io_error(&l.path, &e, cfg);
                return 1;
            }
        }
    } else {
        None
    };

    let ac4_reports: Vec<Ac4CircuitReport> = if run_ac4 {
        loaded
            .as_ref()
            .map(|l| run_ac4_zk_audit(&l.ast))
            .unwrap_or_default()
    } else {
        Vec::new()
    };

    let sym_engines_report: Option<SymEnginesReport> = if let Some(ref sm) = sym_mode_norm {
        match run_sym_engines(sm) {
            Ok(rep) => Some(rep),
            Err(e) => {
                emit_io_error(sm, &e, cfg);
                return 1;
            }
        }
    } else {
        None
    };

    let report = if run_l1_proto {
        loaded.as_ref().map(|l| run_l1_falsifier(&l.ir))
    } else {
        None
    };

    let plugin_report: Option<PluginAuditReport> = if run_plugins {
        loaded.as_ref().map(|l| {
            let mut registry = DetectorRegistry::with_builtins();
            let _ = registry.load_oven_plugins(&l.ast);
            let (pillar_filter, plugin_filter) = if plugin.is_some() {
                let pf = if pillar.is_none() {
                    None
                } else {
                    match pillar_norm.as_str() {
                        "zk" => Some("zk"),
                        "proto" | "protocol" => Some("protocol"),
                        _ => None,
                    }
                };
                (pf, plugin)
            } else {
                match pillar_norm.as_str() {
                    "zk" => (Some("zk"), None),
                    "ros" => (None, Some("concurrent_ros")),
                    "proto" | "protocol" => (Some("protocol"), None),
                    _ => (None, None),
                }
            };
            registry.run_filtered(&l.ast, &l.ir, pillar_filter, plugin_filter)
        })
    } else {
        None
    };

    let bv_probe = if run_bv {
        Some(run_bv_audit_probe())
    } else {
        None
    };

    let sym_result = if run_sym {
        let sbox = analyze_sbox("AES", &AES_SBOX);
        let cert = certify_aes_4round_active_sboxes();
        // Also verify render_active_sbox_heatmap directly on the 4x16 AES grid
        let mut grid = vec![vec![false; 16]; 4];
        for b in grid[0].iter_mut().take(4) {
            *b = true;
        }
        grid[1][0] = true;
        for b in grid[2].iter_mut().take(4) {
            *b = true;
        }
        for b in grid[3].iter_mut() {
            *b = true;
        }
        let heatmap = if cert.heatmap.is_empty() {
            render_active_sbox_heatmap(&grid)
        } else {
            cert.heatmap.clone()
        };
        Some((sbox, cert, heatmap))
    } else {
        None
    };

    let nt_probe = if run_nt {
        Some(run_nt_audit_probe())
    } else {
        None
    };

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let has_l1_burnt = report
        .as_ref()
        .is_some_and(|r| !r.witnesses.is_empty() || r.verdict == OvenVerdict::Burnt);
    let has_plugin_findings = plugin_report
        .as_ref()
        .is_some_and(|pr| !pr.findings.is_empty());
    let has_equiv_distinguished = equiv_results
        .as_ref()
        .is_some_and(|evs| evs.iter().any(|e| e.status == "distinguished"));
    let has_ac4_findings = ac4_reports
        .iter()
        .any(|r| r.status == "under_constrained" || r.status == "over_constrained_unsat");
    let bv_failed = bv_probe
        .as_ref()
        .is_some_and(|b| !b.unsat_verified || !b.sat_verified);
    let exit_code = if has_l1_burnt
        || has_plugin_findings
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
    {
        OvenVerdict::Burnt.exit_code(false)
    } else {
        0
    };

    if tui && !cfg.is_json() && !cfg.is_sarif() {
        let target_label = loaded
            .as_ref()
            .map(|l| l.path.as_str())
            .unwrap_or("<standalone-audit>");
        let sym_ref = sym_result.as_ref().map(|(sbox, cert, _)| (sbox, cert));
        let mut app = AttackTuiApp::from_attack_outputs(
            target_label,
            &pillar_norm,
            report.as_ref(),
            plugin_report.as_ref(),
            sym_ref,
        );
        match run_attack_tui(&mut app) {
            Ok(true) => return exit_code,
            Ok(false) => {
                if !cfg.quiet {
                    eprintln!(
                        "note: `--tui` requested without an interactive TTY; falling back to standard attack report."
                    );
                }
            }
            Err(e) => {
                emit_io_error(target_label, &format!("Attack TUI error: {e}"), cfg);
                return 1;
            }
        }
    }

    if cfg.is_sarif() {
        if let (Some(l), Some(r)) = (&loaded, &report) {
            cfg.print_json(&build_sarif("attack", &l.path, &l.source, &r.diagnostics));
        } else {
            cfg.print_json(&build_sarif("attack", "<pillar-audit>", "", &[]));
        }
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": loaded.as_ref().map(|l| l.path.as_str()),
            "pillar": pillar_norm,
            "sym_mode": sym_mode_norm,
            "plugin": plugin,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "report": report,
            "plugin_audit": plugin_report,
            "ac4_audit": if ac4_reports.is_empty() { serde_json::Value::Null } else { serde_json::to_value(&ac4_reports).unwrap_or(serde_json::Value::Null) },
            "trace_equiv": equiv_results,
            "bv_audit": bv_probe,
            "symmetric": sym_result.as_ref().map(|(sbox, cert, heatmap)| serde_json::json!({
                "sbox": sbox,
                "lrat_cert": cert,
                "heatmap": heatmap,
            })),
            "sym_engines": sym_engines_report,
            "number_theory": nt_probe,
        }));
        return exit_code;
    }

    let has_non_l1_plugin_findings = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings
            .iter()
            .any(|f| f.strategy_id != "protocol_falsifier")
    });

    if has_l1_burnt
        && !has_non_l1_plugin_findings
        && !certify_lrat
        && let (Some(l), Some(r)) = (&loaded, &report)
    {
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Attack",
                &l.path,
                &l.source,
                r,
                elapsed_ms,
                cfg,
            )
        );
        return exit_code;
    }

    let mut sections = Vec::new();
    if let Some(ref l) = loaded {
        let result_label = if let Some(ref pr) = plugin_report {
            if pr.findings.is_empty() {
                cfg.emerald(&pr.epistemic_horizon.verdict_label)
            } else {
                cfg.crimson(&format!(
                    "{} ({} finding(s))",
                    pr.epistemic_horizon.verdict_label,
                    pr.findings.len()
                ))
            }
        } else if let Some(ref r) = report {
            cfg.emerald(&r.horizon.verdict_label)
        } else {
            cfg.emerald("AUDIT COMPLETE")
        };
        sections.push(vec![
            format!(
                "Target  {}  (pillar: {}{})",
                cfg.bold(&l.path),
                pillar_norm,
                plugin
                    .map(|p| format!(", plugin: {p}"))
                    .unwrap_or_default()
            ),
            format!("Digest  {}", cfg.cyan(short_digest(&l.ir.blake3_digest))),
            format!("Result  {result_label}"),
        ]);
    } else {
        sections.push(vec![
            format!("Mode    Standalone Cryptanalysis Audit (pillar: {pillar_norm})"),
            format!(
                "LRAT    {}",
                if certify_lrat { "enabled" } else { "default" }
            ),
        ]);
    }

    if let Some(ref pr) = plugin_report {
        if !pr.findings.is_empty() {
            sections.push(format_plugin_finding_lines(&pr.findings, cfg));
        }
    }
    if !ac4_reports.is_empty() {
        sections.push(format_ac4_lines(&ac4_reports, cfg));
    }
    if let Some(ref evs) = equiv_results {
        sections.push(format_trace_equiv_lines(evs, cfg));
    }
    if let Some(ref bv) = bv_probe {
        sections.push(format_bv_audit_lines(bv, cfg));
    }
    if let Some((ref sbox, ref cert, ref heatmap)) = sym_result {
        sections.push(format_sym_audit_lines(sbox, cert, heatmap, cfg));
    }
    if let Some(ref sym_eng) = sym_engines_report {
        sections.push(format_sym_engines_lines(sym_eng, cfg));
    }
    if let Some(ref probe) = nt_probe {
        sections.push(format_nt_audit_lines(probe, cfg));
    }
    if let Some(ref pr) = plugin_report {
        sections.push(format_horizon_lines(&pr.epistemic_horizon, cfg));
    } else if let Some(ref r) = report {
        sections.push(format_horizon_lines(&r.horizon, cfg));
    }

    let (badge, border_rgb) = if has_l1_burnt
        || has_plugin_findings
        || has_equiv_distinguished
        || has_ac4_findings
        || bv_failed
    {
        (
            format!("FINDINGS DETECTED [{:.0}ms]", elapsed_ms),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if equiv_results.is_some() {
        (
            format!("TRACE EQUIVALENT [{:.0}ms]", elapsed_ms),
            (52, 211, 153),
        )
    } else if bv_probe.is_some() {
        (
            format!("QF_BV + LRAT VERIFIED [{:.0}ms]", elapsed_ms),
            (52, 211, 153),
        )
    } else if certify_lrat {
        (
            format!("LRAT CERTIFIED [{:.0}ms]", elapsed_ms),
            (52, 211, 153),
        )
    } else {
        (format!("NO WITNESS [{:.0}ms]", elapsed_ms), (52, 211, 153))
    };
    print!(
        "{}",
        render_card(
            "ProofOven Attack",
            &badge,
            &sections,
            cfg,
            Some(border_rgb)
        )
    );
    exit_code
}

/// Diagnostic code emitted when `oven verify-cert --source <file.oven>` detects a
/// pre-checker header binding mismatch between a `ProofCertificateV1` and the `.oven` source.
pub const E_CERT_SOURCE_MISMATCH: &str = "E_CERT_SOURCE_MISMATCH";

fn check_cert_source_binding(
    certs: &[ProofCertificateV1],
    ir: &TypedIr,
    source_path: &Path,
) -> Vec<String> {
    let mut mismatches = Vec::new();
    for (idx, cert) in certs.iter().enumerate() {
        // 1) Cryptographic TypedIR BLAKE3 digest binding
        if cert.typed_ir_blake3 != ir.blake3_digest {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
            ));
        }

        // 2) Rigor level binding (source L3 must not be downgraded in certificate)
        if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                cert.theorem_name, cert.rigor_level
            ));
        }

        // 3) Theorem name binding (supports single-case `thm` and multi-case `thm__case`)
        let matched_thm = ir.theorem_items.iter().find(|t| {
            t.name == cert.theorem_name
                || cert
                    .theorem_name
                    .starts_with(&format!("{}__", t.name))
        });
        let Some(thm) = matched_thm else {
            let available: Vec<&str> = ir.theorem_items.iter().map(|t| t.name.as_str()).collect();
            mismatches.push(format!(
                "cert[{idx}]: theorem `{}` not declared in source `{}` (declared: [{}])",
                cert.theorem_name,
                source_path.display(),
                available.join(", ")
            ));
            continue;
        };

        // 4) Declared assumptions binding (reject added/weakened or omitted assumptions)
        let src_assumptions: std::collections::BTreeSet<String> = thm
            .assuming
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        let cert_assumptions: std::collections::BTreeSet<String> = cert
            .declared_assumptions
            .iter()
            .map(|a| a.trim())
            .filter(|a| !a.is_empty())
            .map(ToOwned::to_owned)
            .collect();
        if cert_assumptions != src_assumptions {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): declared_assumptions mismatch (cert={:?}, source={:?})",
                cert.theorem_name, cert_assumptions, src_assumptions
            ));
        }

        // 5) Claimed security bound binding (reject looser/weaker or altered bounds)
        let mut src_bound = parse_rat_bound(thm.bound.as_deref().unwrap_or("0"));
        src_bound.canonicalize();
        let mut cert_bound = cert.claimed_bound.clone();
        cert_bound.canonicalize();
        if cert_bound != src_bound {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): claimed_bound mismatch (cert={:?}, source={:?} from `{}`)",
                cert.theorem_name,
                cert_bound,
                src_bound,
                thm.bound.as_deref().unwrap_or("0")
            ));
        }
    }
    mismatches
}

fn check_cert_v2_source_binding(
    certs: &[ProofCertificateV2],
    ir: &TypedIr,
    source_path: &Path,
) -> Vec<String> {
    let mut mismatches = Vec::new();
    for (idx, cert) in certs.iter().enumerate() {
        // 1) Cryptographic TypedIR BLAKE3 digest binding
        if cert.typed_ir_blake3 != ir.blake3_digest {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): typed_ir_blake3 mismatch (cert={}, source={})",
                cert.theorem_name, cert.typed_ir_blake3, ir.blake3_digest
            ));
        }

        // 2) Rigor level binding (source L3 must not be downgraded in certificate)
        if ir.level == Level::L3 && cert.rigor_level != RigorLevel::L3 {
            mismatches.push(format!(
                "cert[{idx}] (`{}`): rigor_level mismatch (cert={:?}, source=L3)",
                cert.theorem_name, cert.rigor_level
            ));
        }

        // 3) Theorem name binding (supports single-case `thm` and multi-case `thm__case`)
        let matched_thm = ir.theorem_items.iter().find(|t| {
            t.name == cert.theorem_name
                || cert
                    .theorem_name
                    .starts_with(&format!("{}__", t.name))
        });
        if matched_thm.is_none() {
            let available: Vec<&str> = ir.theorem_items.iter().map(|t| t.name.as_str()).collect();
            mismatches.push(format!(
                "cert[{idx}]: theorem `{}` not declared in source `{}` (declared: [{}])",
                cert.theorem_name,
                source_path.display(),
                available.join(", ")
            ));
        }
    }
    mismatches
}

/// Detect whether raw JSON contains a duplicate key in any JSON object (for V2 arrays,
/// complementing `check_certificate_v2_json_with_limits`'s prescanner on single objects).
fn find_duplicate_json_key(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    fn skip_ws(bytes: &[u8], i: &mut usize) {
        while *i < bytes.len() && matches!(bytes[*i], b' ' | b'\t' | b'\r' | b'\n') {
            *i += 1;
        }
    }

    fn read_string(bytes: &[u8], i: &mut usize) -> Option<String> {
        if *i >= bytes.len() || bytes[*i] != b'"' {
            return None;
        }
        let start = *i;
        *i += 1;
        while *i < bytes.len() {
            match bytes[*i] {
                b'\\' => {
                    *i += 2;
                }
                b'"' => {
                    *i += 1;
                    return serde_json::from_slice::<String>(&bytes[start..*i]).ok();
                }
                _ => {
                    *i += 1;
                }
            }
        }
        None
    }

    enum Container {
        Obj(std::collections::BTreeSet<String>, bool), // (keys, expect_key)
        Arr,
    }

    let mut stack: Vec<Container> = Vec::new();
    while i < len {
        skip_ws(bytes, &mut i);
        if i >= len {
            break;
        }
        match bytes[i] {
            b'{' => {
                i += 1;
                stack.push(Container::Obj(std::collections::BTreeSet::new(), true));
            }
            b'[' => {
                i += 1;
                stack.push(Container::Arr);
            }
            b'}' | b']' => {
                i += 1;
                stack.pop();
            }
            b',' => {
                i += 1;
                if let Some(Container::Obj(_, expect_key)) = stack.last_mut() {
                    *expect_key = true;
                }
            }
            b':' => {
                i += 1;
                if let Some(Container::Obj(_, expect_key)) = stack.last_mut() {
                    *expect_key = false;
                }
            }
            b'"' => {
                let s = read_string(bytes, &mut i)?;
                if let Some(Container::Obj(keys, expect_key)) = stack.last_mut()
                    && *expect_key
                {
                    if !keys.insert(s.clone()) {
                        return Some(s);
                    }
                    *expect_key = false;
                }
            }
            _ => {
                i += 1;
            }
        }
    }
    None
}

fn detect_schema_version_v2(raw: &str) -> Option<bool> {
    let val: serde_json::Value = serde_json::from_str(raw).ok()?;
    match &val {
        serde_json::Value::Object(map) => {
            if map.get("schema_version").and_then(|v| v.as_u64()) == Some(2) {
                Some(false) // single V2 object
            } else {
                None
            }
        }
        serde_json::Value::Array(items) if !items.is_empty() => {
            if items
                .first()
                .and_then(|v| v.as_object())
                .and_then(|m| m.get("schema_version"))
                .and_then(|v| v.as_u64())
                == Some(2)
            {
                Some(true) // array of V2 objects
            } else {
                None
            }
        }
        _ => None,
    }
}

fn cmd_verify_cert_v2(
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
    let limits = CheckLimits::default();

    // 1) Strict JSON pre-scan & parsing (catches duplicate JSON keys, oversized/deep JSON, unknown fields)
    let (certs, prechecked_single): (Vec<ProofCertificateV2>, Option<(CertCheckResult, u64)>) =
        if !is_array {
            let t0 = Instant::now();
            let single_res = check_certificate_v2_json_with_limits(raw, &limits);
            let elapsed_us = t0.elapsed().as_micros() as u64;
            if matches!(
                single_res.reject_reason,
                Some(
                    RejectReason::DuplicateJsonKey { .. }
                        | RejectReason::MalformedJson { .. }
                        | RejectReason::ResourceLimitExceeded { .. }
                )
            ) {
                if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 2,
                        "both": both_flag,
                        "agreed": !use_lean_or_both,
                        "cert_blake3": single_res.cert_blake3,
                        "rust_elapsed_us": elapsed_us,
                        "hops_checked": single_res.hops_checked,
                        "lrat_proofs_checked": single_res.lrat_proofs_checked,
                        "diagnostic_code": single_res.diagnostic_code,
                        "reject_reason": single_res.reject_reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let msg = single_res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed V2 certificate JSON".to_string());
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                        format!("Digest   {}", cfg.cyan(&single_res.cert_blake3)),
                        format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {msg}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (ProofCertificateV2)",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            match serde_json::from_str::<ProofCertificateV2>(raw) {
                Ok(c) => (vec![c], Some((single_res, elapsed_us))),
                Err(err) => {
                    if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson { detail: err.to_string() },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                    }
                    return 3;
                }
            }
        } else {
            if let Some(dup_key) = find_duplicate_json_key(raw) {
                let raw_hash = blake3::hash(raw.as_bytes()).to_hex().to_string();
                let reason = RejectReason::DuplicateJsonKey { key: dup_key };
                if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": false,
                        "schema_version": 2,
                        "both": both_flag,
                        "cert_blake3": raw_hash,
                        "diagnostic_code": reason.diagnostic_code(),
                        "reject_reason": reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                        format!("Verdict  {}", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {reason}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert (ProofCertificateV2)",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 3;
            }
            match serde_json::from_str::<Vec<ProofCertificateV2>>(raw) {
                Ok(list) if !list.is_empty() => (list, None),
                Ok(_) => {
                    if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson {
                                detail: "empty V2 certificate array".to_string(),
                            },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(
                            &cert_path.display().to_string(),
                            "empty ProofCertificateV2 array",
                            cfg,
                        );
                    }
                    return 3;
                }
                Err(err) => {
                    if as_json {
                        let payload = serde_json::json!({
                            "ok": false,
                            "accepted": false,
                            "schema_version": 2,
                            "both": both_flag,
                            "diagnostic_code": "E_CERT_MALFORMED_JSON",
                            "reject_reason": RejectReason::MalformedJson { detail: err.to_string() },
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload).unwrap_or_default()
                        );
                    } else {
                        emit_io_error(&cert_path.display().to_string(), &err.to_string(), cfg);
                    }
                    return 3;
                }
            }
        };

    // 2) Optional Pre-Checker Source Binding (`--source <file.oven>`)
    let mut source_typed_ir_blake3: Option<String> = None;
    if let Some(src_path) = source_path {
        let src_text = match fs::read_to_string(src_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&src_path.display().to_string(), &e.to_string(), cfg);
                return 3;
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
                return 3;
            }
        };
        let compiled = lower_and_check(ast);
        let ir = &compiled.ir;
        source_typed_ir_blake3 = Some(ir.blake3_digest.clone());
        let mismatches = check_cert_v2_source_binding(&certs, ir, src_path);
        if !mismatches.is_empty() {
            let first_blake3 = compute_cert_v2_blake3(&certs[0]);
            if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "schema_version": 2,
                    "both": both_flag,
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
                    "Schema   ProofCertificateV2 (schema_version = 2)".to_string(),
                    format!("Source   {}", cfg.bold(&src_path.display().to_string())),
                    format!(
                        "Digest   cert {}  ·  source IR {}",
                        cfg.cyan(&first_blake3),
                        cfg.cyan(short_digest(&ir.blake3_digest))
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
                        "ProofOven Verify-Cert (V2) — Source Binding Rejected",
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

    // 3) Live Lean 4 / Dual Differential Verification (`--lean` / `--both`)
    if use_lean_or_both {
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

        let mut reports: Vec<DifferentialCertReport> = Vec::with_capacity(certs.len());
        let mut rust_results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
        for cert in &certs {
            let r_res = check_certificate_v2(cert, &limits);
            match verify_cert_v2_differential(cert, &root) {
                Ok(diff) => {
                    rust_results.push(r_res);
                    reports.push(diff);
                }
                Err(err) => {
                    emit_io_error("verify-cert", &err, cfg);
                    return 3;
                }
            }
        }

        let all_agreed = reports.iter().all(|r| r.agreed);
        let all_accepted = reports.iter().all(|r| r.rust_ok && r.lean_ok);
        let total_rust_us: u64 = reports.iter().map(|r| r.rust_elapsed_us).sum();
        let total_lean_ms: u64 = reports.iter().map(|r| r.lean_elapsed_ms).sum();
        let first = &reports[0];
        let first_rust = &rust_results[0];

        let exit_code = if all_agreed && all_accepted { 0 } else { 3 };

        if as_json {
            let payload = serde_json::json!({
                "ok": all_agreed && all_accepted,
                "accepted": all_agreed && all_accepted,
                "schema_version": 2,
                "both": both_flag,
                "source_bound": source_path.is_some(),
                "source_matched": source_path.is_some(),
                "source_path": source_path.map(|p| p.display().to_string()),
                "source_typed_ir_blake3": source_typed_ir_blake3,
                "rust_ok": reports.iter().all(|r| r.rust_ok),
                "lean_ok": reports.iter().all(|r| r.lean_ok),
                "agreed": all_agreed,
                "parity_status": if all_agreed { "PARITY_OK" } else { E_CERTCHECK_LEAN_DIVERGENCE },
                "cert_blake3": first.cert_blake3,
                "rust_elapsed_us": total_rust_us,
                "lean_elapsed_ms": total_lean_ms,
                "diagnostic_code": if !all_agreed {
                    Some(E_CERTCHECK_LEAN_DIVERGENCE.to_string())
                } else {
                    rust_results.iter().find_map(|r| r.diagnostic_code.clone())
                },
                "reject_reason": first_rust.reject_reason,
                "differential": reports,
                "results": rust_results,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            );
        } else {
            let status_label = if !all_agreed {
                cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
            } else if all_accepted {
                cfg.emerald("✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)")
            } else {
                cfg.crimson("✗ REJECTED (ProofCertificateV2 · 1-to-1 PARITY)")
            };
            let mut lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                "Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)"
                    .to_string(),
                format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
                format!("Verdict  {status_label}"),
                format!(
                    "Latency  proofoven-certcheck V2: {total_rust_us} µs  ·  live Lean 4: {total_lean_ms} ms"
                ),
            ];
            if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
                lines.push(format!(
                    "Source   {} (✓ bound to TypedIR {})",
                    cfg.bold(&sp.display().to_string()),
                    cfg.cyan(short_digest(sb))
                ));
            }
            for (idx, diff) in reports.iter().enumerate() {
                lines.push(format!(
                    "  cert[{idx}] rust_ok={} lean_ok={} agreed={} blake3={}",
                    diff.rust_ok,
                    diff.lean_ok,
                    diff.agreed,
                    short_digest(&diff.cert_blake3)
                ));
                for r in &diff.rust_reasons {
                    lines.push(format!("    reason: {r}"));
                }
            }
            let border = if all_agreed && all_accepted {
                (52, 211, 153)
            } else {
                cfg.verdict_border_rgb(OvenVerdict::Burnt)
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4)",
                    if all_agreed && all_accepted {
                        "✓ PARITY ACCEPTED"
                    } else if !all_agreed {
                        E_CERTCHECK_LEAN_DIVERGENCE
                    } else {
                        "✗ PARITY REJECTED"
                    },
                    &[lines],
                    cfg,
                    Some(border),
                )
            );
        }
        return exit_code;
    }

    // 4) Pure-Rust `proofoven-certcheck` V2 Verification (`--rust` / default)
    let (results, total_us): (Vec<CertCheckResult>, u64) =
        if let Some((res, us)) = prechecked_single {
            (vec![res], us)
        } else {
            let mut results = Vec::with_capacity(certs.len());
            let mut total_us = 0u64;
            for cert in &certs {
                let t0 = Instant::now();
                let res = check_certificate_v2(cert, &limits);
                total_us = total_us.saturating_add(t0.elapsed().as_micros() as u64);
                results.push(res);
            }
            (results, total_us)
        };

    let all_accepted = results.iter().all(|r| r.accepted);
    let first = &results[0];

    if as_json {
        let payload = serde_json::json!({
            "ok": all_accepted,
            "accepted": all_accepted,
            "schema_version": 2,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "cert_blake3": first.cert_blake3,
            "rust_elapsed_us": total_us,
            "hops_checked": results.iter().map(|r| r.hops_checked).sum::<usize>(),
            "lrat_proofs_checked": results.iter().map(|r| r.lrat_proofs_checked).sum::<usize>(),
            "diagnostic_code": results.iter().find_map(|r| r.diagnostic_code.clone()),
            "reject_reason": results.iter().find_map(|r| r.reject_reason.clone()),
            "results": results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            "Schema   ProofCertificateV2 (schema_version = 2, GameIr + pRHL kernel)".to_string(),
            format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
            format!(
                "Verdict  {} ({total_us} µs, {} cert(s))",
                if all_accepted {
                    cfg.emerald("✓ ACCEPTED (ProofCertificateV2 · Rust-Checked)")
                } else {
                    cfg.crimson("✗ REJECTED")
                },
                results.len()
            ),
        ];
        if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
            lines.push(format!(
                "Source   {} (✓ bound to TypedIR {})",
                cfg.bold(&sp.display().to_string()),
                cfg.cyan(short_digest(sb))
            ));
        }
        for (idx, res) in results.iter().enumerate() {
            if let Some(reason) = &res.reject_reason {
                lines.push(format!("  cert[{idx}] rejected: {reason}"));
            } else {
                lines.push(format!(
                    "  cert[{idx}] accepted ({} hop(s), {} LRAT proof(s))",
                    res.hops_checked, res.lrat_proofs_checked
                ));
            }
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert V2 (Rust-Checked: proofoven-certcheck)",
                if all_accepted {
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

    if all_accepted { 0 } else { 3 }
}

/// Standalone `oven verify-cert <cert.json> [--source <file.oven>] [--lean-root <dir>] [--rust|--lean|--both] [--json]`:
/// auto-detects `schema_version == 1` (`ProofCertificateV1`) or `schema_version == 2`
/// (`ProofCertificateV2`), verifies using pure-Rust `proofoven-certcheck`, optionally
/// enforces pre-checker header binding against `<file.oven>`, and optionally cross-checks
/// 1-to-1 against live `lake env lean`.
pub fn cmd_verify_cert(
    cert_path: &Path,
    source_path: Option<&Path>,
    lean_root_override: Option<&Path>,
    rust_flag: bool,
    lean_flag: bool,
    both: bool,
    json_flag: bool,
    cfg: &RenderConfig,
) -> i32 {
    let as_json = json_flag || cfg.is_json();
    let raw = match fs::read_to_string(cert_path) {
        Ok(s) => s,
        Err(e) => {
            emit_io_error(&cert_path.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
    };

    let eff_both = both || (rust_flag && lean_flag);
    let use_lean_or_both = eff_both || lean_flag;

    // Auto-detect `schema_version == 2` (single V2 cert or JSON array of V2 certs)
    if let Some(is_array) = detect_schema_version_v2(&raw) {
        return cmd_verify_cert_v2(
            cert_path,
            &raw,
            is_array,
            source_path,
            lean_root_override,
            use_lean_or_both,
            eff_both,
            as_json,
            cfg,
        );
    }

    let both = use_lean_or_both;

    // Accept either a single canonical `ProofCertificateV1` or a JSON array of certificates.
    let certs: Vec<ProofCertificateV1> = match serde_json::from_str::<ProofCertificateV1>(&raw) {
        Ok(single) => vec![single],
        Err(_) => match serde_json::from_str::<Vec<ProofCertificateV1>>(&raw) {
            Ok(list) if !list.is_empty() => list,
            _ => {
                // Delegate directly to `check_certificate_json` so malformed JSON yields
                // the canonical `E_CERT_MALFORMED_JSON` verdict & `cert_blake3`.
                let t0 = Instant::now();
                let res = check_certificate_json(&raw);
                let elapsed_us = t0.elapsed().as_micros() as u64;
                if as_json {
                    let payload = serde_json::json!({
                        "ok": false,
                        "accepted": res.accepted,
                        "both": both,
                        "agreed": !both,
                        "cert_blake3": res.cert_blake3,
                        "rust_elapsed_us": elapsed_us,
                        "hops_checked": res.hops_checked,
                        "lrat_proofs_checked": res.lrat_proofs_checked,
                        "diagnostic_code": res.diagnostic_code,
                        "reject_reason": res.reject_reason,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).unwrap_or_default()
                    );
                } else {
                    let msg = res
                        .reject_reason
                        .as_ref()
                        .map(|r| r.to_string())
                        .unwrap_or_else(|| "malformed certificate JSON".to_string());
                    let sections = vec![vec![
                        format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                        format!("Digest   {}", cfg.cyan(&res.cert_blake3)),
                        format!("Verdict  {} ({elapsed_us} µs)", cfg.crimson("✗ REJECTED")),
                        format!("Reason   {msg}"),
                    ]];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven Verify-Cert",
                            "✗ REJECTED",
                            &sections,
                            cfg,
                            Some(cfg.verdict_border_rgb(OvenVerdict::Burnt)),
                        )
                    );
                }
                return 1;
            }
        },
    };

    // Optional Pre-Checker Boundary Lock (`--source <file.oven>`):
    // Independently parse & lower `<file.oven>` to `TypedIR` and enforce header binding
    // (`typed_ir_blake3`, theorem name, declared assumptions, and claimed bound).
    let mut source_typed_ir_blake3: Option<String> = None;
    if let Some(src_path) = source_path {
        let src_text = match fs::read_to_string(src_path) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&src_path.display().to_string(), &e.to_string(), cfg);
                return 1;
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
                return 1;
            }
        };
        let compiled = lower_and_check(ast);
        let ir = &compiled.ir;
        source_typed_ir_blake3 = Some(ir.blake3_digest.clone());
        let mismatches = check_cert_source_binding(&certs, ir, src_path);
        if !mismatches.is_empty() {
            let first_blake3 = compute_cert_blake3(&certs[0]);
            if as_json {
                let payload = serde_json::json!({
                    "ok": false,
                    "accepted": false,
                    "both": both,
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
            return 1;
        }
    }

    if both {
        let root = match find_lean_root(lean_root_override) {
            Some(r) => r,
            None => {
                emit_io_error(
                    "verify-cert",
                    "E_LEAN_ROOT_INVALID: `--both` requires a Lean 4 workspace (`lean/` or `--lean-root <dir>`)",
                    cfg,
                );
                return 1;
            }
        };

        let mut reports: Vec<DifferentialCertReport> = Vec::with_capacity(certs.len());
        let mut rust_results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
        for cert in &certs {
            let r_res = check_certificate(cert, &CheckLimits::default());
            match verify_with_certcheck_and_lean(cert, &root) {
                Ok(diff) => {
                    rust_results.push(r_res);
                    reports.push(diff);
                }
                Err(err) => {
                    emit_io_error("verify-cert", &err, cfg);
                    return 1;
                }
            }
        }

        let all_agreed = reports.iter().all(|r| r.agreed);
        let all_accepted = reports.iter().all(|r| r.rust_ok && r.lean_ok);
        let total_rust_us: u64 = reports.iter().map(|r| r.rust_elapsed_us).sum();
        let total_lean_ms: u64 = reports.iter().map(|r| r.lean_elapsed_ms).sum();
        let first = &reports[0];
        let first_rust = &rust_results[0];

        let exit_code = if !all_agreed {
            5
        } else if all_accepted {
            0
        } else {
            1
        };

        if as_json {
            let payload = serde_json::json!({
                "ok": all_agreed && all_accepted,
                "accepted": all_accepted,
                "both": true,
                "source_bound": source_path.is_some(),
                "source_matched": source_path.is_some(),
                "source_path": source_path.map(|p| p.display().to_string()),
                "source_typed_ir_blake3": source_typed_ir_blake3,
                "rust_ok": reports.iter().all(|r| r.rust_ok),
                "lean_ok": reports.iter().all(|r| r.lean_ok),
                "agreed": all_agreed,
                "parity_status": if all_agreed { "PARITY_OK" } else { E_CERTCHECK_LEAN_DIVERGENCE },
                "cert_blake3": first.cert_blake3,
                "rust_elapsed_us": total_rust_us,
                "lean_elapsed_ms": total_lean_ms,
                "diagnostic_code": if !all_agreed {
                    Some(E_CERTCHECK_LEAN_DIVERGENCE.to_string())
                } else {
                    first_rust.diagnostic_code.clone()
                },
                "reject_reason": first_rust.reject_reason,
                "differential": reports,
                "results": rust_results,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).unwrap_or_default()
            );
        } else {
            let status_label = if !all_agreed {
                cfg.crimson(E_CERTCHECK_LEAN_DIVERGENCE)
            } else if all_accepted {
                cfg.emerald("✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)")
            } else {
                cfg.crimson("✗ REJECTED (1-to-1 PARITY)")
            };
            let mut lines = vec![
                format!("File     {}", cfg.bold(&cert_path.display().to_string())),
                format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
                format!("Verdict  {status_label}"),
                format!(
                    "Latency  proofoven-certcheck: {total_rust_us} µs  ·  live Lean 4: {total_lean_ms} ms"
                ),
            ];
            if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
                lines.push(format!(
                    "Source   {} (✓ bound to TypedIR {})",
                    cfg.bold(&sp.display().to_string()),
                    cfg.cyan(short_digest(sb))
                ));
            }
            for (idx, diff) in reports.iter().enumerate() {
                lines.push(format!(
                    "  cert[{idx}] rust_ok={} lean_ok={} agreed={} blake3={}",
                    diff.rust_ok,
                    diff.lean_ok,
                    diff.agreed,
                    short_digest(&diff.cert_blake3)
                ));
                for r in &diff.rust_reasons {
                    lines.push(format!("    reason: {r}"));
                }
            }
            let border = if all_agreed && all_accepted {
                (52, 211, 153)
            } else {
                cfg.verdict_border_rgb(OvenVerdict::Burnt)
            };
            print!(
                "{}",
                render_card(
                    "ProofOven Verify-Cert (Dual-Certified: Rust + Lean 4)",
                    if all_agreed && all_accepted {
                        "✓ PARITY ACCEPTED"
                    } else if !all_agreed {
                        E_CERTCHECK_LEAN_DIVERGENCE
                    } else {
                        "✗ PARITY REJECTED"
                    },
                    &[lines],
                    cfg,
                    Some(border),
                )
            );
        }
        return exit_code;
    }

    // Pure-Rust `proofoven-certcheck` verification (sub-millisecond, zero Lean required)
    let mut results: Vec<CertCheckResult> = Vec::with_capacity(certs.len());
    let mut latencies_us: Vec<u64> = Vec::with_capacity(certs.len());
    for cert in &certs {
        let t0 = Instant::now();
        let res = check_certificate(cert, &CheckLimits::default());
        latencies_us.push(t0.elapsed().as_micros() as u64);
        results.push(res);
    }

    let all_accepted = results.iter().all(|r| r.accepted);
    let total_us: u64 = latencies_us.iter().sum();
    let first = &results[0];

    if as_json {
        let payload = serde_json::json!({
            "ok": all_accepted,
            "accepted": all_accepted,
            "both": false,
            "source_bound": source_path.is_some(),
            "source_matched": source_path.is_some(),
            "source_path": source_path.map(|p| p.display().to_string()),
            "source_typed_ir_blake3": source_typed_ir_blake3,
            "cert_blake3": first.cert_blake3,
            "rust_elapsed_us": total_us,
            "hops_checked": results.iter().map(|r| r.hops_checked).sum::<usize>(),
            "lrat_proofs_checked": results.iter().map(|r| r.lrat_proofs_checked).sum::<usize>(),
            "diagnostic_code": results.iter().find_map(|r| r.diagnostic_code.clone()),
            "reject_reason": results.iter().find_map(|r| r.reject_reason.clone()),
            "results": results,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&payload).unwrap_or_default()
        );
    } else {
        let mut lines = vec![
            format!("File     {}", cfg.bold(&cert_path.display().to_string())),
            format!("Digest   {}", cfg.cyan(&first.cert_blake3)),
            format!(
                "Verdict  {} ({total_us} µs, {} cert(s))",
                if all_accepted {
                    cfg.emerald("✓ ACCEPTED (Rust-Checked)")
                } else {
                    cfg.crimson("✗ REJECTED")
                },
                results.len()
            ),
        ];
        if let (Some(sp), Some(sb)) = (source_path, source_typed_ir_blake3.as_deref()) {
            lines.push(format!(
                "Source   {} (✓ bound to TypedIR {})",
                cfg.bold(&sp.display().to_string()),
                cfg.cyan(short_digest(sb))
            ));
        }
        for (idx, res) in results.iter().enumerate() {
            if let Some(reason) = &res.reject_reason {
                lines.push(format!("  cert[{idx}] rejected: {reason}"));
            } else {
                lines.push(format!(
                    "  cert[{idx}] accepted ({} hop(s), {} LRAT proof(s))",
                    res.hops_checked, res.lrat_proofs_checked
                ));
            }
        }
        print!(
            "{}",
            render_card(
                "ProofOven Verify-Cert (Rust-Checked: proofoven-certcheck)",
                if all_accepted {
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

    if all_accepted { 0 } else { 1 }
}
