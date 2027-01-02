use crate::common::{LoadedFile, level_name, metric_label};
use crate::render::RenderConfig;
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::AnalysisReport;
use proofoven_engines::{EngineRegistry, EngineVerdictKind};
use proofoven_ir::{ClaimAuditRecord, OvenVerdict, Severity, ToolchainAudit};
use proofoven_ir::audit_types::{StageAudit, StageRunStatus};
use proofoven_lean_bridge::V3AnyCert;
use proofoven_pipeline::{classify_theorem_provenance, reconcile_horizon_label};
use proofoven_prover::{CegisResult, InfoFlowReport};
use proofoven_syntax::Level;
use std::time::Instant;
use super::bake_emit_card::{BakeCardCtx, render_bake_card};
use super::bake_stage34::BakeStage34Result;
use super::certify_types::{format_v3_concrete_bits, honest_v3_trusted_base, v3_cert_assumptions};
use super::options::{BakeOptions, certify_verdict, theorem_linkage_note};
use super::symbolic::{SymbolicEnginePassOutput, symbolic_exit6_label};

pub(super) struct BakeFinalCtx<'a> {
    pub(super) loaded: &'a LoadedFile,
    pub(super) opts: &'a BakeOptions<'a>,
    pub(super) eff_level: Level,
    pub(super) start: Instant,
    pub(super) infoflow_report: &'a InfoFlowReport,
    pub(super) synthesized_sims: &'a [CegisResult],
    pub(super) analysis: &'a mut AnalysisReport,
    pub(super) claims: &'a proofoven_pipeline::ClaimSet,
    pub(super) l3_correct: &'a crate::scheme_correct::L3CorrectnessStore,
    pub(super) symbolic_pass: &'a Option<SymbolicEnginePassOutput>,
    pub(super) sym_explicit: bool,
    pub(super) auto_wiring: &'a Option<crate::resolve::AutoResolveWiring>,
    pub(super) suggested_primitives: &'a Option<Vec<crate::resolve::ResolvedStubJson>>,
    pub(super) property_seed_notice: &'a Option<String>,
    pub(super) stage_audits: &'a mut Vec<StageAudit>,
    pub(super) s34: BakeStage34Result,
    pub(super) cfg: &'a RenderConfig,
}

pub(super) fn emit_bake_final(ctx: BakeFinalCtx<'_>) -> i32 {
    let BakeFinalCtx {
        loaded,
        opts,
        eff_level,
        start,
        infoflow_report,
        synthesized_sims,
        analysis,
        claims,
        l3_correct,
        symbolic_pass,
        sym_explicit,
        auto_wiring,
        suggested_primitives,
        property_seed_notice,
        stage_audits,
        s34,
        cfg,
    } = ctx;
    let ir = &loaded.ir;
    let prover_report = &s34.prover_report;
    let final_verdict = s34.final_verdict;
    let all_diags = &s34.all_diags;
    let open_admits = s34.open_admits;
    let stage4 = &s34.stage4;
    let lean_cert = &stage4.lean_cert;
    let rust_cert_results = &stage4.rust_cert_results;
    let differential_reports = &stage4.differential_reports;
    let rust_certified = stage4.rust_certified;
    let v3_semantic_certified = stage4.v3_semantic_certified;
    let v3_outcomes = &stage4.v3_outcomes;
    let v3_lean_results = &stage4.v3_lean_results;
    let v3_lean_verified_indices = &stage4.v3_lean_verified_indices;
    let _lean_stage_note = &stage4.lean_stage_note;
    let emitted_lean_path = &s34.emitted_lean_path;
    let emitted_cert_path = &s34.emitted_cert_path;
    let complexities = &s34.complexities;
    // Certification gate: the only place a user-facing `✓ BAKED` can be awarded.
    // Spec 15 F1: `v3_semantic_certified` is `true` iff every theorem in this L3 file
    // passed V3 semantic Core certification (plus live Lean 4 when requested).
    let only_default_scheme_notions = ir.theorem_items.is_empty()
        && !claims.checked_default_notions.is_empty()
        && !claims.has_non_scheme_claims;
    // S17-A-01: Live Lean 4 was actually invoked & verified ONLY when `v3_lean_results`
    // is non-empty and every Lean 4 check succeeded with 0 forbidden axioms.
    let v3_live_lean_verified = !v3_lean_results.is_empty()
        && v3_lean_results
            .iter()
            .all(|r| r.accepted && r.forbidden_axioms.is_empty());

    let (gated_verdict, uncertified_reason) = certify_verdict(
        final_verdict,
        eff_level,
        lean_cert.as_ref(),
        rust_certified,
        only_default_scheme_notions,
        v3_semantic_certified,
        v3_live_lean_verified,
        opts.no_certify,
    );
    let final_verdict = gated_verdict;

    let mut v3_verdicts: Vec<serde_json::Value> = Vec::new();
    if v3_semantic_certified && matches!(final_verdict, OvenVerdict::Baked | OvenVerdict::Proofed) {
        for item in v3_outcomes {
            if let Some(ref cert) = item.outcome.certificate {
                let est = prover_report
                    .theorems
                    .iter()
                    .find(|t| t.theorem_name == item.theorem_name)
                    .and_then(|t| t.complexity.as_ref());
                let concrete_bits = match cert {
                    V3AnyCert::Simulation(_) if est.is_none() => "∞ (IT)".to_string(),
                    _ => format_v3_concrete_bits(est, opts.quantum),
                };
                let honest_tb = honest_v3_trusted_base(
                    &item.outcome.trusted_base,
                    v3_lean_verified_indices.contains(&item.theorem_index),
                );
                match cert {
                    V3AnyCert::IndCpaDdh(c) => {
                        v3_verdicts.push(serde_json::json!({
                            "theorem": c.theorem_name,
                            "kind": cert.kind_label(),
                            "proved": item.outcome.proved_statement,
                            "trusted_base": honest_tb,
                            "assumptions": vec![c.assumption_name.clone()],
                            "gaps": "none",
                            "concrete_bits": concrete_bits,
                            "core_blake3": c.core_blake3,
                            "cost_summary": c.cost_summary,
                            "trusted_instance": c.trusted_instance,
                        }));
                    }
                    _ => {
                        v3_verdicts.push(serde_json::json!({
                            "theorem": item.theorem_name,
                            "kind": cert.kind_label(),
                            "proved": item.outcome.proved_statement,
                            "trusted_base": honest_tb,
                            "assumptions": v3_cert_assumptions(cert),
                            "gaps": "none",
                            "concrete_bits": concrete_bits,
                            "core_blake3": cert.core_blake3(),
                        }));
                    }
                }
            }
        }
    }

    let v3_outcomes_json: Vec<serde_json::Value> = v3_outcomes.iter()
        .map(|item| {
            if let Some(ref s1) = item.outcome.slice1_outcome {
                serde_json::to_value(s1).unwrap_or(serde_json::Value::Null)
            } else {
                serde_json::to_value(&item.outcome).unwrap_or(serde_json::Value::Null)
            }
        })
        .collect();

    let mut linkage_notes: Vec<serde_json::Value> = Vec::new();
    for thm in &prover_report.theorems {
        if let Some(note) = theorem_linkage_note(
            thm,
            &prover_report.diagnostics,
            prover_report.theorems.len(),
        ) {
            linkage_notes.push(serde_json::json!({
                "theorem": thm.theorem_name,
                "note": note,
            }));
        }
    }
    if linkage_notes.is_empty() {
        for d in all_diags {
            if d.code == "W_PROVER_UNLINKED_GAMES" {
                linkage_notes.push(serde_json::json!({
                    "theorem": serde_json::Value::Null,
                    "note": d.message,
                }));
            }
        }
    }
    let first_linkage_note: Option<String> = linkage_notes
        .first()
        .and_then(|v| v.get("note").and_then(|n| n.as_str()).map(str::to_string));

    let certification_backend: &'static str = if final_verdict == OvenVerdict::Baked {
        stage4.cert_backend
    } else {
        "Uncertified"
    };

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let sym_exit_override = symbolic_pass.as_ref().and_then(|sp| {
        if sp.disagreement_or_replay_failed {
            Some(6)
        } else if sp.unavailable && sym_explicit {
            Some(3)
        } else if sp.model_illformed && sym_explicit {
            Some(1)
        } else {
            None
        }
    });
    let exit_code = sym_exit_override.unwrap_or_else(|| final_verdict.exit_code(opts.strict));
    let sym_exit6 = if exit_code == 6 {
        symbolic_pass.as_ref().map(symbolic_exit6_label)
    } else {
        None
    };
    reconcile_horizon_label(
        &mut analysis.horizon,
        final_verdict,
        all_diags.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        !analysis.witnesses.is_empty()
            || all_diags.iter().any(|d| d.severity == Severity::Error),
    );
    if let Some(lbl) = sym_exit6 {
        analysis.horizon.verdict_label = lbl.to_string();
    } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
        analysis.horizon.verdict_label = "ENGINE UNAVAILABLE".to_string();
    }

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, all_diags));
        return exit_code;
    }

    if cfg.is_json() {
        let stage = if sym_exit6.is_some() {
            "symbolic_engines"
        } else {
            match final_verdict {
                OvenVerdict::Burnt if lean_cert.as_ref().is_some_and(|c| !c.verified || !c.axiom_audit_clean) => "lean",
                OvenVerdict::Burnt if !rust_cert_results.is_empty() || !differential_reports.is_empty() => "certcheck",
                OvenVerdict::Burnt | OvenVerdict::Underbaked => "prover",
                OvenVerdict::BurntWeak => "complexity",
                _ => "certify",
            }
        };
        let json_verdict = match sym_exit6 {
            Some(lbl) => serde_json::Value::String(lbl.to_string()),
            None => serde_json::to_value(final_verdict).unwrap_or(serde_json::Value::Null),
        };
        stage_audits.push(
            if opts.no_certify || prover_report.theorems.is_empty() {
                StageAudit {
                    stage: "stage4_certcheck".to_string(),
                    status: StageRunStatus::Skipped {
                        reason: if opts.no_certify {
                            "--no-certify".to_string()
                        } else {
                            "no theorems to certify".to_string()
                        },
                    },
                    digest: None,
                    elapsed_ms: None,
                }
            } else {
                StageAudit {
                    stage: "stage4_certcheck".to_string(),
                    status: StageRunStatus::Ran,
                    digest: stage4.cert_blake3.clone(),
                    elapsed_ms: None,
                }
            },
        );
        stage_audits.push(
            if opts.no_lean || (!v3_live_lean_verified && lean_cert.is_none()) {
                StageAudit {
                    stage: "stage4_lean".to_string(),
                    status: StageRunStatus::Skipped {
                        reason: if opts.no_lean {
                            "--no-lean".to_string()
                        } else {
                            "live Lean verification did not run".to_string()
                        },
                    },
                    digest: None,
                    elapsed_ms: None,
                }
            } else {
                StageAudit {
                    stage: "stage4_lean".to_string(),
                    status: StageRunStatus::Ran,
                    digest: stage4.cert_blake3.clone(),
                    elapsed_ms: None,
                }
            },
        );
        let claim_provenance: Vec<ClaimAuditRecord> = prover_report
            .theorems
            .iter()
            .enumerate()
            .map(|(thm_idx, thm)| {
                let v3_digest = if v3_lean_verified_indices.contains(&thm_idx) {
                    v3_outcomes
                        .iter()
                        .find(|o| {
                            o.theorem_index == thm_idx
                                && o.outcome.rust_accepted
                                && !stage4.v3_failed_indices.contains(&thm_idx)
                        })
                        .and_then(|o| o.outcome.certificate.as_ref().map(|c| c.core_blake3()))
                } else {
                    None
                };
                let ext_engine = symbolic_pass.as_ref().and_then(|sp| {
                    sp.results.iter().find_map(|r| {
                        if r.verdict == EngineVerdictKind::Proved
                            && !r.experimental_badge
                            && !r.protocol_name.is_empty()
                            && thm.theorem_name == r.protocol_name
                        {
                            let (tool, ver) = if let Some(ref rep) = r.tamarin_report {
                                (rep.engine.as_str(), rep.version.as_deref())
                            } else if let Some(ref rep) = r.proverif_report {
                                (rep.engine.as_str(), rep.version.as_deref())
                            } else {
                                ("symbolic", None)
                            };
                            Some((tool, ver, Some(r.model_digest.as_str())))
                        } else {
                            None
                        }
                    })
                });
                let effective_thm_verdict = if thm.verdict == OvenVerdict::Baked
                    && final_verdict != OvenVerdict::Baked
                    && v3_digest.is_none()
                    && ext_engine.is_none()
                {
                    OvenVerdict::Proofed
                } else {
                    thm.verdict
                };
                ClaimAuditRecord {
                    target: thm.theorem_name.clone(),
                    claim: thm.claimed_bound.clone(),
                    verdict: effective_thm_verdict,
                    provenance: classify_theorem_provenance(
                        &thm.theorem_name,
                        effective_thm_verdict,
                        v3_digest,
                        ext_engine,
                    ),
                }
            })
            .collect();
        let toolchain_audit: Option<ToolchainAudit> = if sym_explicit
            || symbolic_pass.as_ref().is_some_and(|sp| !sp.results.is_empty())
            || !v3_lean_results.is_empty()
            || lean_cert.is_some()
        {
            Some(EngineRegistry::default().build_toolchain_audit())
        } else {
            None
        };
        let mut report_json = serde_json::json!({
            "ok": exit_code == 0,
            "stage": stage,
            "verdict": json_verdict,
            "certification_backend": certification_backend,
            "cert_schema_version": stage4.cert_schema_version,
            "v3_semantic_certified": v3_semantic_certified,
            "v3_verdicts": v3_verdicts,
            "v3_outcomes": v3_outcomes_json,
            "v3_lean_certs": v3_lean_results,
            "scheme_correctness": l3_correct.to_json(),
            "uncertified_reason": uncertified_reason,
            "linkage_note": first_linkage_note,
            "linkage_notes": linkage_notes,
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
            "checked_default_notions": claims.checked_default_notions,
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
            "property_seed_notice": property_seed_notice,
            "symbolic_engines": symbolic_pass,
        });
        if let Some(obj) = report_json.as_object_mut() {
            if let Ok(v) = serde_json::to_value(&*stage_audits) {
                obj.insert("stage_audits".to_string(), v);
            }
            if let Ok(v) = serde_json::to_value(&claim_provenance) {
                obj.insert("claim_provenance".to_string(), v);
            }
            if let Some(ta) = toolchain_audit {
                if let Ok(v) = serde_json::to_value(ta) {
                    obj.insert("toolchain_audit".to_string(), v);
                }
            }
        }
        cfg.print_json(&report_json);
        return exit_code;
    }
    render_bake_card(BakeCardCtx {
        loaded,
        opts,
        eff_level,
        final_verdict,
        exit_code,
        elapsed_ms,
        open_admits,
        prover_report,
        stage4,
        all_diags,
        infoflow_report,
        synthesized_sims,
        analysis,
        claims,
        l3_correct,
        symbolic_pass,
        sym_exit6,
        auto_wiring,
        suggested_primitives,
        property_seed_notice,
        complexities,
        uncertified_reason: uncertified_reason.as_deref(),
        certification_backend,
        cfg,
    })
}
