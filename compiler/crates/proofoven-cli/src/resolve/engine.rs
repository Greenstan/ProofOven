use super::law_check::check_candidate_laws;
use super::law_scope::collect_stub_laws;
use super::types::{
    FullResolveOutput, ResolveJsonReport, ResolvedStubJson, ResolvedStubWithSpan,
};
use crate::common::level_name;
use proofoven_ir::{
    lookup_primitive, resolve_primitive, resolve_program_stubs, BurnCause, DiagnosticEnvelope,
    OvenVerdict, PrimitiveKind, RejectedCandidate, ResolveOptions, ResolveOutcome, ThreatLevel,
};
use proofoven_syntax::{Level, SourceFile};
use std::collections::BTreeMap;

/// Deterministically resolve all constrained stubs in a `.oven` source string, applying
/// `--quantum` threat elevation and behavioral `law` checking in `proofoven-eval`.
pub fn resolve_source_full(
    source: &str,
    allow_legacy: bool,
    quantum: bool,
    strict: bool,
    auto_resolve: bool,
    require_runtime_backed: bool,
) -> FullResolveOutput {
    let ast = match proofoven_syntax::parse(source) {
        Ok(a) => a,
        Err(errs) => {
            let msg = errs
                .iter()
                .map(|e| e.message.clone())
                .collect::<Vec<_>>()
                .join("; ");
            return FullResolveOutput {
                level: Level::L1,
                spans: Vec::new(),
                json: ResolveJsonReport {
                    ok: false,
                    level: "L1".to_string(),
                    allow_legacy,
                    quantum,
                    entries: Vec::new(),
                    emit_using: Vec::new(),
                    diagnostics: Vec::new(),
                    error: Some(format!("Syntax error in .oven source: {msg}")),
                },
            };
        }
    };

    resolve_ast_full(
        &ast,
        allow_legacy,
        quantum,
        strict,
        auto_resolve,
        require_runtime_backed,
    )
}

pub fn resolve_ast_full(
    ast: &SourceFile,
    allow_legacy: bool,
    quantum: bool,
    strict: bool,
    auto_resolve: bool,
    require_runtime_backed: bool,
) -> FullResolveOutput {
    let opts = ResolveOptions {
        allow_legacy,
        allow_combinators: true,
        require_runtime_backed,
        strict,
        auto_resolve,
    };
    let base_report = resolve_program_stubs(ast, &opts);
    let mut stub_laws = BTreeMap::new();
    collect_stub_laws(&ast.items, &[], &mut stub_laws);

    let mut spans = Vec::new();
    let mut entries = Vec::new();
    let mut emit_using = Vec::new();
    let mut diagnostics = Vec::new();

    // Preserve L3 pinning diagnostics from `resolve_program_stubs`
    for d in &base_report.diagnostics {
        if d.code == "E_L3_UNPINNED_AUTO_RESOLVE" {
            diagnostics.push(d.clone());
        }
    }

    for raw_entry in base_report.entries {
        let mut query = raw_entry.query;
        let mut outcome = if quantum && matches!(query.threat, None | Some(ThreatLevel::Ppt)) {
            query.threat = Some(ThreatLevel::Qpt);
            resolve_primitive(&query)
        } else {
            raw_entry.outcome
        };

        // DEEP-AUX-13: Never claim uncertified/partial stdlib modules are "L3-certified".
        if let ResolveOutcome::Resolved { ref mut candidates } = outcome {
            for cand in candidates.iter_mut() {
                for note in cand.tradeoff_notes.iter_mut() {
                    if note.contains("L3-certified self-hosted .oven stdlib") {
                        *note = note.replace(
                            "L3-certified self-hosted .oven stdlib",
                            "self-hosted .oven stdlib (uncertified / V3 pending)",
                        );
                    }
                }
            }
        }

        let mut law_rejections = Vec::new();
        if let Some(law_ctx) = stub_laws.get(&raw_entry.stub_name)
            && !law_ctx.laws.is_empty()
            && let ResolveOutcome::Resolved { candidates } = outcome
        {
            let mut surviving = Vec::new();
            for cand in candidates {
                match check_candidate_laws(ast, &raw_entry.stub_name, &cand, law_ctx) {
                    Ok(()) => surviving.push(cand),
                    Err(rej) => law_rejections.push(rej),
                }
            }
            if surviving.is_empty() {
                let mut mus = Vec::new();
                for r in &law_rejections {
                    let tag = format!("law:{}", r.law_name);
                    if !mus.contains(&tag) {
                        mus.push(tag);
                    }
                }
                let rejected_near_misses: Vec<RejectedCandidate> = law_rejections
                    .iter()
                    .map(|r| {
                        let inputs_fmt = if r.inputs.is_empty() {
                            String::new()
                        } else {
                            let pairs: Vec<String> = r
                                .inputs
                                .iter()
                                .map(|(k, v)| format!("{k}={v}"))
                                .collect();
                            format!(" [counterexample: {}]", pairs.join(", "))
                        };
                        let info = lookup_primitive(&r.candidate);
                        RejectedCandidate {
                            name: r.candidate.clone(),
                            kind: info.map(|i| i.kind).unwrap_or(PrimitiveKind::Aead),
                            is_combinator: false,
                            status: info
                                .map(|i| i.status)
                                .unwrap_or(proofoven_ir::PrimitiveStatus::Recommended),
                            failed_constraints: vec![format!("{}{}", r.reason, inputs_fmt)],
                        }
                    })
                    .collect();
                outcome = ResolveOutcome::NoMatch {
                    code: "E_RESOLVE_NO_MATCH".to_string(),
                    minimal_unsat_subset: mus,
                    rejected_near_misses,
                    reason: format!(
                        "All runtime-backed candidates failed behavioral law check(s) for stub `{}`",
                        raw_entry.stub_name
                    ),
                };
            } else {
                for (idx, c) in surviving.iter_mut().enumerate() {
                    c.rank = idx + 1;
                }
                outcome = ResolveOutcome::Resolved {
                    candidates: surviving,
                };
            }
        }

        // Emit outcome diagnostics matching proofoven-ir codes
        match &outcome {
            ResolveOutcome::Resolved { candidates } => {
                if let Some(top) = candidates.first() {
                    let flag = format!("--using {}={}", raw_entry.stub_name, top.name);
                    emit_using.push(flag);
                }
            }
            ResolveOutcome::Impossible {
                code,
                theorem_ref,
                reason,
            } => {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        code.clone(),
                        OvenVerdict::Burnt,
                        raw_entry.span,
                        format!(
                            "stub '{}' specifies a theoretically impossible primitive ({theorem_ref}): {reason}",
                            raw_entry.stub_name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Relax the contradictory cryptographic requirements in the stub specification."),
                );
            }
            ResolveOutcome::LegacyOnly { code, reason, .. } => {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        code.clone(),
                        OvenVerdict::BurntWeak,
                        raw_entry.span,
                        format!("stub '{}': {reason}", raw_entry.stub_name),
                    )
                    .with_cause(BurnCause::WeakBitSecurity)
                    .with_repair("Upgrade the stub requirements to match a modern Recommended primitive, or pass --allow-legacy for educational analysis."),
                );
            }
            ResolveOutcome::NoMatch {
                code,
                minimal_unsat_subset,
                reason,
                ..
            } => {
                let mut d = DiagnosticEnvelope::error(
                    code.clone(),
                    OvenVerdict::Underbaked,
                    raw_entry.span,
                    format!("stub '{}': {reason}", raw_entry.stub_name),
                )
                .with_cause(BurnCause::CapabilityGap);
                if !minimal_unsat_subset.is_empty() {
                    d = d.with_repair(format!(
                        "Relax at least one constraint in the minimal unsatisfiable subset: [{}]",
                        minimal_unsat_subset.join(", ")
                    ));
                }
                diagnostics.push(d);
            }
        }

        let using_flag = outcome
            .candidates()
            .first()
            .map(|top| format!("--using {}={}", raw_entry.stub_name, top.name));
        let entry = ResolvedStubJson {
            stub_name: raw_entry.stub_name,
            query,
            outcome,
            law_rejections,
            using_flag,
        };
        spans.push(ResolvedStubWithSpan {
            span: raw_entry.span,
            entry: entry.clone(),
        });
        entries.push(entry);
    }

    let ok = diagnostics.is_empty();
    let json = ResolveJsonReport {
        ok,
        level: level_name(base_report.level).to_string(),
        allow_legacy,
        quantum,
        entries,
        emit_using,
        diagnostics,
        error: None,
    };

    FullResolveOutput {
        level: base_report.level,
        spans,
        json,
    }
}

/// Produce byte-identical compact JSON matching `proofoven_wasm::resolve(src, allow_legacy, quantum)`.
pub fn resolve_source_json(source: &str, allow_legacy: bool, quantum: bool) -> String {
    let out = resolve_source_full(source, allow_legacy, quantum, false, false, false);
    serde_json::to_string(&out.json)
        .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#))
}
