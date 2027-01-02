use crate::common::{to_json, wasm_level_name};
use crate::resolve_laws::{check_candidate_laws, collect_stub_laws, LawRejection};
use proofoven_ir::{
    lookup_primitive, resolve_primitive, resolve_program_stubs, BurnCause, DiagnosticEnvelope,
    OvenVerdict, PrimitiveKind, PrimitiveStatus, RejectedCandidate, ResolveOptions,
    ResolveOutcome, ResolveQuery, ThreatLevel,
};
use proofoven_syntax::parse;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct ResolvedStubJson {
    stub_name: String,
    query: ResolveQuery,
    outcome: ResolveOutcome,
    law_rejections: Vec<LawRejection>,
    using_flag: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
struct ResolveJsonReport {
    ok: bool,
    level: String,
    allow_legacy: bool,
    quantum: bool,
    entries: Vec<ResolvedStubJson>,
    emit_using: Vec<String>,
    diagnostics: Vec<DiagnosticEnvelope>,
    error: Option<String>,
}

/// Resolve constrained Pillar 6.6 `stub` declarations in `.oven` source, returning
/// byte-identical deterministic JSON matching `oven resolve --json`.
pub(crate) fn resolve(src: &str, allow_legacy: bool, quantum: bool) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            let msg = errs
                .iter()
                .map(|e| e.message.clone())
                .collect::<Vec<_>>()
                .join("; ");
            return to_json(&ResolveJsonReport {
                ok: false,
                level: "L1".to_string(),
                allow_legacy,
                quantum,
                entries: Vec::new(),
                emit_using: Vec::new(),
                diagnostics: Vec::new(),
                error: Some(format!("Syntax error in .oven source: {msg}")),
            });
        }
    };

    let opts = ResolveOptions {
        allow_legacy,
        allow_combinators: true,
        require_runtime_backed: false,
        strict: false,
        auto_resolve: false,
    };
    let base_report = resolve_program_stubs(&ast, &opts);
    let mut stub_laws = BTreeMap::new();
    collect_stub_laws(&ast.items, &mut stub_laws);

    let mut entries = Vec::new();
    let mut emit_using = Vec::new();
    let mut diagnostics = Vec::new();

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

        // DEEP-AUX-13: Never advertise uncertified stdlib modules as "L3-certified".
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
        if let Some(laws) = stub_laws.get(&raw_entry.stub_name)
            && !laws.is_empty()
            && let ResolveOutcome::Resolved { candidates } = outcome
        {
            let mut surviving = Vec::new();
            for cand in candidates {
                match check_candidate_laws(&raw_entry.stub_name, &cand, laws) {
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
                            status: info.map(|i| i.status).unwrap_or(PrimitiveStatus::Recommended),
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

        match &outcome {
            ResolveOutcome::Resolved { candidates } => {
                if let Some(top) = candidates.first() {
                    emit_using.push(format!("--using {}={}", raw_entry.stub_name, top.name));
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
        entries.push(ResolvedStubJson {
            stub_name: raw_entry.stub_name,
            query,
            outcome,
            law_rejections,
            using_flag,
        });
    }

    let ok = diagnostics.is_empty();
    to_json(&ResolveJsonReport {
        ok,
        level: wasm_level_name(base_report.level).to_string(),
        allow_legacy,
        quantum,
        entries,
        emit_using,
        diagnostics,
        error: None,
    })
}
