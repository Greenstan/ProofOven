use std::collections::BTreeSet;

use proofoven_syntax::{Level, SourceFile, TopDecl};

use super::catalog::CURATED_COMBINATORS;
use super::constraints::{decompose_constraints, AtomicConstraint, CandidateView};
use super::impossibility::check_theoretical_impossibility;
use super::query::{
    ProgramResolveReport, RejectedCandidate, ResolveOptions, ResolveOutcome, ResolveQuery,
    StubResolutionEntry,
};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::collect_all_top_decls;
use crate::primitives::{all_primitives, PrimitiveStatus};

// ---------------------------------------------------------------------------
// Exact Minimal Unsatisfiable Subset (MUS) Computation
// ---------------------------------------------------------------------------

fn pool_has_match(pool: &[CandidateView], constraints: &[AtomicConstraint]) -> bool {
    pool.iter()
        .any(|cand| constraints.iter().all(|c| c.satisfied_by(cand)))
}

/// Exact destructive MUS extraction: returns a subset-minimal set of constraints
/// that has 0 satisfying candidates in `pool`, while removing any single element
/// yields >= 1 satisfying candidate.
fn compute_exact_mus(pool: &[CandidateView], constraints: &[AtomicConstraint]) -> Vec<String> {
    if constraints.is_empty() || pool_has_match(pool, constraints) {
        return Vec::new();
    }
    let mut active: Vec<AtomicConstraint> = constraints.to_vec();
    let mut i = 0usize;
    while i < active.len() {
        let mut trial = Vec::with_capacity(active.len() - 1);
        trial.extend_from_slice(&active[..i]);
        trial.extend_from_slice(&active[i + 1..]);
        if !pool_has_match(pool, &trial) {
            active.remove(i);
        } else {
            i += 1;
        }
    }
    active.iter().map(AtomicConstraint::describe).collect()
}

// ---------------------------------------------------------------------------
// Core Deterministic Resolver
// ---------------------------------------------------------------------------

/// Deterministically resolve a property-directed [`ResolveQuery`] against the
/// stdlib primitive registry (and optionally curated combinators).
pub fn resolve_primitive(query: &ResolveQuery) -> ResolveOutcome {
    // 1. Theoretical impossibility gate (always checked first, upward-closed)
    if let Some(impossible) = check_theoretical_impossibility(query) {
        return impossible;
    }

    let constraints = decompose_constraints(query);

    // Build primary candidate pool
    let mut primary_pool: Vec<CandidateView> = all_primitives()
        .iter()
        .filter(|p| query.allow_legacy || p.status == PrimitiveStatus::Recommended)
        .map(CandidateView::from_primitive)
        .collect();

    if query.allow_combinators {
        primary_pool.extend(
            CURATED_COMBINATORS
                .iter()
                .map(CandidateView::from_combinator),
        );
    }

    // 2. Hard-constraint filter
    let mut matched: Vec<&CandidateView> = primary_pool
        .iter()
        .filter(|cand| constraints.iter().all(|c| c.satisfied_by(cand)))
        .collect();

    if !matched.is_empty() {
        // 3. Deterministic transparent ranker
        matched.sort_by_key(|c| c.rank_key());
        let candidates = matched
            .into_iter()
            .enumerate()
            .map(|(idx, c)| c.to_ranked(idx + 1))
            .collect();
        return ResolveOutcome::Resolved { candidates };
    }

    // 4. Three-way unsatisfiable diagnosis: check LegacyOnly before NoMatch
    if !query.allow_legacy {
        let legacy_pool: Vec<CandidateView> = all_primitives()
            .iter()
            .filter(|p| p.status != PrimitiveStatus::Recommended)
            .map(CandidateView::from_primitive)
            .collect();
        let mut legacy_matched: Vec<&CandidateView> = legacy_pool
            .iter()
            .filter(|cand| constraints.iter().all(|c| c.satisfied_by(cand)))
            .collect();
        if !legacy_matched.is_empty() {
            legacy_matched.sort_by_key(|c| c.rank_key());
            let names: Vec<&str> = legacy_matched.iter().map(|c| c.name).collect();
            let legacy_candidates = legacy_matched
                .into_iter()
                .enumerate()
                .map(|(idx, c)| c.to_ranked(idx + 1))
                .collect();
            return ResolveOutcome::LegacyOnly {
                code: "E_RESOLVE_LEGACY_ONLY".to_string(),
                legacy_candidates,
                reason: format!(
                    "No recommended primitive satisfies this query; matches exist only in legacy/broken primitives ({}). Pass --allow-legacy (or @allow(legacy_primitive)) only for educational/cryptanalysis scenarios.",
                    names.join(", ")
                ),
            };
        }
    }

    // 5. NoMatch: exact MUS + near-miss rejection diagnostics
    let minimal_unsat_subset = compute_exact_mus(&primary_pool, &constraints);

    let mut scored_misses: Vec<(usize, &CandidateView, Vec<String>)> = primary_pool
        .iter()
        .map(|cand| {
            let failed: Vec<String> = constraints
                .iter()
                .filter(|c| !c.satisfied_by(cand))
                .map(AtomicConstraint::describe)
                .collect();
            (failed.len(), cand, failed)
        })
        .collect();
    scored_misses.sort_by_key(|(n_fail, cand, _)| (*n_fail, cand.rank_key()));

    let min_fail = scored_misses.first().map(|(n, _, _)| *n).unwrap_or(0);
    let mut rejected_near_misses: Vec<RejectedCandidate> = Vec::new();
    let mut seen_signatures: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut overflow: Vec<RejectedCandidate> = Vec::new();

    for (n, cand, failed_constraints) in scored_misses {
        if n > min_fail.saturating_add(1) {
            break;
        }
        let rec = RejectedCandidate {
            name: cand.name.to_string(),
            kind: cand.kind,
            is_combinator: cand.is_combinator,
            status: cand.status,
            failed_constraints: failed_constraints.clone(),
        };
        // Prioritize covering each distinct failed-constraint signature among closest misses
        // so domain-matched near misses (e.g., BLS12_381 failing only threat(QPT)) are always shown.
        if seen_signatures.insert(failed_constraints) {
            rejected_near_misses.push(rec);
        } else {
            overflow.push(rec);
        }
        if rejected_near_misses.len() >= 8 {
            break;
        }
    }
    for rec in overflow {
        if rejected_near_misses.len() >= 5 {
            break;
        }
        rejected_near_misses.push(rec);
    }

    let reason = if minimal_unsat_subset.is_empty() {
        "No primitive in the stdlib catalog satisfies all constraints.".to_string()
    } else {
        format!(
            "No primitive in the stdlib catalog satisfies all constraints; minimal unsatisfiable subset: [{}]",
            minimal_unsat_subset.join(", ")
        )
    };

    ResolveOutcome::NoMatch {
        code: "E_RESOLVE_NO_MATCH".to_string(),
        minimal_unsat_subset,
        rejected_near_misses,
        reason,
    }
}

// ---------------------------------------------------------------------------
// Program-Level Stub Extraction & L3 Pinning Gate
// ---------------------------------------------------------------------------

/// Extract all constrained `TopDecl::Stub` declarations from a parsed `.oven` AST,
/// enforce L3 strict pinning (`E_L3_UNPINNED_AUTO_RESOLVE`), and resolve each stub.
pub fn resolve_program_stubs(program: &SourceFile, opts: &ResolveOptions) -> ProgramResolveReport {
    let all_decls = collect_all_top_decls(&program.items);
    let level = all_decls
        .iter()
        .find_map(|d| match d.node {
            TopDecl::Level(lvl) => Some(lvl),
            _ => None,
        })
        .unwrap_or(Level::L1);

    let mut entries = Vec::new();
    let mut diagnostics = Vec::new();

    for decl in all_decls {
        if let TopDecl::Stub {
            name,
            ty,
            constraints,
            ..
        } = &decl.node
        {
            if constraints.is_empty() {
                continue;
            }

            if level == Level::L3 && opts.strict && opts.auto_resolve {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        "E_L3_UNPINNED_AUTO_RESOLVE",
                        OvenVerdict::Underbaked,
                        decl.span,
                        format!(
                            "L3 strict mode forbids auto-resolving unpinned stub '{name}'; pin a concrete primitive before L3 certification"
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(format!(
                        "Pin '{name}' to a concrete primitive (e.g., via `import std.crypto.<Prim>` or an explicit lockfile binding) before running L3 strict certification."
                    )),
                );
            }

            let query = ResolveQuery::from_stub(name, ty.as_ref(), constraints, opts);
            let outcome = resolve_primitive(&query);

            match &outcome {
                ResolveOutcome::Resolved { .. } => {}
                ResolveOutcome::Impossible {
                    code,
                    theorem_ref,
                    reason,
                } => {
                    diagnostics.push(
                        DiagnosticEnvelope::error(
                            code.clone(),
                            OvenVerdict::Burnt,
                            decl.span,
                            format!(
                                "stub '{name}' specifies a theoretically impossible primitive ({theorem_ref}): {reason}"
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
                            decl.span,
                            format!("stub '{name}': {reason}"),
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
                        decl.span,
                        format!("stub '{name}': {reason}"),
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

            entries.push(StubResolutionEntry {
                stub_name: name.clone(),
                span: decl.span,
                query,
                outcome,
            });
        }
    }

    ProgramResolveReport {
        level,
        entries,
        diagnostics,
    }
}
