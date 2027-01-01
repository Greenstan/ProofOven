use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{parse_corruption_threshold, BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, Span, TheoremHeaders};

use crate::bound_algebra::BoundExpr;
use crate::types::HopVerification;

use super::context::ProofContext;
use super::theorem::TheoremAccum;
use super::helpers_decls::endpoint_model_name;
use super::helpers_builtins::extract_claim_game_endpoints;
use super::helpers_params::claim_is_syntactically_reflexive;

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_theorem_endpoints(
        &self,
        name: &str,
        is_lemma: bool,
        headers: &TheoremHeaders,
        span: Span,
        is_l3: bool,
        saw_case: bool,
        top_bound: BoundExpr,
        case_bounds: &[BoundExpr],
        covered_corrupt_parties: &BTreeSet<String>,
        has_corrupt_case_branch: bool,
        all_case_labels: &[String],
        acc: &mut TheoremAccum,
    ) -> BoundExpr {
        let hops = &acc.hops;
        let hop_is_synthetic = &acc.hop_is_synthetic;
        let has_failure = &mut acc.has_failure;
        let has_underbaked = &mut acc.has_underbaked;
        let admit_count = &mut acc.admit_count;
        let diags = &mut acc.diags;
        // R3-PRV-08: Top-level hops execute sequentially BEFORE any `case` split,
        // so the total advantage bound is `top_bound + max(case_bounds)`, NEVER `max(top_bound, case_bounds)`!
        let summed_bound = if saw_case {
            top_bound.add(&BoundExpr::max_all(case_bounds))
        } else {
            top_bound
        };

        // R3-PRV-02 + DS:EXT-GW5-229: Bind hop chains to `claim: LHS <op> RHS` and enforce
        // adjacent continuity without exempting literal user games named `"Start"` or `"Goal"`.
        if let Some(claim) = &headers.claim {
            if let Some((claim_lhs, claim_rhs)) = extract_claim_game_endpoints(&claim.node) {
                let mut by_case: BTreeMap<String, Vec<(usize, &HopVerification)>> =
                    BTreeMap::new();
                for (i, h) in hops.iter().enumerate() {
                    by_case.entry(h.case_name.clone()).or_default().push((i, h));
                }
                let check_chain_continuity =
                    |chain: &[(usize, &HopVerification)],
                     diags: &mut Vec<DiagnosticEnvelope>,
                     has_failure: &mut bool| {
                        for w in chain.windows(2) {
                            let (prev_idx, prev) = w[0];
                            let (next_idx, next) = w[1];
                            if hop_is_synthetic.get(prev_idx).copied().unwrap_or(false)
                                || hop_is_synthetic.get(next_idx).copied().unwrap_or(false)
                            {
                                continue;
                            }
                            if prev.to_game != next.from_game {
                                *has_failure = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_HOP_DISCONTINUITY",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "disconnected hop chain in '{name}' ({}): '{}' ends at '{}' but next hop starts at '{}'",
                                            prev.case_name, prev.from_game, prev.to_game, next.from_game
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair(format!(
                                        "Ensure adjacent hops connect (`{} ~> {}`).",
                                        prev.to_game, next.from_game
                                    )),
                                );
                            }
                        }
                    };

                if !saw_case {
                    let main_hops: Vec<(usize, &HopVerification)> =
                        by_case.get("main").cloned().unwrap_or_default();
                    let explicit_hops: Vec<(usize, &HopVerification)> = main_hops
                        .iter()
                        .copied()
                        .filter(|(i, _)| !hop_is_synthetic.get(*i).copied().unwrap_or(false))
                        .collect();
                    if !explicit_hops.is_empty() {
                        check_chain_continuity(&explicit_hops, diags, has_failure);
                        let first_from = &explicit_hops[0].1.from_game;
                        let last_to = &explicit_hops[explicit_hops.len() - 1].1.to_game;
                        let endpoints_ok =
                            (*first_from == claim_lhs && *last_to == claim_rhs)
                                || (*first_from == claim_rhs && *last_to == claim_lhs);
                        if !endpoints_ok {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    format!(
                                        "hop chain in '{name}' connects '{first_from} ~> ... ~> {last_to}', which does not match claimed endpoints '{claim_lhs}' and '{claim_rhs}'"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(format!(
                                    "Start the hop chain at '{claim_lhs}' and end at '{claim_rhs}'."
                                )),
                            );
                        }
                    }
                } else {
                    let main_hops: Vec<(usize, &HopVerification)> = by_case
                        .get("main")
                        .cloned()
                        .unwrap_or_default()
                        .into_iter()
                        .filter(|(i, _)| !hop_is_synthetic.get(*i).copied().unwrap_or(false))
                        .collect();
                    if !main_hops.is_empty() {
                        check_chain_continuity(&main_hops, diags, has_failure);
                        if main_hops[0].1.from_game != claim_lhs {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    format!(
                                        "top-level hop chain in '{name}' starts at '{}', expected claim LHS '{claim_lhs}'",
                                        main_hops[0].1.from_game
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified),
                            );
                        }
                    }
                    let expected_case_start = main_hops
                        .last()
                        .map(|(_, h)| h.to_game.as_str())
                        .unwrap_or(claim_lhs.as_str());
                    let mut any_case_continues_from_main = false;
                    let mut reported_empty_case_mismatch = false;
                    let mut checked_case_labels: BTreeSet<String> = BTreeSet::new();
                    for cname in all_case_labels {
                        if !checked_case_labels.insert(cname.clone()) {
                            continue;
                        }
                        let chain_opt = by_case.get(cname);
                        let explicit: Vec<(usize, &HopVerification)> = chain_opt
                            .map(|chain| {
                                chain
                                    .iter()
                                    .copied()
                                    .filter(|(i, _)| {
                                        !hop_is_synthetic.get(*i).copied().unwrap_or(false)
                                    })
                                    .collect()
                            })
                            .unwrap_or_default();
                        if !explicit.is_empty() {
                            check_chain_continuity(&explicit, diags, has_failure);
                            let cf = &explicit[0].1.from_game;
                            let ct = &explicit[explicit.len() - 1].1.to_game;
                            if cf.as_str() == expected_case_start {
                                any_case_continues_from_main = true;
                            }
                            if cf.as_str() != expected_case_start && cf.as_str() != claim_lhs.as_str() {
                                *has_failure = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_HOP_DISCONTINUITY",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "case '{cname}' in '{name}' starts at '{cf}', expected '{expected_case_start}'"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified),
                                );
                            }
                            if ct.as_str() != claim_rhs.as_str() {
                                *has_failure = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_ENDPOINT_MISMATCH",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "case '{cname}' in '{name}' ends at '{ct}', expected claim RHS '{claim_rhs}'"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified),
                                );
                            }
                        } else if chain_opt.is_none_or(|c| c.is_empty())
                            && expected_case_start != claim_rhs.as_str()
                        {
                            // RT3-7-1: An empty `case` block cannot bypass endpoint checking!
                            // Without case hops, this branch stops at `expected_case_start`.
                            *has_failure = true;
                            reported_empty_case_mismatch = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    format!(
                                        "case '{cname}' in '{name}' ends at '{expected_case_start}' with no hops reaching claim RHS '{claim_rhs}'"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(format!(
                                    "Add hops in case '{cname}' connecting '{expected_case_start}' to '{claim_rhs}'."
                                )),
                            );
                        }
                    }
                    // RT3-7-1: If top-level `main_hops` is non-empty and NO case continues from
                    // `main_hops.last().to_game`, then `main_hops` itself MUST reach `claim_rhs`!
                    if !main_hops.is_empty()
                        && !any_case_continues_from_main
                        && !reported_empty_case_mismatch
                        && expected_case_start != claim_rhs.as_str()
                    {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                claim.span,
                                format!(
                                    "top-level hop chain in '{name}' ends at '{expected_case_start}', expected claim RHS '{claim_rhs}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "End the top-level hop chain at '{claim_rhs}' or continue from '{expected_case_start}' in each case branch."
                            )),
                        );
                    }
                }
            }
        }

        // Spec 14 PRF-01: Reject unproved theorems/lemmas with empty proof and non-identical endpoints.
        if hops.is_empty() && !claim_is_syntactically_reflexive(headers.claim.as_ref()) {
            if is_l3 {
                *has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_EMPTY_PROOF",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "{} '{}' has an empty proof block with non-identical claim endpoints",
                            if is_lemma { "lemma" } else { "theorem" },
                            name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Provide a complete proof hop chain connecting the claim endpoints, or bake at L2 while drafting."),
                );
            } else {
                // At L2 and below, mark PAR-BAKED (never BAKED for an empty proof).
                *admit_count += 1;
            }
        }

        // Spec 15 F5: Corruption-case coverage derived from `threat` for `P realizes F`.
        if let Some(claim) = &headers.claim {
            if let Expr::Realizes { proto, func } = &claim.node {
                let proto_name = endpoint_model_name(&proto.node);
                let func_name = endpoint_model_name(&func.node);

                // DS:EXT-GW5-139: Reject protocol declaring `realizes OtherF` when claiming `P realizes F`.
                if let Some(Some(declared_func)) = self.protocol_realizes.get(&proto_name) {
                    if declared_func != &func_name {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                claim.span,
                                format!(
                                    "protocol '{proto_name}' declares `realizes {declared_func}`, which does not match theorem claim '{proto_name} realizes {func_name}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Update `protocol {proto_name} realizes {func_name}:` or fix the theorem claim to '{proto_name} realizes {declared_func}'."
                            )),
                        );
                    }
                }

                let parties = self
                    .protocol_parties
                    .get(&proto_name)
                    .filter(|ps| !ps.is_empty())
                    .or_else(|| {
                        self.functionality_parties
                            .get(&func_name)
                            .filter(|ps| !ps.is_empty())
                    });
                let threat_str = headers
                    .threat
                    .as_deref()
                    .or_else(|| self.protocol_threats.get(&proto_name).map(String::as_str));

                if let (Some(party_list), Some(t_str)) = (parties, threat_str) {
                    let requires_corrupt_coverage = match parse_corruption_threshold(t_str) {
                        Some((t, _n)) => t >= 1,
                        None => {
                            let low = t_str.to_ascii_lowercase();
                            low.contains("malicious")
                                || low.contains("semi-honest")
                                || low.contains("semihonest")
                                || low.contains("covert")
                                || low.contains("byzantine")
                                || low.contains("active")
                                || low.contains("adaptive")
                                || low.contains("mobile")
                        }
                    };
                    // R3-PRV-08: Always enforce per-party corruption coverage when threat requires it —
                    // never bypass when `case corrupt(...)` is omitted or uses wildcard `all`/`*`!
                    if requires_corrupt_coverage {
                        let _ = has_corrupt_case_branch;
                        let missing: Vec<&str> = party_list
                            .iter()
                            .map(String::as_str)
                            .filter(|p| !covered_corrupt_parties.contains(*p))
                            .collect();
                        if !missing.is_empty() {
                            let msg = format!(
                                "simulation theorem '{name}' ({proto_name} realizes {func_name}) is missing required `case corrupt(...)` branch(es) for party/parties: {} under threat '{t_str}'",
                                missing.join(", ")
                            );
                            if is_l3 {
                                *has_underbaked = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_MISSING_CORRUPT_CASE",
                                        OvenVerdict::Underbaked,
                                        claim.span,
                                        msg,
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair(format!(
                                        "Add `case corrupt({}) using Sim_{}:` to cover all corruptible parties.",
                                        missing[0], missing[0]
                                    )),
                                );
                            } else {
                                *admit_count += 1;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_MISSING_CORRUPT_CASE",
                                        OvenVerdict::ParBaked,
                                        claim.span,
                                        msg,
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair(format!(
                                        "Add `case corrupt({}) using Sim_{}:` to cover all corruptible parties.",
                                        missing[0], missing[0]
                                    )),
                                );
                            }
                        }
                    }
                }
            }
        }
        summed_bound
    }
}
