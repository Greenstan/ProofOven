use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{BinOp, Expr, ProofItem, Span, Spanned, TheoremHeaders};

use crate::bound_algebra::{format_expr_compact, BoundExpr};

use super::context::ProofContext;
use super::theorem_headers::HeaderCheckOutput;
use super::theorem::TheoremAccum;
use super::helpers_builtins::proof_has_reduce_hop;
use super::helpers_params::collect_non_exact_perfect_tactics;

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_theorem_sim_claims(
        &self,
        name: &str,
        headers: &TheoremHeaders,
        proof: &'a [Spanned<ProofItem>],
        _span: Span,
        hdr: &HeaderCheckOutput,
        defined_games: &BTreeSet<String>,
        summed_bound: &BoundExpr,
        acc: &mut TheoremAccum,
    ) -> bool {
        let assumption_cone = &hdr.assumption_cone;
        let is_l3 = hdr.is_l3;
        let scheme_notion_claim = &hdr.scheme_notion_claim;
        let claimed_expr = &hdr.claimed_expr;
        let claimed_bound_str = hdr.claimed_bound_str.as_str();
        let is_declared_sim_candidate = hdr.is_declared_sim_candidate;
        let hops = &acc.hops;
        let hop_is_synthetic = &acc.hop_is_synthetic;
        let admit_count = acc.admit_count;
        let has_failure = &mut acc.has_failure;
        let has_underbaked = &mut acc.has_underbaked;
        let diags = &mut acc.diags;
        // Spec 15 F3 / PRF-14 & Slice 3: `realizes` claims backed by declared `Protocol`,
        // `Functionality`, and isolated `Simulator` declarations with no F5/F6/secret-escape
        // errors hand off cleanly to Stage 4 `CoreV3Sim` via `sim_claim`. All other `realizes`
        // and `indiff` claims STILL fail closed as an explicit `admit`-equivalent gap!
        let qualify_sim_claim = is_declared_sim_candidate
            && !*has_failure
            && !*has_underbaked
            && admit_count == 0;
        // DS:EXT-GW5-154 & DS:EXT-GW5-194: Exhaustive claim-shape validation over all `Expr` / `BinOp` forms.
        if let Some(claim) = &headers.claim {
            self.validate_claim_shape_exhaustive(
                name,
                &claim.node,
                claim.span,
                qualify_sim_claim,
                scheme_notion_claim.as_ref(),
                defined_games,
                hops,
                hop_is_synthetic,
                assumption_cone,
                claimed_expr,
                summed_bound,
                &mut acc.admit_count,
                has_failure,
                has_underbaked,
                diags,
            );
        }

        // Step 2 — Typed indistinguishability operator semantic enforcement (`===`, `~=_s`, `~=_c`).
        if let Some(claim) = &headers.claim {
            if let Expr::Binary { op, .. } = &claim.node {
                let has_reduce = proof_has_reduce_hop(proof);
                match op {
                    BinOp::IndistPerf => {
                        let claimed_nonzero = claimed_expr.as_ref().is_some_and(|b| !b.is_zero());
                        let summed_nonzero = !summed_bound.is_zero();
                        let bad_perf_tactics =
                            collect_non_exact_perfect_tactics(proof, claim.span, is_l3);
                        let comp_assumps = self.collect_computational_assumptions_for_claim(
                            assumption_cone,
                            &claim.node,
                        );
                        if claimed_nonzero
                            || summed_nonzero
                            || has_reduce
                            || !bad_perf_tactics.is_empty()
                            || !comp_assumps.is_empty()
                        {
                            *has_failure = true;
                            if !comp_assumps.is_empty() {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_STAT_COMPUTATIONAL_ASSUMP",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' forbids computational assumption(s): {}",
                                            comp_assumps.join(", ")
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair("Remove computational assumptions for `===` (perfect indistinguishability must hold unconditionally against unbounded adversaries), or switch the claim operator to `~=_c`."),
                                );
                            }
                            if has_reduce {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_PERF_NONZERO_BOUND",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' forbids computational `by reduce` hops"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair("Use `bound: 0` with exact zero-loss rewrites (`by egg` / `by canonicalize`) for `===`, or switch the claim operator to `~=_s` / `~=_c`."),
                                );
                            }
                            if claimed_nonzero || summed_nonzero {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_PERF_NONZERO_BOUND",
                                        OvenVerdict::Burnt,
                                        claim.span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' requires zero bound (got claimed '{claimed_bound_str}', summed '{}')",
                                            summed_bound.format_canonical()
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair("Use `bound: 0` with exact zero-loss rewrites (`by egg` / `by canonicalize`) for `===`, or switch the claim operator to `~=_s` / `~=_c`."),
                                );
                            }
                            for (kind_name, tactic_span) in bad_perf_tactics {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_PERF_NONZERO_BOUND",
                                        OvenVerdict::Burnt,
                                        tactic_span,
                                        format!(
                                            "perfect indistinguishability claim (`===`) in '{name}' only accepts AST/rule-replay tactics (`egg` / `canonicalize`); found `{kind_name}`"
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified)
                                    .with_repair(
                                        "Replace the statistical/computational tactic with `by egg` or `by canonicalize`, or switch the claim operator to `~=_s` / `~=_c`.",
                                    ),
                                );
                            }
                        }
                    }
                    BinOp::IndistStat => {
                        // Spec 14 PRF-03: Check BOTH `headers.assuming` AND `headers.requires`,
                        // plus `requires`/`assuming` of any protocol linked by the claim!
                        let comp_assumps = self.collect_computational_assumptions_for_claim(
                            assumption_cone,
                            &claim.node,
                        );
                        let claimed_has_adv =
                            claimed_expr.as_ref().is_some_and(|b| !b.adv_terms.is_empty());
                        let summed_has_adv = !summed_bound.adv_terms.is_empty();
                        if !comp_assumps.is_empty()
                            || has_reduce
                            || claimed_has_adv
                            || summed_has_adv
                        {
                            *has_failure = true;
                            let detail = if !comp_assumps.is_empty() {
                                format!(
                                    "statistical indistinguishability claim (`~=_s`) in '{name}' forbids computational assumption(s): {}",
                                    comp_assumps.join(", ")
                                )
                            } else if has_reduce {
                                format!(
                                    "statistical indistinguishability claim (`~=_s`) in '{name}' forbids computational `by reduce` hops"
                                )
                            } else {
                                format!(
                                    "statistical indistinguishability claim (`~=_s`) in '{name}' forbids computational `Adv(...)` bound '{claimed_bound_str}'"
                                )
                            };
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_STAT_COMPUTATIONAL_ASSUMP",
                                    OvenVerdict::Burnt,
                                    claim.span,
                                    detail,
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair("Use `~=_c` for computational reductions, or remove computational assumptions/`reduce` hops and prove `~=_s` via `stat_tvd`/`renyi`/`bad_event`/`h_coeff`/`egg`/`canonicalize`/`indiff`."),
                            );
                        }
                    }
                    BinOp::IndistComp => {
                        if headers
                            .threat
                            .as_deref()
                            .is_some_and(|t| t.to_ascii_lowercase().contains("unbounded"))
                        {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_PROVER_COMP_UNBOUNDED_THREAT",
                                    claim.span,
                                    format!(
                                        "computational indistinguishability claim (`~=_c`) in '{name}' is paired with an unbounded adversary threat model"
                                    ),
                                )
                                .with_repair("Use `~=_s` or `===` for an unbounded (information-theoretic) adversary, or restrict `threat:` to PPT/QPT."),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }

        // Step 3 — Claim endpoint resolution for `L ~= R` / `~=_c` / `~=_s` / `===`.
        if let Some(claim) = &headers.claim {
            if let Expr::Binary {
                op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                lhs,
                rhs,
            } = &claim.node
            {
                for (side, ep) in [("left", lhs.as_ref()), ("right", rhs.as_ref())] {
                    if !self.is_defined_claim_endpoint(&ep.node, defined_games) {
                        let ep_str = format_expr_compact(&ep.node);
                        if is_l3 {
                            *has_underbaked = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_UNBOUND_GAME",
                                    OvenVerdict::Underbaked,
                                    ep.span,
                                    format!(
                                        "claim {side} endpoint '{ep_str}' in '{name}' does not resolve to any declared game, protocol, or simulator in scope"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `game {ep_str}:` (or a matching `protocol` / `simulator`) in scope."
                                )),
                            );
                        } else {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_PROVER_UNBOUND_GAME",
                                    ep.span,
                                    format!(
                                        "claim {side} endpoint '{ep_str}' in '{name}' is not bound to a declared game, protocol, or simulator"
                                    ),
                                )
                                .with_repair(format!(
                                    "Declare `game {ep_str}:` so endpoint equivalence can be checked mechanically."
                                )),
                            );
                        }
                    }
                }
            }
        }
        qualify_sim_claim
    }
}
