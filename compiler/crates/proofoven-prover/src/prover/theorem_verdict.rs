use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::{Level, Span, TheoremHeaders};

use crate::bound_algebra::BoundExpr;
use crate::types::{ComplexityEstimate, HopStatus, SecurityRegime, TheoremProofReport};

use super::context::ProofContext;
use super::theorem_headers::HeaderCheckOutput;
use super::theorem::TheoremAccum;

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn finalize_theorem_report(
        &self,
        name: &str,
        _headers: &TheoremHeaders,
        span: Span,
        hdr: HeaderCheckOutput,
        summed_bound: BoundExpr,
        qualify_sim_claim: bool,
        bound_algebra_valid: bool,
        regime: SecurityRegime,
        complexity: Option<ComplexityEstimate>,
        est_has_hard_issue: bool,
        acc: TheoremAccum,
    ) -> TheoremProofReport {
        let HeaderCheckOutput {
            scheme_notion_claim,
            claimed_bound_str,
            sim_claim_candidate,
            linkage_note,
            ..
        } = hdr;
        let TheoremAccum {
            mut diags,
            hops,
            admit_count,
            has_failure,
            mut has_underbaked,
            has_weak_hop,
            ..
        } = acc;
        let mut has_weak = has_weak_hop;
        if let Some(est) = &complexity {
            let unmodeled_components: Vec<&str> = est
                .components
                .iter()
                .filter(|c| c.status.is_unmodeled())
                .map(|c| c.assumption.as_str())
                .collect();
            if !unmodeled_components.is_empty() {
                has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "theorem '{name}' contains unmodeled bound term(s) ({}); cannot determine concrete bit-security",
                            unmodeled_components.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(
                        "Rewrite the bound using supported algebraic/polynomial forms (e.g. `q_V^2 / 2^128` or `Adv(ASSUMP)`).",
                    ),
                );
            }
            let has_hard_unestablished_component = est
                .components
                .iter()
                .any(|c| c.status.is_hard_unestablished());
            let all_unestablished = !est.components.is_empty()
                && !has_hard_unestablished_component
                && est
                    .components
                    .iter()
                    .all(|c| !c.conditional_on.is_empty());
            // G14 (RT-7-1): A concrete keyspace cap derived from a declared assumption's
            // Real/Ideal games (e.g. `k <-$ Bits(1)`) establishes a genuine attack bound
            // even when the assumption argument is a user-defined primitive.
            let has_concrete_game_key_cap = est
                .components
                .iter()
                .any(|c| c.key_cap_derived && !c.meets_target);
            let only_unmodeled_below_target = !unmodeled_components.is_empty()
                && est
                    .components
                    .iter()
                    .all(|c| c.status.is_unmodeled() || c.meets_target);
            if est.regime != SecurityRegime::PerfectIT
                && !only_unmodeled_below_target
                && (!all_unestablished || has_concrete_game_key_cap)
                && !est.meets_target
                && est.overall_provable_bits + 1e-9 < est.target_bits
            {
                has_weak = true;
                let tightness_collapse = est.components.iter().any(|c| {
                    let direct = if est.quantum_mode {
                        c.direct_quantum_bits.unwrap_or(0.0)
                    } else {
                        c.direct_classical_bits
                    };
                    let prov = if est.quantum_mode {
                        c.provable_quantum_bits.unwrap_or(0.0)
                    } else {
                        c.provable_classical_bits
                    };
                    let loss = direct - prov;
                    loss > 0.0
                        && direct + 4.0 >= est.target_bits
                        && prov + 1e-6 < est.target_bits
                });
                let (code, cause, msg) = if tightness_collapse {
                    (
                        "E_COMPLEX_TIGHTNESS_COLLAPSE",
                        BurnCause::TightnessCollapse,
                        format!(
                            "theorem '{name}' suffers tightness collapse: provable {:.1} b < target {:.1} b (bottleneck: {}, gap: {:.1} b)",
                            est.overall_provable_bits, est.target_bits, est.bottleneck, est.tightness_gap_bits
                        ),
                    )
                } else {
                    (
                        "E_COMPLEX_BELOW_TARGET",
                        BurnCause::WeakBitSecurity,
                        format!(
                            "theorem '{name}' falls below target security: provable {:.1} b < target {:.1} b (bottleneck: {})",
                            est.overall_provable_bits, est.target_bits, est.bottleneck
                        ),
                    )
                };
                let mut d = DiagnosticEnvelope::error(code, OvenVerdict::BurntWeak, span, msg)
                    .with_cause(cause);
                for tip in &est.param_fix_suggestions {
                    d = d.with_repair(tip.clone());
                }
                diags.push(d);
            } else if est.regime != SecurityRegime::PerfectIT
                && !only_unmodeled_below_target
                && (!all_unestablished || has_concrete_game_key_cap)
                && !est.meets_target
                && !est_has_hard_issue
                && !has_underbaked
                && !has_failure
            {
                has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "theorem '{name}' meets numeric bound ({:.1} b >= target {:.1} b) but contains an unverified/unmodeled assumption component (bottleneck: {})",
                            est.overall_provable_bits, est.target_bits, est.bottleneck
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Replace or properly declare the unmodeled assumption component."),
                );
            }
        }

        // Opus:RT-1-9, DS:EXT-GW5-157, Kimi:RT-1-25, Kimi:RT-1-41:
        // Never allow any theorem with an `Inconclusive` hop to reach `Baked` / `Proofed`
        // unless we are at `Level::L3` AND backed by an active Stage-4 V3 claim.
        let has_inconclusive_hop = hops.iter().any(|h| h.status == HopStatus::Inconclusive);
        let stage4_v3_backed =
            self.ir.level == Level::L3 && (scheme_notion_claim.is_some() || qualify_sim_claim);
        if has_inconclusive_hop && !stage4_v3_backed {
            has_underbaked = true;
            let inc_labels: Vec<String> = hops
                .iter()
                .filter(|h| h.status == HopStatus::Inconclusive)
                .map(|h| format!("{} ~> {} ({})", h.from_game, h.to_game, h.strategy))
                .collect();
            if !diags
                .iter()
                .any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC" && d.severity == Severity::Error)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "theorem '{name}' has inconclusive/deferred hop(s) [{}] that are not discharged by Stage 4 V3 certification at level {:?}",
                            inc_labels.join(", "),
                            self.ir.level
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Use level L3 with a valid Stage 4 V3 scheme-notion or simulator claim, or replace the deferred hop with a mechanically verified proof step."),
                );
            }
        }

        // Determine final verdict for this theorem/lemma:
        // Raw > Burnt > Underbaked > BurntWeak > ParBaked > Baked
        let has_raw = diags
            .iter()
            .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw);
        let verdict = if has_raw {
            OvenVerdict::Raw
        } else if has_failure {
            OvenVerdict::Burnt
        } else if has_underbaked {
            OvenVerdict::Underbaked
        } else if has_weak {
            OvenVerdict::BurntWeak
        } else if admit_count > 0 {
            OvenVerdict::ParBaked
        } else {
            OvenVerdict::Baked
        };

        let sim_claim = if qualify_sim_claim && !has_failure && !has_underbaked && admit_count == 0 {
            sim_claim_candidate
        } else {
            None
        };

        TheoremProofReport {
            theorem_name: name.to_string(),
            protocol_blake3: self.ir.blake3_digest.clone(),
            verdict,
            regime,
            claimed_bound: claimed_bound_str,
            summed_hop_bound: summed_bound.format_canonical(),
            bound_algebra_valid,
            hops,
            admit_count,
            complexity,
            linkage_note,
            scheme_notion_claim,
            sim_claim,
            diagnostics: diags,
        }
    }
}
