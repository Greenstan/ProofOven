use crate::common::{dedup_diagnostics, LoadedFile};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_prover::{ComplexityEstimate, ProverReport, SecurityRegime};
use proofoven_syntax::{Level, Span};
use std::path::Path;

pub(super) fn certify_and_gate_file_estimate(
    file: &Path,
    loaded: &LoadedFile,
    prover_report: &mut ProverReport,
) -> (Vec<ComplexityEstimate>, Vec<DiagnosticEnvelope>) {
    let mut stage4_diags = Vec::new();
    let mut v3_certified_indices = std::collections::BTreeSet::new();
    if loaded.ir.level == Level::L3 {
        let stage4_opts = crate::bake::Stage4CertOptions::default();
        let stem = file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("estimate");
        if let Ok(stage4) = crate::bake::certify_prover_report(
            &loaded.ir,
            &prover_report,
            loaded.ir.level,
            stem,
            &stage4_opts,
        ) {
            if !stage4.v3_failed_indices.is_empty() {
                for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
                    if stage4.v3_failed_indices.contains(&thm_idx) {
                        thm.verdict = OvenVerdict::Underbaked;
                    }
                }
                if matches!(
                    prover_report.verdict,
                    OvenVerdict::Baked
                        | OvenVerdict::Proofed
                        | OvenVerdict::NoClaims
                        | OvenVerdict::ParBaked
                ) {
                    prover_report.verdict = OvenVerdict::Underbaked;
                }
            }
            for o in &stage4.v3_outcomes {
                if o.outcome.rust_accepted
                    && o.outcome.certificate.is_some()
                    && !stage4.v3_failed_indices.contains(&o.theorem_index)
                {
                    v3_certified_indices.insert(o.theorem_index);
                }
            }
            crate::bake::apply_l3_cert_conditional_estimates(
                loaded.ir.level,
                stage4_opts.no_certify,
                prover_report,
                &stage4.v3_outcomes,
                &stage4.v3_failed_indices,
            );
            stage4_diags = stage4.diagnostics;
        }
    }
    // GW5 FAM-05 (Kimi:RT-1-25): A theorem whose prover verdict is `Underbaked` / `Raw` /
    // `Burnt` / `BurntWeak`, or that retains an uncertified `HopStatus::Inconclusive` hop,
    // MUST NOT report `meets_target = true` or `status: "MeetsTarget"`.
    let level_label = match loaded.ir.level {
        Level::L0 => "L0",
        Level::L1 => "L1",
        Level::L2 => "L2",
        Level::L3 => "L3",
    };
    for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
        let is_v3_certified = v3_certified_indices.contains(&thm_idx);
        let has_unverified_inconc = thm
            .hops
            .iter()
            .any(|h| h.status == proofoven_prover::HopStatus::Inconclusive)
            && !is_v3_certified;
        // GW5 FAM-24 (Kimi:RT-4-11): Explicit `by admit(...)` or omitted/empty proofs
        // must never report `meets_target: true`, `"MeetsTarget"`, or exit 0.
        // Complete 0-admit proofs (and L2 opaque `by reduce` steps without explicit admits)
        // emit `W_ESTIMATE_CONDITIONAL` in all formats while keeping exit 0 when numeric
        // security meets target.
        let has_explicit_admit_hop = thm.hops.iter().any(|h| {
            matches!(h.status, proofoven_prover::HopStatus::Admitted)
                && h.strategy.to_ascii_lowercase().contains("admit")
        });
        let has_admit_or_omitted =
            has_explicit_admit_hop || (thm.hops.is_empty() && thm.admit_count > 0);
        let unverified_verdict = matches!(
            thm.verdict,
            OvenVerdict::Underbaked | OvenVerdict::Raw | OvenVerdict::Burnt | OvenVerdict::BurntWeak
        );
        if has_unverified_inconc || has_admit_or_omitted {
            if matches!(
                thm.verdict,
                OvenVerdict::Baked
                    | OvenVerdict::Proofed
                    | OvenVerdict::NoClaims
                    | OvenVerdict::ParBaked
            ) {
                thm.verdict = OvenVerdict::Underbaked;
            }
            if matches!(
                prover_report.verdict,
                OvenVerdict::Baked
                    | OvenVerdict::Proofed
                    | OvenVerdict::NoClaims
                    | OvenVerdict::ParBaked
            ) {
                prover_report.verdict = OvenVerdict::Underbaked;
            }
        }
        if has_unverified_inconc {
            let bt = format!("`{}`", thm.theorem_name);
            let sq = format!("'{}'", thm.theorem_name);
            let already_has_err = stage4_diags.iter().any(|d| {
                d.severity == proofoven_ir::Severity::Error
                    && (d.message.contains(&bt) || d.message.contains(&sq))
            });
            if !already_has_err {
                let msg = if loaded.ir.level != Level::L3 {
                    format!(
                        "Theorem `{}` defers hop verification to Stage 4 CoreV3, which is disabled below level L3 (current level {level_label}); hops remain unverified.",
                        thm.theorem_name
                    )
                } else {
                    format!(
                        "Theorem `{}` retains inconclusive hop(s) that were not certified by Stage 4 CoreV3; security estimate is unverified.",
                        thm.theorem_name
                    )
                };
                stage4_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        msg,
                    )
                    .with_cause(proofoven_ir::BurnCause::CapabilityGap),
                );
            }
        }
        if has_admit_or_omitted && thm.complexity.is_none() {
            let admit_msg = if thm.hops.is_empty() && thm.admit_count > 0 {
                format!(
                    "Theorem `{}` has an omitted/empty proof ({} open admit(s)); bit-security estimate is unverified.",
                    thm.theorem_name, thm.admit_count
                )
            } else if thm.admit_count > 0 {
                format!(
                    "Theorem `{}` contains {} open admit(s); bit-security estimate is unverified.",
                    thm.theorem_name, thm.admit_count
                )
            } else {
                format!(
                    "Theorem `{}` is unverified (ParBaked); bit-security estimate is unverified.",
                    thm.theorem_name
                )
            };
            stage4_diags.push(DiagnosticEnvelope::warning(
                "W_ESTIMATE_CONDITIONAL",
                Span::default(),
                admit_msg,
            ));
        }
        if (has_unverified_inconc || has_admit_or_omitted || unverified_verdict)
            && let Some(est) = thm.complexity.as_mut()
        {
            est.meets_target = false;
            if has_admit_or_omitted
                && !est
                    .conditional_on
                    .iter()
                    .any(|x| x.contains("admit") || x.contains("omitted") || x.contains("ParBaked"))
            {
                let label = if thm.hops.is_empty() && thm.admit_count > 0 {
                    format!("omitted/empty proof ({} open admit(s))", thm.admit_count)
                } else if thm.admit_count > 0 {
                    format!("{} open admit(s)", thm.admit_count)
                } else {
                    "unverified ParBaked theorem".to_string()
                };
                est.conditional_on.push(label);
            }
            if has_unverified_inconc {
                let label = if loaded.ir.level != Level::L3 {
                    format!(
                        "inconclusive hop(s) unverified (Stage 4 CoreV3 requires L3, current level {level_label})"
                    )
                } else {
                    "inconclusive hop(s) not certified by Stage 4 CoreV3".to_string()
                };
                if !est.conditional_on.iter().any(|x| x == &label) {
                    est.conditional_on.push(label);
                }
                if est.regime == SecurityRegime::PerfectIT {
                    est.regime = SecurityRegime::StatisticalIT;
                    est.overall_provable_bits = 0.0;
                    est.tightness_gap_bits = 0.0;
                    est.bottleneck = "Unestablished (unverified inconclusive hop)".to_string();
                }
            }
        }
    }
    let estimates: Vec<ComplexityEstimate> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();
    let mut all_diags = loaded.diagnostics.clone();
    all_diags.extend(prover_report.diagnostics.clone());
    all_diags.extend(stage4_diags);
    for thm in &prover_report.theorems {
        all_diags.extend(thm.diagnostics.clone());
    }
    // GW5 FAM-24 (Kimi:RT-4-11): Emit `W_ESTIMATE_CONDITIONAL` in shared `all_diags`
    // before all format branches so plain, JSON, and SARIF all surface conditionality.
    for est in &estimates {
        if !est.conditional_on.is_empty() {
            all_diags.push(DiagnosticEnvelope::warning(
                "W_ESTIMATE_CONDITIONAL",
                Span::default(),
                format!(
                    "{}: bit-security estimate ({:.1} b) is conditional/unverified on {}",
                    est.target_name,
                    est.overall_provable_bits,
                    est.conditional_on.join(", ")
                ),
            ));
        }
    }
    let all_diags = dedup_diagnostics(all_diags);
    (estimates, all_diags)
}
