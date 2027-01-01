use std::collections::BTreeSet;

use proofoven_ir::assumptions::{lookup_assumption_meta, AssumptionClass};
use proofoven_ir::limits::{BRUTE_FORCE_MAX_KEYS, BRUTE_FORCE_MAX_KEYS_LOG2};

use crate::types::SecurityMetric;
use crate::verdict_status::EstimateStatus;

use super::classify::classify_and_estimate_assumption;
use super::lookup::{
    assump_matches_forked, is_decision_family, normalize_ident_key, parse_assumption_parts,
    split_top_level_disjunction,
};
use super::resolve_helpers::fallback_resolve_assumption_arg;
use super::types::{AssumptionEstimate, EstimatorIssue, RefineProfile};

pub(super) struct CombinedTermEstimate {
    pub(super) est_label: String,
    pub(super) est_status: EstimateStatus,
    pub(super) key_cap_derived: bool,
    pub(super) family_id: String,
    pub(super) direct_c: f64,
    pub(super) direct_q: Option<f64>,
    pub(super) provable_c: f64,
    pub(super) provable_q: Option<f64>,
    pub(super) active_provable: f64,
    pub(super) active_direct: f64,
    pub(super) comp_hard: bool,
    pub(super) comp_cond: Vec<String>,
}

struct EvaluatedDisjunct {
    name: String,
    est: AssumptionEstimate,
    family_id: String,
    direct_c: f64,
    direct_q: Option<f64>,
    provable_c: f64,
    provable_q: Option<f64>,
    active_provable: f64,
    active_direct: f64,
    comp_hard: bool,
    issues: Vec<EstimatorIssue>,
}

#[allow(clippy::too_many_arguments)]
fn eval_single_assumption_term(
    name: &str,
    profile: &RefineProfile,
    lambda_for_catalog: f64,
    metric: SecurityMetric,
    mult_loss_bits: f64,
    coeff_has_missing_vars: bool,
    exp_den: u32,
    root_exponent: f64,
    forked_assumps: &BTreeSet<String>,
    is_quantum: bool,
) -> EvaluatedDisjunct {
    let fallback = if profile.resolved_assumptions.contains_key(name) {
        None
    } else {
        Some(fallback_resolve_assumption_arg(name))
    };
    let desc = profile
        .resolved_assumptions
        .get(name)
        .or(fallback.as_ref());
    let is_decision = desc
        .and_then(|d| d.meta)
        .map(|m| m.decision)
        .unwrap_or_else(|| is_decision_family(name));

    let mut local_issues = Vec::new();
    let mut est = classify_and_estimate_assumption(
        name,
        profile,
        lambda_for_catalog,
        metric,
        desc,
        &mut local_issues,
    );

    // G14 (RT-7-1): Monotonic assumption-game keyspace entropy cap (not applicable to
    // lattice ring-element coefficients `u <-$ Z_q` whose dimension is `n * k`, not 1).
    let (assump_base_raw, _) = parse_assumption_parts(name);
    let assump_base_key = normalize_ident_key(&assump_base_raw);
    let is_lattice_class = desc
        .and_then(|d| d.meta)
        .or_else(|| lookup_assumption_meta(&assump_base_raw))
        .is_some_and(|m| matches!(m.class, AssumptionClass::LatticeLwe | AssumptionClass::LatticeSis));
    let game_key_cap = if is_lattice_class {
        None
    } else {
        profile
            .assumption_game_key_caps
            .get(&assump_base_key)
            .copied()
            .or_else(|| {
                assump_base_raw.rsplit_once('.').and_then(|(_, suf)| {
                    profile
                        .assumption_game_key_caps
                        .get(&normalize_ident_key(suf))
                        .copied()
                })
            })
    };
    if let Some(cap) = game_key_cap {
        let cap_bits = cap.max(0.0);
        let lowered_c = cap_bits + 1e-9 < est.classical_bits;
        let lowered_q = est.quantum_bits.is_some_and(|q| 0.5 * cap_bits + 1e-9 < q);
        est.classical_bits = est.classical_bits.min(cap_bits);
        est.quantum_bits = est.quantum_bits.map(|q| q.min(0.5 * cap_bits));
        if lowered_c || lowered_q {
            est.label = format!("{} [assumption game keyspace cap]", est.label);
            est.key_cap_derived = true;
        }
    }

    // DEEP-LAT-06: Universal monotonic keyspace cap across ALL assumption classes.
    // Symmetric/scheme security is bounded by log2|K| classically and log2|K|/2 under Grover.
    {
        let mut cap_candidates: Vec<f64> = Vec::new();
        if let Some(kb) = profile.scheme_key_bits {
            cap_candidates.push(kb);
        }
        if let Some(kb) = desc.and_then(|d| d.key_bits) {
            if kb > 0.0 {
                cap_candidates.push(kb);
            }
        }
        if let Some(cap) = cap_candidates.into_iter().reduce(f64::min) {
            let cap_bits = cap.max(0.0);
            let within_ceiling = cap_bits <= BRUTE_FORCE_MAX_KEYS_LOG2 as f64
                && (if cap_bits < 127.0 {
                    (1u128 << cap_bits.round() as u32) <= BRUTE_FORCE_MAX_KEYS
                } else {
                    false
                });
            let _ = within_ceiling;
            est.classical_bits = est.classical_bits.min(cap_bits);
            est.quantum_bits = est.quantum_bits.map(|q| q.min(0.5 * cap_bits));
        }
    }

    // AUD-CA-2: Monotonic CRHF output-width cap (n/2 classical, n/3 quantum).
    let is_crhf = desc
        .and_then(|d| d.meta)
        .or_else(|| lookup_assumption_meta(&assump_base_raw))
        .is_some_and(|m| m.id == "crhf");
    if is_crhf {
        let mut out_candidates: Vec<f64> = Vec::new();
        if let Some(ob) = desc.and_then(|d| d.hash_out_bits) {
            out_candidates.push(ob);
        }
        if let Some(ob) = profile.scheme_hash_out_bits {
            out_candidates.push(ob);
        }
        if let Some(ob) = out_candidates.into_iter().reduce(f64::min) {
            let ob_bits = ob.max(0.0);
            est.classical_bits = est.classical_bits.min(ob_bits * 0.5);
            est.quantum_bits = est.quantum_bits.map(|q| q.min(ob_bits / 3.0));
        }
    }

    // Dual metric rule (specs/04 §4.1):
    // - BrFixed: multiplicative factor L costs log2(L) bits.
    // - MwWorkfactor: decision games square advantage => factor L costs 2 * log2(L) bits;
    //   search games keep 1 * log2(L) bits.
    let metric_loss_bits = match metric {
        SecurityMetric::BrFixed => mult_loss_bits,
        SecurityMetric::MwWorkfactor => {
            if is_decision {
                2.0 * mult_loss_bits
            } else {
                mult_loss_bits
            }
        }
    };

    // Targeted forking root exponent (`AUD-PRV-03`).
    let is_forked = forked_assumps
        .iter()
        .any(|f| assump_matches_forked(f, name));
    let alpha = if is_forked && exp_den == 1 {
        0.5
    } else {
        root_exponent
    };

    let direct_c = est.classical_bits;
    let direct_q = est.quantum_bits;
    let provable_c = if !coeff_has_missing_vars {
        (alpha * direct_c - metric_loss_bits).max(0.0)
    } else {
        0.0
    };
    let provable_q = if !coeff_has_missing_vars {
        direct_q.map(|dq| (alpha * dq - metric_loss_bits).max(0.0))
    } else {
        Some(0.0)
    };
    let active_provable = if is_quantum {
        provable_q.unwrap_or(0.0)
    } else {
        provable_c
    };
    let active_direct = if is_quantum {
        direct_q.unwrap_or(0.0)
    } else {
        direct_c
    };
    let comp_hard = est.status.is_hard_issue();
    let family_id = desc
        .map(|d| d.family_id.clone())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| normalize_ident_key(&assump_base_raw));

    EvaluatedDisjunct {
        name: name.to_string(),
        est,
        family_id,
        direct_c,
        direct_q,
        provable_c,
        provable_q,
        active_provable,
        active_direct,
        comp_hard,
        issues: local_issues,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn evaluate_disjunction_or_single(
    name: &str,
    profile: &RefineProfile,
    lambda_for_catalog: f64,
    metric: SecurityMetric,
    mult_loss_bits: f64,
    coeff_has_missing_vars: bool,
    exp_den: u32,
    root_exp: f64,
    forked_assumps: &BTreeSet<String>,
    is_quantum: bool,
    issues: &mut Vec<EstimatorIssue>,
) -> CombinedTermEstimate {
    let disjuncts = split_top_level_disjunction(name);
    let (
        est_label,
        est_status,
        key_cap_derived,
        family_id,
        direct_c,
        direct_q,
        provable_c,
        provable_q,
        active_provable,
        active_direct,
        comp_hard,
        comp_cond,
    ) = if disjuncts.len() <= 1 {
        let single = eval_single_assumption_term(
            name,
            profile,
            lambda_for_catalog,
            metric,
            mult_loss_bits,
            coeff_has_missing_vars,
            exp_den,
            root_exp,
            forked_assumps,
            is_quantum,
        );
        issues.extend(single.issues);
        (
            single.est.label,
            single.est.status,
            single.est.key_cap_derived,
            single.family_id,
            single.direct_c,
            single.direct_q,
            single.provable_c,
            single.provable_q,
            single.active_provable,
            single.active_direct,
            single.comp_hard,
            single.est.conditional_on,
        )
    } else {
        let evaluated: Vec<EvaluatedDisjunct> = disjuncts
            .iter()
            .map(|d| {
                eval_single_assumption_term(
                    d,
                    profile,
                    lambda_for_catalog,
                    metric,
                    mult_loss_bits,
                    coeff_has_missing_vars,
                    exp_den,
                    root_exp,
                    forked_assumps,
                    is_quantum,
                )
            })
            .collect();
        let all_hard = evaluated.iter().all(|d| d.comp_hard);
        let mut has_non_broken_hard = false;
        for d in &evaluated {
            let is_broken = d.est.status.is_broken();
            if d.comp_hard && !is_broken {
                has_non_broken_hard = true;
            }
            if all_hard || !is_broken {
                issues.extend(d.issues.iter().cloned());
            }
        }
        let combined_hard = all_hard || has_non_broken_hard;
        let provable_c = evaluated
            .iter()
            .map(|d| d.provable_c)
            .fold(0.0_f64, f64::max);
        let direct_c = evaluated
            .iter()
            .map(|d| d.direct_c)
            .fold(0.0_f64, f64::max);
        let provable_q = if evaluated.iter().any(|d| d.provable_q.is_some()) {
            Some(
                evaluated
                    .iter()
                    .map(|d| d.provable_q.unwrap_or(0.0))
                    .fold(0.0_f64, f64::max),
            )
        } else {
            None
        };
        let direct_q = if evaluated.iter().any(|d| d.direct_q.is_some()) {
            Some(
                evaluated
                    .iter()
                    .map(|d| d.direct_q.unwrap_or(0.0))
                    .fold(0.0_f64, f64::max),
            )
        } else {
            None
        };
        let active_provable = if is_quantum {
            provable_q.unwrap_or(0.0)
        } else {
            provable_c
        };
        let active_direct = if is_quantum {
            direct_q.unwrap_or(0.0)
        } else {
            direct_c
        };
        if let Some(winner) = evaluated.iter().max_by(|a, b| {
            a.active_provable
                .total_cmp(&b.active_provable)
                .then_with(|| a.provable_c.total_cmp(&b.provable_c))
        }) {
            let (label, status, key_cap_derived) = if !combined_hard {
                (
                    format!("HybridOr({} via {})", winner.est.label, winner.name),
                    EstimateStatus::Ok,
                    winner.est.key_cap_derived,
                )
            } else {
                let picked = evaluated
                    .iter()
                    .find(|d| d.comp_hard && !d.est.status.is_broken())
                    .or_else(|| evaluated.iter().find(|d| d.comp_hard))
                    .unwrap_or(winner);
                (
                    picked.est.label.clone(),
                    picked.est.status.clone(),
                    picked.est.key_cap_derived,
                )
            };
            let cond = if combined_hard {
                let mut merged = Vec::new();
                for d in &evaluated {
                    for c in &d.est.conditional_on {
                        if !merged.iter().any(|x| x == c) {
                            merged.push(c.clone());
                        }
                    }
                }
                merged
            } else {
                winner.est.conditional_on.clone()
            };
            (
                label,
                status,
                key_cap_derived,
                winner.family_id.clone(),
                direct_c,
                direct_q,
                provable_c,
                provable_q,
                active_provable,
                active_direct,
                combined_hard,
                cond,
            )
        } else {
            // `disjuncts.len() >= 2` ensures `evaluated` is non-empty; fail closed otherwise.
            (
                "Unresolved(empty-disjunction)".to_string(),
                EstimateStatus::inapplicable("empty-disjunction"),
                false,
                String::new(),
                0.0,
                None,
                0.0,
                None,
                0.0,
                0.0,
                true,
                vec!["disjunction evaluation produced no results".to_string()],
            )
        }
    };
    CombinedTermEstimate {
        est_label,
        est_status,
        key_cap_derived,
        family_id,
        direct_c,
        direct_q,
        provable_c,
        provable_q,
        active_provable,
        active_direct,
        comp_hard,
        comp_cond,
    }
}
