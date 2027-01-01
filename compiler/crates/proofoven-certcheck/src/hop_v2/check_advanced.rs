use super::pr_bad::{birthday_min_rat, pow2_biguint, PrBadProof};
use super::types::{is_pq_hybrid_assumption, is_unchopped_merkle_damgard};
use crate::cert::{map_rat_err, CheckLimits, RejectReason};
use crate::game_ir::{game_all_vars, validate_game_limits, GameIr, MAX_POW2_BITS};
use crate::hop::O2hVariant;
use crate::lrat::{check_lrat_with_limits, CnfFormula, LratStep};
use crate::rat::{NonNegRat, RatBound};
use num_bigint::BigUint;
use num_traits::One;
use std::collections::BTreeSet;

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_qrom_o2h_v2(
    hop_index: usize,
    g_from: &GameIr,
    g_to: &GameIr,
    hop_loss: &RatBound,
    variant: &O2hVariant,
    reprogram_var: &str,
    query_count: u64,
    guess_prob: &NonNegRat,
    extract_bound: &RatBound,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    if reprogram_var.trim().is_empty() {
        return Err(RejectReason::InvalidQromO2h {
            hop_index,
            detail: "QromO2hV2 reprogram_var must be non-empty".to_string(),
        });
    }
    if query_count == 0 {
        return Err(RejectReason::InvalidQromO2h {
            hop_index,
            detail: "QromO2hV2 query_count must be > 0".to_string(),
        });
    }
    let vars_from = game_all_vars(g_from);
    let vars_to = game_all_vars(g_to);
    if !vars_from.contains(reprogram_var) && !vars_to.contains(reprogram_var) {
        return Err(RejectReason::InvalidQromO2h {
            hop_index,
            detail: format!(
                "QromO2hV2 reprogram_var `{reprogram_var}` does not appear in endpoint games"
            ),
        });
    }
    guess_prob
        .check_bits(limits.max_rat_bits)
        .map_err(map_rat_err)?;
    extract_bound
        .check_bits(limits.max_rat_bits)
        .map_err(map_rat_err)?;
    if !guess_prob.is_positive() || *guess_prob > NonNegRat::one() {
        return Err(RejectReason::InvalidQromO2h {
            hop_index,
            detail: format!(
                "QromO2hV2 guess_prob {guess_prob} must satisfy 0 < guess_prob <= 1"
            ),
        });
    }

    // Exact squared rational O2H check: eps^2 >= coeff * guess_prob
    // <=> p^2 * b >= coeff * a * q^2 where eps = p/q and guess_prob = a/b.
    let q_big = BigUint::from(query_count);
    let coeff = match variant {
        O2hVariant::StandardO2h | O2hVariant::DoubleSidedO2h => {
            BigUint::from(4u64) * &q_big * &q_big
        }
        O2hVariant::SemiClassicalO2h => BigUint::from(4u64) * &q_big,
        O2hVariant::MeasureAndReprogram => {
            let two_q_plus_1 = BigUint::from(2u64) * &q_big + BigUint::one();
            &two_q_plus_1 * &two_q_plus_1
        }
    };
    let p = extract_bound.const_part.num();
    let q = extract_bound.const_part.den();
    let lhs = p * p * guess_prob.den();
    let rhs = coeff * guess_prob.num() * q * q;
    if lhs < rhs {
        return Err(RejectReason::InvalidQromO2h {
            hop_index,
            detail: format!(
                "QromO2hV2 extract_bound {} is smaller than required {:?} bound for Q={query_count}, P={guess_prob}",
                extract_bound.const_part, variant
            ),
        });
    }
    if !extract_bound.le_bound(hop_loss) {
        return Err(RejectReason::HopLossExceedsClaim {
            hop_index,
            detail: "QromO2hV2 extract_bound exceeds hop loss".to_string(),
        });
    }
    // S17-A-02 / PC-03: arithmetic-only O2H bound does not bind reprogram_var
    // semantics to the hop's endpoint games; fail closed.
    Err(RejectReason::InvalidQromO2h {
        hop_index,
        detail: "unsupported QromO2hV2 evidence: arithmetic-only O2H bound is not bound to the hop's game ASTs (fail closed)".to_string(),
    })
}

pub(super) fn validate_h_coeff_v2(
    hop_index: usize,
    hop_loss: &RatBound,
    bad_flag: &str,
    bad_prob_proof: &PrBadProof,
    bad_prob_bound: &RatBound,
    good_ratio_deficit: &RatBound,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    if bad_flag.trim().is_empty() {
        return Err(RejectReason::InvalidHCoeff {
            hop_index,
            detail: "HCoeffV2 bad_flag must be non-empty".to_string(),
        });
    }
    bad_prob_bound
        .check_bits(limits.max_rat_bits)
        .map_err(map_rat_err)?;
    good_ratio_deficit
        .check_bits(limits.max_rat_bits)
        .map_err(map_rat_err)?;
    bad_prob_proof
        .check_bound(bad_prob_bound, limits)
        .map_err(|detail| RejectReason::PrBadProofFailed { hop_index, detail })?;
    let total = bad_prob_bound
        .checked_add(good_ratio_deficit, limits.max_rat_bits)
        .map_err(map_rat_err)?;
    if total.const_part >= NonNegRat::one() {
        return Err(RejectReason::VacuousHCoeffBound { hop_index });
    }
    if !total.le_bound(hop_loss) {
        return Err(RejectReason::HopLossExceedsClaim {
            hop_index,
            detail: "HCoeffV2 bad_prob_bound + good_ratio_deficit exceeds hop loss".to_string(),
        });
    }
    Err(RejectReason::InvalidHCoeff {
        hop_index,
        detail: "unsupported HCoeffV2 evidence: arithmetic-only bounds are not bound to the hop's game ASTs (fail closed)".to_string(),
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_indiff_v2(
    hop_index: usize,
    hop_loss: &RatBound,
    construction: &str,
    ideal_primitive: &str,
    simulator_game: &GameIr,
    private_vars: &[String],
    query_budget: u64,
    capacity_bits: u64,
    dist_bound: &RatBound,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    if construction.trim().is_empty() || ideal_primitive.trim().is_empty() {
        return Err(RejectReason::InvalidIndiff {
            hop_index,
            detail: "IndiffV2 construction and ideal_primitive must be non-empty".to_string(),
        });
    }
    if is_unchopped_merkle_damgard(construction) {
        return Err(RejectReason::IndiffUnchoppedMerkleDamgard {
            hop_index,
            construction: construction.to_string(),
        });
    }
    if query_budget == 0 {
        return Err(RejectReason::InvalidIndiff {
            hop_index,
            detail: "IndiffV2 query_budget must be > 0".to_string(),
        });
    }
    if capacity_bits == 0 || capacity_bits > MAX_POW2_BITS {
        return Err(RejectReason::InvalidIndiff {
            hop_index,
            detail: format!("IndiffV2 capacity_bits {capacity_bits} must be in 1..={MAX_POW2_BITS}"),
        });
    }
    validate_game_limits(simulator_game, limits).map_err(|detail| RejectReason::InvalidIndiff {
        hop_index,
        detail: format!("invalid simulator_game: {detail}"),
    })?;
    if simulator_game.stmts.is_empty() {
        return Err(RejectReason::InvalidIndiff {
            hop_index,
            detail: "IndiffV2 simulator_game must be non-empty".to_string(),
        });
    }

    // Structural simulator isolation: simulator must never reference any private variable.
    let sim_vars = game_all_vars(simulator_game);
    for pv in private_vars {
        if sim_vars.contains(pv.as_str()) {
            return Err(RejectReason::IndiffSimulatorNotIsolated { hop_index });
        }
    }

    dist_bound
        .check_bits(limits.max_rat_bits)
        .map_err(map_rat_err)?;

    let min_rat = if query_budget >= 2 {
        birthday_min_rat(query_budget, capacity_bits, limits.max_rat_bits)
            .map_err(|detail| RejectReason::InvalidIndiff { hop_index, detail })?
    } else {
        let den = pow2_biguint(capacity_bits)
            .map_err(|detail| RejectReason::InvalidIndiff { hop_index, detail })?;
        NonNegRat::new_bounded(BigUint::one(), den, limits.max_rat_bits).map_err(map_rat_err)?
    };
    if !RatBound::of_rat(min_rat.clone()).le_bound(dist_bound) {
        return Err(RejectReason::InvalidIndiff {
            hop_index,
            detail: format!(
                "IndiffV2 dist_bound {} is smaller than capacity bound {min_rat}",
                dist_bound.const_part
            ),
        });
    }
    if !dist_bound.le_bound(hop_loss) {
        return Err(RejectReason::HopLossExceedsClaim {
            hop_index,
            detail: "IndiffV2 dist_bound exceeds hop loss".to_string(),
        });
    }
    // S17-A-02 / PC-03: arithmetic-only capacity bound does not verify
    // simulator equivalence against the hop's endpoint games; fail closed.
    Err(RejectReason::InvalidIndiff {
        hop_index,
        detail: "unsupported IndiffV2 evidence: simulator/capacity arithmetic is not bound to the hop's game ASTs (fail closed)".to_string(),
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_agm_v2(
    hop_index: usize,
    g_from: &GameIr,
    g_to: &GameIr,
    hop_loss: &RatBound,
    group_name: &str,
    assumption_name: &str,
    poly_degree: u64,
    field_bits: u64,
    linear_rep_vars: &[String],
    extract_bound: &RatBound,
    quantum_threat: bool,
    declared_assumptions: &BTreeSet<&str>,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    if group_name.trim().is_empty() || assumption_name.trim().is_empty() {
        return Err(RejectReason::InvalidAgm {
            hop_index,
            detail: "AgmV2 group_name and assumption_name must be non-empty".to_string(),
        });
    }
    if !declared_assumptions.contains(assumption_name) {
        return Err(RejectReason::UndeclaredAssumption {
            hop_index,
            assumption_name: assumption_name.to_string(),
        });
    }
    if poly_degree == 0 {
        return Err(RejectReason::InvalidAgm {
            hop_index,
            detail: "AgmV2 poly_degree must be > 0".to_string(),
        });
    }
    if !(128..=MAX_POW2_BITS).contains(&field_bits) {
        return Err(RejectReason::InvalidAgm {
            hop_index,
            detail: format!("AgmV2 field_bits {field_bits} must be in 128..={MAX_POW2_BITS}"),
        });
    }
    if linear_rep_vars.is_empty() {
        return Err(RejectReason::InvalidAgm {
            hop_index,
            detail: "AgmV2 linear_rep_vars must be non-empty".to_string(),
        });
    }
    let vars_from = game_all_vars(g_from);
    let vars_to = game_all_vars(g_to);
    for lv in linear_rep_vars {
        if lv.trim().is_empty()
            || (!vars_from.contains(lv.as_str()) && !vars_to.contains(lv.as_str()))
        {
            return Err(RejectReason::InvalidAgm {
                hop_index,
                detail: format!("AgmV2 linear_rep_var `{lv}` does not appear in endpoint games"),
            });
        }
    }
    if quantum_threat && !is_pq_hybrid_assumption(assumption_name, declared_assumptions) {
        return Err(RejectReason::AgmQuantumThreatWithoutPqHybrid { hop_index });
    }
    extract_bound
        .check_bits(limits.max_rat_bits)
        .map_err(map_rat_err)?;
    let den = pow2_biguint(field_bits)
        .map_err(|detail| RejectReason::InvalidAgm { hop_index, detail })?;
    let min_rat = NonNegRat::new_bounded(BigUint::from(poly_degree), den, limits.max_rat_bits)
        .map_err(map_rat_err)?;
    if !RatBound::of_rat(min_rat.clone()).le_bound(extract_bound) {
        return Err(RejectReason::InvalidAgm {
            hop_index,
            detail: format!(
                "AgmV2 extract_bound {} violates Schwartz-Zippel minimum {min_rat}",
                extract_bound.const_part
            ),
        });
    }
    if !extract_bound.le_bound(hop_loss) {
        return Err(RejectReason::HopLossExceedsClaim {
            hop_index,
            detail: "AgmV2 extract_bound exceeds hop loss".to_string(),
        });
    }
    // S17-A-02 / PC-03: arithmetic-only Schwartz-Zippel bound does not verify
    // algebraic extraction on the hop's endpoint games; fail closed.
    Err(RejectReason::InvalidAgm {
        hop_index,
        detail: "unsupported AgmV2 evidence: arithmetic-only AGM bound is not bound to the hop's game ASTs (fail closed)".to_string(),
    })
}

pub(super) fn validate_tree_forking_v2(
    hop_index: usize,
    hop_loss: &RatBound,
    arities: &[u64],
    query_count: u64,
    challenge_bits: u64,
    extract_bound: &RatBound,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    if arities.is_empty() {
        return Err(RejectReason::TreeForkingInvalid {
            hop_index,
            detail: "TreeForkingV2 arities must be non-empty".to_string(),
        });
    }
    if query_count == 0 {
        return Err(RejectReason::TreeForkingInvalid {
            hop_index,
            detail: "TreeForkingV2 query_count must be > 0".to_string(),
        });
    }
    if challenge_bits == 0 || challenge_bits > MAX_POW2_BITS {
        return Err(RejectReason::TreeForkingInvalid {
            hop_index,
            detail: format!(
                "TreeForkingV2 challenge_bits {challenge_bits} must be in 1..={MAX_POW2_BITS}"
            ),
        });
    }
    let challenge_space = pow2_biguint(challenge_bits)
        .map_err(|detail| RejectReason::TreeForkingInvalid { hop_index, detail })?;

    let mut sum_k_minus_1 = BigUint::from(0u64);
    for &k in arities {
        if k == 0 {
            return Err(RejectReason::TreeForkingInvalid {
                hop_index,
                detail: "TreeForkingV2 arity must be >= 1".to_string(),
            });
        }
        let km1 = BigUint::from(k - 1);
        if km1 > challenge_space {
            return Err(RejectReason::TreeForkingInvalid {
                hop_index,
                detail: format!(
                    "TreeForkingV2 arity {k} exceeds challenge space 2^{challenge_bits}"
                ),
            });
        }
        sum_k_minus_1 += km1;
    }
    if sum_k_minus_1 == BigUint::from(0u64) {
        return Err(RejectReason::TreeForkingInvalid {
            hop_index,
            detail: "TreeForkingV2 must have at least one round with arity >= 2".to_string(),
        });
    }

    extract_bound
        .check_bits(limits.max_rat_bits)
        .map_err(map_rat_err)?;
    let num = BigUint::from(query_count) * sum_k_minus_1;
    let min_rat = NonNegRat::new_bounded(num, challenge_space, limits.max_rat_bits)
        .map_err(map_rat_err)?;
    if !RatBound::of_rat(min_rat.clone()).le_bound(extract_bound) {
        return Err(RejectReason::TreeForkingInvalid {
            hop_index,
            detail: format!(
                "TreeForkingV2 extract_bound {} is smaller than AFK21 bound {min_rat}",
                extract_bound.const_part
            ),
        });
    }
    if !extract_bound.le_bound(hop_loss) {
        return Err(RejectReason::HopLossExceedsClaim {
            hop_index,
            detail: "TreeForkingV2 extract_bound exceeds hop loss".to_string(),
        });
    }
    // S17-A-02: arithmetic-only forking bound never inspects the hop's endpoint
    // games (`g_from`, `g_to`); fail closed.
    Err(RejectReason::TreeForkingInvalid {
        hop_index,
        detail: "unsupported TreeForkingV2 evidence: arithmetic-only forking bound is not bound to the hop's game ASTs (fail closed)".to_string(),
    })
}

pub(super) fn validate_lrat_unsat_v2(
    cnf: &CnfFormula,
    steps: &[LratStep],
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    check_lrat_with_limits(cnf, steps, limits.max_lrat_clauses).map_err(|err| {
        RejectReason::LratInvalid {
            detail: err.to_string(),
        }
    })?;
    // DEEP-SLV-01: standalone LRAT UNSAT refutation is not linked to the hop's
    // endpoint games (`g_from`, `g_to`); fail closed.
    Err(RejectReason::LratInvalid {
        detail: "unsupported LratUnsatV2 hop evidence: CNF formula is not linked to the hop's endpoint games (fail closed)".to_string(),
    })
}

pub(super) fn validate_lean_witness_v2(
    hop_index: usize,
    theorem_name: &str,
) -> Result<(), RejectReason> {
    if theorem_name.trim().is_empty() {
        return Err(RejectReason::InvalidLeanWitness {
            hop_index,
            detail: "LeanWitnessV2 theorem_name must be non-empty".to_string(),
        });
    }
    // Spec 14 PRF-18: Offline pure-Rust `proofoven-certcheck` cannot audit
    // Lean 4 theorem definitions or axiom cones, so self-asserted
    // `live_verified: true` MUST fail closed here.
    Err(RejectReason::LeanWitnessUnverified {
        hop_index,
        theorem_name: theorem_name.to_string(),
    })
}
