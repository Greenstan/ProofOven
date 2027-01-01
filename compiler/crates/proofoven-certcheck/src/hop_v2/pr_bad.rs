use crate::cert::CheckLimits;
use crate::game_ir::MAX_POW2_BITS;
use crate::rat::{NonNegRat, RatBound};
use num_bigint::BigUint;
use num_traits::One;
use serde::{Deserialize, Serialize};

/// Exact machine-checkable proof of `Pr[bad] <= claimed` for `BadEventV2` and `HCoeffV2`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum PrBadProof {
    UnionBound {
        queries: u64,
        per_query_num: u64,
        per_query_den: u64,
    },
    BirthdayCollision {
        queries: u64,
        domain_bits: u64,
    },
    DomainGuess {
        domain_bits: u64,
    },
    FailureEvent {
        count: u64,
        failure_prob: NonNegRat,
    },
}

pub(super) fn pow2_biguint(bits: u64) -> Result<BigUint, String> {
    if bits > MAX_POW2_BITS {
        return Err(format!(
            "exponent {bits} exceeds MAX_POW2_BITS ({MAX_POW2_BITS})"
        ));
    }
    Ok(BigUint::one() << (bits as usize))
}

pub(super) fn birthday_min_rat(
    queries: u64,
    domain_bits: u64,
    max_bits: u64,
) -> Result<NonNegRat, String> {
    if queries < 2 {
        return Err("birthday bound queries must be >= 2".to_string());
    }
    if domain_bits == 0 || domain_bits > MAX_POW2_BITS {
        return Err(format!(
            "birthday bound domain_bits {domain_bits} must be in 1..={MAX_POW2_BITS}"
        ));
    }
    let q = BigUint::from(queries);
    let q_minus_1 = BigUint::from(queries - 1);
    let num = q * q_minus_1;
    let den = pow2_biguint(domain_bits)? << 1usize;
    NonNegRat::new_bounded(num, den, max_bits).map_err(|e| e.to_string())
}

impl PrBadProof {
    /// Verify in exact arbitrary-precision rational arithmetic that this proof
    /// establishes `min_bound <= claimed`.
    pub fn check_bound(&self, claimed: &RatBound, limits: &CheckLimits) -> Result<(), String> {
        claimed
            .check_bits(limits.max_rat_bits)
            .map_err(|e| e.to_string())?;

        let min_rat = match self {
            PrBadProof::UnionBound {
                queries,
                per_query_num,
                per_query_den,
            } => {
                if *queries == 0 {
                    return Err("UnionBound queries must be > 0".to_string());
                }
                if *per_query_den == 0 {
                    return Err("UnionBound per_query_den must be > 0".to_string());
                }
                let num = BigUint::from(*queries) * BigUint::from(*per_query_num);
                let den = BigUint::from(*per_query_den);
                NonNegRat::new_bounded(num, den, limits.max_rat_bits).map_err(|e| e.to_string())?
            }
            PrBadProof::BirthdayCollision {
                queries,
                domain_bits,
            } => birthday_min_rat(*queries, *domain_bits, limits.max_rat_bits)?,
            PrBadProof::DomainGuess { domain_bits } => {
                if *domain_bits == 0 || *domain_bits > MAX_POW2_BITS {
                    return Err(format!(
                        "DomainGuess domain_bits {domain_bits} must be in 1..={MAX_POW2_BITS}"
                    ));
                }
                let den = pow2_biguint(*domain_bits)?;
                NonNegRat::new_bounded(BigUint::one(), den, limits.max_rat_bits)
                    .map_err(|e| e.to_string())?
            }
            PrBadProof::FailureEvent {
                count,
                failure_prob,
            } => {
                if *count == 0 {
                    return Err("FailureEvent count must be > 0".to_string());
                }
                failure_prob
                    .checked_mul(&NonNegRat::from_u64(*count), limits.max_rat_bits)
                    .map_err(|e| e.to_string())?
            }
        };

        if RatBound::of_rat(min_rat.clone()).le_bound(claimed) {
            Ok(())
        } else {
            Err(format!(
                "PrBadProof minimum bound {min_rat} exceeds claimed bound {}",
                claimed.const_part
            ))
        }
    }
}
