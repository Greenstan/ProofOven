use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_ir::{BurnCause, OvenVerdict};
use proofoven_syntax::Span;
use std::collections::BTreeMap;

use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};

/// Exact signed rational `num / den` (`den > 0`) in lowest terms, arbitrary precision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BigRat {
    pub(super) num: BigInt,
    pub(super) den: BigUint,
}

impl BigRat {
    pub(super) fn new(num: BigInt, den: BigUint) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if num.is_zero() {
            return Some(Self::zero());
        }
        let g = num.magnitude().gcd(&den);
        if g.is_one() {
            Some(Self { num, den })
        } else {
            let g_int = BigInt::from(g.clone());
            Some(Self {
                num: num / g_int,
                den: den / g,
            })
        }
    }

    pub(super) fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigUint::one(),
        }
    }

    pub(super) fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigUint::one(),
        }
    }

    fn from_u64_pair(num: u64, den: u64) -> Option<Self> {
        Self::new(BigInt::from(num), BigUint::from(den))
    }

    pub(super) fn from_bigint(num: BigInt) -> Self {
        Self {
            num,
            den: BigUint::one(),
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub(super) fn is_pos(&self) -> bool {
        self.num.is_positive()
    }

    pub(super) fn neg(&self) -> Self {
        Self {
            num: -self.num.clone(),
            den: self.den.clone(),
        }
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        let g = self.den.gcd(&other.den);
        let d1 = &self.den / &g;
        let d2 = &other.den / &g;
        let num = &self.num * BigInt::from(d2.clone()) + &other.num * BigInt::from(d1);
        let den = &self.den * d2;
        Self::new(num, den).unwrap_or_else(Self::zero)
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub(super) fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let num = &self.num * &other.num;
        let den = &self.den * &other.den;
        Self::new(num, den).unwrap_or_else(Self::zero)
    }

    pub(super) fn div(&self, other: &Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        let mut num = &self.num * BigInt::from(other.den.clone());
        let den = &self.den * other.num.magnitude();
        if other.num.is_negative() {
            num = -num;
        }
        Self::new(num, den)
    }

    fn abs_diff(&self, other: &Self) -> Self {
        let d = self.sub(other);
        Self {
            num: d.num.abs(),
            den: d.den,
        }
    }

    fn div_two(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self::new(self.num.clone(), &self.den * 2u32).unwrap_or_else(Self::zero)
        }
    }

    pub(super) fn gt(&self, other: &Self) -> bool {
        let lhs = &self.num * BigInt::from(other.den.clone());
        let rhs = &other.num * BigInt::from(self.den.clone());
        lhs > rhs
    }

    pub(super) fn cmp_rat(&self, other: &Self) -> std::cmp::Ordering {
        let lhs = &self.num * BigInt::from(other.den.clone());
        let rhs = &other.num * BigInt::from(self.den.clone());
        lhs.cmp(&rhs)
    }

    pub(super) fn pow_u32(&self, exp: u32) -> Option<Self> {
        const MAX_POW_BITS: u64 = 4096;
        if exp == 0 {
            return Some(Self::one());
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        let num_bits = self.num.bits().saturating_mul(exp as u64);
        let den_bits = self.den.bits().saturating_mul(exp as u64);
        if num_bits > MAX_POW_BITS || den_bits > MAX_POW_BITS {
            return None;
        }
        Self::new(self.num.pow(exp), self.den.pow(exp))
    }

    pub(super) fn as_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        // Shift numerator/denominator safely when magnitudes exceed f64::MAX (~2^1024).
        let nb = self.num.bits();
        let db = self.den.bits();
        if nb < 1000 && db < 1000 {
            if let (Some(n), Some(d)) = (self.num.to_f64(), self.den.to_f64()) {
                return n / d;
            }
        }
        let diff = nb as i64 - db as i64;
        if diff > 1020 {
            return if self.num.is_negative() {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            };
        }
        if diff < -1070 {
            return 0.0;
        }
        let shift_n = nb.saturating_sub(64);
        let shift_d = db.saturating_sub(64);
        let n_hi = (self.num.magnitude() >> shift_n).to_f64().unwrap_or(0.0);
        let d_hi = (&self.den >> shift_d).to_f64().unwrap_or(1.0);
        let mag = (n_hi / d_hi) * 2f64.powi((shift_n as i32) - (shift_d as i32));
        if self.num.is_negative() { -mag } else { mag }
    }

    pub(super) fn fmt_exact(&self) -> String {
        if self.den.is_one() {
            format!("{}", self.num)
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }

    pub(super) fn is_quarter(&self) -> bool {
        self.num == BigInt::from(1u32) && self.den == BigUint::from(4u32)
    }
}

/// Parse a finite `f64` from its exact shortest decimal representation (zero `1e-6` rounding).
pub(super) fn parse_decimal_rat(f: f64) -> Option<BigRat> {
    if !f.is_finite() {
        return None;
    }
    if f == 0.0 {
        return Some(BigRat::zero());
    }
    let s = format!("{f}");
    let (neg, rest) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s.as_str()),
    };
    let (mantissa, exp10) = match rest.find(['e', 'E']) {
        Some(i) => (
            &rest[..i],
            rest[i + 1..].parse::<i32>().ok()?,
        ),
        None => (rest, 0i32),
    };
    let (int_part, frac_part) = match mantissa.split_once('.') {
        Some((a, b)) => (a, b),
        None => (mantissa, ""),
    };
    let digits = format!("{int_part}{frac_part}");
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let scale = exp10.checked_sub(i32::try_from(frac_part.len()).ok()?)?;
    if scale.abs() > 4096 {
        return None;
    }
    let mut num = BigInt::parse_bytes(digits.as_bytes(), 10)?;
    if neg {
        num = -num;
    }
    let ten = BigUint::from(10u32);
    if scale >= 0 {
        let factor = ten.pow(scale as u32);
        BigRat::new(num * BigInt::from(factor), BigUint::one())
    } else {
        let den = ten.pow((-scale) as u32);
        BigRat::new(num, den)
    }
}

pub(super) fn parse_bigint_literal(raw: &str) -> Option<BigInt> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    let (neg, rest) = match cleaned.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, cleaned.as_str()),
    };
    let val = if let Some(h) = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")) {
        BigInt::parse_bytes(h.as_bytes(), 16)?
    } else if let Some(b) = rest.strip_prefix("0b").or_else(|| rest.strip_prefix("0B")) {
        BigInt::parse_bytes(b.as_bytes(), 2)?
    } else {
        BigInt::parse_bytes(rest.as_bytes(), 10)?
    };
    Some(if neg { -val } else { val })
}

/// Compute exact Total Variation Distance $\mathrm{TVD}(P, Q) = \frac{1}{2} \sum_i |p_i - q_i|$
/// using exact arbitrary-precision rational arithmetic with zero floating-point rounding error.
pub fn exact_tvd(dist_real: &[(u64, u64)], dist_ideal: &[(u64, u64)]) -> Option<(u128, u128)> {
    let len = dist_real.len().max(dist_ideal.len());
    let mut sum = BigRat::zero();
    for i in 0..len {
        let (pn, pd) = dist_real.get(i).copied().unwrap_or((0, 1));
        let (qn, qd) = dist_ideal.get(i).copied().unwrap_or((0, 1));
        let p = BigRat::from_u64_pair(pn, pd)?;
        let q = BigRat::from_u64_pair(qn, qd)?;
        sum = sum.add(&p.abs_diff(&q));
    }
    let tvd = sum.div_two();
    let num = tvd.num.to_u128()?;
    let den = tvd.den.to_u128()?;
    Some((num, den))
}

/// Evaluate a finite-domain reduction bound claim against exact real and ideal distributions.
///
/// Computes exact rational TVD = `(1/2) * sum |p_i - q_i|` and independently verifies the
/// optimal distinguishing event `T = { i : p_i > q_i }` achieves `Pr[T | Real] - Pr[T | Ideal] == TVD`.
/// Returns a verified `AttackWitness` (`E_REDUCTION_FALSIFIED`) iff `TVD > claimed_num / claimed_den`.
pub fn falsify_finite_bound(
    claimed_num: u64,
    claimed_den: u64,
    dist_real: &[(u64, u64)],
    dist_ideal: &[(u64, u64)],
) -> Option<AttackWitness> {
    let claimed = BigRat::from_u64_pair(claimed_num, claimed_den)?;
    let len = dist_real.len().max(dist_ideal.len());
    let mut real_rats = Vec::with_capacity(len);
    let mut ideal_rats = Vec::with_capacity(len);
    for i in 0..len {
        let (pn, pd) = dist_real.get(i).copied().unwrap_or((0, 1));
        let (qn, qd) = dist_ideal.get(i).copied().unwrap_or((0, 1));
        let label = format!("{i}");
        real_rats.push((label.clone(), label.clone(), BigRat::from_u64_pair(pn, pd)?));
        ideal_rats.push((label.clone(), label, BigRat::from_u64_pair(qn, qd)?));
    }
    falsify_finite_dist_named(
        "RED-FINITE-TVD",
        "finite_domain_reduction",
        Span::default(),
        &claimed,
        &real_rats,
        &ideal_rats,
    )
}

pub(super) fn falsify_finite_dist_named(
    attack_id: &str,
    target_name: &str,
    span: Span,
    claimed: &BigRat,
    dist_real: &[(String, String, BigRat)],
    dist_ideal: &[(String, String, BigRat)],
) -> Option<AttackWitness> {
    let mut map_r: BTreeMap<&str, BigRat> = BTreeMap::new();
    let mut map_i: BTreeMap<&str, BigRat> = BTreeMap::new();
    let mut labels: BTreeMap<&str, &str> = BTreeMap::new();
    for (k, lbl, v) in dist_real {
        let entry = map_r.entry(k.as_str()).or_insert_with(BigRat::zero);
        *entry = entry.add(v);
        labels.entry(k.as_str()).or_insert(lbl.as_str());
    }
    for (k, lbl, v) in dist_ideal {
        let entry = map_i.entry(k.as_str()).or_insert_with(BigRat::zero);
        *entry = entry.add(v);
        labels.entry(k.as_str()).or_insert(lbl.as_str());
    }
    let mut keys: Vec<&str> = map_r.keys().chain(map_i.keys()).copied().collect();
    keys.sort_unstable();
    keys.dedup();

    let mut sum = BigRat::zero();
    for k in &keys {
        let p = map_r.get(k).cloned().unwrap_or_else(BigRat::zero);
        let q = map_i.get(k).cloned().unwrap_or_else(BigRat::zero);
        sum = sum.add(&p.abs_diff(&q));
    }
    let tvd = sum.div_two();
    if !tvd.gt(claimed) {
        return None;
    }

    // Independent re-execution: evaluate optimal distinguisher event T = { y : p(y) > q(y) }.
    let mut pr_real_t = BigRat::zero();
    let mut pr_ideal_t = BigRat::zero();
    let mut accept_set = Vec::new();
    for k in &keys {
        let p = map_r.get(k).cloned().unwrap_or_else(BigRat::zero);
        let q = map_i.get(k).cloned().unwrap_or_else(BigRat::zero);
        if p.gt(&q) {
            accept_set.push(labels.get(k).copied().unwrap_or(*k).to_string());
            pr_real_t = pr_real_t.add(&p);
            pr_ideal_t = pr_ideal_t.add(&q);
        }
    }
    let adv_check = pr_real_t.abs_diff(&pr_ideal_t);
    if adv_check != tvd {
        return None;
    }

    let summary = format!(
        "Reduction bound falsified on `{target_name}`: exact finite-domain TVD = {} ({:.4}) strictly exceeds claimed bound {} ({:.4}).",
        tvd.fmt_exact(),
        tvd.as_f64(),
        claimed.fmt_exact(),
        claimed.as_f64()
    );
    let repairs = vec![
        format!(
            "Correct the claimed reduction bound to account for the exact loss >= {} (or condition the hybrid transition on the missing freshness/non-collision event).",
            tvd.fmt_exact()
        ),
        "Re-check probability arithmetic in the game-hop chain before attempting Lean 4 certification.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_REDUCTION_FALSIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::BoundFalsified,
        attack_id,
        &repairs,
    );

    Some(AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: "ReductionCounterexample".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Evaluate exact rational TVD over {} finite-domain outcomes: {} ({:.6})",
                keys.len(),
                tvd.fmt_exact(),
                tvd.as_f64()
            ),
            format!(
                "Optimal distinguisher event T = {accept_set:?}: Pr[T|Real] = {}, Pr[T|Ideal] = {}",
                pr_real_t.fmt_exact(),
                pr_ideal_t.fmt_exact()
            ),
            format!(
                "Exact check {} > {} -> COUNTEREXAMPLE VERIFIED!",
                tvd.fmt_exact(),
                claimed.fmt_exact()
            ),
        ],
        recovered_secret: None,
        observed_advantage: Some(tvd.as_f64()),
        claimed_bound: Some(claimed.as_f64()),
        goal: Some(AttackGoal::SoundnessBreak),
        access_model: Some(AccessModel::StaticAudit),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

