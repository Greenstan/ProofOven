use std::cmp::Ordering;
use std::fmt;

use super::big_nat::{scale_f64_pow2, BigNat};


/// Exact arbitrary-precision signed rational number `(-1)^neg * num / den`.
/// Always stored in reduced form (`gcd(num, den) == 1`, `den >= 1`, `num == 0 => !neg && den == 1`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExactRat {
    pub(super) neg: bool,
    pub(super) num: BigNat,
    pub(super) den: BigNat,
}

impl Default for ExactRat {
    fn default() -> Self {
        Self::zero()
    }
}

impl ExactRat {
    pub fn zero() -> Self {
        Self {
            neg: false,
            num: BigNat::zero(),
            den: BigNat::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            neg: false,
            num: BigNat::one(),
            den: BigNat::one(),
        }
    }

    pub fn from_i64(v: i64) -> Self {
        Self::from_i128(i128::from(v))
    }

    pub fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        Self {
            neg: v < 0,
            num: BigNat::from_u128(v.unsigned_abs()),
            den: BigNat::one(),
        }
    }

    pub fn from_ratio(num: i128, den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        let neg = (num < 0) ^ (den < 0);
        Self::from_bignat_ratio(
            neg,
            BigNat::from_u128(num.unsigned_abs()),
            BigNat::from_u128(den.unsigned_abs()),
        )
    }

    pub fn from_bignat_ratio(neg: bool, num: BigNat, den: BigNat) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if num.is_zero() {
            return Some(Self::zero());
        }
        let g = BigNat::gcd(&num, &den);
        let (rn, _) = num.div_rem(&g);
        let (rd, _) = den.div_rem(&g);
        Some(Self {
            neg,
            num: rn,
            den: rd,
        })
    }

    /// Exact `2^exp` for signed `exp` (e.g., `pow2_i32(-256)` produces `1 / 2^256 > 0`).
    pub fn pow2_i32(exp: i32) -> Self {
        if exp >= 0 {
            Self {
                neg: false,
                num: BigNat::pow2(exp as u32),
                den: BigNat::one(),
            }
        } else {
            Self {
                neg: false,
                num: BigNat::one(),
                den: BigNat::pow2(exp.unsigned_abs()),
            }
        }
    }

    /// Parse a decimal/scientific literal like `"0.25"`, `"-3.5"`, `"1e-12"`, `"42"` into an exact rational.
    pub fn from_decimal_str(raw: &str) -> Option<Self> {
        let mut s = raw.trim();
        if s.is_empty() {
            return None;
        }
        let mut neg = false;
        if let Some(rest) = s.strip_prefix('-') {
            neg = true;
            s = rest.trim();
        } else if let Some(rest) = s.strip_prefix('+') {
            s = rest.trim();
        }
        let (mantissa, exp10): (&str, i32) = if let Some((m, e)) = s.split_once(['e', 'E']) {
            (m, e.trim().parse::<i32>().ok()?)
        } else {
            (s, 0)
        };
        let (digits, frac_len) = if let Some((int_p, frac_p)) = mantissa.split_once('.') {
            if int_p.is_empty() && frac_p.is_empty() {
                return None;
            }
            let combined = format!("{int_p}{frac_p}");
            (combined, frac_p.len() as i32)
        } else {
            (mantissa.to_string(), 0)
        };
        let num = BigNat::from_decimal_str(&digits)?;
        if num.is_zero() {
            return Some(Self::zero());
        }
        let net_exp = exp10 - frac_len;
        let ten = BigNat::from_u64(10);
        if net_exp >= 0 {
            let scale = ten.pow_u32(net_exp as u32)?;
            Self::from_bignat_ratio(neg, num.mul(&scale), BigNat::one())
        } else {
            let scale = ten.pow_u32(net_exp.unsigned_abs())?;
            Self::from_bignat_ratio(neg, num, scale)
        }
    }

    /// Convert a finite `f64` to an exact rational via its shortest decimal representation.
    pub fn from_f64(val: f64) -> Self {
        if !val.is_finite() || val == 0.0 {
            return Self::zero();
        }
        if let Some(r) = Self::from_decimal_str(&format!("{val}")) {
            return r;
        }
        // Fallback: exact IEEE-754 binary decode `mantissa * 2^exp`.
        let bits = val.to_bits();
        let neg = (bits >> 63) != 0;
        let exp_bits = ((bits >> 52) & 0x7ff) as i32;
        let frac_bits = bits & ((1u64 << 52) - 1);
        let (mant, exp) = if exp_bits == 0 {
            (frac_bits, 1 - 1023 - 52)
        } else {
            ((1u64 << 52) | frac_bits, exp_bits - 1023 - 52)
        };
        let m = BigNat::from_u64(mant);
        if exp >= 0 {
            Self::from_bignat_ratio(neg, m.shl_bits(exp as usize), BigNat::one())
                .unwrap_or_else(Self::zero)
        } else {
            Self::from_bignat_ratio(neg, m, BigNat::pow2(exp.unsigned_abs()))
                .unwrap_or_else(Self::zero)
        }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_one(&self) -> bool {
        !self.neg && self.num.is_one() && self.den.is_one()
    }

    pub fn is_neg(&self) -> bool {
        self.neg && !self.num.is_zero()
    }

    pub fn is_pos(&self) -> bool {
        !self.neg && !self.num.is_zero()
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn to_i64_if_int(&self) -> Option<i64> {
        if !self.den.is_one() {
            return None;
        }
        if self.num.is_zero() {
            return Some(0);
        }
        if self.num.bit_len() > 63 {
            return None;
        }
        let mut mag = 0u64;
        for &w in self.num.limbs.iter().rev() {
            mag = (mag << 32) | u64::from(w);
        }
        if self.neg {
            i64::try_from(mag).ok().and_then(i64::checked_neg)
        } else {
            i64::try_from(mag).ok()
        }
    }

    pub fn neg(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                num: self.num.clone(),
                den: self.den.clone(),
            }
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        let a = self.num.mul(&other.den);
        let b = other.num.mul(&self.den);
        let den = self.den.mul(&other.den);
        if self.neg == other.neg {
            Self::from_bignat_ratio(self.neg, a.add(&b), den).unwrap_or_else(Self::zero)
        } else {
            match a.cmp(&b) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    Self::from_bignat_ratio(self.neg, a.sub(&b), den).unwrap_or_else(Self::zero)
                }
                Ordering::Less => {
                    Self::from_bignat_ratio(other.neg, b.sub(&a), den).unwrap_or_else(Self::zero)
                }
            }
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        Self::from_bignat_ratio(
            self.neg ^ other.neg,
            self.num.mul(&other.num),
            self.den.mul(&other.den),
        )
        .unwrap_or_else(Self::zero)
    }

    pub fn div(&self, other: &Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        Self::from_bignat_ratio(
            self.neg ^ other.neg,
            self.num.mul(&other.den),
            self.den.mul(&other.num),
        )
    }

    pub fn pow_i32(&self, exp: i32) -> Option<Self> {
        if exp == 0 {
            return Some(Self::one());
        }
        let abs_e = exp.unsigned_abs();
        let neg_res = self.neg && (abs_e & 1 == 1);
        let n = self.num.pow_u32(abs_e)?;
        let d = self.den.pow_u32(abs_e)?;
        if exp > 0 {
            Self::from_bignat_ratio(neg_res, n, d)
        } else {
            Self::from_bignat_ratio(neg_res, d, n)
        }
    }

    /// Exact rational square root if `self >= 0` is a perfect square of rationals.
    pub fn exact_sqrt(&self) -> Option<Self> {
        if self.is_neg() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        let rn = self.num.exact_isqrt()?;
        let rd = self.den.exact_isqrt()?;
        Self::from_bignat_ratio(false, rn, rd)
    }

    /// Exact square root if rational, otherwise a tight, strictly-positive rational
    /// upper approximation `r >= sqrt(self)` with >= 53 bits of precision (never
    /// underflows to 0 even for `1 / 2^2001`).
    pub fn sqrt_exact_or_upper(&self) -> Option<Self> {
        if self.is_neg() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        if let Some(exact) = self.exact_sqrt() {
            return Some(exact);
        }
        // Compute ceil(sqrt(num * den * 2^(2*P))) / (den * 2^P) with P chosen so
        // the shifted radicand has >= 110 bits (55 bits of root precision).
        let prod = self.num.mul(&self.den);
        let p_bits: usize = 64;
        let scaled = prod.shl_bits(2 * p_bits);
        let mut r = scaled.isqrt();
        if r.mul(&r) < scaled {
            r = r.add(&BigNat::one());
        }
        let den = self.den.shl_bits(p_bits);
        Self::from_bignat_ratio(false, r, den)
    }

    /// Sound rational **lower** bound on `sqrt(self)` for `self >= 0`:
    /// returns `exact_sqrt()` when `self` is a rational square, otherwise a
    /// strict rational lower bound `L <= sqrt(self)` with >= 55 bits of precision
    /// (`floor(sqrt(num * den * 2^(2*P))) / (den * 2^P)`).
    /// Used on the claimed-bound (RHS) side of `summed <= claimed` so irrational
    /// roots can never be rounded up to falsely accept an under-claimed bound (`RT-W1-5`).
    pub fn sqrt_exact_or_lower(&self) -> Option<Self> {
        if self.is_neg() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        if let Some(exact) = self.exact_sqrt() {
            return Some(exact);
        }
        let prod = self.num.mul(&self.den);
        let p_bits: usize = 64;
        let scaled = prod.shl_bits(2 * p_bits);
        let r = scaled.isqrt();
        let den = self.den.shl_bits(p_bits);
        Self::from_bignat_ratio(false, r, den)
    }

    /// `-log2(|self|)` computed from the exact numerator/denominator bit lengths.
    /// Used by the estimator for tiny exact constants (e.g. `1 / 2^10000`)
    /// that would underflow `f64`.
    pub fn neg_log2_abs(&self) -> f64 {
        if self.is_zero() {
            return f64::INFINITY;
        }
        let (nm, ns) = self.num.top_bits_f64();
        let (dm, ds) = self.den.top_bits_f64();
        let log2_abs = (nm.max(1.0).log2() + ns as f64) - (dm.max(1.0).log2() + ds as f64);
        -log2_abs
    }

    /// Approximate `f64` conversion for display/logging/estimator heuristics ONLY.
    /// NEVER use `to_f64()` for `<=`, `==`, or `is_zero()` soundness checks!
    pub fn to_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let (nm, ns) = self.num.top_bits_f64();
        let (dm, ds) = self.den.top_bits_f64();
        let mag = scale_f64_pow2(nm / dm, ns - ds);
        if self.neg { -mag } else { mag }
    }

    pub fn format_exact(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let sign = if self.neg { "-" } else { "" };
        if self.den.is_one() {
            return format!("{sign}{}", self.num.to_decimal_string());
        }
        if let Some(k) = self.den.exact_pow2_exp() {
            if k >= 16 {
                return format!("{sign}{} / 2^{k}", self.num.to_decimal_string());
            }
        }
        format!(
            "{sign}{}/{}",
            self.num.to_decimal_string(),
            self.den.to_decimal_string()
        )
    }

    pub fn numerator_decimal(&self) -> String {
        self.num.to_decimal_string()
    }

    pub fn denominator_decimal(&self) -> String {
        self.den.to_decimal_string()
    }

    pub fn den_pow2_exp(&self) -> Option<u32> {
        self.den.exact_pow2_exp()
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => {
                let lhs = self.num.mul(&other.den);
                let rhs = other.num.mul(&self.den);
                lhs.cmp(&rhs)
            }
            (true, true) => {
                let lhs = self.num.mul(&other.den);
                let rhs = other.num.mul(&self.den);
                rhs.cmp(&lhs)
            }
        }
    }
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_exact())
    }
}
