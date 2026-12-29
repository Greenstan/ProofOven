use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;

use proofoven_syntax::{BinOp, Expr, UnaryOp};

use crate::types::SecurityRegime;

// ============================================================================
// 0. Exact Arbitrary-Precision Rational Arithmetic (PRF-19, zero extra deps)
// ============================================================================

/// Arbitrary-precision non-negative integer stored in little-endian base-2^32 limbs.
/// Invariant: no trailing zero limbs (`0` is represented by an empty `Vec`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct BigNat {
    limbs: Vec<u32>,
}

impl BigNat {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        if hi == 0 {
            Self { limbs: vec![lo] }
        } else {
            Self { limbs: vec![lo, hi] }
        }
    }

    pub fn from_u128(mut v: u128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let mut limbs = Vec::with_capacity(4);
        while v > 0 {
            limbs.push(v as u32);
            v >>= 32;
        }
        Self { limbs }
    }

    pub fn pow2(exp: u32) -> Self {
        let word = (exp / 32) as usize;
        let bit = exp % 32;
        let mut limbs = vec![0u32; word + 1];
        limbs[word] = 1u32 << bit;
        Self { limbs }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        self.limbs.len() == 1 && self.limbs[0] == 1
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub fn bit_len(&self) -> usize {
        let Some(&top) = self.limbs.last() else {
            return 0;
        };
        (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
    }

    pub fn trailing_zeros(&self) -> usize {
        for (i, &w) in self.limbs.iter().enumerate() {
            if w != 0 {
                return i * 32 + w.trailing_zeros() as usize;
            }
        }
        0
    }

    /// If `self == 2^k` for some `k`, returns `Some(k)`.
    pub fn exact_pow2_exp(&self) -> Option<u32> {
        if self.is_zero() {
            return None;
        }
        let tz = self.trailing_zeros();
        if self.bit_len() == tz + 1 {
            u32::try_from(tz).ok()
        } else {
            None
        }
    }

    fn get_bit(&self, idx: usize) -> bool {
        let word = idx / 32;
        let bit = idx % 32;
        self.limbs.get(word).is_some_and(|&w| ((w >> bit) & 1) != 0)
    }

    fn set_bit(&mut self, idx: usize) {
        let word = idx / 32;
        let bit = idx % 32;
        if self.limbs.len() <= word {
            self.limbs.resize(word + 1, 0);
        }
        self.limbs[word] |= 1u32 << bit;
    }

    fn shl1_in_place(&mut self, low_bit: bool) {
        let mut carry = u32::from(low_bit);
        for w in &mut self.limbs {
            let next_carry = *w >> 31;
            *w = (*w << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    pub fn shl_bits(&self, shift: usize) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        let word_shift = shift / 32;
        let bit_shift = shift % 32;
        let mut out = vec![0u32; self.limbs.len() + word_shift + 1];
        if bit_shift == 0 {
            out[word_shift..word_shift + self.limbs.len()].copy_from_slice(&self.limbs);
        } else {
            let mut carry = 0u32;
            for (i, &w) in self.limbs.iter().enumerate() {
                out[i + word_shift] = (w << bit_shift) | carry;
                carry = w >> (32 - bit_shift);
            }
            out[self.limbs.len() + word_shift] = carry;
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    pub fn shr_bits(&self, shift: usize) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        let word_shift = shift / 32;
        if word_shift >= self.limbs.len() {
            return Self::zero();
        }
        let bit_shift = shift % 32;
        let new_len = self.limbs.len() - word_shift;
        let mut out = vec![0u32; new_len];
        if bit_shift == 0 {
            out.copy_from_slice(&self.limbs[word_shift..]);
        } else {
            let mut carry = 0u32;
            for i in (0..new_len).rev() {
                let w = self.limbs[i + word_shift];
                out[i] = (w >> bit_shift) | carry;
                carry = w << (32 - bit_shift);
            }
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    pub fn add(&self, other: &Self) -> Self {
        let len = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry = 0u64;
        for i in 0..len {
            let a = u64::from(self.limbs.get(i).copied().unwrap_or(0));
            let b = u64::from(other.limbs.get(i).copied().unwrap_or(0));
            let sum = a + b + carry;
            out.push(sum as u32);
            carry = sum >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    /// Requires `self >= other`.
    pub fn sub(&self, other: &Self) -> Self {
        debug_assert!(self >= other);
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = i64::from(self.limbs[i]);
            let b = i64::from(other.limbs.get(i).copied().unwrap_or(0));
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let prod = u64::from(a) * u64::from(b) + u64::from(out[i + j]) + carry;
                out[i + j] = prod as u32;
                carry = prod >> 32;
            }
            out[i + other.limbs.len()] = carry as u32;
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul_add_u32(&mut self, mul: u32, add: u32) {
        let mut carry = u64::from(add);
        for w in &mut self.limbs {
            let prod = u64::from(*w) * u64::from(mul) + carry;
            *w = prod as u32;
            carry = prod >> 32;
        }
        if carry != 0 {
            self.limbs.push(carry as u32);
        }
        self.trim();
    }

    fn div_rem_u32(&self, d: u32) -> (Self, u32) {
        debug_assert!(d != 0);
        let mut q = vec![0u32; self.limbs.len()];
        let mut rem = 0u64;
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 32) | u64::from(self.limbs[i]);
            q[i] = (cur / u64::from(d)) as u32;
            rem = cur % u64::from(d);
        }
        let mut res = Self { limbs: q };
        res.trim();
        (res, rem as u32)
    }

    pub fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        assert!(!divisor.is_zero(), "BigNat division by zero");
        if self < divisor {
            return (Self::zero(), self.clone());
        }
        if divisor.is_one() {
            return (self.clone(), Self::zero());
        }
        if divisor.limbs.len() == 1 {
            let (q, r) = self.div_rem_u32(divisor.limbs[0]);
            return (q, Self::from_u64(u64::from(r)));
        }
        let mut q = Self::zero();
        let mut r = Self::zero();
        for i in (0..self.bit_len()).rev() {
            r.shl1_in_place(self.get_bit(i));
            if r >= *divisor {
                r = r.sub(divisor);
                q.set_bit(i);
            }
        }
        q.trim();
        r.trim();
        (q, r)
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        if a.is_zero() {
            return b.clone();
        }
        if b.is_zero() {
            return a.clone();
        }
        let mut u = a.clone();
        let mut v = b.clone();
        let shift = u.trailing_zeros().min(v.trailing_zeros());
        let utz = u.trailing_zeros();
        u = u.shr_bits(utz);
        loop {
            let vtz = v.trailing_zeros();
            v = v.shr_bits(vtz);
            if u > v {
                std::mem::swap(&mut u, &mut v);
            }
            v = v.sub(&u);
            if v.is_zero() {
                break;
            }
        }
        u.shl_bits(shift)
    }

    pub fn pow_u32(&self, mut exp: u32) -> Option<Self> {
        if exp == 0 {
            return Some(Self::one());
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        if self.is_one() {
            return Some(Self::one());
        }
        if let Some(k) = self.exact_pow2_exp() {
            let total = k.checked_mul(exp)?;
            if total > 16_384 {
                return None;
            }
            return Some(Self::pow2(total));
        }
        // Cap bit growth to protect against DoS on extreme exponents.
        let est_bits = self.bit_len().saturating_mul(exp as usize);
        if est_bits > 16_384 {
            return None;
        }
        let mut base = self.clone();
        let mut acc = Self::one();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        Some(acc)
    }

    pub fn from_decimal_str(s: &str) -> Option<Self> {
        let trimmed = s.trim();
        if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let mut acc = Self::zero();
        for chunk in trimmed.as_bytes().chunks(9) {
            let mut val = 0u32;
            let mut mul = 1u32;
            for &b in chunk {
                val = val * 10 + u32::from(b - b'0');
                mul *= 10;
            }
            acc.mul_add_u32(mul, val);
        }
        Some(acc)
    }

    pub fn to_decimal_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut cur = self.clone();
        let mut chunks = Vec::new();
        while !cur.is_zero() {
            let (q, rem) = cur.div_rem_u32(1_000_000_000);
            chunks.push(rem);
            cur = q;
        }
        let mut out = String::new();
        if let Some(&first) = chunks.last() {
            out.push_str(&first.to_string());
        }
        for &c in chunks.iter().rev().skip(1) {
            out.push_str(&format!("{c:09}"));
        }
        out
    }

    /// Extract top <=53 significant bits as `(mantissa_f64, bit_shift)` where `self ≈ mantissa * 2^bit_shift`.
    fn top_bits_f64(&self) -> (f64, i32) {
        let bl = self.bit_len();
        if bl == 0 {
            return (0.0, 0);
        }
        let shift = bl.saturating_sub(53);
        let top = self.shr_bits(shift);
        let mut v = 0u64;
        for &w in top.limbs.iter().rev() {
            v = (v << 32) | u64::from(w);
        }
        (v as f64, shift as i32)
    }

    pub fn to_f64(&self) -> f64 {
        let (m, shift) = self.top_bits_f64();
        scale_f64_pow2(m, shift)
    }
}

impl Ord for BigNat {
    fn cmp(&self, other: &Self) -> Ordering {
        self.limbs
            .len()
            .cmp(&other.limbs.len())
            .then_with(|| self.limbs.iter().rev().cmp(other.limbs.iter().rev()))
    }
}

impl PartialOrd for BigNat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn scale_f64_pow2(mut val: f64, mut exp: i32) -> f64 {
    if val == 0.0 || !val.is_finite() {
        return val;
    }
    while exp > 1020 {
        val *= 2.0_f64.powi(1020);
        exp -= 1020;
        if !val.is_finite() {
            return val;
        }
    }
    while exp < -1020 {
        val *= 2.0_f64.powi(-1020);
        exp += 1020;
        if val == 0.0 {
            return 0.0;
        }
    }
    val * 2.0_f64.powi(exp)
}

/// Exact arbitrary-precision signed rational number `(-1)^neg * num / den`.
/// Always stored in reduced form (`gcd(num, den) == 1`, `den >= 1`, `num == 0 => !neg && den == 1`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExactRat {
    neg: bool,
    num: BigNat,
    den: BigNat,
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

// ============================================================================
// 1. Symbolic Advantage Keys & Polynomial Coefficients
// ============================================================================

/// A canonical key identifying a cryptographic advantage term `Adv(name)^(exp_num/exp_den)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AdvKey {
    pub name: String,
    pub exp_num: u32,
    pub exp_den: u32,
}

impl AdvKey {
    pub fn linear(name: impl Into<String>) -> Self {
        Self {
            name: canonical_assump_name(&name.into()),
            exp_num: 1,
            exp_den: 1,
        }
    }

    pub fn sqrt(name: impl Into<String>) -> Self {
        Self {
            name: canonical_assump_name(&name.into()),
            exp_num: 1,
            exp_den: 2,
        }
    }

    pub fn base_name(&self) -> &str {
        self.name.split('(').next().unwrap_or(&self.name)
    }

    pub fn root_exponent(&self) -> f64 {
        if self.exp_den == 0 {
            1.0
        } else {
            self.exp_num as f64 / self.exp_den as f64
        }
    }

    /// Exact rational comparison `self.exp_num / self.exp_den <= other.exp_num / other.exp_den`.
    pub fn root_exponent_le(&self, other: &AdvKey) -> bool {
        let sd = if self.exp_den == 0 { 1u128 } else { u128::from(self.exp_den) };
        let od = if other.exp_den == 0 { 1u128 } else { u128::from(other.exp_den) };
        u128::from(self.exp_num) * od <= u128::from(other.exp_num) * sd
    }

    pub fn matches_claim(&self, claim: &AdvKey) -> bool {
        if self.name.eq_ignore_ascii_case(&claim.name) {
            return true;
        }
        // Allow `Adv(DDH)` to match `Adv(DDH(G))` or vice-versa when base names match
        // and one omits type/group parameters.
        let s_has_paren = self.name.contains('(');
        let c_has_paren = claim.name.contains('(');
        if s_has_paren != c_has_paren
            && self.base_name().eq_ignore_ascii_case(claim.base_name())
        {
            return true;
        }
        false
    }
}

/// Symbolic multiplier polynomial `sum_i coeff_i * prod_j var_j^(pow_j)` backed by
/// exact arbitrary-precision rationals (`exact_terms`), with `terms` kept synced as
/// `f64` approximations solely for concrete bit-security estimation & logging.
#[derive(Debug, Clone, Default)]
pub struct SymCoeff {
    /// Display/estimator `f64` mirror of `exact_terms` (NEVER used for soundness checks).
    pub terms: BTreeMap<BTreeMap<String, u32>, f64>,
    /// Authoritative exact rational coefficients keyed by monomial `(var -> exp)`.
    pub exact_terms: BTreeMap<BTreeMap<String, u32>, ExactRat>,
}

impl PartialEq for SymCoeff {
    fn eq(&self, other: &Self) -> bool {
        self.exact_terms == other.exact_terms
    }
}

impl Eq for SymCoeff {}

impl SymCoeff {
    fn sync_f64_cache(&mut self) {
        self.exact_terms.retain(|_, v| !v.is_zero());
        self.terms.clear();
        for (mono, val) in &self.exact_terms {
            self.terms.insert(mono.clone(), val.to_f64());
        }
    }

    pub fn constant_exact(val: ExactRat) -> Self {
        let mut s = Self::default();
        if !val.is_zero() {
            s.exact_terms.insert(BTreeMap::new(), val);
            s.sync_f64_cache();
        }
        s
    }

    pub fn constant_int(val: i128) -> Self {
        Self::constant_exact(ExactRat::from_i128(val))
    }

    pub fn constant(val: f64) -> Self {
        Self::constant_exact(ExactRat::from_f64(val))
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut mono = BTreeMap::new();
        mono.insert(name.into(), 1);
        let mut s = Self::default();
        s.exact_terms.insert(mono, ExactRat::one());
        s.sync_f64_cache();
        s
    }

    pub fn is_zero(&self) -> bool {
        self.exact_terms.values().all(ExactRat::is_zero)
    }

    pub fn is_constant_one(&self) -> bool {
        self.exact_terms.len() == 1
            && self
                .exact_terms
                .get(&BTreeMap::new())
                .is_some_and(ExactRat::is_one)
    }

    pub fn has_negative_term(&self) -> bool {
        self.exact_terms.values().any(ExactRat::is_neg)
    }

    pub fn add_assign(&mut self, other: &SymCoeff) {
        for (mono, val) in &other.exact_terms {
            let next = match self.exact_terms.get(mono) {
                Some(existing) => existing.add(val),
                None => val.clone(),
            };
            if next.is_zero() {
                self.exact_terms.remove(mono);
            } else {
                self.exact_terms.insert(mono.clone(), next);
            }
        }
        self.sync_f64_cache();
    }

    pub fn scale_exact(&self, factor: &ExactRat) -> Self {
        if factor.is_zero() {
            return Self::default();
        }
        let mut out = Self::default();
        for (mono, val) in &self.exact_terms {
            let v = val.mul(factor);
            if !v.is_zero() {
                out.exact_terms.insert(mono.clone(), v);
            }
        }
        out.sync_f64_cache();
        out
    }

    pub fn scale(&self, factor: f64) -> Self {
        self.scale_exact(&ExactRat::from_f64(factor))
    }

    pub fn mul(&self, other: &SymCoeff) -> Self {
        let mut out = Self::default();
        for (m1, v1) in &self.exact_terms {
            for (m2, v2) in &other.exact_terms {
                let mut m = m1.clone();
                for (var, &pow) in m2 {
                    *m.entry(var.clone()).or_insert(0) += pow;
                }
                let prod = v1.mul(v2);
                let next = match out.exact_terms.get(&m) {
                    Some(existing) => existing.add(&prod),
                    None => prod,
                };
                if next.is_zero() {
                    out.exact_terms.remove(&m);
                } else {
                    out.exact_terms.insert(m, next);
                }
            }
        }
        out.sync_f64_cache();
        out
    }

    pub fn max_with(&self, other: &SymCoeff) -> Self {
        let mut out = self.clone();
        for (mono, oval) in &other.exact_terms {
            match out.exact_terms.get_mut(mono) {
                Some(sval) => {
                    if oval > sval {
                        *sval = oval.clone();
                    }
                }
                None => {
                    if self.single_mono_dominated_by(mono, oval) {
                        out.exact_terms
                            .retain(|m, _| !mono_dominates(mono, m) || m == mono);
                        out.exact_terms.insert(mono.clone(), oval.clone());
                    } else if !self
                        .exact_terms
                        .iter()
                        .any(|(m, v)| mono_dominates(m, mono) && v >= oval)
                    {
                        out.exact_terms.insert(mono.clone(), oval.clone());
                    }
                }
            }
        }
        out.sync_f64_cache();
        out
    }

    fn single_mono_dominated_by(&self, dom: &BTreeMap<String, u32>, dom_val: &ExactRat) -> bool {
        self.exact_terms
            .iter()
            .any(|(m, v)| m != dom && mono_dominates(dom, m) && dom_val >= v)
    }

    /// Exact rational check `self <= other` under the standard assumption that positive
    /// symbolic parameters (`delta`, `q_H`, `q`, `n`, `U`, ...) satisfy `var >= 1`.
    pub fn is_le(&self, other: &SymCoeff) -> bool {
        if self.is_zero() {
            return !other.has_negative_term();
        }
        if other.is_zero() {
            return self.exact_terms.values().all(|v| !v.is_pos());
        }
        let mut remaining_other = other.exact_terms.clone();
        for (sm, sv) in &self.exact_terms {
            if !sv.is_pos() {
                continue;
            }
            if let Some(ov) = remaining_other.get_mut(sm) {
                if *ov >= *sv {
                    *ov = ov.sub(sv);
                    continue;
                }
                return false;
            }
            let dominator = remaining_other
                .iter()
                .find(|(om, ov)| *ov >= sv && mono_dominates(om, sm))
                .map(|(om, _)| om.clone());
            if let Some(dom_key) = dominator {
                if let Some(ov) = remaining_other.get_mut(&dom_key) {
                    *ov = ov.sub(sv);
                }
            } else {
                return false;
            }
        }
        true
    }

    /// True if `self` involves any symbolic variable (like `delta`, `q_H`, `U`) that `other` omits.
    pub fn has_missing_multiplier_in(&self, other: &SymCoeff) -> Option<String> {
        for (sm, sv) in &self.exact_terms {
            if !sv.is_pos() || sm.is_empty() {
                continue;
            }
            let covered = other
                .exact_terms
                .iter()
                .any(|(om, ov)| ov.is_pos() && mono_dominates(om, sm));
            if !covered {
                return Some(format_mono(sm));
            }
        }
        None
    }

    pub fn constant_exact_value(&self) -> ExactRat {
        self.exact_terms
            .get(&BTreeMap::new())
            .cloned()
            .unwrap_or_else(ExactRat::zero)
    }

    pub fn constant_value(&self) -> f64 {
        self.constant_exact_value().to_f64()
    }

    pub fn is_pure_constant(&self) -> bool {
        self.exact_terms.len() == 1 && self.exact_terms.contains_key(&BTreeMap::new())
    }

    pub fn format_inline(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut parts = Vec::new();
        for (mono, val) in &self.exact_terms {
            if val.is_zero() {
                continue;
            }
            let mstr = format_mono(mono);
            if mstr.is_empty() {
                parts.push(val.format_exact());
            } else if val.is_one() {
                parts.push(mstr);
            } else {
                parts.push(format!("{} * {}", val.format_exact(), mstr));
            }
        }
        parts.join(" + ")
    }
}

fn mono_dominates(hi: &BTreeMap<String, u32>, lo: &BTreeMap<String, u32>) -> bool {
    for (v, &p) in lo {
        if hi.get(v).copied().unwrap_or(0) < p {
            return false;
        }
    }
    true
}

fn format_mono(mono: &BTreeMap<String, u32>) -> String {
    let mut parts = Vec::new();
    for (v, &p) in mono {
        if p == 1 {
            parts.push(v.clone());
        } else if p > 1 {
            parts.push(format!("{v}^{p}"));
        }
    }
    parts.join(" * ")
}

/// Normalized statistical / negligible bound atom.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StatTerm {
    /// Normalized `numer / 2^pow2_sym`, e.g. `(delta + q_H)^2 / 2^lambda`
    /// with any additive constant `+k` in the exponent folded into the term coefficient `2^(-k)`.
    Pow2Ratio { numer: String, pow2_sym: String },
    /// `negl(param)`
    Negl(String),
    /// Generic normalized symbolic statistical term.
    Raw(String),
}

impl StatTerm {
    pub fn format_atom(&self) -> String {
        match self {
            StatTerm::Pow2Ratio { numer, pow2_sym } => {
                format!("{numer} / 2^{pow2_sym}")
            }
            StatTerm::Negl(p) => format!("negl({p})"),
            StatTerm::Raw(r) => r.clone(),
        }
    }
}

/// Structured symbolic advantage bound expression backed by exact arbitrary-precision
/// rationals (`exact_constant`, `exact_stat_terms`, `SymCoeff::exact_terms`), with
/// `constant` and `stat_terms` kept synced as `f64` caches for `estimator.rs` display only.
#[derive(Debug, Clone, Default)]
pub struct BoundExpr {
    /// Display/estimator `f64` mirror of `exact_constant` (NEVER used for soundness checks).
    pub constant: f64,
    /// Authoritative exact rational constant term.
    pub exact_constant: ExactRat,
    pub adv_terms: BTreeMap<AdvKey, SymCoeff>,
    /// Display/estimator `f64` mirror of `exact_stat_terms` (NEVER used for soundness checks).
    pub stat_terms: BTreeMap<StatTerm, f64>,
    /// Authoritative exact rational coefficients for statistical terms.
    pub exact_stat_terms: BTreeMap<StatTerm, ExactRat>,
}

/// Alias matching Spec 14 PRF-19 terminology.
pub type BoundPoly = BoundExpr;

impl PartialEq for BoundExpr {
    fn eq(&self, other: &Self) -> bool {
        self.exact_constant == other.exact_constant
            && self.adv_terms == other.adv_terms
            && self.exact_stat_terms == other.exact_stat_terms
    }
}

impl Eq for BoundExpr {}

/// Detailed failure reason when verifying `summed <= claimed`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundMismatch {
    /// Claimed `0` (perfect security) but summed hop bound is non-zero.
    NonZeroVsZero { summed: String },
    /// Summed bound invokes an assumption absent from the claimed bound.
    DroppedAssumption { assumption: String, summed_coeff: String },
    /// Summed bound carries a stronger root exponent (e.g. `sqrt(Adv)` vs `Adv`).
    RootExponentMismatch {
        assumption: String,
        summed_exp: String,
        claimed_exp: String,
    },
    /// Hybrid/query multiplier (e.g. `delta`) is missing or undercounted in the claim.
    UndercountedMultiplier {
        assumption: String,
        missing: String,
        summed_coeff: String,
        claimed_coeff: String,
    },
    /// Numeric coefficient in summed bound exceeds claimed coefficient.
    CoefficientExceeded {
        term: String,
        summed_coeff: String,
        claimed_coeff: String,
    },
    /// Statistical or negligible term missing or exceeded in the claim.
    MissingStatTerm { term: String, coeff: String },
    /// Constant statistical loss exceeds claimed constant.
    ConstantExceeded { summed: ExactRat, claimed: ExactRat },
}

impl BoundMismatch {
    pub fn diagnostic_code(&self) -> &'static str {
        match self {
            BoundMismatch::NonZeroVsZero { .. } => "E_REDUCTION_FALSIFIED",
            BoundMismatch::DroppedAssumption { .. } => "E_LEAN_BOUND_MISMATCH",
            BoundMismatch::RootExponentMismatch { .. } => "E_LEAN_BOUND_MISMATCH",
            BoundMismatch::UndercountedMultiplier { .. } => "E_LEAN_COST_MISMATCH",
            BoundMismatch::CoefficientExceeded { .. } => "E_LEAN_COST_MISMATCH",
            BoundMismatch::MissingStatTerm { .. } => "E_LEAN_BOUND_MISMATCH",
            BoundMismatch::ConstantExceeded { .. } => "E_REDUCTION_FALSIFIED",
        }
    }

    pub fn message(&self) -> String {
        match self {
            BoundMismatch::NonZeroVsZero { summed } => {
                format!("claimed zero advantage bound (0), but proof hops accumulate non-zero loss '{summed}'")
            }
            BoundMismatch::DroppedAssumption { assumption, summed_coeff } => {
                format!("dropped assumption term '{summed_coeff} * Adv({assumption})' is missing from claimed bound")
            }
            BoundMismatch::RootExponentMismatch {
                assumption,
                summed_exp,
                claimed_exp,
            } => {
                format!("root exponent mismatch on Adv({assumption}): hops require exponent {summed_exp} (>= claimed exponent {claimed_exp})")
            }
            BoundMismatch::UndercountedMultiplier {
                assumption,
                missing,
                summed_coeff,
                claimed_coeff,
            } => {
                format!("undercounted hybrid/query multiplier '{missing}' on Adv({assumption}): summed '{summed_coeff}' exceeds claimed '{claimed_coeff}'")
            }
            BoundMismatch::CoefficientExceeded {
                term,
                summed_coeff,
                claimed_coeff,
            } => {
                format!("bound coefficient exceeded on '{term}': summed '{summed_coeff}' > claimed '{claimed_coeff}'")
            }
            BoundMismatch::MissingStatTerm { term, coeff } => {
                format!("statistical term '{coeff} * {term}' is missing or exceeds claimed bound")
            }
            BoundMismatch::ConstantExceeded { summed, claimed } => {
                format!(
                    "constant advantage loss {} exceeds claimed constant {}",
                    summed.format_exact(),
                    claimed.format_exact()
                )
            }
        }
    }
}

impl BoundExpr {
    fn sync_f64_cache(&mut self) {
        self.constant = self.exact_constant.to_f64();
        self.exact_stat_terms.retain(|_, v| !v.is_zero());
        self.stat_terms.clear();
        for (k, v) in &self.exact_stat_terms {
            self.stat_terms.insert(k.clone(), v.to_f64());
        }
    }

    pub fn zero() -> Self {
        Self::default()
    }

    pub fn constant_exact(val: ExactRat) -> Self {
        let mut out = Self {
            exact_constant: val,
            ..Self::default()
        };
        out.sync_f64_cache();
        out
    }

    pub fn constant(val: f64) -> Self {
        Self::constant_exact(ExactRat::from_f64(val))
    }

    pub fn adv(name: impl Into<String>, coeff: SymCoeff) -> Self {
        let mut out = Self::default();
        if !coeff.is_zero() {
            out.adv_terms.insert(AdvKey::linear(name), coeff);
        }
        out
    }

    pub fn adv_sqrt(name: impl Into<String>, coeff: SymCoeff) -> Self {
        let mut out = Self::default();
        if !coeff.is_zero() {
            out.adv_terms.insert(AdvKey::sqrt(name), coeff);
        }
        out
    }

    fn insert_stat_term(&mut self, term: StatTerm, coeff: ExactRat) {
        if coeff.is_zero() {
            return;
        }
        let next = match self.exact_stat_terms.get(&term) {
            Some(existing) => existing.add(&coeff),
            None => coeff,
        };
        if next.is_zero() {
            self.exact_stat_terms.remove(&term);
        } else {
            self.exact_stat_terms.insert(term, next);
        }
        self.sync_f64_cache();
    }

    pub fn clamp_constant_to_one(&mut self) {
        let one = ExactRat::one();
        if self.exact_constant > one {
            self.exact_constant = one;
            self.sync_f64_cache();
        }
    }

    pub fn is_zero(&self) -> bool {
        self.exact_constant.is_zero()
            && self.adv_terms.values().all(SymCoeff::is_zero)
            && self.exact_stat_terms.values().all(ExactRat::is_zero)
    }

    /// True if any numeric constant, advantage term coefficient, or statistical term coefficient is negative.
    pub fn has_negative_term(&self) -> bool {
        if self.exact_constant.is_neg() {
            return true;
        }
        if self.adv_terms.values().any(SymCoeff::has_negative_term) {
            return true;
        }
        if self.exact_stat_terms.values().any(ExactRat::is_neg) {
            return true;
        }
        false
    }

    pub fn classify_regime(&self) -> SecurityRegime {
        if self.adv_terms.values().any(|c| !c.is_zero()) {
            SecurityRegime::Computational
        } else if self.exact_constant.is_pos()
            || self.exact_stat_terms.values().any(ExactRat::is_pos)
        {
            SecurityRegime::StatisticalIT
        } else {
            SecurityRegime::PerfectIT
        }
    }

    pub fn negate(&self) -> Self {
        let mut out = Self {
            exact_constant: self.exact_constant.neg(),
            ..Self::default()
        };
        let minus_one = ExactRat::from_i64(-1);
        for (k, c) in &self.adv_terms {
            out.adv_terms.insert(k.clone(), c.scale_exact(&minus_one));
        }
        for (t, v) in &self.exact_stat_terms {
            out.exact_stat_terms.insert(t.clone(), v.neg());
        }
        out.sync_f64_cache();
        out
    }

    pub fn add_assign(&mut self, other: &BoundExpr) {
        self.exact_constant = self.exact_constant.add(&other.exact_constant);
        for (k, c) in &other.adv_terms {
            self.adv_terms.entry(k.clone()).or_default().add_assign(c);
        }
        self.adv_terms.retain(|_, c| !c.is_zero());
        for (t, v) in &other.exact_stat_terms {
            let next = match self.exact_stat_terms.get(t) {
                Some(existing) => existing.add(v),
                None => v.clone(),
            };
            if next.is_zero() {
                self.exact_stat_terms.remove(t);
            } else {
                self.exact_stat_terms.insert(t.clone(), next);
            }
        }
        self.sync_f64_cache();
    }

    pub fn add(&self, other: &BoundExpr) -> Self {
        let mut out = self.clone();
        out.add_assign(other);
        out
    }

    pub fn mul_by_coeff(&self, factor: &SymCoeff) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        let mut out = Self::default();
        let const_val = factor.constant_exact_value();
        let is_pure_const = factor.is_pure_constant();

        if !self.exact_constant.is_zero() {
            if is_pure_const {
                out.exact_constant = self.exact_constant.mul(&const_val);
            } else {
                let raw = format!(
                    "({}) * {}",
                    factor.format_inline(),
                    self.exact_constant.format_exact()
                );
                out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            }
        }
        for (k, c) in &self.adv_terms {
            let scaled = c.mul(factor);
            if !scaled.is_zero() {
                out.adv_terms.insert(k.clone(), scaled);
            }
        }
        for (t, v) in &self.exact_stat_terms {
            if is_pure_const {
                out.insert_stat_term(t.clone(), v.mul(&const_val));
            } else {
                let scaled_term = match t {
                    StatTerm::Pow2Ratio { numer, pow2_sym } => StatTerm::Pow2Ratio {
                        numer: format!("{} * {}", factor.format_inline(), numer),
                        pow2_sym: pow2_sym.clone(),
                    },
                    StatTerm::Negl(p) => StatTerm::Negl(p.clone()),
                    StatTerm::Raw(r) => {
                        StatTerm::Raw(format!("{} * {r}", factor.format_inline()))
                    }
                };
                out.insert_stat_term(scaled_term, v.clone());
            }
        }
        out.sync_f64_cache();
        out
    }

    pub fn max_all(bounds: &[BoundExpr]) -> Self {
        let mut out = Self::zero();
        for b in bounds {
            if b.exact_constant > out.exact_constant {
                out.exact_constant = b.exact_constant.clone();
            }
            for (k, c) in &b.adv_terms {
                let entry = out.adv_terms.entry(k.clone()).or_default();
                *entry = entry.max_with(c);
            }
            for (t, v) in &b.exact_stat_terms {
                let entry = out
                    .exact_stat_terms
                    .entry(t.clone())
                    .or_insert_with(ExactRat::zero);
                if v > entry {
                    *entry = v.clone();
                }
            }
        }
        out.sync_f64_cache();
        out
    }

    /// Exact rational & symbolic check `self <= claimed`, returning all detected violations.
    /// Zero `f64` epsilon tolerance: `1 / 2^256 <= 0` ALWAYS fails!
    pub fn check_le(&self, claimed: &BoundExpr) -> Vec<BoundMismatch> {
        let mut errs = Vec::new();
        if self.is_zero() {
            if claimed.has_negative_term() {
                errs.push(BoundMismatch::ConstantExceeded {
                    summed: ExactRat::zero(),
                    claimed: claimed.exact_constant.clone(),
                });
            }
            return errs;
        }
        if claimed.is_zero() {
            if !self.has_negative_term() || self.exact_constant.is_pos()
                || self.adv_terms.values().any(|c| !c.is_zero())
                || self.exact_stat_terms.values().any(ExactRat::is_pos)
            {
                errs.push(BoundMismatch::NonZeroVsZero {
                    summed: self.format_canonical(),
                });
            }
            return errs;
        }

        // 1. Constant term check (100% exact rational comparison!)
        if self.exact_constant > claimed.exact_constant {
            errs.push(BoundMismatch::ConstantExceeded {
                summed: self.exact_constant.clone(),
                claimed: claimed.exact_constant.clone(),
            });
        }

        // 2. Assumption terms check
        for (sk, sc) in &self.adv_terms {
            if sc.is_zero() {
                continue;
            }
            let matched = claimed
                .adv_terms
                .iter()
                .filter(|(ck, _)| sk.matches_claim(ck))
                .collect::<Vec<_>>();

            if matched.is_empty() {
                errs.push(BoundMismatch::DroppedAssumption {
                    assumption: sk.name.clone(),
                    summed_coeff: sc.format_inline(),
                });
                continue;
            }

            // Since Adv in [0,1], smaller exponent means larger upper bound: Adv^(1/2) >= Adv^1.
            let best = matched
                .iter()
                .find(|(ck, _)| ck.root_exponent_le(sk));
            let Some((_ck, cc)) = best else {
                let (ck, _) = matched[0];
                errs.push(BoundMismatch::RootExponentMismatch {
                    assumption: sk.name.clone(),
                    summed_exp: format!("{}/{}", sk.exp_num, sk.exp_den),
                    claimed_exp: format!("{}/{}", ck.exp_num, ck.exp_den),
                });
                continue;
            };

            if !sc.is_le(cc) {
                if let Some(missing) = sc.has_missing_multiplier_in(cc) {
                    errs.push(BoundMismatch::UndercountedMultiplier {
                        assumption: sk.name.clone(),
                        missing,
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: cc.format_inline(),
                    });
                } else {
                    errs.push(BoundMismatch::CoefficientExceeded {
                        term: format!("Adv({})", sk.name),
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: cc.format_inline(),
                    });
                }
            }
        }

        // 3. Statistical terms check (100% exact rational comparison!)
        for (st, sv) in &self.exact_stat_terms {
            if !sv.is_pos() {
                continue;
            }
            let covered = match st {
                StatTerm::Pow2Ratio { numer, pow2_sym } => {
                    if let Some(cv) = claimed.exact_stat_terms.get(st) {
                        if sv <= cv {
                            true
                        } else {
                            errs.push(BoundMismatch::CoefficientExceeded {
                                term: st.format_atom(),
                                summed_coeff: sv.format_exact(),
                                claimed_coeff: cv.format_exact(),
                            });
                            true
                        }
                    } else {
                        let negl_covers = claimed.exact_stat_terms.keys().any(|ct| match ct {
                            StatTerm::Negl(p) => p == pow2_sym || p == "lambda",
                            _ => false,
                        });
                        let ratio_covers =
                            claimed.exact_stat_terms.iter().any(|(ct, cv)| match ct {
                                StatTerm::Pow2Ratio {
                                    numer: cn,
                                    pow2_sym: cp,
                                } => cp == pow2_sym && sv <= cv && numer_dominated_by(numer, cn),
                                _ => false,
                            });
                        negl_covers || ratio_covers
                    }
                }
                StatTerm::Negl(p) => claimed.exact_stat_terms.keys().any(|ct| match ct {
                    StatTerm::Negl(cp) => cp == p,
                    _ => false,
                }),
                StatTerm::Raw(r) => {
                    if let Some(cv) = claimed.exact_stat_terms.get(st) {
                        if sv <= cv {
                            true
                        } else {
                            errs.push(BoundMismatch::CoefficientExceeded {
                                term: r.clone(),
                                summed_coeff: sv.format_exact(),
                                claimed_coeff: cv.format_exact(),
                            });
                            true
                        }
                    } else {
                        false
                    }
                }
            };
            if !covered {
                errs.push(BoundMismatch::MissingStatTerm {
                    term: st.format_atom(),
                    coeff: sv.format_exact(),
                });
            }
        }

        errs
    }

    pub fn format_canonical(&self) -> String {
        let mut parts = Vec::new();
        for (k, c) in &self.adv_terms {
            if c.is_zero() {
                continue;
            }
            let adv_str = if k.exp_num == 1 && k.exp_den == 1 {
                format!("Adv({})", k.name)
            } else if k.exp_num == 1 && k.exp_den == 2 {
                format!("sqrt(Adv({}))", k.name)
            } else {
                format!("Adv({})^{{{}/{}}}", k.name, k.exp_num, k.exp_den)
            };
            if c.is_constant_one() {
                parts.push(adv_str);
            } else {
                parts.push(format!("{} * {adv_str}", c.format_inline()));
            }
        }
        for (t, v) in &self.exact_stat_terms {
            if v.is_zero() {
                continue;
            }
            let atom = t.format_atom();
            if v.is_one() {
                parts.push(atom);
            } else {
                parts.push(format!("{} * {atom}", v.format_exact()));
            }
        }
        if !self.exact_constant.is_zero() || parts.is_empty() {
            parts.push(self.exact_constant.format_exact());
        }
        parts.join(" + ")
    }
}

impl fmt::Display for BoundExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_canonical())
    }
}

/// Parse a `BoundExpr` directly from a `proofoven_syntax::Expr` using exact rational arithmetic.
pub fn parse_bound_ast(expr: &Expr) -> BoundExpr {
    // Handle lemma inequalities like `Pr[...] <= RHS` by extracting RHS.
    if let Expr::Binary { op: BinOp::Le, rhs, .. } = expr {
        return parse_bound_ast(&rhs.node);
    }

    match expr {
        Expr::Int(n) => BoundExpr::constant_exact(ExactRat::from_i128(*n)),
        Expr::BigInt(s) => BoundExpr::constant_exact(
            ExactRat::from_decimal_str(s).unwrap_or_else(ExactRat::zero),
        ),
        Expr::Float(x) => BoundExpr::constant_exact(ExactRat::from_f64(*x)),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => parse_bound_ast(&inner.node).negate(),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => parse_bound_ast(&lhs.node).add(&parse_bound_ast(&rhs.node)),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => parse_bound_ast(&lhs.node).add(&parse_bound_ast(&rhs.node).negate()),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            if let (Some(lv), Some(rv)) = (eval_const_exact(&lhs.node), eval_const_exact(&rhs.node))
            {
                return BoundExpr::constant_exact(lv.mul(&rv));
            }
            let lb = parse_bound_ast(&lhs.node);
            let rb = parse_bound_ast(&rhs.node);
            if let Some(c) = expr_as_sym_coeff(&lhs.node) {
                return rb.mul_by_coeff(&c);
            }
            if let Some(c) = expr_as_sym_coeff(&rhs.node) {
                return lb.mul_by_coeff(&c);
            }
            let raw = format!(
                "({}) * ({})",
                format_expr_compact(&lhs.node),
                format_expr_compact(&rhs.node)
            );
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            // Pure exact rational constants (including `1/4`, `1/2`, `1 / 2^256`, `3 / 2^512`)!
            if let (Some(n), Some(d)) = (eval_const_exact(&lhs.node), eval_const_exact(&rhs.node)) {
                if let Some(q) = n.div(&d) {
                    return BoundExpr::constant_exact(q);
                }
            }
            // Ratio over `2^(sym + offset)` or `2^k` (k >= 16) with symbolic numerator,
            // e.g. `(q_H + delta)^2 / 2^(lambda + 1)`, `q^2 / 2^256`.
            if let Some((pow2_sym, pow2_offset)) = parse_pow2_expr(&rhs.node) {
                let (ncoeff, numer) = normalize_numer_expr(&lhs.node);
                let coeff = ncoeff.mul(&ExactRat::pow2_i32(-pow2_offset));
                let mut out = BoundExpr::zero();
                out.insert_stat_term(StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
                return out;
            }
            // Fallback division by exact constant
            if let Some(d) = eval_const_exact(&rhs.node) {
                if let Some(inv) = ExactRat::one().div(&d) {
                    return parse_bound_ast(&lhs.node).mul_by_coeff(&SymCoeff::constant_exact(inv));
                }
            }
            let raw = format!(
                "{} / {}",
                format_expr_compact(&lhs.node),
                format_expr_compact(&rhs.node)
            );
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            // `Adv(X)^(1/2)`
            if let Some(exp_r) = eval_const_exact(&rhs.node) {
                let half = ExactRat::from_ratio(1, 2).unwrap();
                if exp_r == half {
                    let inner = parse_bound_ast(&lhs.node);
                    let mut out = BoundExpr::zero();
                    for (k, c) in inner.adv_terms {
                        out.adv_terms.insert(
                            AdvKey {
                                name: k.name,
                                exp_num: 1,
                                exp_den: 2,
                            },
                            c,
                        );
                    }
                    if !out.adv_terms.is_empty() {
                        return out;
                    }
                }
                if let Some(base) = eval_const_exact(&lhs.node) {
                    if let Some(exp_i) = exp_r.to_i64_if_int().and_then(|e| i32::try_from(e).ok()) {
                        if let Some(p) = base.pow_i32(exp_i) {
                            return BoundExpr::constant_exact(p);
                        }
                    }
                }
            }
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            if cname.eq_ignore_ascii_case("Adv") {
                let inner = args
                    .first()
                    .map(|a| format_expr_compact(&a.value.node))
                    .unwrap_or_else(|| "Unknown".to_string());
                return BoundExpr::adv(inner, SymCoeff::constant_exact(ExactRat::one()));
            }
            if cname.eq_ignore_ascii_case("sqrt") {
                if let Some(a0) = args.first() {
                    let inner = parse_bound_ast(&a0.value.node);
                    if !inner.adv_terms.is_empty() {
                        let mut out = BoundExpr::zero();
                        for (k, c) in inner.adv_terms {
                            out.adv_terms.insert(
                                AdvKey {
                                    name: k.name,
                                    exp_num: k.exp_num,
                                    exp_den: k.exp_den * 2,
                                },
                                c,
                            );
                        }
                        return out;
                    }
                    if inner.exact_constant.is_pos() {
                        return BoundExpr::constant(inner.exact_constant.to_f64().sqrt());
                    }
                }
            }
            if cname.eq_ignore_ascii_case("negl") {
                let p = args
                    .first()
                    .map(|a| format_expr_compact(&a.value.node))
                    .unwrap_or_else(|| "lambda".to_string());
                let mut out = BoundExpr::zero();
                out.insert_stat_term(StatTerm::Negl(p), ExactRat::one());
                return out;
            }
            if cname.eq_ignore_ascii_case("max") {
                let sub: Vec<BoundExpr> = args
                    .iter()
                    .map(|a| parse_bound_ast(&a.value.node))
                    .collect();
                return BoundExpr::max_all(&sub);
            }
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
        Expr::Ident(id) => {
            if id == "0" {
                return BoundExpr::zero();
            }
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(id.clone()), ExactRat::one());
            out
        }
        _ => {
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
    }
}

/// Parse a `BoundExpr` from a textual formula such as
/// `"delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda"`.
pub fn parse_bound_str(input: &str) -> BoundExpr {
    let trimmed = input.trim();
    if trimmed.is_empty() || trimmed == "0" {
        return BoundExpr::zero();
    }
    // Strip `Pr[...] <= ` prefix if present.
    let rhs = if let Some(idx) = trimmed.find("<=") {
        trimmed[idx + 2..].trim()
    } else {
        trimmed
    };
    if let Ok(spanned) = proofoven_syntax::parse_expr(rhs) {
        return parse_bound_ast(&spanned.node);
    }
    // Fallback: split on top-level '+' and parse atoms with exact rationals.
    let mut out = BoundExpr::zero();
    for term in split_top_level_plus(rhs) {
        let t = term.trim();
        if t.is_empty() || t == "0" {
            continue;
        }
        if let Some(v) = ExactRat::from_decimal_str(t) {
            out.add_assign(&BoundExpr::constant_exact(v));
        } else if let Some((n, d)) = t.split_once('/') {
            if let (Some(nv), Some(dv)) = (
                ExactRat::from_decimal_str(n.trim()),
                ExactRat::from_decimal_str(d.trim()),
            ) {
                if let Some(q) = nv.div(&dv) {
                    out.add_assign(&BoundExpr::constant_exact(q));
                    continue;
                }
            }
            out.insert_stat_term(StatTerm::Raw(t.to_string()), ExactRat::one());
        } else {
            out.insert_stat_term(StatTerm::Raw(t.to_string()), ExactRat::one());
        }
    }
    out
}

/// Extract a symbolic multiplier coefficient from a range expression like `1..=delta`,
/// `0..delta`, `1..=4`, or `0..q_H`.
pub fn extract_hybrid_multiplier(range_expr: &Expr) -> SymCoeff {
    match range_expr {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            if let (Some(s), Some(e)) = (eval_const_exact(&start.node), eval_const_exact(&end.node))
            {
                let mut count = e.sub(&s);
                if *inclusive {
                    count = count.add(&ExactRat::one());
                }
                let one = ExactRat::one();
                if count < one {
                    count = one;
                }
                return SymCoeff::constant_exact(count);
            }
            if let Some(c) = expr_as_sym_coeff(&end.node) {
                return c;
            }
            SymCoeff::var(format_expr_compact(&end.node))
        }
        _ => expr_as_sym_coeff(range_expr)
            .unwrap_or_else(|| SymCoeff::var(format_expr_compact(range_expr))),
    }
}

/// Format an AST expression compactly (used across `prover.rs` and `bound_algebra.rs`).
pub fn format_expr_compact(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(x) => ExactRat::from_f64(*x).format_exact(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, .. } => raw.clone(),
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(id) => id.clone(),
        Expr::Field { base, field } => format!("{}.{}", format_expr_compact(&base.node), field),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr_compact(&expr.node)),
            UnaryOp::Neg => format!("-{}", format_expr_compact(&expr.node)),
            UnaryOp::BitNot => format!("~{}", format_expr_compact(&expr.node)),
            UnaryOp::Not => format!("not {}", format_expr_compact(&expr.node)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let op_s = match op {
                BinOp::Pow => "^",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::ClMul => "clmul",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::RotL => "<<<",
                BinOp::RotR => ">>>",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "||",
                BinOp::Inter => "inter",
                BinOp::Union => "union",
                BinOp::BitAnd => "&",
                BinOp::Xor => "xor",
                BinOp::BitOr => "|",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::In => "in",
                BinOp::Indist => "~=",
                BinOp::IndistComp => "~=_c",
                BinOp::IndistStat => "~=_s",
                BinOp::IndistPerf => "===",
                BinOp::IsNotion => "is",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                BinOp::Tensor => "tensor",
                BinOp::After => "after",
            };
            if matches!(op, BinOp::Pow) {
                format!(
                    "{}^{}",
                    format_expr_compact(&lhs.node),
                    format_expr_compact(&rhs.node)
                )
            } else {
                format!(
                    "{} {op_s} {}",
                    format_expr_compact(&lhs.node),
                    format_expr_compact(&rhs.node)
                )
            }
        }
        Expr::Call { callee, args, .. } => {
            let c = format_expr_compact(&callee.node);
            let a = args
                .iter()
                .map(|arg| format_expr_compact(&arg.value.node))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{c}({a})")
        }
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!(
                "{}{sep}{}",
                format_expr_compact(&start.node),
                format_expr_compact(&end.node)
            )
        }
        Expr::Tuple(xs) => format!(
            "({})",
            xs.iter()
                .map(|x| format_expr_compact(&x.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Card(inner) => format!("|{}|", format_expr_compact(&inner.node)),
        Expr::Prob(inner) => format!("Pr[{}]", format_expr_compact(&inner.node)),
        Expr::Realizes { proto, func } => {
            format!(
                "{} realizes {}",
                format_expr_compact(&proto.node),
                format_expr_compact(&func.node)
            )
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                "{} indiff {} using {}",
                format_expr_compact(&construction.node),
                format_expr_compact(&ideal.node),
                format_expr_compact(&sim.node)
            ),
            None => format!(
                "{} indiff {}",
                format_expr_compact(&construction.node),
                format_expr_compact(&ideal.node)
            ),
        },
        _ => "<expr>".to_string(),
    }
}

pub fn canonical_assump_name(raw: &str) -> String {
    raw.chars().filter(|c| !c.is_whitespace()).collect()
}

fn callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(id) => id.clone(),
        Expr::Field { base, field } => format!("{}.{field}", callee_name(&base.node)),
        _ => format_expr_compact(expr),
    }
}

fn eval_const_exact(expr: &Expr) -> Option<ExactRat> {
    match expr {
        Expr::Int(n) => Some(ExactRat::from_i128(*n)),
        Expr::BigInt(s) => ExactRat::from_decimal_str(s),
        Expr::Float(x) if x.is_finite() => Some(ExactRat::from_f64(*x)),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => eval_const_exact(&expr.node).map(|v| v.neg()),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => Some(eval_const_exact(&lhs.node)?.add(&eval_const_exact(&rhs.node)?)),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => Some(eval_const_exact(&lhs.node)?.sub(&eval_const_exact(&rhs.node)?)),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Some(eval_const_exact(&lhs.node)?.mul(&eval_const_exact(&rhs.node)?)),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            let d = eval_const_exact(&rhs.node)?;
            eval_const_exact(&lhs.node)?.div(&d)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let base = eval_const_exact(&lhs.node)?;
            let exp_r = eval_const_exact(&rhs.node)?;
            let exp_i = exp_r.to_i64_if_int().and_then(|e| i32::try_from(e).ok())?;
            base.pow_i32(exp_i)
        }
        _ => None,
    }
}

fn expr_as_sym_coeff(expr: &Expr) -> Option<SymCoeff> {
    if let Some(v) = eval_const_exact(expr) {
        return Some(SymCoeff::constant_exact(v));
    }
    match expr {
        Expr::Ident(id) => Some(SymCoeff::var(id.clone())),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Some(expr_as_sym_coeff(&lhs.node)?.mul(&expr_as_sym_coeff(&rhs.node)?)),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let mut l = expr_as_sym_coeff(&lhs.node)?;
            l.add_assign(&expr_as_sym_coeff(&rhs.node)?);
            Some(l)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            if let (Expr::Ident(id), Some(p)) = (&lhs.node, eval_const_exact(&rhs.node)) {
                if let Some(pi) = p.to_i64_if_int() {
                    if pi >= 0 && pi <= i64::from(u32::MAX) {
                        let mut mono = BTreeMap::new();
                        if pi > 0 {
                            mono.insert(id.clone(), pi as u32);
                        }
                        let mut out = SymCoeff::default();
                        out.exact_terms.insert(mono, ExactRat::one());
                        out.sync_f64_cache();
                        return Some(out);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn parse_pow2_expr(expr: &Expr) -> Option<(String, i32)> {
    let Expr::Binary {
        op: BinOp::Pow,
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    let base = eval_const_exact(&lhs.node)?;
    if base != ExactRat::from_i64(2) {
        return None;
    }
    match &rhs.node {
        Expr::Ident(sym) => Some((sym.clone(), 0)),
        Expr::Int(n) if *n >= 16 => Some((format!("{n}"), 0)),
        Expr::Binary {
            op: BinOp::Add,
            lhs: rl,
            rhs: rr,
        } => {
            if let (Expr::Ident(sym), Some(off)) = (&rl.node, eval_const_exact(&rr.node)) {
                let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                return Some((sym.clone(), off_i));
            }
            if let (Some(off), Expr::Ident(sym)) = (eval_const_exact(&rl.node), &rr.node) {
                let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                return Some((sym.clone(), off_i));
            }
            None
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs: rl,
            rhs: rr,
        } => {
            if let (Expr::Ident(sym), Some(off)) = (&rl.node, eval_const_exact(&rr.node)) {
                let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                return Some((sym.clone(), off_i.checked_neg()?));
            }
            None
        }
        _ => None,
    }
}

fn normalize_numer_expr(expr: &Expr) -> (ExactRat, String) {
    match expr {
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let mut terms = Vec::new();
            collect_add_terms(&lhs.node, &mut terms);
            terms.sort();
            let base_str = if terms.len() == 1 {
                terms[0].clone()
            } else {
                format!("({})", terms.join(" + "))
            };
            (
                ExactRat::one(),
                format!("{base_str}^{}", format_expr_compact(&rhs.node)),
            )
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            if let Some(c) = eval_const_exact(&lhs.node) {
                let (rc, rn) = normalize_numer_expr(&rhs.node);
                return (c.mul(&rc), rn);
            }
            if let Some(c) = eval_const_exact(&rhs.node) {
                let (lc, ln) = normalize_numer_expr(&lhs.node);
                return (c.mul(&lc), ln);
            }
            (ExactRat::one(), format_expr_compact(expr))
        }
        _ => (ExactRat::one(), format_expr_compact(expr)),
    }
}

fn collect_add_terms(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            collect_add_terms(&lhs.node, out);
            collect_add_terms(&rhs.node, out);
        }
        _ => out.push(format_expr_compact(expr)),
    }
}

fn numer_dominated_by(small: &str, big: &str) -> bool {
    if small == big {
        return true;
    }
    let (sb, sp) = split_base_pow(small);
    let (bb, bp) = split_base_pow(big);
    if sp == bp {
        let s_atoms: Vec<&str> = sb
            .trim_matches(|c| c == '(' || c == ')')
            .split('+')
            .map(str::trim)
            .collect();
        let b_atoms: Vec<&str> = bb
            .trim_matches(|c| c == '(' || c == ')')
            .split('+')
            .map(str::trim)
            .collect();
        return s_atoms.iter().all(|a| b_atoms.contains(a));
    }
    false
}

fn split_base_pow(s: &str) -> (&str, &str) {
    if let Some((b, p)) = s.rsplit_once('^') {
        (b.trim(), p.trim())
    } else {
        (s.trim(), "1")
    }
}

fn split_top_level_plus(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '+' if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_rat_pow2_256_is_strictly_positive_and_never_rounds_to_zero() {
        let tiny = parse_bound_str("1 / 2^256");
        let zero = BoundExpr::zero();
        assert!(!tiny.is_zero(), "1 / 2^256 must never round to zero");
        assert!(tiny.exact_constant.is_pos());
        assert_eq!(tiny.classify_regime(), SecurityRegime::StatisticalIT);
        assert!(
            !tiny.check_le(&zero).is_empty(),
            "1 / 2^256 <= 0 must be rejected"
        );
        let smaller = parse_bound_str("1 / 2^257");
        assert!(smaller.check_le(&tiny).is_empty());
        assert!(!tiny.check_le(&smaller).is_empty());
        let doubled = tiny.add(&tiny);
        let expected = parse_bound_str("1 / 2^255");
        assert_eq!(doubled, expected);
    }
}
