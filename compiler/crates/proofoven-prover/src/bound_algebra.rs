use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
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

    /// Integer square root `floor(sqrt(self))` using binary Newton iteration.
    pub fn isqrt(&self) -> Self {
        if self.is_zero() || self.is_one() {
            return self.clone();
        }
        let bits = self.bit_len();
        let mut x = Self::pow2(((bits + 1) / 2) as u32);
        loop {
            let (q, _) = self.div_rem(&x);
            let next = x.add(&q).shr_bits(1);
            if next >= x {
                return x;
            }
            x = next;
        }
    }

    /// Exact integer square root if `self` is a perfect square, else `None`.
    pub fn exact_isqrt(&self) -> Option<Self> {
        let r = self.isqrt();
        if r.mul(&r) == *self {
            Some(r)
        } else {
            None
        }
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
        // Require exact canonical assumption name match (case-insensitive) including any
        // type/group parameters — never wildcard bare `DDH` against `DDH(G)` (`AUD-PRV-2`).
        self.name.eq_ignore_ascii_case(&claim.name)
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
    /// Rejects any negative term in `other` (`DEEP-LAT-05`), and splits consumption across
    /// exact matches plus dominating higher-degree monomials (`AUD-PRV-24`).
    pub fn is_le(&self, other: &SymCoeff) -> bool {
        self.try_subtract_from(other).is_some()
    }

    /// Attempt to cover `self` using `other` (assuming all symbolic vars >= 1), returning
    /// the remaining unused positive budget `other - self` on success, or `None` if `self`
    /// cannot be proved `<= other`. Rejects any negative term in `other`.
    pub fn try_subtract_from(&self, other: &SymCoeff) -> Option<SymCoeff> {
        if other.has_negative_term() {
            return None;
        }
        if self.is_zero() {
            return Some(other.clone());
        }
        if other.is_zero() {
            if self.exact_terms.values().all(|v| !v.is_pos()) {
                return Some(SymCoeff::default());
            }
            return None;
        }
        let mut remaining_other = other.exact_terms.clone();
        // Process higher-degree required monomials first so exact/tight dominators are
        // reserved for them before lower-degree terms consume them.
        let mut req_terms: Vec<(&BTreeMap<String, u32>, &ExactRat)> = self
            .exact_terms
            .iter()
            .filter(|(_, v)| v.is_pos())
            .collect();
        req_terms.sort_by(|(m1, _), (m2, _)| {
            let d1: u32 = m1.values().sum();
            let d2: u32 = m2.values().sum();
            d2.cmp(&d1).then_with(|| m1.cmp(m2))
        });

        for (sm, sv) in req_terms {
            let mut need = sv.clone();
            // 1. Consume exact monomial match first (up to available budget).
            if let Some(ov) = remaining_other.get_mut(sm) {
                if ov.is_pos() {
                    if *ov >= need {
                        *ov = ov.sub(&need);
                        need = ExactRat::zero();
                    } else {
                        need = need.sub(ov);
                        *ov = ExactRat::zero();
                    }
                }
            }
            // 2. Consume remaining need from dominating higher-degree monomials (smallest degree first).
            if need.is_pos() {
                let mut doms: Vec<BTreeMap<String, u32>> = remaining_other
                    .iter()
                    .filter(|(om, ov)| *om != sm && ov.is_pos() && mono_dominates(om, sm))
                    .map(|(om, _)| om.clone())
                    .collect();
                doms.sort_by(|m1, m2| {
                    let d1: u32 = m1.values().sum();
                    let d2: u32 = m2.values().sum();
                    d1.cmp(&d2).then_with(|| m1.cmp(m2))
                });
                for dom_key in doms {
                    if !need.is_pos() {
                        break;
                    }
                    if let Some(ov) = remaining_other.get_mut(&dom_key) {
                        if *ov >= need {
                            *ov = ov.sub(&need);
                            need = ExactRat::zero();
                        } else {
                            need = need.sub(ov);
                            *ov = ExactRat::zero();
                        }
                    }
                }
            }
            if need.is_pos() {
                return None;
            }
        }
        let mut rem = SymCoeff {
            exact_terms: remaining_other,
            terms: BTreeMap::new(),
        };
        rem.sync_f64_cache();
        Some(rem)
    }

    /// Raise a `SymCoeff` polynomial to a small non-negative integer power `exp`.
    pub fn pow_u32(&self, mut exp: u32) -> Option<Self> {
        if exp > 32 {
            return None;
        }
        let mut acc = Self::constant_exact(ExactRat::one());
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
                if acc.exact_terms.len() > 256 {
                    return None;
                }
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
                if base.exact_terms.len() > 256 {
                    return None;
                }
            }
        }
        Some(acc)
    }

    /// Exact/conservative square root of a non-negative `SymCoeff` multiplier (`RT-W1-5`).
    /// For odd variable exponents `v^(2k+1)`, emits `v^k * sqrt(v)` (exact!) instead of
    /// rounding up to `v^(k+1)`, so `sqrt(q * Adv)` is NEVER inflated to `q * sqrt(Adv)`.
    /// When `allow_upper_approx` is `false` (used on RHS claimed bounds), refuses to split
    /// multi-term sums (`sqrt(a+b) < sqrt(a)+sqrt(b)`) and only takes exact rational roots.
    pub fn sqrt_with_polarity(&self, allow_upper_approx: bool) -> Option<Self> {
        if self.has_negative_term() {
            return None;
        }
        let pos_terms: Vec<_> = self
            .exact_terms
            .iter()
            .filter(|(_, v)| v.is_pos())
            .collect();
        if !allow_upper_approx && pos_terms.len() > 1 {
            return None;
        }
        let mut out = Self::default();
        for (mono, val) in pos_terms {
            let r = if allow_upper_approx {
                val.sqrt_exact_or_upper()?
            } else {
                // On RHS (lower bound), compute exact root if perfect square, else floor rational root
                // (never inflate the claimed bound!).
                val.sqrt_exact_or_lower()?
            };
            let mut new_mono = BTreeMap::new();
            for (v, &p) in mono {
                let even = p / 2;
                if even > 0 {
                    *new_mono.entry(v.clone()).or_insert(0) += even;
                }
                if p % 2 == 1 {
                    *new_mono.entry(format!("sqrt({v})")).or_insert(0) += 1;
                }
            }
            let next = match out.exact_terms.get(&new_mono) {
                Some(existing) => existing.add(&r),
                None => r,
            };
            if !next.is_zero() {
                out.exact_terms.insert(new_mono, next);
            }
        }
        out.sync_f64_cache();
        Some(out)
    }

    pub fn sqrt_upper(&self) -> Option<Self> {
        self.sqrt_with_polarity(true)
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

fn mono_half_powers(mono: &BTreeMap<String, u32>) -> BTreeMap<String, u64> {
    let mut hp: BTreeMap<String, u64> = BTreeMap::new();
    for (v, &p) in mono {
        if let Some(inner) = v.strip_prefix("sqrt(").and_then(|s| s.strip_suffix(')')) {
            *hp.entry(inner.to_string()).or_insert(0) += p as u64;
        } else {
            *hp.entry(v.clone()).or_insert(0) += (p as u64) * 2;
        }
    }
    hp
}

fn mono_dominates(hi: &BTreeMap<String, u32>, lo: &BTreeMap<String, u32>) -> bool {
    let hi_hp = mono_half_powers(hi);
    let lo_hp = mono_half_powers(lo);
    for (v, &p) in &lo_hp {
        if hi_hp.get(v).copied().unwrap_or(0) < p {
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
                let needs_parens = (numer.contains(" + ") || numer.contains(" - "))
                    && !(numer.starts_with('(') && numer.ends_with(')'));
                if needs_parens {
                    format!("({numer}) / 2^{pow2_sym}")
                } else {
                    format!("{numer} / 2^{pow2_sym}")
                }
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
        let (mut cur_term, mut cur_coeff) = canonicalize_pow2_ratio_term(term, coeff);
        loop {
            let Some(existing) = self.exact_stat_terms.remove(&cur_term) else {
                if !cur_coeff.is_zero() {
                    self.exact_stat_terms.insert(cur_term, cur_coeff);
                }
                break;
            };
            let merged = existing.add(&cur_coeff);
            if merged.is_zero() {
                break;
            }
            let (next_term, next_coeff) = canonicalize_pow2_ratio_term(cur_term, merged);
            cur_term = next_term;
            cur_coeff = next_coeff;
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
            self.insert_stat_term(t.clone(), v.clone());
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
            } else if let Some(k) = self.exact_constant.den.exact_pow2_exp().filter(|&k| k >= 16) {
                let all_neg = !factor.exact_terms.is_empty()
                    && factor.exact_terms.values().all(ExactRat::is_neg);
                let signed_factor = if all_neg {
                    factor.scale_exact(&ExactRat::from_i64(-1))
                } else {
                    factor.clone()
                };
                let (poly_c, n_str) = poly_to_coeff_and_numer(&signed_factor);
                let num_rat = ExactRat::from_bignat_ratio(
                    self.exact_constant.neg ^ all_neg,
                    self.exact_constant.num.clone(),
                    BigNat::one(),
                )
                .unwrap_or_else(ExactRat::zero);
                out.insert_stat_term(
                    StatTerm::Pow2Ratio {
                        numer: n_str,
                        pow2_sym: k.to_string(),
                    },
                    num_rat.mul(&poly_c),
                );
            } else {
                let raw = format!(
                    "({}) * {}",
                    factor.format_inline(),
                    self.exact_constant.format_exact()
                );
                let all_neg = !factor.exact_terms.is_empty()
                    && factor.exact_terms.values().all(ExactRat::is_neg);
                let sign = if all_neg {
                    if self.exact_constant.is_neg() {
                        ExactRat::one()
                    } else {
                        ExactRat::from_i64(-1)
                    }
                } else if factor.has_negative_term() || self.exact_constant.is_neg() {
                    ExactRat::from_i64(-1)
                } else {
                    ExactRat::one()
                };
                out.insert_stat_term(StatTerm::Raw(raw), sign);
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
                let fac_str = if factor.exact_terms.len() > 1 {
                    format!("({})", factor.format_inline())
                } else {
                    factor.format_inline()
                };
                let all_neg = !factor.exact_terms.is_empty()
                    && factor.exact_terms.values().all(ExactRat::is_neg);
                let scaled_term = match t {
                    StatTerm::Pow2Ratio { numer, pow2_sym } => {
                        let combined = if let (Some(np), Some(p)) =
                            (parse_numer_as_poly(numer), Some(factor))
                        {
                            let prod = np.mul(p);
                            let (c_fac, n_str) = poly_to_coeff_and_numer(&prod);
                            let eff_coeff = if prod.has_negative_term() && c_fac.is_pos() {
                                c_fac.neg()
                            } else {
                                c_fac
                            };
                            out.insert_stat_term(
                                StatTerm::Pow2Ratio {
                                    numer: n_str,
                                    pow2_sym: pow2_sym.clone(),
                                },
                                v.mul(&eff_coeff),
                            );
                            continue;
                        } else {
                            let n_wrapped = if numer.contains(" + ") || numer.contains(" - ") {
                                format!("({numer})")
                            } else {
                                numer.clone()
                            };
                            format!("{fac_str} * {n_wrapped}")
                        };
                        StatTerm::Pow2Ratio {
                            numer: combined,
                            pow2_sym: pow2_sym.clone(),
                        }
                    }
                    StatTerm::Negl(p) => {
                        // W1-P2-19 + RT-W14-14: Never discard a symbolic multiplier (positive or negative)
                        // on `negl(p)` so `q * negl(lambda)` never collapses to `negl(lambda)`.
                        if all_neg && v.is_neg() {
                            out.insert_stat_term(StatTerm::Negl(p.clone()), v.neg());
                        } else {
                            let new_v = if all_neg || factor.has_negative_term() {
                                if v.is_neg() {
                                    v.clone()
                                } else {
                                    v.neg()
                                }
                            } else {
                                v.clone()
                            };
                            out.insert_stat_term(
                                StatTerm::Raw(format!("{fac_str} * negl({p})")),
                                new_v,
                            );
                        }
                        continue;
                    }
                    StatTerm::Raw(r) => {
                        let new_v = if all_neg {
                            v.neg()
                        } else if factor.has_negative_term() {
                            if v.is_neg() {
                                v.clone()
                            } else {
                                v.neg()
                            }
                        } else {
                            v.clone()
                        };
                        out.insert_stat_term(StatTerm::Raw(format!("{fac_str} * {r}")), new_v);
                        continue;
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

    /// Polarity-sound `max(...)` aggregation (`W1-P2-18`):
    /// - `upper == true` (LHS / summed loss): sound upper bound via `max_all` (`max(A, B) <= A + B`).
    /// - `upper == false` (RHS / claimed bound): NEVER inflates `max(A, B)` to `A + B` and NEVER
    ///   calls additive `SymCoeff::max_with`. Picks a provably dominant argument if one exists,
    ///   otherwise preserves an exact canonical opaque `StatTerm::Raw("max(...)")` so
    ///   `A + B <= max(A, B)` is ALWAYS rejected.
    pub fn max_all_with_polarity(bounds: &[BoundExpr], upper: bool) -> Self {
        if bounds.is_empty() {
            return Self::zero();
        }
        if bounds.len() == 1 {
            return bounds[0].clone();
        }
        if upper {
            return Self::max_all(bounds);
        }
        // Check whether one argument provably dominates every other argument.
        for (j, cand) in bounds.iter().enumerate() {
            if cand.has_negative_term() {
                continue;
            }
            let dominates_all = bounds
                .iter()
                .enumerate()
                .all(|(i, b)| i == j || b.check_le(cand).is_empty());
            if dominates_all {
                return cand.clone();
            }
        }
        if bounds.iter().all(BoundExpr::has_negative_term) {
            return bounds[0].clone();
        }
        // Incomparable arguments: retain non-dominated canonical representations as opaque `max(...)`.
        let mut kept: Vec<&BoundExpr> = Vec::new();
        for (i, b) in bounds.iter().enumerate() {
            let dominated = bounds.iter().enumerate().any(|(j, other)| {
                i != j
                    && !other.has_negative_term()
                    && b.check_le(other).is_empty()
                    && (!other.check_le(b).is_empty() || j < i)
            });
            if !dominated {
                kept.push(b);
            }
        }
        let mut parts: Vec<String> = if kept.is_empty() {
            bounds.iter().map(BoundExpr::format_canonical).collect()
        } else {
            kept.iter().map(|b| b.format_canonical()).collect()
        };
        parts.sort();
        parts.dedup();
        let mut out = Self::zero();
        out.insert_stat_term(
            StatTerm::Raw(format!("max({})", parts.join(", "))),
            ExactRat::one(),
        );
        out
    }

    /// Exact rational & symbolic check `self <= claimed`, returning all detected violations.
    /// Zero `f64` epsilon tolerance: `1 / 2^256 <= 0` ALWAYS fails!
    pub fn check_le(&self, claimed: &BoundExpr) -> Vec<BoundMismatch> {
        let mut errs = Vec::new();
        // Always reject any negative term in the claimed bound (`DEEP-LAT-05`),
        // whether `self` is zero or non-zero.
        if claimed.has_negative_term() {
            errs.push(BoundMismatch::ConstantExceeded {
                summed: self.exact_constant.clone(),
                claimed: claimed.exact_constant.clone(),
            });
            return errs;
        }
        // Reject invalid arithmetic sentinels in either bound (`AUD-PRV-9`).
        for st in self.exact_stat_terms.keys().chain(claimed.exact_stat_terms.keys()) {
            if let StatTerm::Raw(r) = st {
                if r.starts_with("invalid_") {
                    errs.push(BoundMismatch::MissingStatTerm {
                        term: r.clone(),
                        coeff: "1".to_string(),
                    });
                    return errs;
                }
            }
        }
        if self.is_zero() {
            return errs;
        }
        if claimed.is_zero() {
            if !self.has_negative_term()
                || self.exact_constant.is_pos()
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

        // 2. Assumption terms check — consume matched positive budget so one claimed
        // term can NEVER be reused to discharge multiple obligations (`AUD-PRV-01`).
        let mut rem_adv = claimed.adv_terms.clone();
        for (sk, sc) in &self.adv_terms {
            if sc.is_zero() {
                continue;
            }
            let matching_keys: Vec<AdvKey> = rem_adv
                .keys()
                .filter(|ck| sk.matches_claim(ck))
                .cloned()
                .collect();

            if matching_keys.is_empty() {
                errs.push(BoundMismatch::DroppedAssumption {
                    assumption: sk.name.clone(),
                    summed_coeff: sc.format_inline(),
                });
                continue;
            }

            // Since Adv in [0,1], smaller exponent means larger upper bound: Adv^(1/2) >= Adv^1.
            let eligible_keys: Vec<AdvKey> = matching_keys
                .iter()
                .filter(|ck| ck.root_exponent_le(sk))
                .cloned()
                .collect();
            if eligible_keys.is_empty() {
                let ck = &matching_keys[0];
                errs.push(BoundMismatch::RootExponentMismatch {
                    assumption: sk.name.clone(),
                    summed_exp: format!("{}/{}", sk.exp_num, sk.exp_den),
                    claimed_exp: format!("{}/{}", ck.exp_num, ck.exp_den),
                });
                continue;
            }

            // Try to discharge `sc` from one matching claimed key (consuming its budget).
            let mut discharged = false;
            for ck in &eligible_keys {
                if let Some(cc) = rem_adv.get(ck) {
                    if let Some(leftover) = sc.try_subtract_from(cc) {
                        rem_adv.insert(ck.clone(), leftover);
                        discharged = true;
                        break;
                    }
                }
            }
            if !discharged {
                let best_cc = rem_adv
                    .get(&eligible_keys[0])
                    .cloned()
                    .unwrap_or_default();
                if let Some(missing) = sc.has_missing_multiplier_in(&best_cc) {
                    errs.push(BoundMismatch::UndercountedMultiplier {
                        assumption: sk.name.clone(),
                        missing,
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: best_cc.format_inline(),
                    });
                } else {
                    errs.push(BoundMismatch::CoefficientExceeded {
                        term: format!("Adv({})", sk.name),
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: best_cc.format_inline(),
                    });
                }
            }
        }

        // 3. Statistical terms check (100% exact rational + polynomial multiset comparison,
        // consuming matched positive budget from `rem_stat`).
        let mut rem_stat = claimed.exact_stat_terms.clone();
        for (st, sv) in &self.exact_stat_terms {
            if !sv.is_pos() {
                continue;
            }
            let covered = match st {
                StatTerm::Pow2Ratio { numer, pow2_sym } => {
                    // 3a. Exact key match (consume if sufficient).
                    let exact_ok = if let Some(cv) = rem_stat.get_mut(st) {
                        if *sv <= *cv {
                            *cv = cv.sub(sv);
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    if exact_ok {
                        true
                    } else {
                        // 3b. `negl(p)` covers ONLY symbolic `2^p` with polynomial numerator
                        // (NEVER fixed concrete `2^20` and NEVER `2^lambda / 2^lambda`, `AUD-PRV-3`, `AUD-BOUND-01`).
                        let sym_denom = !pow2_sym.is_empty()
                            && !pow2_sym.chars().all(|c| c.is_ascii_digit());
                        let poly_numer = is_polynomial_numer(numer);
                        let negl_suffix = format!(" * negl({pow2_sym})");
                        let negl_covers = sym_denom
                            && poly_numer
                            && claimed.exact_stat_terms.iter().any(|(ct, cv)| {
                                cv.is_pos()
                                    && match ct {
                                        StatTerm::Negl(p) => p == pow2_sym,
                                        StatTerm::Raw(r) => r
                                            .strip_suffix(&negl_suffix)
                                            .and_then(|pre| parse_numer_as_poly(pre.trim()))
                                            .is_some_and(|p| !p.has_negative_term()),
                                        _ => false,
                                    }
                            });
                        if negl_covers {
                            true
                        } else {
                            // 3c. Dominating Pow2Ratio in `rem_stat` (same symbolic exponent,
                            // OR concrete `s_bits >= c_bits` such as `q_V/2^128 <= q_V/2^64` `AUD-PRV-8`).
                            let mut matched_dom: Option<(StatTerm, ExactRat)> = None;
                            let s_bits = pow2_sym.parse::<u32>().ok();
                            for (ct, cv) in &rem_stat {
                                if !cv.is_pos() {
                                    continue;
                                }
                                let StatTerm::Pow2Ratio {
                                    numer: cn,
                                    pow2_sym: cp,
                                } = ct
                                else {
                                    continue;
                                };
                                let eff_sv = if cp == pow2_sym {
                                    sv.clone()
                                } else if let (Some(sb), Some(cb)) =
                                    (s_bits, cp.parse::<u32>().ok())
                                {
                                    if sb >= cb {
                                        let diff = i32::try_from(sb - cb).unwrap_or(i32::MAX);
                                        if diff <= 16_384 {
                                            sv.mul(&ExactRat::pow2_i32(-diff))
                                        } else {
                                            continue;
                                        }
                                    } else {
                                        continue;
                                    }
                                } else {
                                    continue;
                                };
                                if let Some(used_cv) =
                                    numer_poly_consume(&eff_sv, numer, cv, cn)
                                {
                                    matched_dom = Some((ct.clone(), used_cv));
                                    break;
                                }
                            }
                            if let Some((ct_key, used)) = matched_dom {
                                if let Some(cv) = rem_stat.get_mut(&ct_key) {
                                    *cv = cv.sub(&used);
                                }
                                true
                            } else if let Some(cv) = claimed.exact_stat_terms.get(st) {
                                errs.push(BoundMismatch::CoefficientExceeded {
                                    term: st.format_atom(),
                                    summed_coeff: sv.format_exact(),
                                    claimed_coeff: cv.format_exact(),
                                });
                                true
                            } else {
                                false
                            }
                        }
                    }
                }
                StatTerm::Negl(p) => {
                    // RT-W14-14: Compare exact coefficients and deduct from `rem_stat` uniformly.
                    if let Some(cv) = rem_stat.get_mut(st) {
                        if *sv <= *cv {
                            *cv = cv.sub(sv);
                            true
                        } else {
                            errs.push(BoundMismatch::CoefficientExceeded {
                                term: format!("negl({p})"),
                                summed_coeff: sv.format_exact(),
                                claimed_coeff: cv.format_exact(),
                            });
                            true
                        }
                    } else {
                        false
                    }
                }
                StatTerm::Raw(r) => {
                    if let Some(cv) = rem_stat.get_mut(st) {
                        if *sv <= *cv {
                            *cv = cv.sub(sv);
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
            } else if c.exact_terms.len() > 1 {
                parts.push(format!("({}) * {adv_str}", c.format_inline()));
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

/// Parse a `BoundExpr` directly from a `proofoven_syntax::Expr` using exact rational arithmetic
/// (upper-bound polarity: sound for LHS summed hop losses).
pub fn parse_bound_ast(expr: &Expr) -> BoundExpr {
    parse_bound_ast_with_consts(expr, &BTreeMap::new())
}

/// Parse a `BoundExpr` with lower-bound polarity (`RT-W1-5`): sound for RHS claimed bounds,
/// never inflating `sqrt(...)` via subadditive sum splitting or ceiling rational roots.
pub fn parse_bound_ast_lower(expr: &Expr) -> BoundExpr {
    parse_bound_ast_lower_with_consts(expr, &BTreeMap::new())
}

/// Parse a `BoundExpr` (upper-bound polarity) resolving lexical `const` definitions in `consts`
/// with cycle protection (`DS:EXT-GW5-108`).
pub fn parse_bound_ast_with_consts(expr: &Expr, consts: &BTreeMap<String, Expr>) -> BoundExpr {
    let mut visiting = BTreeSet::new();
    parse_bound_ast_polarity(expr, true, consts, &mut visiting)
}

/// Parse a `BoundExpr` (lower-bound polarity) resolving lexical `const` definitions in `consts`
/// with cycle protection (`DS:EXT-GW5-108`).
pub fn parse_bound_ast_lower_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
) -> BoundExpr {
    let mut visiting = BTreeSet::new();
    parse_bound_ast_polarity(expr, false, consts, &mut visiting)
}

fn invalid_cyclic_const_bound(name: &str) -> BoundExpr {
    let mut out = BoundExpr::zero();
    out.insert_stat_term(
        StatTerm::Raw(format!("invalid_cyclic_const({name})")),
        ExactRat::one(),
    );
    out
}

fn canonicalize_pow2_ratio_term(term: StatTerm, coeff: ExactRat) -> (StatTerm, ExactRat) {
    let StatTerm::Pow2Ratio { numer, pow2_sym } = term else {
        return (term, coeff);
    };
    let Ok(b) = pow2_sym.parse::<u32>() else {
        return (StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
    };
    if b < 16 || coeff.is_zero() {
        return (StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
    }
    // Fold pure power-of-2 denominators (e.g. `1/2^64` from `q_V^2 / 2^64 / 2^64`) into `2^b`.
    if let Some(k) = coeff.den.exact_pow2_exp().filter(|&k| k > 0) {
        if let Some(nb) = b.checked_add(k).filter(|&nb| nb <= 16_384) {
            let new_coeff = ExactRat::from_bignat_ratio(coeff.neg, coeff.num, BigNat::one())
                .unwrap_or_else(ExactRat::zero);
            return (
                StatTerm::Pow2Ratio {
                    numer,
                    pow2_sym: nb.to_string(),
                },
                new_coeff,
            );
        }
    }
    // Fold power-of-2 factors in the numerator coefficient (e.g. `2 * q_V^2 / 2^129`,
    // `q_V^2 / 2^256 * 2^128`) down into `2^b` while keeping `b >= 16`.
    let tz = coeff.num.trailing_zeros();
    if tz > 0 && b > 16 {
        let shift = tz.min((b - 16) as usize);
        if shift > 0 {
            let new_num = coeff.num.shr_bits(shift);
            let new_b = b - shift as u32;
            let new_coeff = ExactRat::from_bignat_ratio(coeff.neg, new_num, coeff.den)
                .unwrap_or_else(ExactRat::zero);
            return (
                StatTerm::Pow2Ratio {
                    numer,
                    pow2_sym: new_b.to_string(),
                },
                new_coeff,
            );
        }
    }
    (StatTerm::Pow2Ratio { numer, pow2_sym }, coeff)
}

fn parse_bound_ast_polarity(
    expr: &Expr,
    upper: bool,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> BoundExpr {
    // Handle lemma inequalities like `Pr[...] <= RHS` by extracting RHS.
    if let Expr::Binary { op: BinOp::Le, rhs, .. } = expr {
        return parse_bound_ast_polarity(&rhs.node, upper, consts, visiting);
    }

    match expr {
        Expr::Int(n) => BoundExpr::constant_exact(ExactRat::from_i128(*n)),
        Expr::BigInt(s) => {
            let cleaned: String = s.chars().filter(|&c| c != '_').collect();
            match ExactRat::from_decimal_str(&cleaned) {
                Some(v) => BoundExpr::constant_exact(v),
                None => {
                    let mut out = BoundExpr::zero();
                    out.insert_stat_term(
                        StatTerm::Raw(format!("invalid_bigint({s})")),
                        ExactRat::one(),
                    );
                    out
                }
            }
        }
        Expr::Float(x) => BoundExpr::constant_exact(ExactRat::from_f64(*x)),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => parse_bound_ast_polarity(&inner.node, !upper, consts, visiting).negate(),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => parse_bound_ast_polarity(&lhs.node, upper, consts, visiting)
            .add(&parse_bound_ast_polarity(&rhs.node, upper, consts, visiting)),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => parse_bound_ast_polarity(&lhs.node, upper, consts, visiting)
            .add(&parse_bound_ast_polarity(&rhs.node, !upper, consts, visiting).negate()),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let mut cycle_hit = None;
            if let (Some(lv), Some(rv)) = (
                eval_const_exact_with_consts(&lhs.node, consts, visiting, &mut cycle_hit),
                eval_const_exact_with_consts(&rhs.node, consts, visiting, &mut cycle_hit),
            ) {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                return BoundExpr::constant_exact(lv.mul(&rv));
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // Normalize `(k / 2^n) * poly` and `poly * (k / 2^n)` (`n >= 16`) directly into
            // `Pow2Ratio` without splitting mixed-sign polynomials like `q_V * (q_V - 1)`
            // (`Opus:RT-7-2`).
            if let Some(lv) =
                eval_const_exact_with_consts(&lhs.node, consts, visiting, &mut cycle_hit)
            {
                if cycle_hit.is_none() && lv.den.exact_pow2_exp().is_some_and(|k| k >= 16) {
                    if let Some(poly) =
                        expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
                    {
                        if let Some(cyc) = cycle_hit {
                            return invalid_cyclic_const_bound(&cyc);
                        }
                        return BoundExpr::constant_exact(lv).mul_by_coeff(&poly);
                    }
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            if let Some(rv) =
                eval_const_exact_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
            {
                if cycle_hit.is_none() && rv.den.exact_pow2_exp().is_some_and(|k| k >= 16) {
                    if let Some(poly) =
                        expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, &mut cycle_hit)
                    {
                        if let Some(cyc) = cycle_hit {
                            return invalid_cyclic_const_bound(&cyc);
                        }
                        return BoundExpr::constant_exact(rv).mul_by_coeff(&poly);
                    }
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // RT3-W1-01 + RT4-W1-04: Sound polarity-aware multiplication by a symbolic coefficient.
            // Split mixed-sign coefficients `c = c_pos + c_neg` so positive terms keep `upper`
            // polarity while negative terms flip to `!upper` (prevents `(q - 1) * max(A, B)` from
            // inflating `max(A, B)` to `A + B` on RHS, while preserving negative terms for `W1-P2-19`).
            let mul_with_sym_polarity =
                |c: &SymCoeff, other: &Expr, visiting: &mut BTreeSet<String>| -> BoundExpr {
                    if !c.has_negative_term() {
                        return parse_bound_ast_polarity(other, upper, consts, visiting)
                            .mul_by_coeff(c);
                    }
                    let all_neg = !c.exact_terms.is_empty()
                        && c.exact_terms.values().all(ExactRat::is_neg);
                    if all_neg {
                        return parse_bound_ast_polarity(other, !upper, consts, visiting)
                            .mul_by_coeff(c);
                    }
                    let mut c_pos = SymCoeff::default();
                    let mut c_neg = SymCoeff::default();
                    for (mono, val) in &c.exact_terms {
                        if val.is_neg() {
                            c_neg.exact_terms.insert(mono.clone(), val.clone());
                        } else if !val.is_zero() {
                            c_pos.exact_terms.insert(mono.clone(), val.clone());
                        }
                    }
                    c_pos.sync_f64_cache();
                    c_neg.sync_f64_cache();
                    let pos_part = parse_bound_ast_polarity(other, upper, consts, visiting)
                        .mul_by_coeff(&c_pos);
                    let neg_part = parse_bound_ast_polarity(other, !upper, consts, visiting)
                        .mul_by_coeff(&c_neg);
                    pos_part.add(&neg_part)
                };
            if let Some(c) =
                expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                return mul_with_sym_polarity(&c, &rhs.node, visiting);
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            if let Some(c) =
                expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                return mul_with_sym_polarity(&c, &lhs.node, visiting);
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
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
            let mut cycle_hit = None;
            // Pure exact rational constants (including `1/4`, `1/2`, `1 / 2^256`, `3 / 2^512`)!
            if let Some(d) =
                eval_const_exact_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                if d.is_zero() {
                    let mut out = BoundExpr::zero();
                    out.insert_stat_term(
                        StatTerm::Raw("invalid_div_by_zero".to_string()),
                        ExactRat::one(),
                    );
                    return out;
                }
                if let Some(n) =
                    eval_const_exact_with_consts(&lhs.node, consts, visiting, &mut cycle_hit)
                {
                    if let Some(cyc) = cycle_hit {
                        return invalid_cyclic_const_bound(&cyc);
                    }
                    if let Some(q) = n.div(&d) {
                        return BoundExpr::constant_exact(q);
                    }
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // Exact cancellation `2^(sym + o1) / 2^(sym + o2) = 2^(o1 - o2)` (e.g. `2^lambda / 2^lambda = 1`).
            if let (Some((lsym, loff)), Some((rsym, roff))) = (
                parse_pow2_expr_with_consts(&lhs.node, consts, visiting, &mut cycle_hit),
                parse_pow2_expr_with_consts(&rhs.node, consts, visiting, &mut cycle_hit),
            ) {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                if lsym == rsym {
                    let Some(diff) = loff.checked_sub(roff) else {
                        return invalid_cyclic_const_bound("pow2_offset_overflow");
                    };
                    if !(-1_000_000..=1_000_000).contains(&diff) {
                        return invalid_cyclic_const_bound("pow2_offset_overflow");
                    }
                    return BoundExpr::constant_exact(ExactRat::pow2_i32(diff));
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // Fold nested division by powers of 2 such as `q_V^2 / 2^64 / 2^64 -> q_V^2 / 2^128`
            // without disturbing compound inner divisors (`RT-W14-29`, `Opus:RT-7-2`).
            if let Expr::Binary {
                op: BinOp::Div,
                rhs: inner_rhs,
                ..
            } = &lhs.node
            {
                if parse_pow2_expr_with_consts(&inner_rhs.node, consts, visiting, &mut cycle_hit)
                    .is_some()
                {
                    if let Some(cyc) = cycle_hit {
                        return invalid_cyclic_const_bound(&cyc);
                    }
                    if let Some(d) =
                        eval_const_exact_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
                    {
                        if let Some(cyc) = cycle_hit {
                            return invalid_cyclic_const_bound(&cyc);
                        }
                        if d.is_zero() {
                            let mut out = BoundExpr::zero();
                            out.insert_stat_term(
                                StatTerm::Raw("invalid_div_by_zero".to_string()),
                                ExactRat::one(),
                            );
                            return out;
                        }
                        if let Some(inv) = ExactRat::one().div(&d) {
                            let eff_upper = if d.is_neg() { !upper } else { upper };
                            return parse_bound_ast_polarity(&lhs.node, eff_upper, consts, visiting)
                                .mul_by_coeff(&SymCoeff::constant_exact(inv));
                        }
                    }
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // Ratio over `2^(sym + offset)` or `2^k` (k >= 16) with symbolic numerator,
            // e.g. `(q_H + delta)^2 / 2^(lambda + 1)`, `q^2 / 2^256`, `q_V^2 / 2^(64 + 64)`,
            // `q_V^2 / (2^64 * 2^64)`.
            if let Some((pow2_sym, pow2_offset)) =
                parse_pow2_expr_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                let (ncoeff, numer) =
                    normalize_numer_expr_with_consts(&lhs.node, consts, visiting, &mut cycle_hit);
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                let coeff = ncoeff.mul(&ExactRat::pow2_i32(-pow2_offset));
                let mut out = BoundExpr::zero();
                out.insert_stat_term(StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
                return out;
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // Exact monomial cancellation for `num / (den_mono * 2^k)` (e.g. `q_V^3 / (q_V * 2^128)`)
            // under the standard `var >= 1` invariant (`Opus:RT-7-2`).
            if let Some(((pow2_sym, pow2_offset), den_poly)) =
                split_pow2_and_den_poly(&rhs.node, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                if let Some(num_poly) =
                    expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, &mut cycle_hit)
                {
                    if let Some(cyc) = cycle_hit {
                        return invalid_cyclic_const_bound(&cyc);
                    }
                    if let Some(quot) = exact_div_by_monomial(&num_poly, &den_poly) {
                        let (ncoeff, numer) = poly_to_coeff_and_numer(&quot);
                        let coeff = ncoeff.mul(&ExactRat::pow2_i32(-pow2_offset));
                        let mut out = BoundExpr::zero();
                        out.insert_stat_term(StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
                        return out;
                    }
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // Fallback division by exact constant
            if let Some(d) =
                eval_const_exact_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                if let Some(inv) = ExactRat::one().div(&d) {
                    let eff_upper = if d.is_neg() { !upper } else { upper };
                    return parse_bound_ast_polarity(&lhs.node, eff_upper, consts, visiting)
                        .mul_by_coeff(&SymCoeff::constant_exact(inv));
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let mut cycle_hit = None;
            // `X^(1/2)` — uses the same sound `apply_sqrt` as `sqrt(X)` (`DEEP-LAT-04`, `AUD-PRV-46`).
            if let Some(exp_r) =
                eval_const_exact_with_consts(&rhs.node, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                if ExactRat::from_ratio(1, 2).is_some_and(|half| exp_r == half) {
                    return apply_sqrt(
                        parse_bound_ast_polarity(&lhs.node, upper, consts, visiting),
                        upper,
                    );
                }
                if let Some(exp_i) = exp_r.to_i64_if_int().and_then(|e| i32::try_from(e).ok()) {
                    if let Some(base) =
                        eval_const_exact_with_consts(&lhs.node, consts, visiting, &mut cycle_hit)
                    {
                        if let Some(cyc) = cycle_hit {
                            return invalid_cyclic_const_bound(&cyc);
                        }
                        if let Some(p) = base.pow_i32(exp_i) {
                            return BoundExpr::constant_exact(p);
                        }
                    }
                    if let Some(cyc) = cycle_hit {
                        return invalid_cyclic_const_bound(&cyc);
                    }
                    // Normalize `(poly / 2^k)^n` (e.g. `(q_V / 2^64)^2 -> q_V^2 / 2^128`) (`Opus:RT-7-2`).
                    if (1..=32).contains(&exp_i) {
                        let exp_u = exp_i as u32;
                        let base_b = parse_bound_ast_polarity(&lhs.node, upper, consts, visiting);
                        if base_b.exact_constant.is_zero()
                            && base_b.adv_terms.is_empty()
                            && base_b.exact_stat_terms.len() == 1
                        {
                            if let Some((st, c)) = base_b.exact_stat_terms.iter().next() {
                                if !c.is_neg() {
                                    if let StatTerm::Pow2Ratio { numer, pow2_sym } = st {
                                        if let Some(new_b) = pow2_sym
                                            .parse::<u32>()
                                            .ok()
                                            .and_then(|b| b.checked_mul(exp_u))
                                            .filter(|&nb| nb <= 16_384)
                                        {
                                            if let (Some(np), Some(new_c)) = (
                                                parse_numer_as_poly(numer)
                                                    .and_then(|p| p.pow_u32(exp_u)),
                                                c.pow_i32(exp_i),
                                            ) {
                                                let (nf, n_str) = poly_to_coeff_and_numer(&np);
                                                let mut out = BoundExpr::zero();
                                                out.insert_stat_term(
                                                    StatTerm::Pow2Ratio {
                                                        numer: n_str,
                                                        pow2_sym: new_b.to_string(),
                                                    },
                                                    new_c.mul(&nf),
                                                );
                                                return out;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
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
                    return apply_sqrt(
                        parse_bound_ast_polarity(&a0.value.node, upper, consts, visiting),
                        upper,
                    );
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
                    .map(|a| parse_bound_ast_polarity(&a.value.node, upper, consts, visiting))
                    .collect();
                return BoundExpr::max_all_with_polarity(&sub, upper);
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
            if let Some(rhs) = consts.get(id) {
                if !visiting.insert(id.clone()) {
                    return invalid_cyclic_const_bound(id);
                }
                let resolved = parse_bound_ast_polarity(rhs, upper, consts, visiting);
                visiting.remove(id);
                return resolved;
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
/// `0..delta`, `0..=N`, `-5..N`, `1..=4`, or `0..q_H`.
/// Returns `Err` for reversed, empty, or non-positive concrete or symbolic ranges
/// (`R3-PRV-13`, `RT3-7-1`).
pub fn try_extract_hybrid_multiplier(range_expr: &Expr) -> Result<SymCoeff, String> {
    let count = match range_expr {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            if let (Some(s), Some(e)) = (eval_const_exact(&start.node), eval_const_exact(&end.node))
            {
                let mut c = e.sub(&s);
                if *inclusive {
                    c = c.add(&ExactRat::one());
                }
                if !c.is_pos() {
                    return Err(format!(
                        "empty or reversed hybrid range '{}': step count is {}",
                        format_expr_compact(range_expr),
                        c.format_exact()
                    ));
                }
                return Ok(SymCoeff::constant_exact(c));
            }
            let end_c = expr_as_sym_coeff(&end.node)
                .unwrap_or_else(|| SymCoeff::var(format_expr_compact(&end.node)));
            let start_c = expr_as_sym_coeff(&start.node)
                .unwrap_or_else(|| SymCoeff::var(format_expr_compact(&start.node)));
            let minus_one = ExactRat::from_i64(-1);
            let mut c = end_c;
            c.add_assign(&start_c.scale_exact(&minus_one));
            if *inclusive {
                c.add_assign(&SymCoeff::constant_exact(ExactRat::one()));
            }
            c
        }
        _ => expr_as_sym_coeff(range_expr)
            .unwrap_or_else(|| SymCoeff::var(format_expr_compact(range_expr))),
    };

    // RT3-7-1: Every valid hybrid step count MUST be provably non-negative and non-zero
    // (no negative symbolic or constant terms, not identically zero, and at least one
    // positive symbolic term or positive constant term).
    let has_pos_sym = count
        .exact_terms
        .iter()
        .any(|(mono, v)| !mono.is_empty() && v.is_pos());
    let const_part = count
        .exact_terms
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(ExactRat::zero);
    if count.is_zero() || count.has_negative_term() || (!has_pos_sym && !const_part.is_pos()) {
        return Err(format!(
            "invalid or non-positive symbolic hybrid range '{}': step count '{}' is not provably positive",
            format_expr_compact(range_expr),
            count.format_inline()
        ));
    }

    Ok(count)
}

/// Extract a symbolic multiplier coefficient from a range expression (`R3-PRV-13`).
/// For reversed/empty concrete ranges returns `SymCoeff::zero()` (never silently clamps to `1`).
pub fn extract_hybrid_multiplier(range_expr: &Expr) -> SymCoeff {
    try_extract_hybrid_multiplier(range_expr).unwrap_or_default()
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
        Expr::Unary { op, expr } => {
            let inner = format_expr_compact(&expr.node);
            let wrapped = if matches!(expr.node, Expr::Binary { .. }) {
                format!("({inner})")
            } else {
                inner
            };
            match op {
                UnaryOp::Inv => format!("{wrapped}^-1"),
                UnaryOp::Neg => format!("-{wrapped}"),
                UnaryOp::BitNot => format!("~{wrapped}"),
                UnaryOp::Not => format!("not {wrapped}"),
            }
        }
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
                let l_str = format_expr_compact(&lhs.node);
                let l_wrapped = if matches!(lhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({l_str})")
                } else {
                    l_str
                };
                let r_str = format_expr_compact(&rhs.node);
                let r_wrapped = if matches!(rhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({r_str})")
                } else {
                    r_str
                };
                format!("{l_wrapped}^{r_wrapped}")
            } else if matches!(op, BinOp::BitOr) {
                // Keep associative disjunctions flat (`A | B | C`) instead of `((A | B) | C)`
                // so assumption splitters handle arbitrarily nested `Adv(A | B | C)` uniformly.
                let l_str = format_expr_compact(&lhs.node);
                let l_wrapped = if matches!(lhs.node, Expr::Binary { op: inner_op, .. } if inner_op != BinOp::BitOr)
                {
                    format!("({l_str})")
                } else {
                    l_str
                };
                let r_str = format_expr_compact(&rhs.node);
                let r_wrapped = if matches!(rhs.node, Expr::Binary { op: inner_op, .. } if inner_op != BinOp::BitOr)
                {
                    format!("({r_str})")
                } else {
                    r_str
                };
                format!("{l_wrapped} | {r_wrapped}")
            } else {
                // W1-P2-20: Always parenthesize nested binary subexpressions so non-associative
                // trees like `q / (2^lambda / q)` vs `(q / 2^lambda) / q` never collide.
                let l_str = format_expr_compact(&lhs.node);
                let l_wrapped = if matches!(lhs.node, Expr::Binary { .. }) {
                    format!("({l_str})")
                } else {
                    l_str
                };
                let r_str = format_expr_compact(&rhs.node);
                let r_wrapped = if matches!(rhs.node, Expr::Binary { .. }) {
                    format!("({r_str})")
                } else {
                    r_str
                };
                format!("{l_wrapped} {op_s} {r_wrapped}")
            }
        }
        Expr::Call { callee, args, .. } => {
            let c = format_expr_compact(&callee.node);
            let a = args
                .iter()
                .map(|arg| match &arg.name {
                    Some(name) => format!("{name}={}", format_expr_compact(&arg.value.node)),
                    None => format_expr_compact(&arg.value.node),
                })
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
    let empty = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    let mut cycle_hit = None;
    eval_const_exact_with_consts(expr, &empty, &mut visiting, &mut cycle_hit)
}

fn eval_const_exact_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<ExactRat> {
    let mut memo: BTreeMap<String, Option<ExactRat>> = BTreeMap::new();
    eval_const_exact_with_consts_memo(expr, consts, visiting, cycle_hit, &mut memo)
}

fn eval_const_exact_with_consts_memo(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
    memo: &mut BTreeMap<String, Option<ExactRat>>,
) -> Option<ExactRat> {
    match expr {
        Expr::Int(n) => Some(ExactRat::from_i128(*n)),
        Expr::BigInt(s) => {
            let cleaned: String = s.chars().filter(|&c| c != '_').collect();
            ExactRat::from_decimal_str(&cleaned)
        }
        Expr::Float(x) if x.is_finite() => Some(ExactRat::from_f64(*x)),
        Expr::Ident(id) => {
            if let Some(cached) = memo.get(id) {
                return cached.clone();
            }
            let rhs = consts.get(id)?;
            if !visiting.insert(id.clone()) {
                if cycle_hit.is_none() {
                    *cycle_hit = Some(id.clone());
                }
                return None;
            }
            let res = eval_const_exact_with_consts_memo(rhs, consts, visiting, cycle_hit, memo);
            visiting.remove(id);
            memo.insert(id.clone(), res.clone());
            res
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => eval_const_exact_with_consts_memo(&expr.node, consts, visiting, cycle_hit, memo)
            .map(|v| v.neg()),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => Some(
            eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?
                .add(&eval_const_exact_with_consts_memo(
                    &rhs.node, consts, visiting, cycle_hit, memo,
                )?),
        ),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => Some(
            eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?.sub(
                &eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?,
            ),
        ),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Some(
            eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?.mul(
                &eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?,
            ),
        ),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            let n =
                eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?;
            let d =
                eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?;
            n.div(&d)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let base =
                eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?;
            let exp_r =
                eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?;
            let exp_i = exp_r.to_i64_if_int().and_then(|e| i32::try_from(e).ok())?;
            base.pow_i32(exp_i)
        }
        _ => None,
    }
}

fn apply_sqrt(inner: BoundExpr, upper: bool) -> BoundExpr {
    if inner.is_zero() {
        return BoundExpr::zero();
    }
    if inner.has_negative_term() {
        let mut out = BoundExpr::zero();
        out.insert_stat_term(
            StatTerm::Raw("invalid_sqrt_negative".to_string()),
            ExactRat::one(),
        );
        return out;
    }
    // RT-W1-5: On lower-bound polarity (RHS claimed bound), `sqrt(a + b)` MUST NOT be
    // split subadditively into `sqrt(a) + sqrt(b)` (which strictly inflates the RHS!).
    let term_count = usize::from(inner.exact_constant.is_pos())
        + inner.adv_terms.values().filter(|c| !c.is_zero()).count()
        + inner.exact_stat_terms.values().filter(|v| v.is_pos()).count();
    if !upper && term_count > 1 {
        let mut out = BoundExpr::zero();
        out.insert_stat_term(
            StatTerm::Raw(format!("sqrt({})", inner.format_canonical())),
            ExactRat::one(),
        );
        return out;
    }
    let mut out = BoundExpr::zero();
    // 1. Constant part: NEVER dropped, NEVER underflows `1/2^2000` to 0 (`DEEP-LAT-04`).
    if inner.exact_constant.is_pos() {
        let r_opt = if upper {
            inner.exact_constant.sqrt_exact_or_upper()
        } else {
            inner.exact_constant.sqrt_exact_or_lower()
        };
        if let Some(r) = r_opt {
            out.exact_constant = r;
        }
    }
    // 2. Advantage terms: halve exponent AND take exact/polarity-sound square root of coefficient.
    for (k, c) in inner.adv_terms {
        if c.is_zero() {
            continue;
        }
        let c_sqrt = match c.sqrt_with_polarity(upper) {
            Some(s) => s,
            None => {
                out.insert_stat_term(
                    StatTerm::Raw(format!("sqrt({} * Adv({}))", c.format_inline(), k.name)),
                    ExactRat::one(),
                );
                return out;
            }
        };
        let new_key = AdvKey {
            name: k.name,
            exp_num: k.exp_num,
            exp_den: k.exp_den.saturating_mul(2),
        };
        out.adv_terms.entry(new_key).or_default().add_assign(&c_sqrt);
    }
    // 3. Statistical terms: NEVER dropped when taking sqrt (`DEEP-LAT-04`).
    for (st, v) in inner.exact_stat_terms {
        if !v.is_pos() {
            continue;
        }
        let v_sqrt = if upper {
            v.sqrt_exact_or_upper().unwrap_or_else(ExactRat::one)
        } else {
            v.sqrt_exact_or_lower().unwrap_or_else(ExactRat::zero)
        };
        match st {
            StatTerm::Pow2Ratio { numer, pow2_sym } => {
                if let Some(bits) = pow2_sym.parse::<u32>().ok().filter(|b| b % 2 == 0) {
                    if let Some(np) = parse_numer_as_poly(&numer)
                        .and_then(|p| p.sqrt_with_polarity(upper))
                    {
                        let (cf, n_str) = poly_to_coeff_and_numer(&np);
                        out.insert_stat_term(
                            StatTerm::Pow2Ratio {
                                numer: n_str,
                                pow2_sym: (bits / 2).to_string(),
                            },
                            v_sqrt.mul(&cf),
                        );
                        continue;
                    }
                }
                out.insert_stat_term(
                    StatTerm::Raw(format!("sqrt({numer} / 2^{pow2_sym})")),
                    v_sqrt,
                );
            }
            StatTerm::Negl(p) => {
                out.insert_stat_term(StatTerm::Negl(p), v_sqrt);
            }
            StatTerm::Raw(r) => {
                out.insert_stat_term(StatTerm::Raw(format!("sqrt({r})")), v_sqrt);
            }
        }
    }
    out.sync_f64_cache();
    out
}

fn expr_as_sym_coeff(expr: &Expr) -> Option<SymCoeff> {
    let empty = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    let mut cycle_hit = None;
    expr_as_sym_coeff_with_consts(expr, &empty, &mut visiting, &mut cycle_hit)
}

fn expr_as_sym_coeff_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<SymCoeff> {
    if let Some(v) = eval_const_exact_with_consts(expr, consts, visiting, cycle_hit) {
        return Some(SymCoeff::constant_exact(v));
    }
    if cycle_hit.is_some() {
        return None;
    }
    match expr {
        Expr::Ident(id) => {
            if let Some(rhs) = consts.get(id) {
                if !visiting.insert(id.clone()) {
                    if cycle_hit.is_none() {
                        *cycle_hit = Some(id.clone());
                    }
                    return None;
                }
                let res = expr_as_sym_coeff_with_consts(rhs, consts, visiting, cycle_hit);
                visiting.remove(id);
                return res;
            }
            Some(SymCoeff::var(id.clone()))
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(
            expr_as_sym_coeff_with_consts(&inner.node, consts, visiting, cycle_hit)?
                .scale_exact(&ExactRat::from_i64(-1)),
        ),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Some(
            expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?
                .mul(&expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, cycle_hit)?),
        ),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let mut l = expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
            l.add_assign(&expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, cycle_hit)?);
            Some(l)
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let mut l = expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
            let r = expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, cycle_hit)?
                .scale_exact(&ExactRat::from_i64(-1));
            l.add_assign(&r);
            Some(l)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            if let Some(p) = eval_const_exact_with_consts(&rhs.node, consts, visiting, cycle_hit) {
                if let Some(pi) = p.to_i64_if_int() {
                    if pi >= 0 && pi <= 32 {
                        let base =
                            expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
                        return base.pow_u32(pi as u32);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn parse_pow2_expr_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<(String, i32)> {
    // Recognize any pure constant expression equal to 2^k for k >= 16,
    // e.g. `2^(64 + 64)`, `2^64 * 2^64`, or `2^L` where `const L = 128`.
    if let Some(val) = eval_const_exact_with_consts(expr, consts, visiting, cycle_hit) {
        if !val.is_neg() && val.den.is_one() {
            if let Some(k) = val.num.exact_pow2_exp() {
                if k >= 16 {
                    return Some((format!("{k}"), 0));
                }
            }
        }
    }
    if cycle_hit.is_some() {
        return None;
    }
    let Expr::Binary {
        op: BinOp::Pow,
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    let base = eval_const_exact_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
    if base != ExactRat::from_i64(2) {
        return None;
    }
    match &rhs.node {
        Expr::Ident(sym) => {
            if cycle_hit.is_some() {
                return None;
            }
            Some((sym.clone(), 0))
        }
        Expr::Int(n) if *n >= 16 => Some((format!("{n}"), 0)),
        Expr::Binary {
            op: BinOp::Add,
            lhs: rl,
            rhs: rr,
        } => {
            if let (Expr::Ident(sym), Some(off)) = (
                &rl.node,
                eval_const_exact_with_consts(&rr.node, consts, visiting, cycle_hit),
            ) {
                if cycle_hit.is_none() && !consts.contains_key(sym) {
                    let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                    return Some((sym.clone(), off_i));
                }
            }
            if cycle_hit.is_some() {
                return None;
            }
            if let (Some(off), Expr::Ident(sym)) = (
                eval_const_exact_with_consts(&rl.node, consts, visiting, cycle_hit),
                &rr.node,
            ) {
                if cycle_hit.is_none() && !consts.contains_key(sym) {
                    let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                    return Some((sym.clone(), off_i));
                }
            }
            None
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs: rl,
            rhs: rr,
        } => {
            if let (Expr::Ident(sym), Some(off)) = (
                &rl.node,
                eval_const_exact_with_consts(&rr.node, consts, visiting, cycle_hit),
            ) {
                if cycle_hit.is_none() && !consts.contains_key(sym) {
                    let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                    return Some((sym.clone(), off_i.checked_neg()?));
                }
            }
            None
        }
        _ => None,
    }
}

fn split_pow2_and_den_poly(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<((String, i32), SymCoeff)> {
    fn collect_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        if let Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } = e
        {
            collect_mul(&lhs.node, out);
            collect_mul(&rhs.node, out);
        } else {
            out.push(e);
        }
    }
    let mut factors = Vec::new();
    collect_mul(expr, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    let mut pow2_bits: u32 = 0;
    let mut sym_pow2: Option<(String, i32)> = None;
    let mut den_poly = SymCoeff::constant_exact(ExactRat::one());
    let mut has_non_pow2 = false;

    for f in factors {
        if let Some(val) = eval_const_exact_with_consts(f, consts, visiting, cycle_hit) {
            if cycle_hit.is_some() {
                return None;
            }
            if !val.is_neg() && val.den.is_one() {
                if let Some(k) = val.num.exact_pow2_exp().filter(|&k| k > 0) {
                    pow2_bits = pow2_bits.checked_add(k)?;
                    continue;
                }
            }
            den_poly = den_poly.mul(&SymCoeff::constant_exact(val));
            has_non_pow2 = true;
            continue;
        }
        if cycle_hit.is_some() {
            return None;
        }
        if sym_pow2.is_none() {
            if let Some((sym, off)) = parse_pow2_expr_with_consts(f, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return None;
                }
                if let Ok(b) = sym.parse::<u32>() {
                    let eff = i32::try_from(b).ok()?.checked_add(off)?;
                    if eff > 0 {
                        pow2_bits = pow2_bits.checked_add(eff as u32)?;
                        continue;
                    }
                } else {
                    sym_pow2 = Some((sym, off));
                    continue;
                }
            }
            if cycle_hit.is_some() {
                return None;
            }
        }
        let fp = expr_as_sym_coeff_with_consts(f, consts, visiting, cycle_hit)?;
        if cycle_hit.is_some() {
            return None;
        }
        den_poly = den_poly.mul(&fp);
        has_non_pow2 = true;
    }

    if !has_non_pow2 || den_poly.is_zero() {
        return None;
    }
    if let Some((sym, off)) = sym_pow2 {
        let off_total = off.checked_add(i32::try_from(pow2_bits).ok()?)?;
        Some(((sym, off_total), den_poly))
    } else if pow2_bits >= 16 && pow2_bits <= 16_384 {
        Some(((pow2_bits.to_string(), 0), den_poly))
    } else {
        None
    }
}

fn exact_div_by_monomial(num_poly: &SymCoeff, den_poly: &SymCoeff) -> Option<SymCoeff> {
    if num_poly.exact_terms.is_empty() || den_poly.exact_terms.len() != 1 {
        return None;
    }
    let (d_mono, d_coeff) = den_poly.exact_terms.iter().next()?;
    if !d_coeff.is_pos() {
        return None;
    }
    let mut out = SymCoeff::default();
    for (n_mono, n_coeff) in &num_poly.exact_terms {
        let mut q_mono = n_mono.clone();
        for (var, &dp) in d_mono {
            let cur = q_mono.get(var).copied().unwrap_or(0);
            if cur < dp {
                return None;
            }
            if cur == dp {
                q_mono.remove(var);
            } else {
                q_mono.insert(var.clone(), cur - dp);
            }
        }
        let q_coeff = n_coeff.div(d_coeff)?;
        if !q_coeff.is_zero() {
            out.exact_terms.insert(q_mono, q_coeff);
        }
    }
    out.sync_f64_cache();
    Some(out)
}

fn poly_to_coeff_and_numer(poly: &SymCoeff) -> (ExactRat, String) {
    if poly.is_zero() {
        return (ExactRat::zero(), "0".to_string());
    }
    if poly.exact_terms.len() == 1 {
        if let Some((mono, val)) = poly.exact_terms.iter().next() {
            let mstr = format_mono(mono);
            if mstr.is_empty() {
                return (val.clone(), "1".to_string());
            }
            return (val.clone(), mstr);
        }
    }
    (ExactRat::one(), poly.format_inline())
}

fn parse_numer_as_poly(s: &str) -> Option<SymCoeff> {
    let parsed = proofoven_syntax::parse_expr(s.trim()).ok()?;
    expr_as_sym_coeff(&parsed.node)
}

fn is_polynomial_numer(s: &str) -> bool {
    parse_numer_as_poly(s).is_some()
}

fn normalize_numer_expr_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> (ExactRat, String) {
    match expr {
        // Preserve compact `(delta + q_H)^2` and `(q * delta)^2` forms so `estimator.rs`
        // recognizes squared collision terms, while `numer_poly_consume` still expands
        // both sides to exact `SymCoeff` polynomials during `check_le` (`AUD-PRV-4`).
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let mut terms = Vec::new();
            collect_add_terms_with_consts(&lhs.node, consts, visiting, cycle_hit, &mut terms);
            if cycle_hit.is_some() {
                return (ExactRat::one(), format_expr_compact(expr));
            }
            terms.sort();
            let base_str = if terms.len() == 1 {
                if matches!(lhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({})", terms[0])
                } else {
                    terms[0].clone()
                }
            } else {
                format!("({})", terms.join(" + "))
            };
            let exp_str = if let Some(e) =
                eval_const_exact_with_consts(&rhs.node, consts, visiting, cycle_hit)
            {
                let formatted = e.format_exact();
                if e.is_neg() || !e.is_integer() {
                    format!("({formatted})")
                } else {
                    formatted
                }
            } else {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                let raw = format_expr_compact(&rhs.node);
                if matches!(rhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({raw})")
                } else {
                    raw
                }
            };
            (ExactRat::one(), format!("{base_str}^{exp_str}"))
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            if let Some(c) = eval_const_exact_with_consts(&lhs.node, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                let (rc, rn) =
                    normalize_numer_expr_with_consts(&rhs.node, consts, visiting, cycle_hit);
                return (c.mul(&rc), rn);
            }
            if cycle_hit.is_some() {
                return (ExactRat::one(), format_expr_compact(expr));
            }
            if let Some(c) = eval_const_exact_with_consts(&rhs.node, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                let (lc, ln) =
                    normalize_numer_expr_with_consts(&lhs.node, consts, visiting, cycle_hit);
                return (c.mul(&lc), ln);
            }
            if cycle_hit.is_some() {
                return (ExactRat::one(), format_expr_compact(expr));
            }
            if let Some(poly) =
                expr_as_sym_coeff_with_consts(expr, consts, visiting, cycle_hit)
            {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                return poly_to_coeff_and_numer(&poly);
            }
            (ExactRat::one(), format_expr_compact(expr))
        }
        _ => {
            // Normalize linear sums like `q_H + q_H -> (2, "q_H")` (`AUD-PRV-01`, `AUD-BOUND-02`).
            if let Some(poly) = expr_as_sym_coeff_with_consts(expr, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                return poly_to_coeff_and_numer(&poly);
            }
            (ExactRat::one(), format_expr_compact(expr))
        }
    }
}

fn collect_add_terms_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
    out: &mut Vec<String>,
) {
    match expr {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            collect_add_terms_with_consts(&lhs.node, consts, visiting, cycle_hit, out);
            collect_add_terms_with_consts(&rhs.node, consts, visiting, cycle_hit, out);
        }
        Expr::Ident(id) => {
            if let Some(val) = eval_const_exact_with_consts(expr, consts, visiting, cycle_hit) {
                out.push(val.format_exact());
            } else {
                out.push(id.clone());
            }
        }
        _ => {
            if let Some(poly) = expr_as_sym_coeff_with_consts(expr, consts, visiting, cycle_hit) {
                out.push(poly.format_inline());
            } else {
                out.push(format_expr_compact(expr));
            }
        }
    }
}

/// Check whether `sv * small <= cv * big` using exact polynomial comparison (multiset/coefficient
/// aware), returning the fraction of `cv` consumed on success (`AUD-PRV-01`, `AUD-PRV-47`, `AUD-PRV-48`).
fn numer_poly_consume(sv: &ExactRat, small: &str, cv: &ExactRat, big: &str) -> Option<ExactRat> {
    if small == big {
        return (*sv <= *cv).then_some(sv.clone());
    }
    if let (Some(sp), Some(bp)) = (parse_numer_as_poly(small), parse_numer_as_poly(big)) {
        let lhs_poly = sp.scale_exact(sv);
        let rhs_poly = bp.scale_exact(cv);
        if lhs_poly.is_le(&rhs_poly) {
            // Compute the tightest fraction of `cv` needed (at most `cv`):
            // if `sv <= cv` and `sp <= bp`, consuming `sv` leaves `cv - sv`; else consume full `cv`.
            if *sv <= *cv && sp.is_le(&bp) {
                return Some(sv.clone());
            }
            return Some(cv.clone());
        }
        return None;
    }
    None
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
