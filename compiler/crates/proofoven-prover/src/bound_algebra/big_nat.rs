use std::cmp::Ordering;

// ============================================================================
// 0. Exact Arbitrary-Precision Rational Arithmetic (PRF-19, zero extra deps)
// ============================================================================

/// Arbitrary-precision non-negative integer stored in little-endian base-2^32 limbs.
/// Invariant: no trailing zero limbs (`0` is represented by an empty `Vec`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct BigNat {
    pub(super) limbs: Vec<u32>,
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
    pub(super) fn top_bits_f64(&self) -> (f64, i32) {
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

pub(super) fn scale_f64_pow2(mut val: f64, mut exp: i32) -> f64 {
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
