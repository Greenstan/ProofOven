//! Arithmetic, comparison, division, GCD, exponentiation, and parsing for `ConstBits`.

use super::const_bits::ConstBits;
use super::MAX_CONST_BITS;

impl ConstBits {
    pub(super) fn add(&self, other: &Self) -> Option<Self> {
        let len = self.words.len().max(other.words.len());
        let mut words = Vec::with_capacity(len + 1);
        let mut carry = 0u128;
        for i in 0..len {
            let a = self.words.get(i).copied().unwrap_or(0) as u128;
            let b = other.words.get(i).copied().unwrap_or(0) as u128;
            let sum = a + b + carry;
            words.push(sum as u64);
            carry = sum >> 64;
        }
        if carry > 0 {
            words.push(carry as u64);
        }
        let mut out = Self { words };
        out.normalize();
        (out.bit_len() <= MAX_CONST_BITS).then_some(out)
    }

    fn cmp_val(&self, other: &Self) -> std::cmp::Ordering {
        match self.words.len().cmp(&other.words.len()) {
            std::cmp::Ordering::Equal => {
                for i in (0..self.words.len()).rev() {
                    match self.words[i].cmp(&other.words[i]) {
                        std::cmp::Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                std::cmp::Ordering::Equal
            }
            ord => ord,
        }
    }

    pub(super) fn sub_checked(&self, other: &Self) -> Option<Self> {
        if self.cmp_val(other) == std::cmp::Ordering::Less {
            return None;
        }
        let mut words = Vec::with_capacity(self.words.len());
        let mut borrow = 0i128;
        for i in 0..self.words.len() {
            let a = self.words[i] as i128;
            let b = other.words.get(i).copied().unwrap_or(0) as i128;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            words.push(diff as u64);
        }
        let mut out = Self { words };
        out.normalize();
        Some(out)
    }

    fn mul_small(&self, m: u64) -> Option<Self> {
        if self.is_zero() || m == 0 {
            return Some(Self::zero());
        }
        let mut words = Vec::with_capacity(self.words.len() + 1);
        let mut carry = 0u128;
        for &w in &self.words {
            let prod = (w as u128) * (m as u128) + carry;
            words.push(prod as u64);
            carry = prod >> 64;
        }
        if carry > 0 {
            words.push(carry as u64);
        }
        let mut out = Self { words };
        out.normalize();
        (out.bit_len() <= MAX_CONST_BITS).then_some(out)
    }

    pub(super) fn mul_checked(&self, other: &Self) -> Option<Self> {
        if self.is_zero() || other.is_zero() {
            return Some(Self::zero());
        }
        if self.bit_len() + other.bit_len() > MAX_CONST_BITS + 1 {
            return None;
        }
        let mut words = vec![0u64; self.words.len() + other.words.len()];
        for (i, &a) in self.words.iter().enumerate() {
            let mut carry = 0u128;
            for (j, &b) in other.words.iter().enumerate() {
                let cur = (words[i + j] as u128) + (a as u128) * (b as u128) + carry;
                words[i + j] = cur as u64;
                carry = cur >> 64;
            }
            if carry > 0 {
                words[i + other.words.len()] =
                    words[i + other.words.len()].wrapping_add(carry as u64);
            }
        }
        let mut out = Self { words };
        out.normalize();
        (out.bit_len() <= MAX_CONST_BITS).then_some(out)
    }

    pub(super) fn div_rem(&self, divisor: &Self) -> Option<(Self, Self)> {
        if divisor.is_zero() {
            return None;
        }
        if self.cmp_val(divisor) == std::cmp::Ordering::Less {
            return Some((Self::zero(), self.clone()));
        }
        if let (Some(a), Some(b)) = (self.to_u128(), divisor.to_u128()) {
            return Some((Self::from_u128(a / b), Self::from_u128(a % b)));
        }
        let mut q = Self::zero();
        let mut r = Self::zero();
        for i in (0..self.bit_len()).rev() {
            r = r.shl_checked(1)?;
            if self.get_bit(i) {
                r.set_bit(0);
            }
            if r.cmp_val(divisor) != std::cmp::Ordering::Less {
                r = r.sub_checked(divisor)?;
                q.set_bit(i);
            }
        }
        q.normalize();
        r.normalize();
        Some((q, r))
    }

    pub(super) fn gcd(mut a: Self, mut b: Self) -> Self {
        if let (Some(x), Some(y)) = (a.to_u128(), b.to_u128()) {
            let mut m = x;
            let mut n = y;
            while n != 0 {
                let t = m % n;
                m = n;
                n = t;
            }
            return Self::from_u128(m);
        }
        while !b.is_zero() {
            let Some((_, r)) = a.div_rem(&b) else {
                return Self::one();
            };
            a = b;
            b = r;
        }
        a
    }

    pub(super) fn pow_checked(&self, exp: usize) -> Option<Self> {
        if exp == 0 {
            return Some(Self::one());
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        if self.is_one() {
            return Some(Self::one());
        }
        let mut base = self.clone();
        let mut res = Self::one();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                res = res.mul_checked(&base)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.mul_checked(&base)?;
            }
        }
        Some(res)
    }

    pub(super) fn parse_str(raw: &str) -> Option<Self> {
        let cleaned = raw.trim().replace('_', "");
        let s = cleaned.split(':').next().unwrap_or(&cleaned).trim();
        if s.is_empty() {
            return None;
        }
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return None;
            }
            let padded = if hex.len() % 2 == 1 {
                format!("0{hex}")
            } else {
                hex.to_string()
            };
            let mut bytes = Vec::with_capacity(padded.len() / 2);
            for chunk in padded.as_bytes().chunks_exact(2) {
                let hi = (chunk[0] as char).to_digit(16)? as u8;
                let lo = (chunk[1] as char).to_digit(16)? as u8;
                bytes.push((hi << 4) | lo);
            }
            return Self::from_be_bytes(&bytes);
        }
        if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
            if bin.is_empty() || !bin.bytes().all(|b| matches!(b, b'0' | b'1')) {
                return None;
            }
            if bin.len() > MAX_CONST_BITS {
                return None;
            }
            let mut out = Self::zero();
            for (idx, b) in bin.bytes().rev().enumerate() {
                if b == b'1' {
                    out.set_bit(idx);
                }
            }
            out.normalize();
            return Some(out);
        }
        if !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let mut acc = Self::zero();
        for ch in s.bytes() {
            let d = (ch - b'0') as u64;
            acc = acc.mul_small(10)?;
            acc = acc.add(&Self::from_u128(d as u128))?;
        }
        Some(acc)
    }
}
