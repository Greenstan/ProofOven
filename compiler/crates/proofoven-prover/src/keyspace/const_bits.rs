//! Arbitrary-width bounded non-negative integer representation and bitwise ops.

use super::MAX_CONST_BITS;

/// Arbitrary-width non-negative integer constant (little-endian 64-bit limbs),
/// bounded to `MAX_CONST_BITS` so pathological shifts/exponents cannot OOM.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ConstBits {
    pub(super) words: Vec<u64>,
}

impl ConstBits {
    pub(super) fn zero() -> Self {
        Self { words: Vec::new() }
    }

    pub(super) fn one() -> Self {
        Self { words: vec![1] }
    }

    pub(super) fn from_u128(v: u128) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            let mut out = Self {
                words: vec![v as u64, (v >> 64) as u64],
            };
            out.normalize();
            out
        }
    }

    pub(super) fn normalize(&mut self) {
        while self.words.last() == Some(&0) {
            self.words.pop();
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.words.is_empty()
    }

    pub(super) fn is_one(&self) -> bool {
        self.words.len() == 1 && self.words[0] == 1
    }

    pub(super) fn bit_len(&self) -> usize {
        match self.words.last() {
            None => 0,
            Some(&top) => (self.words.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
        }
    }

    pub(super) fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    pub(super) fn low_bits_ones_count(&self, width: usize) -> usize {
        if width == 0 || self.words.is_empty() {
            return 0;
        }
        let full_words = width / 64;
        let rem_bits = width % 64;
        let mut total = 0usize;
        for &w in self.words.iter().take(full_words) {
            total += w.count_ones() as usize;
        }
        if rem_bits > 0
            && let Some(&w) = self.words.get(full_words)
        {
            let mask = (1u64 << rem_bits) - 1;
            total += (w & mask).count_ones() as usize;
        }
        total
    }

    /// Return sorted non-overlapping half-open intervals `[lo, hi)` of set bits,
    /// or `None` if there are more than `MAX_BIT_INTERVALS` disjoint runs.
    pub(super) fn set_bit_intervals(&self, max_intervals: usize) -> Option<Vec<(u64, u64)>> {
        let mut intervals: Vec<(u64, u64)> = Vec::new();
        let mut run_start: Option<u64> = None;
        for (wi, &word) in self.words.iter().enumerate() {
            let base = (wi as u64) * 64;
            if word == 0 {
                if let Some(st) = run_start.take() {
                    intervals.push((st, base));
                    if intervals.len() > max_intervals {
                        return None;
                    }
                }
                continue;
            }
            if word == u64::MAX {
                if run_start.is_none() {
                    run_start = Some(base);
                }
                continue;
            }
            for bi in 0..64u64 {
                let is_set = (word >> bi) & 1 == 1;
                let pos = base + bi;
                if is_set {
                    if run_start.is_none() {
                        run_start = Some(pos);
                    }
                } else if let Some(st) = run_start.take() {
                    intervals.push((st, pos));
                    if intervals.len() > max_intervals {
                        return None;
                    }
                }
            }
        }
        if let Some(st) = run_start {
            intervals.push((st, (self.words.len() as u64) * 64));
            if intervals.len() > max_intervals {
                return None;
            }
        }
        Some(intervals)
    }

    pub(super) fn get_bit(&self, idx: usize) -> bool {
        let wi = idx / 64;
        let bi = idx % 64;
        self.words.get(wi).is_some_and(|w| (w >> bi) & 1 == 1)
    }

    pub(super) fn set_bit(&mut self, idx: usize) {
        if idx >= MAX_CONST_BITS {
            return;
        }
        let wi = idx / 64;
        let bi = idx % 64;
        if self.words.len() <= wi {
            self.words.resize(wi + 1, 0);
        }
        self.words[wi] |= 1u64 << bi;
    }

    pub(super) fn to_u128(&self) -> Option<u128> {
        if self.words.len() > 2 {
            return None;
        }
        let lo = self.words.first().copied().unwrap_or(0) as u128;
        let hi = self.words.get(1).copied().unwrap_or(0) as u128;
        Some(lo | (hi << 64))
    }

    pub(super) fn to_usize(&self) -> Option<usize> {
        self.to_u128().and_then(|v| usize::try_from(v).ok())
    }

    pub(super) fn to_f64_lossy(&self) -> f64 {
        let mut acc = 0.0_f64;
        for &w in self.words.iter().rev() {
            acc = acc * 18_446_744_073_709_551_616.0 + (w as f64);
        }
        acc
    }

    pub(super) fn log2_approx(&self) -> Option<f64> {
        let bl = self.bit_len();
        if bl == 0 {
            return None;
        }
        if bl <= 1020 {
            let v = self.to_f64_lossy();
            if v.is_finite() && v > 0.0 {
                return Some(v.log2());
            }
        }
        let top_idx = bl - 1;
        let shift = top_idx.saturating_sub(52);
        let top = self.shr(shift).to_u128()? as f64;
        Some(top.log2() + (shift as f64))
    }

    pub(super) fn from_be_bytes(bs: &[u8]) -> Option<Self> {
        if bs.len() * 8 > MAX_CONST_BITS {
            return None;
        }
        let mut words = Vec::with_capacity(bs.len().div_ceil(8));
        let mut cur = 0u64;
        let mut shift = 0u32;
        for &b in bs.iter().rev() {
            cur |= (b as u64) << shift;
            shift += 8;
            if shift == 64 {
                words.push(cur);
                cur = 0;
                shift = 0;
            }
        }
        if shift > 0 {
            words.push(cur);
        }
        let mut out = Self { words };
        out.normalize();
        Some(out)
    }

    pub(super) fn bit_and(&self, other: &Self) -> Self {
        let len = self.words.len().min(other.words.len());
        let mut words = Vec::with_capacity(len);
        for i in 0..len {
            words.push(self.words[i] & other.words[i]);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    pub(super) fn bit_or(&self, other: &Self) -> Self {
        let len = self.words.len().max(other.words.len());
        let mut words = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.words.get(i).copied().unwrap_or(0);
            let b = other.words.get(i).copied().unwrap_or(0);
            words.push(a | b);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    pub(super) fn bit_xor(&self, other: &Self) -> Self {
        let len = self.words.len().max(other.words.len());
        let mut words = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.words.get(i).copied().unwrap_or(0);
            let b = other.words.get(i).copied().unwrap_or(0);
            words.push(a ^ b);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    pub(super) fn shl_checked(&self, shift: usize) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::zero());
        }
        if self.bit_len().saturating_add(shift) > MAX_CONST_BITS {
            return None;
        }
        let word_shift = shift / 64;
        let bit_shift = shift % 64;
        let mut words = vec![0u64; self.words.len() + word_shift + usize::from(bit_shift > 0)];
        for (i, &w) in self.words.iter().enumerate() {
            words[i + word_shift] |= w << bit_shift;
            if bit_shift > 0 {
                words[i + word_shift + 1] |= w >> (64 - bit_shift);
            }
        }
        let mut out = Self { words };
        out.normalize();
        Some(out)
    }

    pub(super) fn shr(&self, shift: usize) -> Self {
        let word_shift = shift / 64;
        if word_shift >= self.words.len() {
            return Self::zero();
        }
        let bit_shift = shift % 64;
        let mut words = Vec::with_capacity(self.words.len() - word_shift);
        for i in word_shift..self.words.len() {
            let mut v = self.words[i] >> bit_shift;
            if bit_shift > 0
                && let Some(&hi) = self.words.get(i + 1)
            {
                v |= hi << (64 - bit_shift);
            }
            words.push(v);
        }
        let mut out = Self { words };
        out.normalize();
        out
    }

    pub(super) fn truncate_bits(&self, width: usize) -> Self {
        if width == 0 || self.words.is_empty() {
            return Self::zero();
        }
        let full_words = width / 64;
        let rem_bits = width % 64;
        let mut words: Vec<u64> = self.words.iter().take(full_words).copied().collect();
        if rem_bits > 0
            && let Some(&w) = self.words.get(full_words)
        {
            words.push(w & ((1u64 << rem_bits) - 1));
        }
        let mut out = Self { words };
        out.normalize();
        out
    }
}
