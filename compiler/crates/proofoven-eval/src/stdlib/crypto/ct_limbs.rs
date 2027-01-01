use crate::stdlib::math::mod_norm;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::Zero;
use std::borrow::Cow;

// ---------------------------------------------------------------------------
// Zero-Alloc Safe Stack-Limb Helpers
// ---------------------------------------------------------------------------

#[inline(always)]
pub(super) const fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let sum = (a as u128) + (b as u128) + (carry as u128);
    (sum as u64, (sum >> 64) as u64)
}

#[inline(always)]
pub(super) const fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let diff = (a as u128).wrapping_sub((b as u128) + (borrow as u128));
    (diff as u64, (diff >> 127) as u64)
}

#[inline(always)]
pub(super) const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    let res = (a as u128) + (b as u128) * (c as u128) + (carry as u128);
    (res as u64, (res >> 64) as u64)
}

// ---------------------------------------------------------------------------
// Branchless Constant-Time Primitives (Zero `if`, `#![forbid(unsafe_code)]`)
// ---------------------------------------------------------------------------

/// Constant-time equality on `u64`: returns `u64::MAX` if `a == b`, else `0`.
#[inline(always)]
pub(super) fn ct_eq_u64(a: u64, b: u64) -> u64 {
    let x = a ^ b;
    let neq = (x | x.wrapping_neg()) >> 63;
    neq.wrapping_sub(1)
}

/// Constant-time select on `u64`: returns `a` when `mask == u64::MAX`, `b` when `mask == 0`.
#[inline(always)]
pub(super) fn ct_select_u64(mask: u64, a: u64, b: u64) -> u64 {
    (a & mask) | (b & !mask)
}

/// Constant-time select on `u8`: returns `a` when `mask == 0xFF`, `b` when `mask == 0x00`.
#[inline(always)]
pub(super) fn ct_select_u8(mask: u8, a: u8, b: u8) -> u8 {
    (a & mask) | (b & !mask)
}

/// Constant-time byte-slice equality: returns `0xFF` iff `a.len() == b.len()` and all bytes match,
/// otherwise `0x00`. Does not short-circuit on differing bytes.
#[inline]
pub(super) fn ct_eq_bytes(a: &[u8], b: &[u8]) -> u8 {
    if a.len() != b.len() {
        return 0x00;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    // If diff == 0: wrapping_sub(1) == 0xFFFF => >> 8 == 0xFF.
    // If diff != 0: wrapping_sub(1) in 0..=254 => >> 8 == 0x00.
    ((diff as u16).wrapping_sub(1) >> 8) as u8
}

/// Constant-time `a < b` comparison on 256-bit little-endian limbs via full borrow propagation.
#[inline(always)]
pub(super) fn u64x4_lt_ct(a: &[u64; 4], b: &[u64; 4]) -> bool {
    let (_, b0) = sbb(a[0], b[0], 0);
    let (_, b1) = sbb(a[1], b[1], b0);
    let (_, b2) = sbb(a[2], b[2], b1);
    let (_, b3) = sbb(a[3], b[3], b2);
    b3 != 0
}

/// Convert `n` modulo `m` to little-endian `[u64; 4]` with zero heap allocation
/// on the common path `0 <= n < m`.
#[inline]
pub(super) fn bigint_to_u64x4_mod(n: &BigInt, m_big: &BigInt, m_limbs: &[u64; 4]) -> [u64; 4] {
    if n.sign() != Sign::Minus {
        let mut iter = n.magnitude().iter_u64_digits();
        let d0 = iter.next().unwrap_or(0);
        let d1 = iter.next().unwrap_or(0);
        let d2 = iter.next().unwrap_or(0);
        let d3 = iter.next().unwrap_or(0);
        if iter.next().is_none() {
            let limbs = [d0, d1, d2, d3];
            if u64x4_lt_ct(&limbs, m_limbs) {
                return limbs;
            }
        }
    }
    let norm = mod_norm(n, m_big);
    let mut iter = norm.magnitude().iter_u64_digits();
    [
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
    ]
}

#[inline]
pub(super) fn u64x4_to_bigint(limbs: [u64; 4]) -> BigInt {
    if limbs == [0, 0, 0, 0] {
        return BigInt::zero();
    }
    let mut bytes = [0u8; 32];
    bytes[0..8].copy_from_slice(&limbs[0].to_le_bytes());
    bytes[8..16].copy_from_slice(&limbs[1].to_le_bytes());
    bytes[16..24].copy_from_slice(&limbs[2].to_le_bytes());
    bytes[24..32].copy_from_slice(&limbs[3].to_le_bytes());
    BigInt::from_bytes_le(Sign::Plus, &bytes)
}

#[inline]
pub(super) fn value_bytes_cow(v: &Value) -> Result<Cow<'_, [u8]>, String> {
    match v {
        Value::Bytes(bs) => Ok(Cow::Borrowed(bs.as_slice())),
        Value::Str(s) => Ok(Cow::Borrowed(s.as_bytes())),
        other => Ok(Cow::Owned(other.as_bytes()?)),
    }
}

/// Branchless constant-time signed radix-16 recoding of a 256-bit scalar `k`.
/// Produces 64 signed digits `d[i] in -8..=7` and a final carry `c in 0..=1` such that
/// `sum_{i=0}^{63} d[i] * 16^i + c * 16^64 == k`.
#[inline]
pub(super) fn recode_signed_radix16(k: &[u64; 4]) -> ([i8; 64], u8) {
    let mut digits = [0i8; 64];
    let mut carry = 0i16;
    for limb_idx in 0..4 {
        let w = k[limb_idx];
        for nib_idx in 0..16 {
            let nib = ((w >> (nib_idx * 4)) & 0xf) as i16;
            let raw = nib + carry;
            carry = (raw + 8) >> 4;
            digits[limb_idx * 16 + nib_idx] = (raw - (carry << 4)) as i8;
        }
    }
    (digits, carry as u8)
}

/// Constant-time `a < b` comparison on 384-bit little-endian limbs.
#[inline(always)]
fn u64x6_lt_ct(a: &[u64; 6], b: &[u64; 6]) -> bool {
    let (_, b0) = sbb(a[0], b[0], 0);
    let (_, b1) = sbb(a[1], b[1], b0);
    let (_, b2) = sbb(a[2], b[2], b1);
    let (_, b3) = sbb(a[3], b[3], b2);
    let (_, b4) = sbb(a[4], b[4], b3);
    let (_, b5) = sbb(a[5], b[5], b4);
    b5 != 0
}

#[inline]
pub(super) fn bigint_to_u64x6_mod(n: &BigInt, m_big: &BigInt, m_limbs: &[u64; 6]) -> [u64; 6] {
    if n.sign() != Sign::Minus {
        let mut iter = n.magnitude().iter_u64_digits();
        let d0 = iter.next().unwrap_or(0);
        let d1 = iter.next().unwrap_or(0);
        let d2 = iter.next().unwrap_or(0);
        let d3 = iter.next().unwrap_or(0);
        let d4 = iter.next().unwrap_or(0);
        let d5 = iter.next().unwrap_or(0);
        if iter.next().is_none() {
            let limbs = [d0, d1, d2, d3, d4, d5];
            if u64x6_lt_ct(&limbs, m_limbs) {
                return limbs;
            }
        }
    }
    let norm = mod_norm(n, m_big);
    let mut iter = norm.magnitude().iter_u64_digits();
    [
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
        iter.next().unwrap_or(0),
    ]
}

#[inline]
pub(super) fn u64x6_to_bigint(limbs: [u64; 6]) -> BigInt {
    if limbs == [0, 0, 0, 0, 0, 0] {
        return BigInt::zero();
    }
    let mut bytes = [0u8; 48];
    for i in 0..6 {
        bytes[i * 8..(i + 1) * 8].copy_from_slice(&limbs[i].to_le_bytes());
    }
    BigInt::from_bytes_le(Sign::Plus, &bytes)
}

/// Branchless constant-time signed radix-16 recoding of a 384-bit scalar `k`.
#[inline]
pub(super) fn recode_signed_radix16_6(k: &[u64; 6]) -> ([i8; 96], u8) {
    let mut digits = [0i8; 96];
    let mut carry = 0i16;
    for limb_idx in 0..6 {
        let w = k[limb_idx];
        for nib_idx in 0..16 {
            let nib = ((w >> (nib_idx * 4)) & 0xf) as i16;
            let raw = nib + carry;
            carry = (raw + 8) >> 4;
            digits[limb_idx * 16 + nib_idx] = (raw - (carry << 4)) as i8;
        }
    }
    (digits, carry as u8)
}

