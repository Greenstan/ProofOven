use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use super::ct_limbs::{adc, bigint_to_u64x4_mod, ct_eq_u64, mac, sbb, u64x4_to_bigint};
use super::curve_params::p256_params;

// ---------------------------------------------------------------------------
// Fast Stack-Limb P-256 Field (`Fp256` in Montgomery form, R = 2^256 mod p)
// p = 2^256 - 2^224 + 2^192 + 2^96 - 1
// Note: -p^{-1} mod 2^64 == 1, so Montgomery reduction needs no m-multiply!
// ---------------------------------------------------------------------------

pub(super) const P256_P: [u64; 4] = [
    0xffffffffffffffff,
    0x00000000ffffffff,
    0x0000000000000000,
    0xffffffff00000001,
];

pub(super) const P256_N: [u64; 4] = [
    0xf3b9cac2fc632551,
    0xbce6faada7179e84,
    0xffffffffffffffff,
    0xffffffff00000000,
];

/// R = 2^256 mod p (Montgomery representation of 1).
const P256_R: [u64; 4] = [
    0x0000000000000001,
    0xffffffff00000000,
    0xffffffffffffffff,
    0x00000000fffffffe,
];

/// R^2 = 2^512 mod p (used to convert canonical limbs into Montgomery form).
const P256_R2: [u64; 4] = [
    0x0000000000000003,
    0xfffffffbffffffff,
    0xfffffffffffffffe,
    0x00000004fffffffd,
];

/// Curve parameter b in Montgomery form: b * R mod p.
const P256_B_MONT: [u64; 4] = [
    0xd89cdf6229c4bddf,
    0xacf005cd78843090,
    0xe5a220abf7212ed6,
    0xdc30061d04874834,
];

/// Generator Gx in Montgomery form: Gx * R mod p.
const P256_GX_MONT: [u64; 4] = [
    0x79e730d418a9143c,
    0x75ba95fc5fedb601,
    0x79fb732b77622510,
    0x18905f76a53755c6,
];

/// Generator Gy in Montgomery form: Gy * R mod p.
const P256_GY_MONT: [u64; 4] = [
    0xddf25357ce95560a,
    0x8b4ab8e4ba19e45c,
    0xd2e88688dd21f325,
    0x8571ff1825885d85,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Fp256(pub(super) [u64; 4]);

impl Fp256 {
    pub(super) const ZERO: Self = Self([0, 0, 0, 0]);
    pub(super) const ONE: Self = Self(P256_R);
    pub(super) const B: Self = Self(P256_B_MONT);
    pub(super) const B3: Self = Self::B.double().add(Self::B);
    pub(super) const GX: Self = Self(P256_GX_MONT);
    pub(super) const GY: Self = Self(P256_GY_MONT);

    #[inline(always)]
    pub(super) fn is_zero(self) -> bool {
        ct_eq_u64(self.0[0] | self.0[1] | self.0[2] | self.0[3], 0) != 0
    }

    #[inline(always)]
    pub(super) const fn sub_if_ge_p(r: [u64; 4], carry: u64) -> Self {
        let (d0, b0) = sbb(r[0], P256_P[0], 0);
        let (d1, b1) = sbb(r[1], P256_P[1], b0);
        let (d2, b2) = sbb(r[2], P256_P[2], b1);
        let (d3, b3) = sbb(r[3], P256_P[3], b2);
        let (_, underflow) = sbb(carry, 0, b3);
        let mask = 0u64.wrapping_sub(underflow);
        Self([
            (r[0] & mask) | (d0 & !mask),
            (r[1] & mask) | (d1 & !mask),
            (r[2] & mask) | (d2 & !mask),
            (r[3] & mask) | (d3 & !mask),
        ])
    }

    #[inline]
    pub(super) const fn add(self, rhs: Self) -> Self {
        let (r0, c0) = adc(self.0[0], rhs.0[0], 0);
        let (r1, c1) = adc(self.0[1], rhs.0[1], c0);
        let (r2, c2) = adc(self.0[2], rhs.0[2], c1);
        let (r3, c3) = adc(self.0[3], rhs.0[3], c2);
        Self::sub_if_ge_p([r0, r1, r2, r3], c3)
    }

    #[inline]
    pub(super) const fn double(self) -> Self {
        let r0 = self.0[0] << 1;
        let r1 = (self.0[1] << 1) | (self.0[0] >> 63);
        let r2 = (self.0[2] << 1) | (self.0[1] >> 63);
        let r3 = (self.0[3] << 1) | (self.0[2] >> 63);
        let c = self.0[3] >> 63;
        Self::sub_if_ge_p([r0, r1, r2, r3], c)
    }

    #[inline]
    pub(super) fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = sbb(self.0[0], rhs.0[0], 0);
        let (d1, b1) = sbb(self.0[1], rhs.0[1], b0);
        let (d2, b2) = sbb(self.0[2], rhs.0[2], b1);
        let (d3, b3) = sbb(self.0[3], rhs.0[3], b2);
        let mask = 0u64.wrapping_sub(b3);
        let (r0, c0) = adc(d0, P256_P[0] & mask, 0);
        let (r1, c1) = adc(d1, P256_P[1] & mask, c0);
        let (r2, c2) = adc(d2, P256_P[2] & mask, c1);
        let (r3, _) = adc(d3, P256_P[3] & mask, c2);
        Self([r0, r1, r2, r3])
    }

    #[inline]
    pub(super) fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Montgomery reduction of a 512-bit integer `t < p * R`.
    /// Exploits `p' = -p^{-1} mod 2^64 = 1`, `P[0] = 2^64 - 1`, and `P[2] = 0`.
    #[inline]
    pub(super) fn mont_reduce(t: [u64; 8]) -> Self {
        let [t0, t1, t2, t3, t4, t5, t6, t7] = t;

        // Round 0: k = t0; t0 + k * (2^64 - 1) = k * 2^64 => lo = 0, carry = k.
        let k = t0;
        let (t1, c) = mac(t1, k, P256_P[1], k);
        let (t2, c) = adc(t2, 0, c);
        let (t3, c) = mac(t3, k, P256_P[3], c);
        let (t4, carry2) = adc(t4, c, 0);

        // Round 1
        let k = t1;
        let (t2, c) = mac(t2, k, P256_P[1], k);
        let (t3, c) = adc(t3, 0, c);
        let (t4, c) = mac(t4, k, P256_P[3], c);
        let (t5, carry2) = adc(t5, c, carry2);

        // Round 2
        let k = t2;
        let (t3, c) = mac(t3, k, P256_P[1], k);
        let (t4, c) = adc(t4, 0, c);
        let (t5, c) = mac(t5, k, P256_P[3], c);
        let (t6, carry2) = adc(t6, c, carry2);

        // Round 3
        let k = t3;
        let (t4, c) = mac(t4, k, P256_P[1], k);
        let (t5, c) = adc(t5, 0, c);
        let (t6, c) = mac(t6, k, P256_P[3], c);
        let (t7, carry2) = adc(t7, c, carry2);

        Self::sub_if_ge_p([t4, t5, t6, t7], carry2)
    }

    #[inline]
    pub(super) fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;

        let (r0, c) = mac(0, a[0], b[0], 0);
        let (r1, c) = mac(0, a[0], b[1], c);
        let (r2, c) = mac(0, a[0], b[2], c);
        let (r3, r4) = mac(0, a[0], b[3], c);

        let (r1, c) = mac(r1, a[1], b[0], 0);
        let (r2, c) = mac(r2, a[1], b[1], c);
        let (r3, c) = mac(r3, a[1], b[2], c);
        let (r4, r5) = mac(r4, a[1], b[3], c);

        let (r2, c) = mac(r2, a[2], b[0], 0);
        let (r3, c) = mac(r3, a[2], b[1], c);
        let (r4, c) = mac(r4, a[2], b[2], c);
        let (r5, r6) = mac(r5, a[2], b[3], c);

        let (r3, c) = mac(r3, a[3], b[0], 0);
        let (r4, c) = mac(r4, a[3], b[1], c);
        let (r5, c) = mac(r5, a[3], b[2], c);
        let (r6, r7) = mac(r6, a[3], b[3], c);

        Self::mont_reduce([r0, r1, r2, r3, r4, r5, r6, r7])
    }

    #[inline]
    pub(super) fn sqr(self) -> Self {
        let a = self.0;

        let (r1, c) = mac(0, a[0], a[1], 0);
        let (r2, c) = mac(0, a[0], a[2], c);
        let (r3, r4) = mac(0, a[0], a[3], c);

        let (r3, c) = mac(r3, a[1], a[2], 0);
        let (r4, r5) = mac(r4, a[1], a[3], c);

        let (r5, r6) = mac(r5, a[2], a[3], 0);

        let r7 = r6 >> 63;
        let r6 = (r6 << 1) | (r5 >> 63);
        let r5 = (r5 << 1) | (r4 >> 63);
        let r4 = (r4 << 1) | (r3 >> 63);
        let r3 = (r3 << 1) | (r2 >> 63);
        let r2 = (r2 << 1) | (r1 >> 63);
        let r1 = r1 << 1;

        let (r0, c) = mac(0, a[0], a[0], 0);
        let (r1, c) = adc(r1, c, 0);
        let (r2, c) = mac(r2, a[1], a[1], c);
        let (r3, c) = adc(r3, c, 0);
        let (r4, c) = mac(r4, a[2], a[2], c);
        let (r5, c) = adc(r5, c, 0);
        let (r6, c) = mac(r6, a[3], a[3], c);
        let (r7, _) = adc(r7, c, 0);

        Self::mont_reduce([r0, r1, r2, r3, r4, r5, r6, r7])
    }

    #[inline]
    pub(super) fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sqr();
        }
        self
    }

    /// Multiplicative inverse via Fermat's Little Theorem: a^(p-2) mod p.
    /// Addition chain for p - 2 = 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffd
    /// (255 squarings + 13 multiplications, zero heap allocations).
    pub(super) fn inv(self) -> Self {
        let x1 = self;
        let x2 = x1.sqr().mul(x1);
        let x4 = x2.sqr_n(2).mul(x2);
        let x8 = x4.sqr_n(4).mul(x4);
        let x16 = x8.sqr_n(8).mul(x8);
        let x32 = x16.sqr_n(16).mul(x16);

        let mut t = x32;
        t = t.sqr_n(32).mul(x1);
        t = t.sqr_n(128).mul(x32);
        t = t.sqr_n(32).mul(x32);
        t = t.sqr_n(16).mul(x16);
        t = t.sqr_n(8).mul(x8);
        t = t.sqr_n(4).mul(x4);
        t = t.sqr_n(2).mul(x2);
        t.sqr_n(2).mul(x1)
    }

    #[inline]
    pub(super) fn from_canonical_limbs(limbs: [u64; 4]) -> Self {
        Self(limbs).mul(Self(P256_R2))
    }

    #[inline]
    pub(super) fn to_canonical_limbs(self) -> [u64; 4] {
        Self::mont_reduce([self.0[0], self.0[1], self.0[2], self.0[3], 0, 0, 0, 0]).0
    }

    #[inline]
    pub(super) fn from_bigint(n: &BigInt) -> Self {
        let limbs = bigint_to_u64x4_mod(n, &p256_params().p, &P256_P);
        Self::from_canonical_limbs(limbs)
    }

    #[inline]
    pub(super) fn from_value(v: &Value) -> Result<Self, String> {
        match v {
            Value::BigInt(bi) => Ok(Self::from_bigint(bi)),
            Value::Int(n) if *n >= 0 => {
                let lo = *n as u64;
                let hi = (*n >> 64) as u64;
                Ok(Self::from_canonical_limbs([lo, hi, 0, 0]))
            }
            other => Ok(Self::from_bigint(&value_to_bigint(other)?)),
        }
    }

    #[inline]
    pub(super) fn to_bigint(self) -> BigInt {
        u64x4_to_bigint(self.to_canonical_limbs())
    }
}

