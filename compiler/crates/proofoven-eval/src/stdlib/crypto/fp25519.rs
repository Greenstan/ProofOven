use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use super::ct_limbs::{bigint_to_u64x4_mod, u64x4_to_bigint};
use super::curve_params::ed25519_params;

// ---------------------------------------------------------------------------
// Fast Stack-Limb Ed25519 / Ristretto255 Field (`Fp25519` over p = 2^255 - 19)
// Radix-2^51 representation: [u64; 5], invariant: every limb <= 2^51.
// ---------------------------------------------------------------------------

const MASK51: u64 = (1u64 << 51) - 1;

pub(super) const ED25519_P: [u64; 4] = [
    0xffffffffffffffed,
    0xffffffffffffffff,
    0xffffffffffffffff,
    0x7fffffffffffffff,
];

pub(super) const ED25519_L: [u64; 4] = [
    0x5812631a5cf5d3ed,
    0x14def9dea2f79cd6,
    0x0000000000000000,
    0x1000000000000000,
];

/// Twisted Edwards constant d = -121665 / 121666 mod (2^255 - 19) in radix-2^51.
const ED_D_LIMBS: [u64; 5] = [
    0x34dca135978a3,
    0x1a8283b156ebd,
    0x5e7a26001c029,
    0x739c663a03cbb,
    0x52036cee2b6ff,
];

/// 2 * d mod (2^255 - 19) in radix-2^51.
const ED_TWO_D_LIMBS: [u64; 5] = [
    0x69b9426b2f159,
    0x35050762add7a,
    0x3cf44c0038052,
    0x6738cc7407977,
    0x2406d9dc56dff,
];

/// Ed25519 basepoint Bx in radix-2^51.
const ED_BX_LIMBS: [u64; 5] = [
    0x62d608f25d51a,
    0x412a4b4f6592a,
    0x75b7171a4b31d,
    0x1ff60527118fe,
    0x216936d3cd6e5,
];

/// Ed25519 basepoint By in radix-2^51.
const ED_BY_LIMBS: [u64; 5] = [
    0x6666666666658,
    0x4cccccccccccc,
    0x1999999999999,
    0x3333333333333,
    0x6666666666666,
];

#[derive(Clone, Copy, Debug)]
pub(super) struct Fp25519(pub(super) [u64; 5]);

impl PartialEq for Fp25519 {
    fn eq(&self, other: &Self) -> bool {
        self.to_canonical_u64x4() == other.to_canonical_u64x4()
    }
}

impl Eq for Fp25519 {}

impl Fp25519 {
    pub(super) const ZERO: Self = Self([0, 0, 0, 0, 0]);
    pub(super) const ONE: Self = Self([1, 0, 0, 0, 0]);
    pub(super) const D: Self = Self(ED_D_LIMBS);
    pub(super) const TWO_D: Self = Self(ED_TWO_D_LIMBS);
    pub(super) const BX: Self = Self(ED_BX_LIMBS);
    pub(super) const BY: Self = Self(ED_BY_LIMBS);

    #[inline(always)]
    pub(super) fn reduce_weak(mut h: [u64; 5]) -> Self {
        let c0 = h[0] >> 51;
        h[0] &= MASK51;
        h[1] += c0;
        let c1 = h[1] >> 51;
        h[1] &= MASK51;
        h[2] += c1;
        let c2 = h[2] >> 51;
        h[2] &= MASK51;
        h[3] += c2;
        let c3 = h[3] >> 51;
        h[3] &= MASK51;
        h[4] += c3;
        let c4 = h[4] >> 51;
        h[4] &= MASK51;
        h[0] += c4 * 19;
        let c0 = h[0] >> 51;
        h[0] &= MASK51;
        h[1] += c0;
        Self(h)
    }

    #[inline(always)]
    pub(super) fn add_unreduced(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline(always)]
    pub(super) fn double_unreduced(self) -> Self {
        Self([
            self.0[0] << 1,
            self.0[1] << 1,
            self.0[2] << 1,
            self.0[3] << 1,
            self.0[4] << 1,
        ])
    }

    /// Unreduced subtraction `self + 2p - rhs` for tight inputs (`rhs` limbs < 2^52 - 38).
    #[inline(always)]
    pub(super) fn sub_2p(self, rhs: Self) -> Self {
        Self([
            self.0[0] + ((1u64 << 52) - 38) - rhs.0[0],
            self.0[1] + ((1u64 << 52) - 2) - rhs.0[1],
            self.0[2] + ((1u64 << 52) - 2) - rhs.0[2],
            self.0[3] + ((1u64 << 52) - 2) - rhs.0[3],
            self.0[4] + ((1u64 << 52) - 2) - rhs.0[4],
        ])
    }

    /// Unreduced subtraction `self + 4p - rhs` for inputs with `rhs` limbs < 2^53 - 76.
    #[inline(always)]
    pub(super) fn sub_4p(self, rhs: Self) -> Self {
        Self([
            self.0[0] + ((1u64 << 53) - 76) - rhs.0[0],
            self.0[1] + ((1u64 << 53) - 4) - rhs.0[1],
            self.0[2] + ((1u64 << 53) - 4) - rhs.0[2],
            self.0[3] + ((1u64 << 53) - 4) - rhs.0[3],
            self.0[4] + ((1u64 << 53) - 4) - rhs.0[4],
        ])
    }

    #[inline]
    pub(super) fn add(self, rhs: Self) -> Self {
        Self::reduce_weak([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline]
    pub(super) fn double(self) -> Self {
        Self::reduce_weak([
            self.0[0] << 1,
            self.0[1] << 1,
            self.0[2] << 1,
            self.0[3] << 1,
            self.0[4] << 1,
        ])
    }

    #[inline]
    pub(super) fn sub(self, rhs: Self) -> Self {
        // Add 2p = [2^52 - 38, 2^52 - 2, 2^52 - 2, 2^52 - 2, 2^52 - 2] to avoid underflow.
        Self::reduce_weak([
            self.0[0] + ((1u64 << 52) - 38) - rhs.0[0],
            self.0[1] + ((1u64 << 52) - 2) - rhs.0[1],
            self.0[2] + ((1u64 << 52) - 2) - rhs.0[2],
            self.0[3] + ((1u64 << 52) - 2) - rhs.0[3],
            self.0[4] + ((1u64 << 52) - 2) - rhs.0[4],
        ])
    }

    #[inline]
    pub(super) fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }

    #[inline]
    pub(super) fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = rhs.0;

        let b1_19 = (b1 * 19) as u128;
        let b2_19 = (b2 * 19) as u128;
        let b3_19 = (b3 * 19) as u128;
        let b4_19 = (b4 * 19) as u128;

        let a0 = a0 as u128;
        let a1 = a1 as u128;
        let a2 = a2 as u128;
        let a3 = a3 as u128;
        let a4 = a4 as u128;
        let b0 = b0 as u128;
        let b1 = b1 as u128;
        let b2 = b2 as u128;
        let b3 = b3 as u128;
        let b4 = b4 as u128;

        let t0 = a0 * b0 + a1 * b4_19 + a2 * b3_19 + a3 * b2_19 + a4 * b1_19;
        let t1 = a0 * b1 + a1 * b0 + a2 * b4_19 + a3 * b3_19 + a4 * b2_19;
        let t2 = a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4_19 + a4 * b3_19;
        let t3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4_19;
        let t4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0;

        let c0 = t0 >> 51;
        let mut h0 = (t0 as u64) & MASK51;
        let t1 = t1 + c0;
        let c1 = t1 >> 51;
        let mut h1 = (t1 as u64) & MASK51;
        let t2 = t2 + c1;
        let c2 = t2 >> 51;
        let mut h2 = (t2 as u64) & MASK51;
        let t3 = t3 + c2;
        let c3 = t3 >> 51;
        let h3 = (t3 as u64) & MASK51;
        let t4 = t4 + c3;
        let c4 = t4 >> 51;
        let h4 = (t4 as u64) & MASK51;

        let t0_b = (h0 as u128) + c4 * 19;
        h0 = (t0_b as u64) & MASK51;
        h1 += (t0_b >> 51) as u64;
        let c1_b = h1 >> 51;
        h1 &= MASK51;
        h2 += c1_b;

        Self([h0, h1, h2, h3, h4])
    }

    #[inline]
    pub(super) fn sqr(self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;

        let a0_2 = (a0 * 2) as u128;
        let a1_2 = (a1 * 2) as u128;
        let a1_38 = (a1 * 38) as u128;
        let a2_38 = (a2 * 38) as u128;
        let a3_19 = (a3 * 19) as u128;
        let a3_38 = (a3 * 38) as u128;
        let a4_19 = (a4 * 19) as u128;

        let a0 = a0 as u128;
        let a1 = a1 as u128;
        let a2 = a2 as u128;
        let a3 = a3 as u128;
        let a4 = a4 as u128;

        let t0 = a0 * a0 + a1_38 * a4 + a2_38 * a3;
        let t1 = a0_2 * a1 + a2_38 * a4 + a3_19 * a3;
        let t2 = a0_2 * a2 + a1 * a1 + a3_38 * a4;
        let t3 = a0_2 * a3 + a1_2 * a2 + a4_19 * a4;
        let t4 = a0_2 * a4 + a1_2 * a3 + a2 * a2;

        let c0 = t0 >> 51;
        let mut h0 = (t0 as u64) & MASK51;
        let t1 = t1 + c0;
        let c1 = t1 >> 51;
        let mut h1 = (t1 as u64) & MASK51;
        let t2 = t2 + c1;
        let c2 = t2 >> 51;
        let mut h2 = (t2 as u64) & MASK51;
        let t3 = t3 + c2;
        let c3 = t3 >> 51;
        let h3 = (t3 as u64) & MASK51;
        let t4 = t4 + c3;
        let c4 = t4 >> 51;
        let h4 = (t4 as u64) & MASK51;

        let t0_b = (h0 as u128) + c4 * 19;
        h0 = (t0_b as u64) & MASK51;
        h1 += (t0_b >> 51) as u64;
        let c1_b = h1 >> 51;
        h1 &= MASK51;
        h2 += c1_b;

        Self([h0, h1, h2, h3, h4])
    }

    #[inline]
    pub(super) fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sqr();
        }
        self
    }

    /// Multiplicative inverse via Fermat's Little Theorem: a^(2^255 - 21) mod p
    /// (254 squarings + 11 multiplications, zero heap allocations).
    pub(super) fn inv(self) -> Self {
        let z2 = self.sqr();
        let z9 = z2.sqr_n(2).mul(self);
        let z11 = z9.mul(z2);
        let z5 = z11.sqr().mul(z9);
        let z10 = z5.sqr_n(5).mul(z5);
        let z20 = z10.sqr_n(10).mul(z10);
        let z40 = z20.sqr_n(20).mul(z20);
        let z50 = z40.sqr_n(10).mul(z10);
        let z100 = z50.sqr_n(50).mul(z50);
        let z200 = z100.sqr_n(100).mul(z100);
        let z250 = z200.sqr_n(50).mul(z50);
        z250.sqr_n(5).mul(z11)
    }

    #[inline]
    pub(super) fn from_u64x4(limbs: [u64; 4]) -> Self {
        let [l0, l1, l2, l3] = limbs;
        let h0 = l0 & MASK51;
        let h1 = ((l0 >> 51) | (l1 << 13)) & MASK51;
        let h2 = ((l1 >> 38) | (l2 << 26)) & MASK51;
        let h3 = ((l2 >> 25) | (l3 << 39)) & MASK51;
        let h4 = (l3 >> 12) & MASK51;
        Self([h0, h1, h2, h3, h4])
    }

    pub(super) fn to_canonical_u64x4(self) -> [u64; 4] {
        // Two carry passes guarantee all 5 limbs are strictly < 2^51 (value < 2^255).
        let mut h = self.0;
        for _ in 0..2 {
            let c0 = h[0] >> 51;
            h[0] &= MASK51;
            h[1] += c0;
            let c1 = h[1] >> 51;
            h[1] &= MASK51;
            h[2] += c1;
            let c2 = h[2] >> 51;
            h[2] &= MASK51;
            h[3] += c2;
            let c3 = h[3] >> 51;
            h[3] &= MASK51;
            h[4] += c3;
            let c4 = h[4] >> 51;
            h[4] &= MASK51;
            h[0] += c4 * 19;
        }
        // Conditional subtraction of p = 2^255 - 19: q = 1 iff value + 19 >= 2^255.
        let mut q = (h[0] + 19) >> 51;
        q = (h[1] + q) >> 51;
        q = (h[2] + q) >> 51;
        q = (h[3] + q) >> 51;
        q = (h[4] + q) >> 51;

        h[0] += 19 * q;
        let c0 = h[0] >> 51;
        h[0] &= MASK51;
        h[1] += c0;
        let c1 = h[1] >> 51;
        h[1] &= MASK51;
        h[2] += c1;
        let c2 = h[2] >> 51;
        h[2] &= MASK51;
        h[3] += c2;
        let c3 = h[3] >> 51;
        h[3] &= MASK51;
        h[4] = (h[4] + c3) & MASK51;

        let l0 = h[0] | (h[1] << 51);
        let l1 = (h[1] >> 13) | (h[2] << 38);
        let l2 = (h[2] >> 26) | (h[3] << 25);
        let l3 = (h[3] >> 39) | (h[4] << 12);
        [l0, l1, l2, l3]
    }

    #[inline]
    pub(super) fn from_bigint(n: &BigInt) -> Self {
        let limbs = bigint_to_u64x4_mod(n, &ed25519_params().p, &ED25519_P);
        Self::from_u64x4(limbs)
    }

    #[inline]
    pub(super) fn from_value(v: &Value) -> Result<Self, String> {
        match v {
            Value::BigInt(bi) => Ok(Self::from_bigint(bi)),
            Value::Int(n) if *n >= 0 => {
                let lo = *n as u64;
                let hi = (*n >> 64) as u64;
                Ok(Self::from_u64x4([lo, hi, 0, 0]))
            }
            other => Ok(Self::from_bigint(&value_to_bigint(other)?)),
        }
    }

    #[inline]
    pub(super) fn to_bigint(self) -> BigInt {
        u64x4_to_bigint(self.to_canonical_u64x4())
    }
}

