use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use super::ct_limbs::{adc, bigint_to_u64x6_mod, ct_eq_u64, ct_select_u64, mac, recode_signed_radix16_6, sbb, u64x6_to_bigint};
use super::curve_params::p384_params;

// ---------------------------------------------------------------------------
// Fast Stack-Limb NIST P-384 (`secp384r1`) Field & Complete Projective Curve
// p = 2^384 - 2^128 - 2^96 + 2^32 - 1, a = p - 3, FIPS 186-5 / SEC 2
// ---------------------------------------------------------------------------

const P384_INV: u64 = 0x0000_0001_0000_0001; // -p^{-1} mod 2^64

const P384_P: [u64; 6] = [
    0x0000_0000_ffff_ffff,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

pub(super) const P384_N: [u64; 6] = [
    0xecec_196a_ccc5_2973,
    0x581a_0db2_48b0_a77a,
    0xc763_4d81_f437_2ddf,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

const P384_R: [u64; 6] = [
    0xffff_ffff_0000_0001,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0001,
    0x0000_0000_0000_0000,
    0x0000_0000_0000_0000,
    0x0000_0000_0000_0000,
];

const P384_R2: [u64; 6] = [
    0xffff_fffe_0000_0001,
    0x0000_0002_0000_0000,
    0xffff_fffe_0000_0000,
    0x0000_0002_0000_0000,
    0x0000_0000_0000_0001,
    0x0000_0000_0000_0000,
];

const P384_B_MONT: [u64; 6] = [
    0x0811_8871_9d41_2dcc,
    0xf729_add8_7a4c_32ec,
    0x77f2_209b_1920_022e,
    0xe337_4bee_9493_8ae2,
    0xb62b_21f4_1f02_2094,
    0xcd08_114b_604f_bff9,
];

const P384_B3_MONT: [u64; 6] = [
    0x1834_9952_d7c3_8966,
    0xe57d_098b_6ee4_98c4,
    0x67d6_61d1_4b60_068e,
    0xa9a5_e3cb_bdba_a0a7,
    0x2281_65dc_5d06_61be,
    0x6718_33e2_20ef_3fed,
];

const P384_P_MINUS_2: [u64; 6] = [
    0x0000_0000_ffff_fffd,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

const P384_P_PLUS_1_DIV_4: [u64; 6] = [
    0x0000_0000_4000_0000,
    0xbfff_ffff_c000_0000,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x3fff_ffff_ffff_ffff,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Fp384(pub(super) [u64; 6]);

impl Fp384 {
    pub(super) const ZERO: Self = Self([0, 0, 0, 0, 0, 0]);
    pub(super) const ONE: Self = Self(P384_R);
    pub(super) const B: Self = Self(P384_B_MONT);
    pub(super) const B3: Self = Self(P384_B3_MONT);

    #[inline(always)]
    pub(super) fn is_zero(self) -> bool {
        ct_eq_u64(
            self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4] | self.0[5],
            0,
        ) != 0
    }

    #[inline(always)]
    pub(super) const fn sub_if_ge_p(r: [u64; 6], carry: u64) -> Self {
        let (d0, b0) = sbb(r[0], P384_P[0], 0);
        let (d1, b1) = sbb(r[1], P384_P[1], b0);
        let (d2, b2) = sbb(r[2], P384_P[2], b1);
        let (d3, b3) = sbb(r[3], P384_P[3], b2);
        let (d4, b4) = sbb(r[4], P384_P[4], b3);
        let (d5, b5) = sbb(r[5], P384_P[5], b4);
        let (_, underflow) = sbb(carry, 0, b5);
        let mask = 0u64.wrapping_sub(underflow);
        Self([
            (r[0] & mask) | (d0 & !mask),
            (r[1] & mask) | (d1 & !mask),
            (r[2] & mask) | (d2 & !mask),
            (r[3] & mask) | (d3 & !mask),
            (r[4] & mask) | (d4 & !mask),
            (r[5] & mask) | (d5 & !mask),
        ])
    }

    #[inline]
    pub(super) const fn add(self, rhs: Self) -> Self {
        let (r0, c0) = adc(self.0[0], rhs.0[0], 0);
        let (r1, c1) = adc(self.0[1], rhs.0[1], c0);
        let (r2, c2) = adc(self.0[2], rhs.0[2], c1);
        let (r3, c3) = adc(self.0[3], rhs.0[3], c2);
        let (r4, c4) = adc(self.0[4], rhs.0[4], c3);
        let (r5, c5) = adc(self.0[5], rhs.0[5], c4);
        Self::sub_if_ge_p([r0, r1, r2, r3, r4, r5], c5)
    }

    #[inline]
    pub(super) const fn double(self) -> Self {
        let r0 = self.0[0] << 1;
        let r1 = (self.0[1] << 1) | (self.0[0] >> 63);
        let r2 = (self.0[2] << 1) | (self.0[1] >> 63);
        let r3 = (self.0[3] << 1) | (self.0[2] >> 63);
        let r4 = (self.0[4] << 1) | (self.0[3] >> 63);
        let r5 = (self.0[5] << 1) | (self.0[4] >> 63);
        let c = self.0[5] >> 63;
        Self::sub_if_ge_p([r0, r1, r2, r3, r4, r5], c)
    }

    #[inline]
    pub(super) fn sub(self, rhs: Self) -> Self {
        let (d0, b0) = sbb(self.0[0], rhs.0[0], 0);
        let (d1, b1) = sbb(self.0[1], rhs.0[1], b0);
        let (d2, b2) = sbb(self.0[2], rhs.0[2], b1);
        let (d3, b3) = sbb(self.0[3], rhs.0[3], b2);
        let (d4, b4) = sbb(self.0[4], rhs.0[4], b3);
        let (d5, b5) = sbb(self.0[5], rhs.0[5], b4);
        let mask = 0u64.wrapping_sub(b5);
        let (r0, c0) = adc(d0, P384_P[0] & mask, 0);
        let (r1, c1) = adc(d1, P384_P[1] & mask, c0);
        let (r2, c2) = adc(d2, P384_P[2] & mask, c1);
        let (r3, c3) = adc(d3, P384_P[3] & mask, c2);
        let (r4, c4) = adc(d4, P384_P[4] & mask, c3);
        let (r5, _) = adc(d5, P384_P[5] & mask, c4);
        Self([r0, r1, r2, r3, r4, r5])
    }

    #[inline]
    pub(super) fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }

    #[inline]
    pub(super) fn mont_reduce(mut t: [u64; 12]) -> Self {
        let mut carry2: u64 = 0;
        for i in 0..6 {
            let k = t[i].wrapping_mul(P384_INV);
            let (_, mut c) = mac(t[i], k, P384_P[0], 0);
            for j in 1..6 {
                let (sum, nc) = mac(t[i + j], k, P384_P[j], c);
                t[i + j] = sum;
                c = nc;
            }
            let (sum, nc) = adc(t[i + 6], c, carry2);
            t[i + 6] = sum;
            carry2 = nc;
        }
        Self::sub_if_ge_p([t[6], t[7], t[8], t[9], t[10], t[11]], carry2)
    }

    #[inline]
    pub(super) fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let mut r = [0u64; 12];
        for i in 0..6 {
            let mut c = 0u64;
            for j in 0..6 {
                let (sum, nc) = mac(r[i + j], a[i], b[j], c);
                r[i + j] = sum;
                c = nc;
            }
            r[i + 6] = c;
        }
        Self::mont_reduce(r)
    }

    #[inline]
    pub(super) fn sqr(self) -> Self {
        self.mul(self)
    }

    pub(super) fn pow(self, exp: &[u64; 6]) -> Self {
        let mut acc = Self::ONE;
        for limb_idx in (0..6).rev() {
            let w = exp[limb_idx];
            for bit in (0..64).rev() {
                acc = acc.sqr();
                let mask = 0u64.wrapping_sub((w >> bit) & 1);
                let prod = acc.mul(self);
                acc = ct_select_fp384(mask, prod, acc);
            }
        }
        acc
    }

    pub(super) fn inv(self) -> Self {
        self.pow(&P384_P_MINUS_2)
    }

    pub(super) fn sqrt(self) -> Option<Self> {
        let y = self.pow(&P384_P_PLUS_1_DIV_4);
        if y.sqr() == self {
            Some(y)
        } else {
            None
        }
    }

    #[inline]
    pub(super) fn from_canonical_limbs(limbs: [u64; 6]) -> Self {
        Self(limbs).mul(Self(P384_R2))
    }

    #[inline]
    pub(super) fn to_canonical_limbs(self) -> [u64; 6] {
        Self::mont_reduce([
            self.0[0], self.0[1], self.0[2], self.0[3], self.0[4], self.0[5], 0, 0, 0, 0, 0, 0,
        ])
        .0
    }

    #[inline]
    pub(super) fn from_bigint(n: &BigInt) -> Self {
        let limbs = bigint_to_u64x6_mod(n, &p384_params().p, &P384_P);
        Self::from_canonical_limbs(limbs)
    }

    #[inline]
    pub(super) fn from_value(v: &Value) -> Result<Self, String> {
        match v {
            Value::BigInt(bi) => Ok(Self::from_bigint(bi)),
            Value::Int(n) if *n >= 0 => {
                let lo = *n as u64;
                let hi = (*n >> 64) as u64;
                Ok(Self::from_canonical_limbs([lo, hi, 0, 0, 0, 0]))
            }
            other => Ok(Self::from_bigint(&value_to_bigint(other)?)),
        }
    }

    #[inline]
    pub(super) fn to_bigint(self) -> BigInt {
        u64x6_to_bigint(self.to_canonical_limbs())
    }
}

#[inline(always)]
fn ct_select_fp384(mask: u64, a: Fp384, b: Fp384) -> Fp384 {
    Fp384([
        ct_select_u64(mask, a.0[0], b.0[0]),
        ct_select_u64(mask, a.0[1], b.0[1]),
        ct_select_u64(mask, a.0[2], b.0[2]),
        ct_select_u64(mask, a.0[3], b.0[3]),
        ct_select_u64(mask, a.0[4], b.0[4]),
        ct_select_u64(mask, a.0[5], b.0[5]),
    ])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct P384Proj {
    pub(super) x: Fp384,
    pub(super) y: Fp384,
    pub(super) z: Fp384,
}

#[inline(always)]
fn ct_select_p384_proj(mask: u64, a: P384Proj, b: P384Proj) -> P384Proj {
    P384Proj {
        x: ct_select_fp384(mask, a.x, b.x),
        y: ct_select_fp384(mask, a.y, b.y),
        z: ct_select_fp384(mask, a.z, b.z),
    }
}

impl P384Proj {
    pub(super) const INF: Self = Self {
        x: Fp384::ZERO,
        y: Fp384::ONE,
        z: Fp384::ZERO,
    };

    #[inline]
    pub(super) fn from_affine(x: Fp384, y: Fp384) -> Self {
        Self {
            x,
            y,
            z: Fp384::ONE,
        }
    }

    pub(super) fn to_affine(self) -> Option<(Fp384, Fp384)> {
        if self.z.is_zero() {
            return None;
        }
        let zinv = self.z.inv();
        Some((self.x.mul(zinv), self.y.mul(zinv)))
    }

    /// Complete branchless projective point addition on NIST P-384 (`a = -3`, `b = P384_B`).
    /// Renes–Costello–Batina 2015, Algorithm 7 in homogeneous `(X, Y, Z)`.
    #[inline]
    pub(super) fn add(self, rhs: Self) -> Self {
        let t0 = self.x.mul(rhs.x);
        let t1 = self.y.mul(rhs.y);
        let t2 = self.z.mul(rhs.z);
        let a = self.x.add(self.y).mul(rhs.x.add(rhs.y)).sub(t0.add(t1));
        let b = self.y.add(self.z).mul(rhs.y.add(rhs.z)).sub(t1.add(t2));
        let c = self.x.add(self.z).mul(rhs.x.add(rhs.z)).sub(t0.add(t2));

        let b3_t2 = Fp384::B3.mul(t2);
        let c3 = c.double().add(c);
        let d = b3_t2.sub(c3);
        let n = t1.add(d);
        let m = t1.sub(d);

        let u3 = t0.double().add(t0);
        let w3 = t2.double().add(t2);
        let l = u3.sub(w3);
        let w9 = w3.double().add(w3);
        let k = Fp384::B3.mul(c).sub(u3).sub(w9);

        let x3 = a.mul(m).sub(b.mul(k));
        let y3 = l.mul(k).add(n.mul(m));
        let z3 = b.mul(n).add(a.mul(l));
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Complete branchless projective point doubling on NIST P-384 (`a = -3`, `b = P384_B`).
    #[inline]
    pub(super) fn double(self) -> Self {
        let t0 = self.x.sqr();
        let t1 = self.y.sqr();
        let t2 = self.z.sqr();
        let a = self.x.mul(self.y).double();
        let b = self.y.mul(self.z).double();
        let c = self.x.mul(self.z).double();

        let b3_t2 = Fp384::B3.mul(t2);
        let c3 = c.double().add(c);
        let d = b3_t2.sub(c3);
        let n = t1.add(d);
        let m = t1.sub(d);

        let u3 = t0.double().add(t0);
        let w3 = t2.double().add(t2);
        let l = u3.sub(w3);
        let w9 = w3.double().add(w3);
        let k = Fp384::B3.mul(c).sub(u3).sub(w9);

        let x3 = a.mul(m).sub(b.mul(k));
        let y3 = l.mul(k).add(n.mul(m));
        let z3 = b.mul(t1).double().double();
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Constant-time signed 4-bit windowed scalar multiplication on P-384.
    pub(super) fn mul_scalar(self, k: &[u64; 6]) -> Self {
        let mut table = [Self::INF; 8];
        table[0] = self;
        table[1] = self.double();
        table[2] = table[1].add(self);
        table[3] = table[1].double();
        table[4] = table[3].add(self);
        table[5] = table[2].double();
        table[6] = table[5].add(self);
        table[7] = table[3].double();

        let (digits, carry) = recode_signed_radix16_6(k);
        let mut acc = ct_select_p384_proj(ct_eq_u64(carry as u64, 1), self, Self::INF);
        for win in (0..96).rev() {
            acc = acc.double().double().double().double();
            let d = digits[win];
            let neg_mask = ((d >> 7) as i64) as u64;
            let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
            let mut selected = Self::INF;
            for (idx, &entry) in table.iter().enumerate() {
                let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
                selected = ct_select_p384_proj(mask, entry, selected);
            }
            let neg_y = selected.y.neg();
            selected.y = ct_select_fp384(neg_mask, neg_y, selected.y);
            acc = acc.add(selected);
        }
        acc
    }
}

