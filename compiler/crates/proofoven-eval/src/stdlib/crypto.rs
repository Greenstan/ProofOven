use crate::eval::EvalSession;
use crate::stdlib::math::{
    crt_big, is_prime_big, lagrange_interp_at, mod_inv_big, mod_norm, mod_pow_big, poly_eval_mod,
};
use crate::stdlib::text_bytes::hex_encode;
use crate::stdlib::{
    bigint_to_be_bytes_fixed, bigint_to_le_bytes_fixed, bigint_to_value, default_field_prime,
    make_builtin_fn, make_domain, make_namespace, parse_raw_bigint, value_to_bigint,
    value_to_bytes_compact,
};
use crate::value::Value;
use aes::cipher::{generic_array::GenericArray, BlockDecrypt, BlockEncrypt, KeyInit};
use aes::{Aes128, Aes256};
use ark_bls12_381::{Bls12_381, Fq12, Fr as BlsFr, G1Affine, G1Projective, G2Affine, G2Projective};
use ark_ec::hashing::curve_maps::wb::WBMap;
use ark_ec::hashing::map_to_curve_hasher::MapToCurveBasedHasher;
use ark_ec::hashing::HashToCurve;
use ark_ec::pairing::{Pairing, PairingOutput};
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup};
use ark_ff::field_hashers::DefaultFieldHasher;
use ark_ff::{Field as ArkField, PrimeField as ArkPrimeField};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::RngCore;
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::OnceLock;

// ---------------------------------------------------------------------------
// Curve Parameters (Genuine NIST P-256 & Ed25519 / Ristretto255 prime subgroup)
// ---------------------------------------------------------------------------

struct P256Params {
    p: BigInt,
    n: BigInt,
    gx: BigInt,
    gy: BigInt,
}

fn p256_params() -> &'static P256Params {
    static PARAMS: OnceLock<P256Params> = OnceLock::new();
    PARAMS.get_or_init(|| P256Params {
        p: parse_raw_bigint("0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff")
            .unwrap(),
        n: parse_raw_bigint("0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551")
            .unwrap(),
        gx: parse_raw_bigint("0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296")
            .unwrap(),
        gy: parse_raw_bigint("0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5")
            .unwrap(),
    })
}

pub fn p256_order() -> BigInt {
    p256_params().n.clone()
}

struct P384Params {
    p: BigInt,
    n: BigInt,
    gx: BigInt,
    gy: BigInt,
}

fn p384_params() -> &'static P384Params {
    static PARAMS: OnceLock<P384Params> = OnceLock::new();
    PARAMS.get_or_init(|| P384Params {
        p: parse_raw_bigint("0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff")
            .unwrap(),
        n: parse_raw_bigint("0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973")
            .unwrap(),
        gx: parse_raw_bigint("0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7")
            .unwrap(),
        gy: parse_raw_bigint("0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f")
            .unwrap(),
    })
}

pub fn p384_order() -> BigInt {
    p384_params().n.clone()
}

pub fn p384_prime() -> BigInt {
    p384_params().p.clone()
}

struct Ed25519Params {
    p: BigInt,
    l: BigInt,
    bx: BigInt,
    by: BigInt,
}

fn ed25519_params() -> &'static Ed25519Params {
    static PARAMS: OnceLock<Ed25519Params> = OnceLock::new();
    PARAMS.get_or_init(|| {
        let p = parse_raw_bigint("0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed")
            .unwrap();
        let l = parse_raw_bigint("0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed")
            .unwrap();
        let bx =
            parse_raw_bigint("15112221349535400772501151409588531511454012693041857206046113283949847762202")
                .unwrap();
        let by =
            parse_raw_bigint("46316835694926478169428394003475163141307993866256225615783033603165251855960")
                .unwrap();
        Ed25519Params { p, l, bx, by }
    })
}

pub fn ristretto_order() -> BigInt {
    ed25519_params().l.clone()
}

pub fn bls_order() -> BigInt {
    static ORDER: OnceLock<BigInt> = OnceLock::new();
    ORDER
        .get_or_init(|| {
            parse_raw_bigint("0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001")
                .unwrap()
        })
        .clone()
}

// ---------------------------------------------------------------------------
// Zero-Alloc Safe Stack-Limb Helpers
// ---------------------------------------------------------------------------

#[inline(always)]
const fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let sum = (a as u128) + (b as u128) + (carry as u128);
    (sum as u64, (sum >> 64) as u64)
}

#[inline(always)]
const fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let diff = (a as u128).wrapping_sub((b as u128) + (borrow as u128));
    (diff as u64, (diff >> 127) as u64)
}

#[inline(always)]
const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    let res = (a as u128) + (b as u128) * (c as u128) + (carry as u128);
    (res as u64, (res >> 64) as u64)
}

// ---------------------------------------------------------------------------
// Branchless Constant-Time Primitives (Zero `if`, `#![forbid(unsafe_code)]`)
// ---------------------------------------------------------------------------

/// Constant-time equality on `u64`: returns `u64::MAX` if `a == b`, else `0`.
#[inline(always)]
fn ct_eq_u64(a: u64, b: u64) -> u64 {
    let x = a ^ b;
    let neq = (x | x.wrapping_neg()) >> 63;
    neq.wrapping_sub(1)
}

/// Constant-time select on `u64`: returns `a` when `mask == u64::MAX`, `b` when `mask == 0`.
#[inline(always)]
fn ct_select_u64(mask: u64, a: u64, b: u64) -> u64 {
    (a & mask) | (b & !mask)
}

/// Constant-time select on `u8`: returns `a` when `mask == 0xFF`, `b` when `mask == 0x00`.
#[inline(always)]
fn ct_select_u8(mask: u8, a: u8, b: u8) -> u8 {
    (a & mask) | (b & !mask)
}

/// Constant-time byte-slice equality: returns `0xFF` iff `a.len() == b.len()` and all bytes match,
/// otherwise `0x00`. Does not short-circuit on differing bytes.
#[inline]
fn ct_eq_bytes(a: &[u8], b: &[u8]) -> u8 {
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
fn u64x4_lt_ct(a: &[u64; 4], b: &[u64; 4]) -> bool {
    let (_, b0) = sbb(a[0], b[0], 0);
    let (_, b1) = sbb(a[1], b[1], b0);
    let (_, b2) = sbb(a[2], b[2], b1);
    let (_, b3) = sbb(a[3], b[3], b2);
    b3 != 0
}

/// Convert `n` modulo `m` to little-endian `[u64; 4]` with zero heap allocation
/// on the common path `0 <= n < m`.
#[inline]
fn bigint_to_u64x4_mod(n: &BigInt, m_big: &BigInt, m_limbs: &[u64; 4]) -> [u64; 4] {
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
fn u64x4_to_bigint(limbs: [u64; 4]) -> BigInt {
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
fn value_bytes_cow(v: &Value) -> Result<Cow<'_, [u8]>, String> {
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
fn recode_signed_radix16(k: &[u64; 4]) -> ([i8; 64], u8) {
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
fn bigint_to_u64x6_mod(n: &BigInt, m_big: &BigInt, m_limbs: &[u64; 6]) -> [u64; 6] {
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
fn u64x6_to_bigint(limbs: [u64; 6]) -> BigInt {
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
fn recode_signed_radix16_6(k: &[u64; 6]) -> ([i8; 96], u8) {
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

const P384_N: [u64; 6] = [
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
struct Fp384([u64; 6]);

impl Fp384 {
    const ZERO: Self = Self([0, 0, 0, 0, 0, 0]);
    const ONE: Self = Self(P384_R);
    const B: Self = Self(P384_B_MONT);
    const B3: Self = Self(P384_B3_MONT);

    #[inline(always)]
    fn is_zero(self) -> bool {
        ct_eq_u64(
            self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4] | self.0[5],
            0,
        ) != 0
    }

    #[inline(always)]
    const fn sub_if_ge_p(r: [u64; 6], carry: u64) -> Self {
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
    const fn add(self, rhs: Self) -> Self {
        let (r0, c0) = adc(self.0[0], rhs.0[0], 0);
        let (r1, c1) = adc(self.0[1], rhs.0[1], c0);
        let (r2, c2) = adc(self.0[2], rhs.0[2], c1);
        let (r3, c3) = adc(self.0[3], rhs.0[3], c2);
        let (r4, c4) = adc(self.0[4], rhs.0[4], c3);
        let (r5, c5) = adc(self.0[5], rhs.0[5], c4);
        Self::sub_if_ge_p([r0, r1, r2, r3, r4, r5], c5)
    }

    #[inline]
    const fn double(self) -> Self {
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
    fn sub(self, rhs: Self) -> Self {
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
    fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }

    #[inline]
    fn mont_reduce(mut t: [u64; 12]) -> Self {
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
    fn mul(self, rhs: Self) -> Self {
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
    fn sqr(self) -> Self {
        self.mul(self)
    }

    fn pow(self, exp: &[u64; 6]) -> Self {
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

    fn inv(self) -> Self {
        self.pow(&P384_P_MINUS_2)
    }

    fn sqrt(self) -> Option<Self> {
        let y = self.pow(&P384_P_PLUS_1_DIV_4);
        if y.sqr() == self {
            Some(y)
        } else {
            None
        }
    }

    #[inline]
    fn from_canonical_limbs(limbs: [u64; 6]) -> Self {
        Self(limbs).mul(Self(P384_R2))
    }

    #[inline]
    fn to_canonical_limbs(self) -> [u64; 6] {
        Self::mont_reduce([
            self.0[0], self.0[1], self.0[2], self.0[3], self.0[4], self.0[5], 0, 0, 0, 0, 0, 0,
        ])
        .0
    }

    #[inline]
    fn from_bigint(n: &BigInt) -> Self {
        let limbs = bigint_to_u64x6_mod(n, &p384_params().p, &P384_P);
        Self::from_canonical_limbs(limbs)
    }

    #[inline]
    fn from_value(v: &Value) -> Result<Self, String> {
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
    fn to_bigint(self) -> BigInt {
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
struct P384Proj {
    x: Fp384,
    y: Fp384,
    z: Fp384,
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
    const INF: Self = Self {
        x: Fp384::ZERO,
        y: Fp384::ONE,
        z: Fp384::ZERO,
    };

    #[inline]
    fn from_affine(x: Fp384, y: Fp384) -> Self {
        Self {
            x,
            y,
            z: Fp384::ONE,
        }
    }

    fn to_affine(self) -> Option<(Fp384, Fp384)> {
        if self.z.is_zero() {
            return None;
        }
        let zinv = self.z.inv();
        Some((self.x.mul(zinv), self.y.mul(zinv)))
    }

    /// Complete branchless projective point addition on NIST P-384 (`a = -3`, `b = P384_B`).
    /// Renes–Costello–Batina 2015, Algorithm 7 in homogeneous `(X, Y, Z)`.
    #[inline]
    fn add(self, rhs: Self) -> Self {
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
    fn double(self) -> Self {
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
    fn mul_scalar(self, k: &[u64; 6]) -> Self {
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

// ---------------------------------------------------------------------------
// Fast Stack-Limb P-256 Field (`Fp256` in Montgomery form, R = 2^256 mod p)
// p = 2^256 - 2^224 + 2^192 + 2^96 - 1
// Note: -p^{-1} mod 2^64 == 1, so Montgomery reduction needs no m-multiply!
// ---------------------------------------------------------------------------

const P256_P: [u64; 4] = [
    0xffffffffffffffff,
    0x00000000ffffffff,
    0x0000000000000000,
    0xffffffff00000001,
];

const P256_N: [u64; 4] = [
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
struct Fp256([u64; 4]);

impl Fp256 {
    const ZERO: Self = Self([0, 0, 0, 0]);
    const ONE: Self = Self(P256_R);
    const B: Self = Self(P256_B_MONT);
    const B3: Self = Self::B.double().add(Self::B);
    const GX: Self = Self(P256_GX_MONT);
    const GY: Self = Self(P256_GY_MONT);

    #[inline(always)]
    fn is_zero(self) -> bool {
        ct_eq_u64(self.0[0] | self.0[1] | self.0[2] | self.0[3], 0) != 0
    }

    #[inline(always)]
    const fn sub_if_ge_p(r: [u64; 4], carry: u64) -> Self {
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
    const fn add(self, rhs: Self) -> Self {
        let (r0, c0) = adc(self.0[0], rhs.0[0], 0);
        let (r1, c1) = adc(self.0[1], rhs.0[1], c0);
        let (r2, c2) = adc(self.0[2], rhs.0[2], c1);
        let (r3, c3) = adc(self.0[3], rhs.0[3], c2);
        Self::sub_if_ge_p([r0, r1, r2, r3], c3)
    }

    #[inline]
    const fn double(self) -> Self {
        let r0 = self.0[0] << 1;
        let r1 = (self.0[1] << 1) | (self.0[0] >> 63);
        let r2 = (self.0[2] << 1) | (self.0[1] >> 63);
        let r3 = (self.0[3] << 1) | (self.0[2] >> 63);
        let c = self.0[3] >> 63;
        Self::sub_if_ge_p([r0, r1, r2, r3], c)
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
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
    fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Montgomery reduction of a 512-bit integer `t < p * R`.
    /// Exploits `p' = -p^{-1} mod 2^64 = 1`, `P[0] = 2^64 - 1`, and `P[2] = 0`.
    #[inline]
    fn mont_reduce(t: [u64; 8]) -> Self {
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
    fn mul(self, rhs: Self) -> Self {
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
    fn sqr(self) -> Self {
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
    fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sqr();
        }
        self
    }

    /// Multiplicative inverse via Fermat's Little Theorem: a^(p-2) mod p.
    /// Addition chain for p - 2 = 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffd
    /// (255 squarings + 13 multiplications, zero heap allocations).
    fn inv(self) -> Self {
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
    fn from_canonical_limbs(limbs: [u64; 4]) -> Self {
        Self(limbs).mul(Self(P256_R2))
    }

    #[inline]
    fn to_canonical_limbs(self) -> [u64; 4] {
        Self::mont_reduce([self.0[0], self.0[1], self.0[2], self.0[3], 0, 0, 0, 0]).0
    }

    #[inline]
    fn from_bigint(n: &BigInt) -> Self {
        let limbs = bigint_to_u64x4_mod(n, &p256_params().p, &P256_P);
        Self::from_canonical_limbs(limbs)
    }

    #[inline]
    fn from_value(v: &Value) -> Result<Self, String> {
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
    fn to_bigint(self) -> BigInt {
        u64x4_to_bigint(self.to_canonical_limbs())
    }
}

// ---------------------------------------------------------------------------
// Constant-Time Complete P-256 Homogeneous Projective Arithmetic (a = -3)
// Renes–Costello–Batina 2015 (ePrint 2015/1060), Algorithm 7 + CT 16-entry scan
// ---------------------------------------------------------------------------

#[inline(always)]
fn ct_select_fp256(mask: u64, a: Fp256, b: Fp256) -> Fp256 {
    Fp256([
        ct_select_u64(mask, a.0[0], b.0[0]),
        ct_select_u64(mask, a.0[1], b.0[1]),
        ct_select_u64(mask, a.0[2], b.0[2]),
        ct_select_u64(mask, a.0[3], b.0[3]),
    ])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct P256Proj {
    x: Fp256,
    y: Fp256,
    z: Fp256,
}

#[inline(always)]
fn ct_select_p256_proj(mask: u64, a: P256Proj, b: P256Proj) -> P256Proj {
    P256Proj {
        x: ct_select_fp256(mask, a.x, b.x),
        y: ct_select_fp256(mask, a.y, b.y),
        z: ct_select_fp256(mask, a.z, b.z),
    }
}

impl P256Proj {
    const INF: Self = Self {
        x: Fp256::ZERO,
        y: Fp256::ONE,
        z: Fp256::ZERO,
    };

    #[inline]
    fn from_affine(x: Fp256, y: Fp256) -> Self {
        Self {
            x,
            y,
            z: Fp256::ONE,
        }
    }

    fn to_affine(self) -> Option<(Fp256, Fp256)> {
        if self.z.is_zero() {
            return None;
        }
        let zinv = self.z.inv();
        Some((self.x.mul(zinv), self.y.mul(zinv)))
    }

    /// Complete branchless projective point addition on P-256 (`a = -3`, `b = P256_B`).
    /// Implements Renes–Costello–Batina 2015, Algorithm 7 in homogeneous `(X, Y, Z)`:
    /// handles `P + Q`, `P + P`, `P + (-P) = O`, `O + P = P`, `P + O = P`, `O + O = O`
    /// identically with zero secret branches.
    #[inline]
    fn add(self, rhs: Self) -> Self {
        let t0 = self.x.mul(rhs.x);
        let t1 = self.y.mul(rhs.y);
        let t2 = self.z.mul(rhs.z);
        let a = self.x.add(self.y).mul(rhs.x.add(rhs.y)).sub(t0.add(t1));
        let b = self.y.add(self.z).mul(rhs.y.add(rhs.z)).sub(t1.add(t2));
        let c = self.x.add(self.z).mul(rhs.x.add(rhs.z)).sub(t0.add(t2));

        let b3_t2 = Fp256::B3.mul(t2);
        let c3 = c.double().add(c);
        let d = b3_t2.sub(c3);
        let n = t1.add(d);
        let m = t1.sub(d);

        let u3 = t0.double().add(t0);
        let w3 = t2.double().add(t2);
        let l = u3.sub(w3);
        let w9 = w3.double().add(w3);
        let k = Fp256::B3.mul(c).sub(u3).sub(w9);

        let x3 = a.mul(m).sub(b.mul(k));
        let y3 = l.mul(k).add(n.mul(m));
        let z3 = b.mul(n).add(a.mul(l));
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Complete branchless projective point doubling on P-256 (`a = -3`, `b = P256_B`).
    /// Exception-free for all points including the point at infinity `(0, Y, 0)`.
    #[inline]
    fn double(self) -> Self {
        let t0 = self.x.sqr();
        let t1 = self.y.sqr();
        let t2 = self.z.sqr();
        let a = self.x.mul(self.y).double();
        let b = self.y.mul(self.z).double();
        let c = self.x.mul(self.z).double();

        let b3_t2 = Fp256::B3.mul(t2);
        let c3 = c.double().add(c);
        let d = b3_t2.sub(c3);
        let n = t1.add(d);
        let m = t1.sub(d);

        let u3 = t0.double().add(t0);
        let w3 = t2.double().add(t2);
        let l = u3.sub(w3);
        let w9 = w3.double().add(w3);
        let k = Fp256::B3.mul(c).sub(u3).sub(w9);

        let x3 = a.mul(m).sub(b.mul(k));
        let y3 = l.mul(k).add(n.mul(m));
        let z3 = b.mul(t1).double().double();
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Constant-time signed 4-bit windowed scalar multiplication with 8-entry linear table scan.
    /// Zero secret branches and zero secret-dependent memory indexing.
    fn mul_scalar(self, k: &[u64; 4]) -> Self {
        let mut table = [Self::INF; 8];
        table[0] = self;
        table[1] = self.double();
        table[2] = table[1].add(self);
        table[3] = table[1].double();
        table[4] = table[3].add(self);
        table[5] = table[2].double();
        table[6] = table[5].add(self);
        table[7] = table[3].double();

        let (digits, carry) = recode_signed_radix16(k);
        let mut acc = ct_select_p256_proj(ct_eq_u64(carry as u64, 1), self, Self::INF);
        for win in (0..64).rev() {
            acc = acc.double().double().double().double();
            let d = digits[win];
            let neg_mask = ((d >> 7) as i64) as u64;
            let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
            let mut selected = Self::INF;
            for (idx, &entry) in table.iter().enumerate() {
                let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
                selected = ct_select_p256_proj(mask, entry, selected);
            }
            let neg_y = selected.y.neg();
            selected.y = ct_select_fp256(neg_mask, neg_y, selected.y);
            acc = acc.add(selected);
        }
        acc
    }
}

struct P256BaseTable {
    rows: Vec<[P256Proj; 8]>,
    top: P256Proj,
}

/// Precomputed signed radix-16 fixed-base table for P-256 generator G:
/// `rows[i][j-1] = (j * 16^i) * G` (normalized with `Z = 1`) for `i in 0..64`, `j in 1..=8`,
/// plus `top = 16^64 * G`. Built once via Montgomery batch inversion (1 field inverse total).
fn p256_base_table() -> &'static P256BaseTable {
    static TABLE: OnceLock<P256BaseTable> = OnceLock::new();
    TABLE.get_or_init(|| {
        const TOTAL: usize = 64 * 8 + 1;
        let mut projs = Vec::with_capacity(TOTAL);
        let mut base = P256Proj::from_affine(Fp256::GX, Fp256::GY);
        for _ in 0..64 {
            let mut cur = base;
            projs.push(cur);
            for _ in 1..8 {
                cur = cur.add(base);
                projs.push(cur);
            }
            base = cur.double(); // 16 * base
        }
        projs.push(base); // 16^64 * G

        // Montgomery batch inversion of all 513 Z coordinates with a single inv().
        let mut prods = Vec::with_capacity(TOTAL);
        let mut acc = Fp256::ONE;
        for p in &projs {
            acc = acc.mul(p.z);
            prods.push(acc);
        }
        let mut inv = acc.inv();
        let mut rows = vec![[P256Proj::INF; 8]; 64];
        let mut top = P256Proj::INF;
        for idx in (0..TOTAL).rev() {
            let zinv = if idx == 0 {
                inv
            } else {
                let zi = inv.mul(prods[idx - 1]);
                inv = inv.mul(projs[idx].z);
                zi
            };
            let p = projs[idx];
            let norm = P256Proj::from_affine(p.x.mul(zinv), p.y.mul(zinv));
            if idx == TOTAL - 1 {
                top = norm;
            } else {
                rows[idx / 8][idx % 8] = norm;
            }
        }
        P256BaseTable { rows, top }
    })
}

/// Constant-time zero-doubling scalar multiplication `k * G` using 8-entry signed linear table scans.
fn p256_mul_base(k: &[u64; 4]) -> P256Proj {
    let tbl = p256_base_table();
    let (digits, carry) = recode_signed_radix16(k);
    let mut acc = ct_select_p256_proj(ct_eq_u64(carry as u64, 1), tbl.top, P256Proj::INF);
    for (win, &d) in digits.iter().enumerate() {
        let neg_mask = ((d >> 7) as i64) as u64;
        let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
        let row = &tbl.rows[win];
        let mut selected = P256Proj::INF;
        for (idx, &entry) in row.iter().enumerate() {
            let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
            selected = ct_select_p256_proj(mask, entry, selected);
        }
        let neg_y = selected.y.neg();
        selected.y = ct_select_fp256(neg_mask, neg_y, selected.y);
        acc = acc.add(selected);
    }
    acc
}

// ---------------------------------------------------------------------------
// Fast Stack-Limb Ed25519 / Ristretto255 Field (`Fp25519` over p = 2^255 - 19)
// Radix-2^51 representation: [u64; 5], invariant: every limb <= 2^51.
// ---------------------------------------------------------------------------

const MASK51: u64 = (1u64 << 51) - 1;

const ED25519_P: [u64; 4] = [
    0xffffffffffffffed,
    0xffffffffffffffff,
    0xffffffffffffffff,
    0x7fffffffffffffff,
];

const ED25519_L: [u64; 4] = [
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
struct Fp25519([u64; 5]);

impl PartialEq for Fp25519 {
    fn eq(&self, other: &Self) -> bool {
        self.to_canonical_u64x4() == other.to_canonical_u64x4()
    }
}

impl Eq for Fp25519 {}

impl Fp25519 {
    const ZERO: Self = Self([0, 0, 0, 0, 0]);
    const ONE: Self = Self([1, 0, 0, 0, 0]);
    const D: Self = Self(ED_D_LIMBS);
    const TWO_D: Self = Self(ED_TWO_D_LIMBS);
    const BX: Self = Self(ED_BX_LIMBS);
    const BY: Self = Self(ED_BY_LIMBS);

    #[inline(always)]
    fn reduce_weak(mut h: [u64; 5]) -> Self {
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
    fn add_unreduced(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline(always)]
    fn double_unreduced(self) -> Self {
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
    fn sub_2p(self, rhs: Self) -> Self {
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
    fn sub_4p(self, rhs: Self) -> Self {
        Self([
            self.0[0] + ((1u64 << 53) - 76) - rhs.0[0],
            self.0[1] + ((1u64 << 53) - 4) - rhs.0[1],
            self.0[2] + ((1u64 << 53) - 4) - rhs.0[2],
            self.0[3] + ((1u64 << 53) - 4) - rhs.0[3],
            self.0[4] + ((1u64 << 53) - 4) - rhs.0[4],
        ])
    }

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::reduce_weak([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline]
    fn double(self) -> Self {
        Self::reduce_weak([
            self.0[0] << 1,
            self.0[1] << 1,
            self.0[2] << 1,
            self.0[3] << 1,
            self.0[4] << 1,
        ])
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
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
    fn neg(self) -> Self {
        Self::ZERO.sub(self)
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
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
    fn sqr(self) -> Self {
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
    fn sqr_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sqr();
        }
        self
    }

    /// Multiplicative inverse via Fermat's Little Theorem: a^(2^255 - 21) mod p
    /// (254 squarings + 11 multiplications, zero heap allocations).
    fn inv(self) -> Self {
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
    fn from_u64x4(limbs: [u64; 4]) -> Self {
        let [l0, l1, l2, l3] = limbs;
        let h0 = l0 & MASK51;
        let h1 = ((l0 >> 51) | (l1 << 13)) & MASK51;
        let h2 = ((l1 >> 38) | (l2 << 26)) & MASK51;
        let h3 = ((l2 >> 25) | (l3 << 39)) & MASK51;
        let h4 = (l3 >> 12) & MASK51;
        Self([h0, h1, h2, h3, h4])
    }

    fn to_canonical_u64x4(self) -> [u64; 4] {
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
    fn from_bigint(n: &BigInt) -> Self {
        let limbs = bigint_to_u64x4_mod(n, &ed25519_params().p, &ED25519_P);
        Self::from_u64x4(limbs)
    }

    #[inline]
    fn from_value(v: &Value) -> Result<Self, String> {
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
    fn to_bigint(self) -> BigInt {
        u64x4_to_bigint(self.to_canonical_u64x4())
    }
}

// ---------------------------------------------------------------------------
// Stack-Allocated Ed25519 Extended Coordinates (a = -1, complete law)
// ---------------------------------------------------------------------------

#[inline(always)]
fn ct_select_fp25519(mask: u64, a: Fp25519, b: Fp25519) -> Fp25519 {
    Fp25519([
        ct_select_u64(mask, a.0[0], b.0[0]),
        ct_select_u64(mask, a.0[1], b.0[1]),
        ct_select_u64(mask, a.0[2], b.0[2]),
        ct_select_u64(mask, a.0[3], b.0[3]),
        ct_select_u64(mask, a.0[4], b.0[4]),
    ])
}

#[derive(Clone, Copy, Debug)]
struct EdExt {
    x: Fp25519,
    y: Fp25519,
    z: Fp25519,
    t: Fp25519,
}

#[inline(always)]
fn ct_select_edext(mask: u64, a: EdExt, b: EdExt) -> EdExt {
    EdExt {
        x: ct_select_fp25519(mask, a.x, b.x),
        y: ct_select_fp25519(mask, a.y, b.y),
        z: ct_select_fp25519(mask, a.z, b.z),
        t: ct_select_fp25519(mask, a.t, b.t),
    }
}

#[derive(Clone, Copy, Debug)]
struct EdAffineCached {
    y_minus_x: Fp25519,
    y_plus_x: Fp25519,
    xy2d: Fp25519,
}

#[inline(always)]
fn ct_select_ed_affine_cached(
    mask: u64,
    a: EdAffineCached,
    b: EdAffineCached,
) -> EdAffineCached {
    EdAffineCached {
        y_minus_x: ct_select_fp25519(mask, a.y_minus_x, b.y_minus_x),
        y_plus_x: ct_select_fp25519(mask, a.y_plus_x, b.y_plus_x),
        xy2d: ct_select_fp25519(mask, a.xy2d, b.xy2d),
    }
}

impl EdAffineCached {
    const ID: Self = Self {
        y_minus_x: Fp25519::ONE,
        y_plus_x: Fp25519::ONE,
        xy2d: Fp25519::ZERO,
    };

    #[inline]
    fn from_affine(x: Fp25519, y: Fp25519) -> Self {
        Self {
            y_minus_x: y.sub(x),
            y_plus_x: y.add(x),
            xy2d: x.mul(y).mul(Fp25519::TWO_D),
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct EdCached {
    y_minus_x: Fp25519,
    y_plus_x: Fp25519,
    z2: Fp25519,
    t2d: Fp25519,
}

#[inline(always)]
fn ct_select_ed_cached(mask: u64, a: EdCached, b: EdCached) -> EdCached {
    EdCached {
        y_minus_x: ct_select_fp25519(mask, a.y_minus_x, b.y_minus_x),
        y_plus_x: ct_select_fp25519(mask, a.y_plus_x, b.y_plus_x),
        z2: ct_select_fp25519(mask, a.z2, b.z2),
        t2d: ct_select_fp25519(mask, a.t2d, b.t2d),
    }
}

impl EdCached {
    #[inline]
    fn from_ext(p: EdExt) -> Self {
        Self {
            y_minus_x: p.y.sub(p.x),
            y_plus_x: p.y.add(p.x),
            z2: p.z.double(),
            t2d: p.t.mul(Fp25519::TWO_D),
        }
    }
}

impl EdExt {
    const ID: Self = Self {
        x: Fp25519::ZERO,
        y: Fp25519::ONE,
        z: Fp25519::ONE,
        t: Fp25519::ZERO,
    };

    #[inline]
    fn from_affine(x: Fp25519, y: Fp25519) -> Self {
        Self {
            x,
            y,
            z: Fp25519::ONE,
            t: x.mul(y),
        }
    }

    fn to_affine(self) -> (Fp25519, Fp25519) {
        let zinv = self.z.inv();
        (self.x.mul(zinv), self.y.mul(zinv))
    }

    /// Dedicated twisted-Edwards (a = -1) doubling without computing T (4S + 3M).
    #[inline]
    fn double_no_t(self) -> Self {
        let a = self.x.sqr();
        let b = self.y.sqr();
        let c = self.z.sqr().double_unreduced();
        let g = b.sub_2p(a);
        let f = c.sub_4p(g);
        let h = a.add_unreduced(b);
        let e = self.x.add_unreduced(self.y).sqr().sub_4p(h);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: Fp25519::ZERO,
        }
    }

    /// Dedicated twisted-Edwards (a = -1) doubling producing full extended coords (4S + 4M).
    #[inline]
    fn double(self) -> Self {
        let a = self.x.sqr();
        let b = self.y.sqr();
        let c = self.z.sqr().double_unreduced();
        let g = b.sub_2p(a);
        let f = c.sub_4p(g);
        let h = a.add_unreduced(b);
        let e = self.x.add_unreduced(self.y).sqr().sub_4p(h);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    #[inline]
    fn add_cached(self, rhs: EdCached) -> Self {
        let a = self.y.sub_2p(self.x).mul(rhs.y_minus_x);
        let b = self.y.add_unreduced(self.x).mul(rhs.y_plus_x);
        let c = self.t.mul(rhs.t2d);
        let d = self.z.mul(rhs.z2);
        let e = b.sub_2p(a);
        let f = d.sub_2p(c);
        let g = d.add_unreduced(c);
        let h = b.add_unreduced(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    /// Extended + Cached addition without computing T (7M, used when immediately followed by `double_no_t`).
    #[inline]
    fn add_cached_no_t(self, rhs: EdCached) -> Self {
        let a = self.y.sub_2p(self.x).mul(rhs.y_minus_x);
        let b = self.y.add_unreduced(self.x).mul(rhs.y_plus_x);
        let c = self.t.mul(rhs.t2d);
        let d = self.z.mul(rhs.z2);
        let e = b.sub_2p(a);
        let f = d.sub_2p(c);
        let g = d.add_unreduced(c);
        let h = b.add_unreduced(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: Fp25519::ZERO,
        }
    }

    /// Mixed Extended + Affine cached addition (rhs has Z = 1): only 7M.
    #[inline]
    fn add_affine_cached(self, rhs: EdAffineCached) -> Self {
        let a = self.y.sub_2p(self.x).mul(rhs.y_minus_x);
        let b = self.y.add_unreduced(self.x).mul(rhs.y_plus_x);
        let c = self.t.mul(rhs.xy2d);
        let d = self.z.double_unreduced();
        let e = b.sub_2p(a);
        let f = d.sub_2p(c);
        let g = d.add_unreduced(c);
        let h = b.add_unreduced(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_cached(EdCached::from_ext(rhs))
    }

    #[inline]
    fn neg(self) -> Self {
        Self {
            x: self.x.neg(),
            y: self.y,
            z: self.z,
            t: self.t.neg(),
        }
    }

    /// Constant-time signed 4-bit windowed scalar multiplication with 8-entry linear table scan.
    /// Zero secret branches and zero secret-dependent memory indexing.
    fn mul_scalar(self, k: &[u64; 4]) -> Self {
        let id_cached = EdCached::from_ext(Self::ID);
        let p1 = self;
        let p2 = p1.double();
        let p1_c = EdCached::from_ext(p1);
        let p3 = p2.add_cached(p1_c);
        let p4 = p2.double();
        let p5 = p4.add_cached(p1_c);
        let p6 = p3.double();
        let p7 = p6.add_cached(p1_c);
        let p8 = p4.double();
        let table = [
            p1_c,
            EdCached::from_ext(p2),
            EdCached::from_ext(p3),
            EdCached::from_ext(p4),
            EdCached::from_ext(p5),
            EdCached::from_ext(p6),
            EdCached::from_ext(p7),
            EdCached::from_ext(p8),
        ];

        let (digits, carry) = recode_signed_radix16(k);
        let mut acc = ct_select_edext(ct_eq_u64(carry as u64, 1), self, Self::ID);
        for win in (0..64).rev() {
            acc = acc.double_no_t().double_no_t().double_no_t().double();
            let d = digits[win];
            let neg_mask = ((d >> 7) as i64) as u64;
            let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
            let mut selected = id_cached;
            for (idx, &entry) in table.iter().enumerate() {
                let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
                selected = ct_select_ed_cached(mask, entry, selected);
            }
            let y_minus = ct_select_fp25519(neg_mask, selected.y_plus_x, selected.y_minus_x);
            let y_plus = ct_select_fp25519(neg_mask, selected.y_minus_x, selected.y_plus_x);
            let t2d = ct_select_fp25519(neg_mask, selected.t2d.neg(), selected.t2d);
            let signed_sel = EdCached {
                y_minus_x: y_minus,
                y_plus_x: y_plus,
                z2: selected.z2,
                t2d,
            };
            if win > 0 {
                acc = acc.add_cached_no_t(signed_sel);
            } else {
                acc = acc.add_cached(signed_sel);
            }
        }
        acc
    }
}

struct EdBaseTable {
    rows: Vec<[EdAffineCached; 8]>,
    top: EdAffineCached,
}

/// Precomputed signed radix-16 fixed-base table for Ed25519 basepoint B:
/// `rows[i][j-1] = (j * 16^i) * B` in affine cached form for `i in 0..64`, `j in 1..=8`,
/// plus `top = 16^64 * B`. Built once via Montgomery batch inversion (1 field inverse total).
fn ed_base_table() -> &'static EdBaseTable {
    static TABLE: OnceLock<EdBaseTable> = OnceLock::new();
    TABLE.get_or_init(|| {
        const TOTAL: usize = 64 * 8 + 1;
        let mut exts = Vec::with_capacity(TOTAL);
        let mut base = EdExt::from_affine(Fp25519::BX, Fp25519::BY);
        for _ in 0..64 {
            let base_c = EdCached::from_ext(base);
            let mut cur = base;
            exts.push(cur);
            for _ in 1..8 {
                cur = cur.add_cached(base_c);
                exts.push(cur);
            }
            base = cur.double(); // 16 * base
        }
        exts.push(base); // 16^64 * B

        let mut prods = Vec::with_capacity(TOTAL);
        let mut acc = Fp25519::ONE;
        for p in &exts {
            acc = acc.mul(p.z);
            prods.push(acc);
        }
        let mut inv = acc.inv();
        let mut rows = vec![[EdAffineCached::ID; 8]; 64];
        let mut top = EdAffineCached::ID;
        for idx in (0..TOTAL).rev() {
            let zinv = if idx == 0 {
                inv
            } else {
                let zi = inv.mul(prods[idx - 1]);
                inv = inv.mul(exts[idx].z);
                zi
            };
            let p = exts[idx];
            let norm = EdAffineCached::from_affine(p.x.mul(zinv), p.y.mul(zinv));
            if idx == TOTAL - 1 {
                top = norm;
            } else {
                rows[idx / 8][idx % 8] = norm;
            }
        }
        EdBaseTable { rows, top }
    })
}

/// Constant-time zero-doubling scalar multiplication `k * B` using 8-entry signed linear table scans.
fn ed_mul_base(k: &[u64; 4]) -> EdExt {
    let tbl = ed_base_table();
    let (digits, carry) = recode_signed_radix16(k);
    let mut acc = EdExt::ID;
    for (win, &d) in digits.iter().enumerate() {
        let neg_mask = ((d >> 7) as i64) as u64;
        let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
        let row = &tbl.rows[win];
        let mut selected = EdAffineCached::ID;
        for (idx, &entry) in row.iter().enumerate() {
            let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
            selected = ct_select_ed_affine_cached(mask, entry, selected);
        }
        let signed_sel = EdAffineCached {
            y_minus_x: ct_select_fp25519(neg_mask, selected.y_plus_x, selected.y_minus_x),
            y_plus_x: ct_select_fp25519(neg_mask, selected.y_minus_x, selected.y_plus_x),
            xy2d: ct_select_fp25519(neg_mask, selected.xy2d.neg(), selected.xy2d),
        };
        acc = acc.add_affine_cached(signed_sel);
    }
    let top_sel = ct_select_ed_affine_cached(ct_eq_u64(carry as u64, 1), tbl.top, EdAffineCached::ID);
    acc.add_affine_cached(top_sel)
}

/// Batch-normalize a slice of `EdExt` points to affine `(Fp25519, Fp25519)` with a single
/// Montgomery batch inversion (`1` Fermat inverse total instead of `n`).
fn ed_batch_to_affine(pts: &[EdExt]) -> Vec<(Fp25519, Fp25519)> {
    let n = pts.len();
    if n == 0 {
        return Vec::new();
    }
    let mut prods = Vec::with_capacity(n);
    let mut acc = Fp25519::ONE;
    for p in pts {
        acc = acc.mul(p.z);
        prods.push(acc);
    }
    let mut inv = acc.inv();
    let mut out = vec![(Fp25519::ZERO, Fp25519::ONE); n];
    for i in (0..n).rev() {
        let zinv = if i == 0 {
            inv
        } else {
            let zi = inv.mul(prods[i - 1]);
            inv = inv.mul(pts[i].z);
            zi
        };
        out[i] = (pts[i].x.mul(zinv), pts[i].y.mul(zinv));
    }
    out
}

#[inline]
fn ed_affine_to_be_bytes(x: Fp25519, y: Fp25519) -> [u8; 32] {
    let y_limbs = y.to_canonical_u64x4();
    let x_limbs = x.to_canonical_u64x4();
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&y_limbs[3].to_be_bytes());
    out[8..16].copy_from_slice(&y_limbs[2].to_be_bytes());
    out[16..24].copy_from_slice(&y_limbs[1].to_be_bytes());
    out[24..32].copy_from_slice(&y_limbs[0].to_be_bytes());
    if (x_limbs[0] & 1) == 1 {
        out[0] |= 0x80;
    }
    out
}

/// Internal opaque handle for Ristretto255 extended points shared with `stdlib::frontier`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EdPoint(EdExt);

impl EdPoint {
    pub(crate) const ID: Self = Self(EdExt::ID);

    #[inline]
    pub(crate) fn generator() -> Self {
        Self(EdExt::from_affine(Fp25519::BX, Fp25519::BY))
    }

    pub(crate) fn from_value(v: &Value) -> Result<Self, String> {
        let Value::Map(m) = v else {
            return Err("expected Ristretto255 EC point".to_string());
        };
        if !matches!(m.get("curve"), Some(Value::Str(c)) if c == "Ristretto255") {
            return Err("expected Ristretto255 EC point".to_string());
        }
        let x = Fp25519::from_value(m.get("x").ok_or("missing x")?)?;
        let y = Fp25519::from_value(m.get("y").ok_or("missing y")?)?;
        Ok(Self(EdExt::from_affine(x, y)))
    }

    #[inline]
    pub(crate) fn add(self, rhs: Self) -> Self {
        Self(self.0.add(rhs.0))
    }

    #[inline]
    pub(crate) fn neg(self) -> Self {
        Self(self.0.neg())
    }

    #[inline]
    pub(crate) fn mul_base(s: &BigInt) -> Self {
        let k = bigint_to_u64x4_mod(s, &ed25519_params().l, &ED25519_L);
        Self(ed_mul_base(&k))
    }

    #[inline]
    pub(crate) fn mul_scalar(self, s: &BigInt) -> Self {
        let k = bigint_to_u64x4_mod(s, &ed25519_params().l, &ED25519_L);
        Self(self.0.mul_scalar(&k))
    }

    /// Public-scalar multiplication (ONLY for non-secret scalars such as IPFE functional key vector `y`
    /// or plaintext coordinates in public-key encryption; never use on secret keys).
    pub(crate) fn mul_public_scalar(self, s: &BigInt) -> Self {
        if s.is_zero() {
            return Self::ID;
        }
        if s == &BigInt::one() {
            return self;
        }
        if s == &BigInt::from(-1) {
            return self.neg();
        }
        // Fast path for small public scalars |s| < 2^32 (e.g. IPFE integer vectors)
        if let Some(mag_u64) = s.magnitude().iter_u64_digits().next() {
            if s.magnitude().iter_u64_digits().nth(1).is_none() && mag_u64 <= (1u64 << 32) {
                let mut base = if s.sign() == Sign::Minus {
                    self.0.neg()
                } else {
                    self.0
                };
                let mut acc = EdExt::ID;
                let mut n = mag_u64;
                while n > 0 {
                    if (n & 1) == 1 {
                        acc = acc.add(base);
                    }
                    n >>= 1;
                    if n > 0 {
                        base = base.double();
                    }
                }
                return Self(acc);
            }
        }
        self.mul_scalar(s)
    }

    pub(crate) fn to_value(self) -> Value {
        let (x, y) = self.0.to_affine();
        make_ristretto_point(x.to_bigint(), y.to_bigint())
    }

    pub(crate) fn batch_to_values(pts: &[Self]) -> Vec<Value> {
        let raw: Vec<EdExt> = pts.iter().map(|p| p.0).collect();
        ed_batch_to_affine(&raw)
            .into_iter()
            .map(|(x, y)| make_ristretto_point(x.to_bigint(), y.to_bigint()))
            .collect()
    }

    pub(crate) fn batch_to_be_bytes(pts: &[Self]) -> Vec<[u8; 32]> {
        let raw: Vec<EdExt> = pts.iter().map(|p| p.0).collect();
        ed_batch_to_affine(&raw)
            .into_iter()
            .map(|(x, y)| ed_affine_to_be_bytes(x, y))
            .collect()
    }

    pub(crate) fn batch_to_values_and_be_bytes(pts: &[Self]) -> (Vec<Value>, Vec<[u8; 32]>) {
        let raw: Vec<EdExt> = pts.iter().map(|p| p.0).collect();
        let aff = ed_batch_to_affine(&raw);
        let mut vals = Vec::with_capacity(aff.len());
        let mut bytes = Vec::with_capacity(aff.len());
        for (x, y) in aff {
            bytes.push(ed_affine_to_be_bytes(x, y));
            vals.push(make_ristretto_point(x.to_bigint(), y.to_bigint()));
        }
        (vals, bytes)
    }
}

// ---------------------------------------------------------------------------
// Value constructors & operators for EC Points
// ---------------------------------------------------------------------------

pub fn is_ec_point(v: &Value) -> bool {
    matches!(v, Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ECPoint"))
}

pub fn make_p256_point(x: BigInt, y: BigInt, inf: bool) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("P256".to_string()));
    m.insert("inf".to_string(), Value::Bool(inf));
    m.insert("x".to_string(), bigint_to_value(x));
    m.insert("y".to_string(), bigint_to_value(y));
    Value::Map(m)
}

pub fn make_p384_point(x: BigInt, y: BigInt, inf: bool) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("P384".to_string()));
    m.insert("inf".to_string(), Value::Bool(inf));
    m.insert("x".to_string(), bigint_to_value(x));
    m.insert("y".to_string(), bigint_to_value(y));
    Value::Map(m)
}

pub fn p384_from_bytes(bs: &[u8]) -> Result<Value, String> {
    let p = &p384_params().p;
    if bs.len() == 1 && bs[0] == 0x00 {
        return Ok(make_p384_point(BigInt::zero(), BigInt::zero(), true));
    }
    if bs.len() == 97 && bs[0] == 0x04 {
        let x_big = BigInt::from_bytes_be(Sign::Plus, &bs[1..49]);
        let y_big = BigInt::from_bytes_be(Sign::Plus, &bs[49..97]);
        if &x_big >= p || &y_big >= p {
            return Err("P384.from_bytes: coordinate out of field range".to_string());
        }
        let x = Fp384::from_bigint(&x_big);
        let y = Fp384::from_bigint(&y_big);
        let rhs = x.sqr().mul(x).sub(x.double().add(x)).add(Fp384::B);
        if y.sqr() != rhs {
            return Err("P384.from_bytes: point is not on NIST P-384 curve".to_string());
        }
        return Ok(make_p384_point(x_big, y_big, false));
    }
    if bs.len() == 49 && (bs[0] == 0x02 || bs[0] == 0x03) {
        let x_big = BigInt::from_bytes_be(Sign::Plus, &bs[1..49]);
        if &x_big >= p {
            return Err("P384.from_bytes: x-coordinate out of field range".to_string());
        }
        let x = Fp384::from_bigint(&x_big);
        let rhs = x.sqr().mul(x).sub(x.double().add(x)).add(Fp384::B);
        let Some(mut y) = rhs.sqrt() else {
            return Err("P384.from_bytes: x-coordinate does not lie on NIST P-384".to_string());
        };
        let want_odd = bs[0] == 0x03;
        let is_odd = (y.to_canonical_limbs()[0] & 1) == 1;
        if is_odd != want_odd {
            y = y.neg();
        }
        return Ok(make_p384_point(x_big, y.to_bigint(), false));
    }
    Err(format!(
        "P384.from_bytes: expected 1-byte infinity, 49-byte compressed, or 97-byte uncompressed SEC1 encoding (got {} bytes)",
        bs.len()
    ))
}

pub fn make_ristretto_point(x: BigInt, y: BigInt) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("Ristretto255".to_string()));
    m.insert("inf".to_string(), Value::Bool(false));
    m.insert("x".to_string(), bigint_to_value(x));
    m.insert("y".to_string(), bigint_to_value(y));
    Value::Map(m)
}

// ---------------------------------------------------------------------------
// Concrete BLS12-381 Type-3 Pairing Helpers (`ark-bls12-381`, prime-order subgroups)
// ---------------------------------------------------------------------------

const BLS_POINT_CACHE_CAP: usize = 512;
const BLS_H2G1_CACHE_CAP: usize = 256;
const ED_POINT_CACHE_CAP: usize = 1024;

type BlsG1Prepared = <Bls12_381 as Pairing>::G1Prepared;
type BlsG2Prepared = <Bls12_381 as Pairing>::G2Prepared;

thread_local! {
    static BLS_G1_CACHE: RefCell<HashMap<[u8; 48], G1Affine>> = RefCell::new(HashMap::with_capacity(64));
    static BLS_G2_CACHE: RefCell<HashMap<[u8; 96], G2Affine>> = RefCell::new(HashMap::with_capacity(64));
    static BLS_H2G1_CACHE: RefCell<HashMap<[u8; 32], G1Affine>> = RefCell::new(HashMap::with_capacity(32));
    static ED_VALID_POINT_CACHE: RefCell<HashSet<([u64; 4], [u64; 4])>> = RefCell::new(HashSet::with_capacity(128));
    static ED_DECODE_CACHE: RefCell<HashMap<[u8; 32], EdExt>> = RefCell::new(HashMap::with_capacity(64));
}

fn bls_g1_gen_bytes() -> &'static [u8; 48] {
    static BYTES: OnceLock<[u8; 48]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 48];
        G1Affine::generator()
            .serialize_compressed(&mut arr[..])
            .expect("G1 generator serialize");
        arr
    })
}

fn bls_g1_id_bytes() -> &'static [u8; 48] {
    static BYTES: OnceLock<[u8; 48]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 48];
        G1Affine::identity()
            .serialize_compressed(&mut arr[..])
            .expect("G1 identity serialize");
        arr
    })
}

fn bls_g2_gen_bytes() -> &'static [u8; 96] {
    static BYTES: OnceLock<[u8; 96]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 96];
        G2Affine::generator()
            .serialize_compressed(&mut arr[..])
            .expect("G2 generator serialize");
        arr
    })
}

fn bls_g2_id_bytes() -> &'static [u8; 96] {
    static BYTES: OnceLock<[u8; 96]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 96];
        G2Affine::identity()
            .serialize_compressed(&mut arr[..])
            .expect("G2 identity serialize");
        arr
    })
}

fn bls_g2_gen_prepared() -> &'static BlsG2Prepared {
    static PREP: OnceLock<BlsG2Prepared> = OnceLock::new();
    PREP.get_or_init(|| BlsG2Prepared::from(G2Affine::generator()))
}

#[inline]
fn bls_cache_insert_g1(key: [u8; 48], pt: G1Affine) {
    BLS_G1_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= BLS_POINT_CACHE_CAP {
            map.clear();
        }
        map.insert(key, pt);
    });
}

#[inline]
fn bls_cache_insert_g2(key: [u8; 96], pt: G2Affine) {
    BLS_G2_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= BLS_POINT_CACHE_CAP {
            map.clear();
        }
        map.insert(key, pt);
    });
}

fn bigint_to_bls_fr(s: &BigInt) -> BlsFr {
    if s.sign() != Sign::Minus {
        let mut iter = s.magnitude().iter_u64_digits();
        let d0 = iter.next().unwrap_or(0);
        let d1 = iter.next().unwrap_or(0);
        let d2 = iter.next().unwrap_or(0);
        let d3 = iter.next().unwrap_or(0);
        if iter.next().is_none() {
            if d1 == 0 && d2 == 0 && d3 == 0 {
                return BlsFr::from(d0);
            }
            let mut le = [0u8; 32];
            le[0..8].copy_from_slice(&d0.to_le_bytes());
            le[8..16].copy_from_slice(&d1.to_le_bytes());
            le[16..24].copy_from_slice(&d2.to_le_bytes());
            le[24..32].copy_from_slice(&d3.to_le_bytes());
            return BlsFr::from_le_bytes_mod_order(&le);
        }
    }
    let r = bls_order();
    let reduced = mod_norm(s, &r);
    let le = bigint_to_le_bytes_fixed(&reduced, 32);
    BlsFr::from_le_bytes_mod_order(&le)
}

#[inline]
fn value_to_bls_fr(v: &Value) -> Result<BlsFr, String> {
    match v {
        Value::Int(n) if *n >= 0 => {
            if *n <= u64::MAX as i128 {
                Ok(BlsFr::from(*n as u64))
            } else {
                Ok(BlsFr::from_le_bytes_mod_order(&(*n as u128).to_le_bytes()))
            }
        }
        Value::BigInt(bi) => Ok(bigint_to_bls_fr(bi)),
        other => Ok(bigint_to_bls_fr(&value_to_bigint(other)?)),
    }
}

fn serialize_bls_gt(gt: PairingOutput<Bls12_381>) -> Vec<u8> {
    let mut out = Vec::with_capacity(576);
    gt.0.serialize_compressed(&mut out)
        .expect("Fq12 compressed serialization");
    out
}

pub(crate) fn serialize_bls_gt_bytes(v: &Value) -> Result<Vec<u8>, String> {
    Ok(serialize_bls_gt(value_to_bls_gt(v)?))
}

pub fn make_bls_g1_point(p: G1Projective) -> Value {
    let affine: G1Affine = p.into_affine();
    let is_inf = affine.is_zero();
    let mut arr = [0u8; 48];
    affine
        .serialize_compressed(&mut arr[..])
        .expect("G1Affine compressed serialization");
    bls_cache_insert_g1(arr, affine);
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("BLS12_381_G1".to_string()));
    m.insert("inf".to_string(), Value::Bool(is_inf));
    m.insert("bytes".to_string(), Value::Bytes(arr.to_vec()));
    Value::Map(m)
}

pub fn make_bls_g2_point(q: G2Projective) -> Value {
    let affine: G2Affine = q.into_affine();
    let is_inf = affine.is_zero();
    let mut arr = [0u8; 96];
    affine
        .serialize_compressed(&mut arr[..])
        .expect("G2Affine compressed serialization");
    bls_cache_insert_g2(arr, affine);
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("BLS12_381_G2".to_string()));
    m.insert("inf".to_string(), Value::Bool(is_inf));
    m.insert("bytes".to_string(), Value::Bytes(arr.to_vec()));
    Value::Map(m)
}

pub fn make_bls_gt_point(gt: PairingOutput<Bls12_381>) -> Value {
    let bytes = serialize_bls_gt(gt);
    let is_id = gt.0 == Fq12::ONE;
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("BLS12_381_GT".to_string()));
    m.insert("inf".to_string(), Value::Bool(is_id));
    m.insert("bytes".to_string(), Value::Bytes(bytes));
    Value::Map(m)
}

pub(crate) fn value_to_bls_g1_affine(v: &Value) -> Result<G1Affine, String> {
    let bytes_cow: Cow<'_, [u8]> = match v {
        Value::Map(m) => {
            if !matches!(m.get("curve"), Some(Value::Str(c)) if c == "BLS12_381_G1") {
                return Err("expected BLS12_381_G1 point".to_string());
            }
            value_bytes_cow(m.get("bytes").ok_or("missing BLS12_381_G1 bytes")?)?
        }
        Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
        _ => return Err("expected BLS12_381_G1 point or compressed bytes".to_string()),
    };
    let slice = bytes_cow.as_ref();
    if slice.len() == 48 {
        let arr: [u8; 48] = slice.try_into().unwrap();
        if &arr == bls_g1_gen_bytes() {
            return Ok(G1Affine::generator());
        }
        if &arr == bls_g1_id_bytes() {
            return Ok(G1Affine::identity());
        }
        if let Some(hit) = BLS_G1_CACHE.with(|c| c.borrow().get(&arr).copied()) {
            return Ok(hit);
        }
        // `deserialize_compressed` enforces both on-curve AND prime-order subgroup checks.
        let affine = G1Affine::deserialize_compressed(&arr[..])
            .map_err(|e| format!("invalid BLS12_381 G1 point (curve/subgroup check failed): {e}"))?;
        bls_cache_insert_g1(arr, affine);
        return Ok(affine);
    }
    G1Affine::deserialize_compressed(slice)
        .map_err(|e| format!("invalid BLS12_381 G1 point (curve/subgroup check failed): {e}"))
}

pub(crate) fn value_to_bls_g2_affine(v: &Value) -> Result<G2Affine, String> {
    let bytes_cow: Cow<'_, [u8]> = match v {
        Value::Map(m) => {
            if !matches!(m.get("curve"), Some(Value::Str(c)) if c == "BLS12_381_G2") {
                return Err("expected BLS12_381_G2 point".to_string());
            }
            value_bytes_cow(m.get("bytes").ok_or("missing BLS12_381_G2 bytes")?)?
        }
        Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
        _ => return Err("expected BLS12_381_G2 point or compressed bytes".to_string()),
    };
    let slice = bytes_cow.as_ref();
    if slice.len() == 96 {
        let arr: [u8; 96] = slice.try_into().unwrap();
        if &arr == bls_g2_gen_bytes() {
            return Ok(G2Affine::generator());
        }
        if &arr == bls_g2_id_bytes() {
            return Ok(G2Affine::identity());
        }
        if let Some(hit) = BLS_G2_CACHE.with(|c| c.borrow().get(&arr).copied()) {
            return Ok(hit);
        }
        // `deserialize_compressed` enforces both on-curve AND prime-order subgroup checks.
        let affine = G2Affine::deserialize_compressed(&arr[..])
            .map_err(|e| format!("invalid BLS12_381 G2 point (curve/subgroup check failed): {e}"))?;
        bls_cache_insert_g2(arr, affine);
        return Ok(affine);
    }
    G2Affine::deserialize_compressed(slice)
        .map_err(|e| format!("invalid BLS12_381 G2 point (curve/subgroup check failed): {e}"))
}

pub(crate) fn value_to_bls_g2(v: &Value) -> Result<G2Projective, String> {
    Ok(value_to_bls_g2_affine(v)?.into_group())
}

pub(crate) fn value_to_bls_gt(v: &Value) -> Result<PairingOutput<Bls12_381>, String> {
    let bytes = match v {
        Value::Map(m) => {
            if !matches!(m.get("curve"), Some(Value::Str(c)) if c == "BLS12_381_GT") {
                return Err("expected BLS12_381_GT element".to_string());
            }
            value_bytes_cow(m.get("bytes").ok_or("missing BLS12_381_GT bytes")?)?
        }
        Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
        _ => return Err("expected BLS12_381_GT element or compressed bytes".to_string()),
    };
    let fq12 = Fq12::deserialize_compressed(bytes.as_ref())
        .map_err(|e| format!("invalid BLS12_381 GT element: {e}"))?;
    // Verify prime-order-r subgroup membership in Fq12*.
    if fq12.pow(BlsFr::MODULUS) != Fq12::ONE {
        return Err("invalid BLS12_381 GT element (failed order-r subgroup check)".to_string());
    }
    Ok(PairingOutput(fq12))
}

/// Standard IETF RFC 9380 / BLS signature ciphersuite DST for BLS12-381 G1.
pub const BLS_SIG_G1_RFC9380_DST: &[u8] = b"BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_";

type BlsG1Rfc9380Hasher = MapToCurveBasedHasher<
    G1Projective,
    DefaultFieldHasher<Sha256, 128>,
    WBMap<ark_bls12_381::g1::Config>,
>;

fn default_bls_g1_hasher() -> &'static BlsG1Rfc9380Hasher {
    static HASHER: OnceLock<BlsG1Rfc9380Hasher> = OnceLock::new();
    HASHER.get_or_init(|| {
        BlsG1Rfc9380Hasher::new(BLS_SIG_G1_RFC9380_DST)
            .expect("RFC 9380 BLS12-381 G1 hasher initialization must succeed")
    })
}

/// RFC 9380 `BLS12381G1_XMD:SHA-256_SSWU_RO_` hash-to-curve with an explicit DST.
pub fn bls_hash_to_g1_affine_with_dst(msg: &[u8], dst: &[u8]) -> Result<G1Affine, String> {
    if dst == BLS_SIG_G1_RFC9380_DST {
        return Ok(bls_hash_to_g1_affine(msg));
    }
    let hasher = BlsG1Rfc9380Hasher::new(dst)
        .map_err(|e| format!("BLS12_381.hash_to_g1 RFC 9380 init failed: {e:?}"))?;
    hasher
        .hash(msg)
        .map_err(|e| format!("BLS12_381.hash_to_g1 RFC 9380 hash failed: {e:?}"))
}

fn bls_hash_to_g1_affine(msg: &[u8]) -> G1Affine {
    let key: [u8; 32] = Sha256::digest(msg).into();
    if let Some(hit) = BLS_H2G1_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return hit;
    }
    let pt = default_bls_g1_hasher()
        .hash(msg)
        .expect("RFC 9380 BLS12-381 G1 hash_to_curve is infallible for valid ciphersuite");
    BLS_H2G1_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= BLS_H2G1_CACHE_CAP {
            map.clear();
        }
        map.insert(key, pt);
    });
    pt
}

/// Deterministic RFC 9380 (`BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_`) hash-to-G1
/// using `expand_message_xmd(SHA-256)` + Simplified SWU + 11-isogeny + cofactor clearing.
pub fn bls_hash_to_g1(msg: &[u8]) -> G1Projective {
    bls_hash_to_g1_affine(msg).into_group()
}

pub fn bls_gt_generator() -> PairingOutput<Bls12_381> {
    static GT_GEN: OnceLock<PairingOutput<Bls12_381>> = OnceLock::new();
    *GT_GEN.get_or_init(|| Bls12_381::pairing(G1Affine::generator(), G2Affine::generator()))
}

pub fn ec_curve_name(v: &Value) -> Option<&str> {
    if let Value::Map(m) = v {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ECPoint") {
            return m.get("curve").and_then(|c| c.as_str().ok());
        }
    }
    None
}

pub fn ec_order_for_curve(curve: &str) -> BigInt {
    match curve {
        "P256" => p256_order(),
        "P384" => p384_order(),
        "Ristretto255" => ristretto_order(),
        "BLS12_381_G1" | "BLS12_381_G2" | "BLS12_381_GT" => bls_order(),
        _ => p256_order(),
    }
}

pub fn ec_points_equal(a: &Value, b: &Value) -> bool {
    let (Value::Map(ma), Value::Map(mb)) = (a, b) else {
        return false;
    };
    let ca = ma.get("curve").and_then(|v| v.as_str().ok());
    let cb = mb.get("curve").and_then(|v| v.as_str().ok());
    if ca != cb {
        return false;
    }
    match ca {
        Some("BLS12_381_G1") | Some("BLS12_381_G2") | Some("BLS12_381_GT") => {
            ma.get("bytes").and_then(|v| v.as_bytes().ok())
                == mb.get("bytes").and_then(|v| v.as_bytes().ok())
        }
        _ => {
            let ia = ma.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false);
            let ib = mb.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false);
            if ia && ib {
                return true;
            }
            if ia != ib {
                return false;
            }
            ma.get("x").and_then(|v| value_to_bigint(v).ok())
                == mb.get("x").and_then(|v| value_to_bigint(v).ok())
                && ma.get("y").and_then(|v| value_to_bigint(v).ok())
                    == mb.get("y").and_then(|v| value_to_bigint(v).ok())
        }
    }
}

pub fn ec_point_to_bytes(v: &Value) -> Result<Vec<u8>, String> {
    let Value::Map(m) = v else {
        return Err("not an EC point".to_string());
    };
    let curve = m.get("curve").and_then(|v| v.as_str().ok()).unwrap_or("");
    match curve {
        "BLS12_381_G1" | "BLS12_381_G2" | "BLS12_381_GT" => {
            m.get("bytes").ok_or("missing BLS12_381 bytes")?.as_bytes()
        }
        "P256" => {
            if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
                return Ok(vec![0u8; 1]);
            }
            let x = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let mut out = Vec::with_capacity(65);
            out.push(0x04);
            out.extend_from_slice(&bigint_to_be_bytes_fixed(&x, 32));
            out.extend_from_slice(&bigint_to_be_bytes_fixed(&y, 32));
            Ok(out)
        }
        "P384" => {
            if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
                return Ok(vec![0u8; 1]);
            }
            let x = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let mut out = Vec::with_capacity(97);
            out.push(0x04);
            out.extend_from_slice(&bigint_to_be_bytes_fixed(&x, 48));
            out.extend_from_slice(&bigint_to_be_bytes_fixed(&y, 48));
            Ok(out)
        }
        "Ristretto255" => {
            let x = Fp25519::from_value(m.get("x").ok_or("missing x")?)?;
            let y = Fp25519::from_value(m.get("y").ok_or("missing y")?)?;
            Ok(ed_affine_to_be_bytes(x, y).to_vec())
        }
        _ => Err(format!("unknown curve {curve}")),
    }
}

pub fn ec_point_to_hex(v: &Value) -> Result<String, String> {
    Ok(hex_encode(&ec_point_to_bytes(v)?))
}

pub fn ec_is_on_curve(v: &Value) -> Result<bool, String> {
    let Value::Map(m) = v else {
        return Ok(false);
    };
    let curve = m.get("curve").and_then(|v| v.as_str().ok()).unwrap_or("");
    match curve {
        "P256" => {
            if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
                return Ok(true);
            }
            let x = Fp256::from_value(m.get("x").ok_or("missing x")?)?;
            let y = Fp256::from_value(m.get("y").ok_or("missing y")?)?;
            let lhs = y.sqr();
            let x3 = x.sqr().mul(x);
            let three_x = x.double().add(x);
            let rhs = x3.sub(three_x).add(Fp256::B);
            Ok(lhs == rhs)
        }
        "P384" => {
            if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
                return Ok(true);
            }
            let x_big = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y_big = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let p = &p384_params().p;
            if x_big.sign() == Sign::Minus || &x_big >= p || y_big.sign() == Sign::Minus || &y_big >= p {
                return Ok(false);
            }
            let x = Fp384::from_bigint(&x_big);
            let y = Fp384::from_bigint(&y_big);
            let lhs = y.sqr();
            let x3 = x.sqr().mul(x);
            let three_x = x.double().add(x);
            let rhs = x3.sub(three_x).add(Fp384::B);
            Ok(lhs == rhs)
        }
        "Ristretto255" => {
            let x = Fp25519::from_value(m.get("x").ok_or("missing x")?)?;
            let y = Fp25519::from_value(m.get("y").ok_or("missing y")?)?;
            let key = (x.to_canonical_u64x4(), y.to_canonical_u64x4());
            if ED_VALID_POINT_CACHE.with(|c| c.borrow().contains(&key)) {
                return Ok(true);
            }
            let x2 = x.sqr();
            let y2 = y.sqr();
            let lhs = y2.sub(x2);
            let rhs = Fp25519::ONE.add(Fp25519::D.mul(x2).mul(y2));
            if lhs != rhs {
                return Ok(false);
            }
            // Also verify prime-order-l subgroup membership (`l * P == identity`)
            // so cofactor-8 small-subgroup torsion points (order 2, 4, 8) are rejected.
            let l_p = EdExt::from_affine(x, y).mul_scalar(&ED25519_L);
            let valid = l_p.x == Fp25519::ZERO && l_p.y == l_p.z && l_p.z != Fp25519::ZERO;
            if valid {
                ED_VALID_POINT_CACHE.with(|c| {
                    let mut set = c.borrow_mut();
                    if set.len() >= ED_POINT_CACHE_CAP {
                        set.clear();
                    }
                    set.insert(key);
                });
            }
            Ok(valid)
        }
        "BLS12_381_G1" => Ok(value_to_bls_g1_affine(v).is_ok()),
        "BLS12_381_G2" => Ok(value_to_bls_g2_affine(v).is_ok()),
        "BLS12_381_GT" => Ok(value_to_bls_gt(v).is_ok()),
        _ => Ok(false),
    }
}

pub fn ec_neg(v: &Value) -> Result<Value, String> {
    let Value::Map(m) = v else {
        return Err("expected EC point".to_string());
    };
    let curve = m.get("curve").and_then(|c| c.as_str().ok()).unwrap_or("");
    match curve {
        "P256" => {
            if m.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                return Ok(v.clone());
            }
            let x = value_to_bigint(m.get("x").unwrap())?;
            let y = Fp256::from_value(m.get("y").unwrap())?;
            Ok(make_p256_point(x, y.neg().to_bigint(), false))
        }
        "P384" => {
            if m.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                return Ok(v.clone());
            }
            let x = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y = Fp384::from_value(m.get("y").ok_or("missing y")?)?;
            Ok(make_p384_point(x, y.neg().to_bigint(), false))
        }
        "Ristretto255" => {
            let x = Fp25519::from_value(m.get("x").unwrap())?;
            let y = value_to_bigint(m.get("y").unwrap())?;
            Ok(make_ristretto_point(x.neg().to_bigint(), y))
        }
        "BLS12_381_G1" => Ok(make_bls_g1_point((-value_to_bls_g1_affine(v)?).into_group())),
        "BLS12_381_G2" => Ok(make_bls_g2_point((-value_to_bls_g2_affine(v)?).into_group())),
        "BLS12_381_GT" => Ok(make_bls_gt_point(-value_to_bls_gt(v)?)),
        _ => Err(format!("unknown curve {curve}")),
    }
}

pub fn ec_add(a: &Value, b: &Value) -> Result<Value, String> {
    let (Value::Map(ma), Value::Map(mb)) = (a, b) else {
        return Err("expected EC points".to_string());
    };
    let ca = ma.get("curve").and_then(|v| v.as_str().ok()).unwrap_or("");
    let cb = mb.get("curve").and_then(|v| v.as_str().ok()).unwrap_or("");
    if ca != cb {
        return Err(format!("cannot add EC points on different curves: {ca} vs {cb}"));
    }
    match ca {
        "P256" => {
            let pa = if ma.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                P256Proj::INF
            } else {
                P256Proj::from_affine(
                    Fp256::from_value(ma.get("x").unwrap())?,
                    Fp256::from_value(ma.get("y").unwrap())?,
                )
            };
            let pb = if mb.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                P256Proj::INF
            } else {
                P256Proj::from_affine(
                    Fp256::from_value(mb.get("x").unwrap())?,
                    Fp256::from_value(mb.get("y").unwrap())?,
                )
            };
            let sum = pa.add(pb);
            match sum.to_affine() {
                Some((x, y)) => Ok(make_p256_point(x.to_bigint(), y.to_bigint(), false)),
                None => Ok(make_p256_point(BigInt::zero(), BigInt::zero(), true)),
            }
        }
        "P384" => {
            let pa = if ma.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                P384Proj::INF
            } else {
                P384Proj::from_affine(
                    Fp384::from_value(ma.get("x").ok_or("missing x")?)?,
                    Fp384::from_value(ma.get("y").ok_or("missing y")?)?,
                )
            };
            let pb = if mb.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                P384Proj::INF
            } else {
                P384Proj::from_affine(
                    Fp384::from_value(mb.get("x").ok_or("missing x")?)?,
                    Fp384::from_value(mb.get("y").ok_or("missing y")?)?,
                )
            };
            let sum = pa.add(pb);
            match sum.to_affine() {
                Some((x, y)) => Ok(make_p384_point(x.to_bigint(), y.to_bigint(), false)),
                None => Ok(make_p384_point(BigInt::zero(), BigInt::zero(), true)),
            }
        }
        "Ristretto255" => {
            let pa = EdExt::from_affine(
                Fp25519::from_value(ma.get("x").unwrap())?,
                Fp25519::from_value(ma.get("y").unwrap())?,
            );
            let pb = EdExt::from_affine(
                Fp25519::from_value(mb.get("x").unwrap())?,
                Fp25519::from_value(mb.get("y").unwrap())?,
            );
            let (x, y) = pa.add(pb).to_affine();
            Ok(make_ristretto_point(x.to_bigint(), y.to_bigint()))
        }
        "BLS12_381_G1" => Ok(make_bls_g1_point(
            value_to_bls_g1_affine(a)?.into_group() + value_to_bls_g1_affine(b)?,
        )),
        "BLS12_381_G2" => Ok(make_bls_g2_point(
            value_to_bls_g2_affine(a)?.into_group() + value_to_bls_g2_affine(b)?,
        )),
        "BLS12_381_GT" => Ok(make_bls_gt_point(value_to_bls_gt(a)? + value_to_bls_gt(b)?)),
        _ => Err(format!("unknown curve {ca}")),
    }
}

pub fn ec_scalar_mul(pt: &Value, scalar: &BigInt) -> Result<Value, String> {
    let Value::Map(m) = pt else {
        return Err("expected EC point".to_string());
    };
    let curve = m.get("curve").and_then(|v| v.as_str().ok()).unwrap_or("");
    match curve {
        "P256" => {
            if m.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                return Ok(pt.clone());
            }
            let params = p256_params();
            let k = bigint_to_u64x4_mod(scalar, &params.n, &P256_N);
            let bx = Fp256::from_value(m.get("x").unwrap())?;
            let by = Fp256::from_value(m.get("y").unwrap())?;
            let res = if bx == Fp256::GX && by == Fp256::GY {
                p256_mul_base(&k)
            } else {
                P256Proj::from_affine(bx, by).mul_scalar(&k)
            };
            match res.to_affine() {
                Some((x, y)) => Ok(make_p256_point(x.to_bigint(), y.to_bigint(), false)),
                None => Ok(make_p256_point(BigInt::zero(), BigInt::zero(), true)),
            }
        }
        "P384" => {
            if m.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                return Ok(pt.clone());
            }
            let params = p384_params();
            let k = bigint_to_u64x6_mod(scalar, &params.n, &P384_N);
            let bx = Fp384::from_value(m.get("x").ok_or("missing x")?)?;
            let by = Fp384::from_value(m.get("y").ok_or("missing y")?)?;
            let res = P384Proj::from_affine(bx, by).mul_scalar(&k);
            match res.to_affine() {
                Some((x, y)) => Ok(make_p384_point(x.to_bigint(), y.to_bigint(), false)),
                None => Ok(make_p384_point(BigInt::zero(), BigInt::zero(), true)),
            }
        }
        "Ristretto255" => {
            let params = ed25519_params();
            let k = bigint_to_u64x4_mod(scalar, &params.l, &ED25519_L);
            let bx = Fp25519::from_value(m.get("x").unwrap())?;
            let by = Fp25519::from_value(m.get("y").unwrap())?;
            let res = if bx == Fp25519::BX && by == Fp25519::BY {
                ed_mul_base(&k)
            } else {
                EdExt::from_affine(bx, by).mul_scalar(&k)
            };
            let (x, y) = res.to_affine();
            Ok(make_ristretto_point(x.to_bigint(), y.to_bigint()))
        }
        "BLS12_381_G1" => {
            let fr = bigint_to_bls_fr(scalar);
            Ok(make_bls_g1_point(
                value_to_bls_g1_affine(pt)?.mul_bigint(fr.into_bigint()),
            ))
        }
        "BLS12_381_G2" => {
            let fr = bigint_to_bls_fr(scalar);
            Ok(make_bls_g2_point(
                value_to_bls_g2_affine(pt)?.mul_bigint(fr.into_bigint()),
            ))
        }
        "BLS12_381_GT" => {
            let fr = bigint_to_bls_fr(scalar);
            Ok(make_bls_gt_point(value_to_bls_gt(pt)? * fr))
        }
        _ => Err(format!("unknown curve {curve}")),
    }
}

pub fn curve_generator(curve: &str) -> Value {
    match curve {
        "P384" => {
            let params = p384_params();
            make_p384_point(params.gx.clone(), params.gy.clone(), false)
        }
        "Ristretto255" => {
            let params = ed25519_params();
            make_ristretto_point(params.bx.clone(), params.by.clone())
        }
        "BLS12_381_G1" => make_bls_g1_point(G1Projective::generator()),
        "BLS12_381_G2" => make_bls_g2_point(G2Projective::generator()),
        "BLS12_381_GT" => make_bls_gt_point(bls_gt_generator()),
        _ => {
            let params = p256_params();
            make_p256_point(params.gx.clone(), params.gy.clone(), false)
        }
    }
}

pub fn curve_identity(curve: &str) -> Value {
    match curve {
        "P384" => make_p384_point(BigInt::zero(), BigInt::zero(), true),
        "Ristretto255" => make_ristretto_point(BigInt::zero(), BigInt::one()),
        "BLS12_381_G1" => make_bls_g1_point(G1Projective::from(G1Affine::identity())),
        "BLS12_381_G2" => make_bls_g2_point(G2Projective::from(G2Affine::identity())),
        "BLS12_381_GT" => make_bls_gt_point(PairingOutput(Fq12::ONE)),
        _ => make_p256_point(BigInt::zero(), BigInt::zero(), true),
    }
}

pub fn is_curve_namespace(v: &Value) -> Option<&str> {
    if let Value::Map(m) = v {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Namespace") {
            return match m.get("__name").and_then(|n| n.as_str().ok()) {
                Some("P256") => Some("P256"),
                Some("P384") => Some("P384"),
                Some("Ristretto255") => Some("Ristretto255"),
                Some("BLS12_381") => Some("BLS12_381"),
                _ => None,
            };
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Namespaces
// ---------------------------------------------------------------------------

pub fn aes128_namespace() -> Value {
    make_namespace(
        "AES128",
        vec![
            ("encrypt", make_builtin_fn("AES128.encrypt")),
            ("decrypt", make_builtin_fn("AES128.decrypt")),
        ],
    )
}

pub fn aes256_namespace() -> Value {
    make_namespace(
        "AES256",
        vec![
            ("encrypt", make_builtin_fn("AES256.encrypt")),
            ("decrypt", make_builtin_fn("AES256.decrypt")),
        ],
    )
}

pub fn aes_gcm_namespace() -> Value {
    make_namespace(
        "AES_GCM",
        vec![
            ("encrypt", make_builtin_fn("AES_GCM.encrypt")),
            ("decrypt", make_builtin_fn("AES_GCM.decrypt")),
        ],
    )
}

pub fn chacha20_poly1305_namespace() -> Value {
    make_namespace(
        "ChaCha20_Poly1305",
        vec![
            ("encrypt", make_builtin_fn("ChaCha20_Poly1305.encrypt")),
            ("decrypt", make_builtin_fn("ChaCha20_Poly1305.decrypt")),
        ],
    )
}

pub fn aes_cmac_namespace() -> Value {
    make_namespace(
        "AES_CMAC",
        vec![
            ("mac", make_builtin_fn("AES_CMAC.mac")),
            ("verify", make_builtin_fn("AES_CMAC.verify")),
        ],
    )
}

pub fn aes_cfb_namespace() -> Value {
    make_namespace(
        "AES_CFB",
        vec![
            ("encrypt", make_builtin_fn("AES_CFB.encrypt")),
            ("decrypt", make_builtin_fn("AES_CFB.decrypt")),
        ],
    )
}

pub fn aes_ofb_namespace() -> Value {
    make_namespace(
        "AES_OFB",
        vec![
            ("encrypt", make_builtin_fn("AES_OFB.encrypt")),
            ("decrypt", make_builtin_fn("AES_OFB.decrypt")),
        ],
    )
}

pub fn aes_ctr_namespace() -> Value {
    make_namespace(
        "AES_CTR",
        vec![
            ("encrypt", make_builtin_fn("AES_CTR.encrypt")),
            ("decrypt", make_builtin_fn("AES_CTR.decrypt")),
        ],
    )
}

pub fn poseidon2_namespace() -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Namespace".to_string()));
    m.insert("__name".to_string(), Value::Str("Poseidon2".to_string()));
    m.insert("__call".to_string(), Value::Str("Poseidon2".to_string()));
    m.insert("hash".to_string(), make_builtin_fn("Poseidon2.hash"));
    m.insert("permute".to_string(), make_builtin_fn("Poseidon2.permute"));
    m.insert(
        "permute_inv".to_string(),
        make_builtin_fn("Poseidon2.permute_inv"),
    );
    m.insert("prime".to_string(), Value::Int(POSEIDON2_GOLDILOCKS_P as i128));
    Value::Map(m)
}

pub fn rabin_namespace() -> Value {
    make_namespace(
        "Rabin",
        vec![
            ("keygen", make_builtin_fn("Rabin.keygen")),
            ("eval", make_builtin_fn("Rabin.eval")),
            ("invert", make_builtin_fn("Rabin.invert")),
        ],
    )
}

pub fn goldwasser_micali_namespace() -> Value {
    make_namespace(
        "GoldwasserMicali",
        vec![
            ("keygen", make_builtin_fn("GoldwasserMicali.keygen")),
            ("encrypt", make_builtin_fn("GoldwasserMicali.encrypt")),
            ("decrypt", make_builtin_fn("GoldwasserMicali.decrypt")),
        ],
    )
}

pub fn paillier_namespace() -> Value {
    make_namespace(
        "Paillier",
        vec![
            ("keygen", make_builtin_fn("Paillier.keygen")),
            ("encrypt", make_builtin_fn("Paillier.encrypt")),
            ("decrypt", make_builtin_fn("Paillier.decrypt")),
        ],
    )
}

pub fn chacha20_namespace() -> Value {
    make_namespace(
        "ChaCha20",
        vec![
            ("encrypt", make_builtin_fn("ChaCha20.encrypt")),
            ("decrypt", make_builtin_fn("ChaCha20.decrypt")),
        ],
    )
}

pub fn mlkem_namespace() -> Value {
    make_namespace(
        "MLKEM",
        vec![
            ("keygen", make_builtin_fn("MLKEM.keygen")),
            ("encaps", make_builtin_fn("MLKEM.encaps")),
            ("decaps", make_builtin_fn("MLKEM.decaps")),
        ],
    )
}

pub fn p256_namespace() -> Value {
    let g = curve_generator("P256");
    let order = p256_order();
    make_namespace(
        "P256",
        vec![
            ("G", g.clone()),
            ("g", g),
            ("O", curve_identity("P256")),
            ("Scalar", make_domain("P256.Scalar", Some(order.clone()))),
            ("order", make_builtin_fn("P256.order")),
            ("generator", make_builtin_fn("P256.generator")),
            ("is_on_curve", make_builtin_fn("P256.is_on_curve")),
            ("identity", make_builtin_fn("P256.identity")),
        ],
    )
}

pub fn p384_namespace() -> Value {
    let g = curve_generator("P384");
    let order = p384_order();
    make_namespace(
        "P384",
        vec![
            ("G", g.clone()),
            ("g", g),
            ("O", curve_identity("P384")),
            ("Scalar", make_domain("P384.Scalar", Some(order))),
            ("order", make_builtin_fn("P384.order")),
            ("prime", make_builtin_fn("P384.prime")),
            ("generator", make_builtin_fn("P384.generator")),
            ("identity", make_builtin_fn("P384.identity")),
            ("add", make_builtin_fn("P384.add")),
            ("mul", make_builtin_fn("P384.mul")),
            ("scalar_mul", make_builtin_fn("P384.scalar_mul")),
            ("neg", make_builtin_fn("P384.neg")),
            ("is_on_curve", make_builtin_fn("P384.is_on_curve")),
            ("to_bytes", make_builtin_fn("P384.to_bytes")),
            ("from_bytes", make_builtin_fn("P384.from_bytes")),
        ],
    )
}

pub fn ristretto255_namespace() -> Value {
    let g = curve_generator("Ristretto255");
    let order = ristretto_order();
    make_namespace(
        "Ristretto255",
        vec![
            ("G", g.clone()),
            ("g", g),
            ("O", curve_identity("Ristretto255")),
            ("Scalar", make_domain("Ristretto255.Scalar", Some(order))),
            ("order", make_builtin_fn("Ristretto255.order")),
            ("generator", make_builtin_fn("Ristretto255.generator")),
            ("is_on_curve", make_builtin_fn("Ristretto255.is_on_curve")),
            ("identity", make_builtin_fn("Ristretto255.identity")),
        ],
    )
}

pub fn bls12_381_namespace() -> Value {
    let order = bls_order();
    make_namespace(
        "BLS12_381",
        vec![
            ("G1", curve_generator("BLS12_381_G1")),
            ("G2", curve_generator("BLS12_381_G2")),
            ("GT", curve_generator("BLS12_381_GT")),
            ("Scalar", make_domain("BLS12_381.Scalar", Some(order))),
            ("g1", make_builtin_fn("BLS12_381.g1")),
            ("generator_g1", make_builtin_fn("BLS12_381.generator_g1")),
            ("g2", make_builtin_fn("BLS12_381.g2")),
            ("generator_g2", make_builtin_fn("BLS12_381.generator_g2")),
            ("identity_g1", make_builtin_fn("BLS12_381.identity_g1")),
            ("identity_g2", make_builtin_fn("BLS12_381.identity_g2")),
            ("gt_identity", make_builtin_fn("BLS12_381.gt_identity")),
            ("is_gt_identity", make_builtin_fn("BLS12_381.is_gt_identity")),
            ("scalar_mul_g1", make_builtin_fn("BLS12_381.scalar_mul_g1")),
            ("scalar_mul_g2", make_builtin_fn("BLS12_381.scalar_mul_g2")),
            ("add_g1", make_builtin_fn("BLS12_381.add_g1")),
            ("add_g2", make_builtin_fn("BLS12_381.add_g2")),
            ("pair", make_builtin_fn("BLS12_381.pair")),
            ("pairing", make_builtin_fn("BLS12_381.pairing")),
            ("pairing_check", make_builtin_fn("BLS12_381.pairing_check")),
            ("gt_pow", make_builtin_fn("BLS12_381.gt_pow")),
            ("gt_mul", make_builtin_fn("BLS12_381.gt_mul")),
            ("hash_to_g1", make_builtin_fn("BLS12_381.hash_to_g1")),
            ("sign", make_builtin_fn("BLS12_381.sign")),
            ("verify", make_builtin_fn("BLS12_381.verify")),
            ("is_on_curve", make_builtin_fn("BLS12_381.is_on_curve")),
            ("order", make_builtin_fn("BLS12_381.order")),
        ],
    )
}

pub fn shamir_namespace() -> Value {
    make_namespace(
        "Shamir",
        vec![
            ("split", make_builtin_fn("Shamir.split")),
            ("reconstruct", make_builtin_fn("Shamir.reconstruct")),
        ],
    )
}

pub fn zkp_namespace() -> Value {
    make_namespace(
        "ZKP",
        vec![
            ("prove", make_builtin_fn("ZKP.prove")),
            ("verify", make_builtin_fn("ZKP.verify")),
            ("extract", make_builtin_fn("ZKP.extract")),
            ("sim_prove", make_builtin_fn("ZKP.sim_prove")),
            ("pedersen_commit", make_builtin_fn("SigmaBullets.pedersen_commit")),
            ("prove_ipa", make_builtin_fn("SigmaBullets.prove_ipa")),
            ("verify_ipa", make_builtin_fn("SigmaBullets.verify_ipa")),
        ],
    )
}

pub fn sigma_bullets_namespace() -> Value {
    let zkp = zkp_namespace();
    make_namespace(
        "SigmaBullets",
        vec![
            ("Default", zkp),
            ("prove", make_builtin_fn("SigmaBullets.prove")),
            ("verify", make_builtin_fn("SigmaBullets.verify")),
            ("pedersen_commit", make_builtin_fn("SigmaBullets.pedersen_commit")),
            ("prove_ipa", make_builtin_fn("SigmaBullets.prove_ipa")),
            ("verify_ipa", make_builtin_fn("SigmaBullets.verify_ipa")),
        ],
    )
}

// ---------------------------------------------------------------------------
// Stateful deterministic RandomOracle
// ---------------------------------------------------------------------------

pub fn query_random_oracle(oracle_name: &str, input: &[u8], session: &mut EvalSession) -> Vec<u8> {
    let key = hex_encode(input);
    if let Some(existing) = session
        .ro_tables
        .get(oracle_name)
        .and_then(|t| t.get(&key))
        .cloned()
    {
        return existing;
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven::RO::");
    hasher.update(oracle_name.as_bytes());
    hasher.update(b"::");
    hasher.update(input);
    let out = hasher.finalize().as_bytes().to_vec();
    session
        .ro_tables
        .entry(oracle_name.to_string())
        .or_default()
        .insert(key, out.clone());
    out
}

fn sha256_bytes(data: &[u8]) -> Vec<u8> {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher.finalize().to_vec()
}

// ---------------------------------------------------------------------------
// Pure-Rust ChaCha20 (RFC 8439 §2.4.2)
// ---------------------------------------------------------------------------

#[inline(always)]
fn chacha_quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] ^= s[a];
    s[d] = s[d].rotate_left(16);

    s[c] = s[c].wrapping_add(s[d]);
    s[b] ^= s[c];
    s[b] = s[b].rotate_left(12);

    s[a] = s[a].wrapping_add(s[b]);
    s[d] ^= s[a];
    s[d] = s[d].rotate_left(8);

    s[c] = s[c].wrapping_add(s[d]);
    s[b] ^= s[c];
    s[b] = s[b].rotate_left(7);
}

fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut state = [0u32; 16];
    state[0] = 0x6170_7865;
    state[1] = 0x3320_646e;
    state[2] = 0x7962_2d32;
    state[3] = 0x6b20_6574;
    for i in 0..8 {
        state[4 + i] = u32::from_le_bytes([
            key[4 * i],
            key[4 * i + 1],
            key[4 * i + 2],
            key[4 * i + 3],
        ]);
    }
    state[12] = counter;
    for i in 0..3 {
        state[13 + i] = u32::from_le_bytes([
            nonce[4 * i],
            nonce[4 * i + 1],
            nonce[4 * i + 2],
            nonce[4 * i + 3],
        ]);
    }

    let mut working = state;
    for _ in 0..10 {
        // Column rounds
        chacha_quarter_round(&mut working, 0, 4, 8, 12);
        chacha_quarter_round(&mut working, 1, 5, 9, 13);
        chacha_quarter_round(&mut working, 2, 6, 10, 14);
        chacha_quarter_round(&mut working, 3, 7, 11, 15);
        // Diagonal rounds
        chacha_quarter_round(&mut working, 0, 5, 10, 15);
        chacha_quarter_round(&mut working, 1, 6, 11, 12);
        chacha_quarter_round(&mut working, 2, 7, 8, 13);
        chacha_quarter_round(&mut working, 3, 4, 9, 14);
    }

    let mut out = [0u8; 64];
    for i in 0..16 {
        let word = working[i].wrapping_add(state[i]).to_le_bytes();
        out[4 * i..4 * i + 4].copy_from_slice(&word);
    }
    out
}

pub fn chacha20_xor(key: &[u8; 32], nonce: &[u8; 12], counter: u32, input: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; input.len()];
    let mut blk_counter = counter;
    for (in_chunk, out_chunk) in input.chunks(64).zip(out.chunks_mut(64)) {
        let ks = chacha20_block(key, blk_counter, nonce);
        for (o, (&b, &k)) in out_chunk.iter_mut().zip(in_chunk.iter().zip(ks.iter())) {
            *o = b ^ k;
        }
        blk_counter = blk_counter.wrapping_add(1);
    }
    out
}

// ---------------------------------------------------------------------------
// Pure-Rust HMAC-SHA256 (RFC 2104 / RFC 4231)
// ---------------------------------------------------------------------------

pub fn hmac_sha256_bytes(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut k_block = [0u8; 64];
    if key.len() > 64 {
        let mut h = Sha256::new();
        h.update(key);
        k_block[..32].copy_from_slice(&h.finalize());
    } else {
        k_block[..key.len()].copy_from_slice(key);
    }

    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= k_block[i];
        opad[i] ^= k_block[i];
    }

    let mut inner = Sha256::new();
    inner.update(ipad);
    inner.update(msg);
    let inner_digest = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(opad);
    outer.update(inner_digest);
    let out_digest = outer.finalize();

    let mut out = [0u8; 32];
    out.copy_from_slice(&out_digest);
    out
}

// ---------------------------------------------------------------------------
// Pure-Rust SHA3-256 (NIST FIPS 202, Keccak-f[1600], rate 136, domain 0x06)
// ---------------------------------------------------------------------------

const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

const KECCAK_RHO: [u32; 25] = [
    0, 1, 62, 28, 27,
    36, 44, 6, 55, 20,
    3, 10, 43, 25, 39,
    41, 45, 15, 21, 8,
    18, 2, 61, 56, 14,
];

fn keccak_f1600(a: &mut [u64; 25]) {
    for &rc in &KECCAK_RC {
        // Theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        let mut d = [0u64; 5];
        for x in 0..5 {
            d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        }
        for y in 0..5 {
            for x in 0..5 {
                a[x + 5 * y] ^= d[x];
            }
        }

        // Rho & Pi
        let mut b = [0u64; 25];
        for y in 0..5 {
            for x in 0..5 {
                let idx = x + 5 * y;
                let dst = y + 5 * ((2 * x + 3 * y) % 5);
                b[dst] = a[idx].rotate_left(KECCAK_RHO[idx]);
            }
        }

        // Chi
        for y in 0..5 {
            for x in 0..5 {
                let row = 5 * y;
                a[x + row] = b[x + row] ^ ((!b[(x + 1) % 5 + row]) & b[(x + 2) % 5 + row]);
            }
        }

        // Iota
        a[0] ^= rc;
    }
}

/// Generic Keccak-f[1600] sponge for NIST FIPS 202 (SHA3-256, SHA3-512, SHAKE128, SHAKE256).
fn keccak_sponge(input: &[u8], rate: usize, domain: u8, out_len: usize) -> Vec<u8> {
    let mut state = [0u64; 25];
    let lanes = rate / 8;

    let mut offset = 0usize;
    while offset + rate <= input.len() {
        let block = &input[offset..offset + rate];
        for i in 0..lanes {
            let lane = u64::from_le_bytes([
                block[8 * i],
                block[8 * i + 1],
                block[8 * i + 2],
                block[8 * i + 3],
                block[8 * i + 4],
                block[8 * i + 5],
                block[8 * i + 6],
                block[8 * i + 7],
            ]);
            state[i] ^= lane;
        }
        keccak_f1600(&mut state);
        offset += rate;
    }

    let mut last = [0u8; 200];
    let rem = input.len() - offset;
    last[..rem].copy_from_slice(&input[offset..]);
    last[rem] ^= domain;
    last[rate - 1] ^= 0x80;
    for i in 0..lanes {
        let lane = u64::from_le_bytes([
            last[8 * i],
            last[8 * i + 1],
            last[8 * i + 2],
            last[8 * i + 3],
            last[8 * i + 4],
            last[8 * i + 5],
            last[8 * i + 6],
            last[8 * i + 7],
        ]);
        state[i] ^= lane;
    }
    keccak_f1600(&mut state);

    let mut out = Vec::with_capacity(out_len);
    let mut block_buf = [0u8; 200];
    while out.len() < out_len {
        for i in 0..lanes {
            block_buf[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
        }
        let take = (out_len - out.len()).min(rate);
        out.extend_from_slice(&block_buf[..take]);
        if out.len() < out_len {
            keccak_f1600(&mut state);
        }
    }
    out
}

pub fn sha3_256_bytes(input: &[u8]) -> [u8; 32] {
    let raw = keccak_sponge(input, 136, 0x06, 32);
    let mut out = [0u8; 32];
    out.copy_from_slice(&raw);
    out
}

pub fn sha3_512_bytes(data: &[u8]) -> [u8; 64] {
    let raw = keccak_sponge(data, 72, 0x06, 64);
    let mut out = [0u8; 64];
    out.copy_from_slice(&raw);
    out
}

pub fn shake128_xof(input: &[u8], out_len: usize) -> Vec<u8> {
    keccak_sponge(input, 168, 0x1F, out_len)
}

pub fn shake256_xof(input: &[u8], out_len: usize) -> Vec<u8> {
    keccak_sponge(input, 136, 0x1F, out_len)
}

/// Incremental SHAKE128 squeeze state for FIPS 203 `SampleNTT` (rate 168 = 56 * 3 bytes).
struct Shake128Stream {
    state: [u64; 25],
    buf: [u8; 168],
    pos: usize,
}

impl Shake128Stream {
    fn new(input: &[u8]) -> Self {
        const RATE: usize = 168;
        const LANES: usize = RATE / 8;
        let mut state = [0u64; 25];
        let mut offset = 0usize;
        while offset + RATE <= input.len() {
            let block = &input[offset..offset + RATE];
            for i in 0..LANES {
                let lane = u64::from_le_bytes([
                    block[8 * i],
                    block[8 * i + 1],
                    block[8 * i + 2],
                    block[8 * i + 3],
                    block[8 * i + 4],
                    block[8 * i + 5],
                    block[8 * i + 6],
                    block[8 * i + 7],
                ]);
                state[i] ^= lane;
            }
            keccak_f1600(&mut state);
            offset += RATE;
        }
        let mut last = [0u8; RATE];
        let rem = input.len() - offset;
        last[..rem].copy_from_slice(&input[offset..]);
        last[rem] ^= 0x1F;
        last[RATE - 1] ^= 0x80;
        for i in 0..LANES {
            let lane = u64::from_le_bytes([
                last[8 * i],
                last[8 * i + 1],
                last[8 * i + 2],
                last[8 * i + 3],
                last[8 * i + 4],
                last[8 * i + 5],
                last[8 * i + 6],
                last[8 * i + 7],
            ]);
            state[i] ^= lane;
        }
        keccak_f1600(&mut state);

        let mut buf = [0u8; RATE];
        for i in 0..LANES {
            buf[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
        }
        Self { state, buf, pos: 0 }
    }

    #[inline]
    fn next_3_bytes(&mut self) -> [u8; 3] {
        if self.pos >= 168 {
            keccak_f1600(&mut self.state);
            for i in 0..21 {
                self.buf[8 * i..8 * i + 8].copy_from_slice(&self.state[i].to_le_bytes());
            }
            self.pos = 0;
        }
        let out = [self.buf[self.pos], self.buf[self.pos + 1], self.buf[self.pos + 2]];
        self.pos += 3;
        out
    }
}

// ---------------------------------------------------------------------------
// Genuine NIST FIPS 203 ML-KEM over Z_3329[X]/(X^256 + 1)
// Constant-Time Cooley-Tukey NTT, Gentleman-Sande INTT, BaseCaseMultiply,
// Barrett Reduction (zero `/` or `%` on secret coeffs), FIPS 202 G/H/J/PRF/XOF
// ---------------------------------------------------------------------------

const MLKEM_Q: u32 = 3329;
const MLKEM_N: usize = 256;

const fn mlkem_bitrev7(x: usize) -> u32 {
    let mut v = x as u32;
    let mut r = 0u32;
    let mut i = 0;
    while i < 7 {
        r = (r << 1) | (v & 1);
        v >>= 1;
        i += 1;
    }
    r
}

/// Compile-time modular exponentiation `base^exp mod 3329` for generating FIPS 203 zeta tables.
const fn mlkem_const_pow_q(mut base: u32, mut exp: u32) -> u16 {
    let mut acc = 1u32;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = (acc * base) % MLKEM_Q;
        }
        base = (base * base) % MLKEM_Q;
        exp >>= 1;
    }
    acc as u16
}

const fn build_mlkem_zetas() -> [u16; 128] {
    let mut t = [0u16; 128];
    let mut i = 0;
    while i < 128 {
        t[i] = mlkem_const_pow_q(17, mlkem_bitrev7(i));
        i += 1;
    }
    t
}

const fn build_mlkem_basecase_gammas() -> [u16; 128] {
    let mut t = [0u16; 128];
    let mut i = 0;
    while i < 128 {
        t[i] = mlkem_const_pow_q(17, 2 * mlkem_bitrev7(i) + 1);
        i += 1;
    }
    t
}

/// Exact NIST FIPS 203 `zetas[k] = 17^{BitRev_7(k)} mod 3329` for `k in 0..128`.
const MLKEM_ZETAS: [u16; 128] = build_mlkem_zetas();

/// Exact NIST FIPS 203 `BaseCaseMultiply` twiddles `17^{2 * BitRev_7(i) + 1} mod 3329`.
const MLKEM_BASECASE_GAMMAS: [u16; 128] = build_mlkem_basecase_gammas();

#[derive(Clone, Copy)]
struct MlKemParams {
    k: usize,
    eta1: usize,
    eta2: usize,
    du: usize,
    dv: usize,
}

impl MlKemParams {
    fn from_level(level: i128) -> Result<Self, String> {
        match level {
            512 => Ok(Self { k: 2, eta1: 3, eta2: 2, du: 10, dv: 4 }),
            768 => Ok(Self { k: 3, eta1: 2, eta2: 2, du: 10, dv: 4 }),
            1024 => Ok(Self { k: 4, eta1: 2, eta2: 2, du: 11, dv: 5 }),
            other => Err(format!(
                "MLKEM.keygen expects security level 512, 768, or 1024, got {other}"
            )),
        }
    }

    fn from_pk_len(len: usize) -> Result<Self, String> {
        match len {
            800 => Self::from_level(512),
            1184 => Self::from_level(768),
            1568 => Self::from_level(1024),
            other => Err(format!(
                "MLKEM invalid public key length {other} (expected 800, 1184, or 1568)"
            )),
        }
    }

    fn from_sk_len(len: usize) -> Result<Self, String> {
        match len {
            1632 => Self::from_level(512),
            2400 => Self::from_level(768),
            3168 => Self::from_level(1024),
            other => Err(format!(
                "MLKEM invalid secret key length {other} (expected 1632, 2400, or 3168)"
            )),
        }
    }

    fn pk_len(self) -> usize {
        384 * self.k + 32
    }

    fn ct_len(self) -> usize {
        32 * (self.du * self.k + self.dv)
    }
}

type MlKemPoly = [u16; MLKEM_N];

/// Branchless conditional subtraction of `MLKEM_Q` for `r < 2 * MLKEM_Q`.
#[inline(always)]
fn mlkem_cond_sub_q(r: u32) -> u16 {
    let d = r.wrapping_sub(MLKEM_Q);
    let mask = 0u32.wrapping_sub(d >> 31);
    ((r & mask) | (d & !mask)) as u16
}

/// Branchless constant-time Barrett reduction `a mod 3329` for any `a: u32`.
/// Uses zero hardware `/` or `%` instructions and zero secret branches.
#[inline(always)]
fn mlkem_barrett_reduce(a: u32) -> u16 {
    const BARRETT_M: u64 = 1_290_167; // floor(2^32 / 3329)
    let q_hat = (((a as u64) * BARRETT_M) >> 32) as u32;
    let r = a - q_hat * MLKEM_Q;
    mlkem_cond_sub_q(r)
}

#[inline(always)]
fn mlkem_add_q(a: u16, b: u16) -> u16 {
    mlkem_cond_sub_q((a as u32) + (b as u32))
}

#[inline(always)]
fn mlkem_sub_q(a: u16, b: u16) -> u16 {
    mlkem_cond_sub_q((a as u32) + MLKEM_Q - (b as u32))
}

#[inline(always)]
fn mlkem_mul_q(a: u16, b: u16) -> u16 {
    mlkem_barrett_reduce((a as u32) * (b as u32))
}

fn mlkem_poly_add(a: &MlKemPoly, b: &MlKemPoly) -> MlKemPoly {
    let mut out = [0u16; MLKEM_N];
    for i in 0..MLKEM_N {
        out[i] = mlkem_add_q(a[i], b[i]);
    }
    out
}

fn mlkem_poly_sub(a: &MlKemPoly, b: &MlKemPoly) -> MlKemPoly {
    let mut out = [0u16; MLKEM_N];
    for i in 0..MLKEM_N {
        out[i] = mlkem_sub_q(a[i], b[i]);
    }
    out
}

/// Constant-time NIST FIPS 203 Algorithm 9: Cooley–Tukey forward NTT over Z_3329[X]/(X^256 + 1).
pub fn mlkem_ntt(f: &MlKemPoly) -> MlKemPoly {
    let mut a = *f;
    let mut i = 1usize;
    let mut len = 128usize;
    while len >= 2 {
        let mut start = 0usize;
        while start < MLKEM_N {
            let zeta = MLKEM_ZETAS[i];
            i += 1;
            for j in start..(start + len) {
                let t = mlkem_mul_q(zeta, a[j + len]);
                a[j + len] = mlkem_sub_q(a[j], t);
                a[j] = mlkem_add_q(a[j], t);
            }
            start += 2 * len;
        }
        len >>= 1;
    }
    a
}

/// Constant-time NIST FIPS 203 Algorithm 10: Gentleman–Sande inverse NTT over Z_3329[X]/(X^256 + 1).
pub fn mlkem_intt(f_hat: &MlKemPoly) -> MlKemPoly {
    let mut a = *f_hat;
    let mut i = 127usize;
    let mut len = 2usize;
    while len <= 128 {
        let mut start = 0usize;
        while start < MLKEM_N {
            let zeta = MLKEM_ZETAS[i];
            i = i.wrapping_sub(1);
            for j in start..(start + len) {
                let t = a[j];
                a[j] = mlkem_add_q(t, a[j + len]);
                a[j + len] = mlkem_mul_q(zeta, mlkem_sub_q(a[j + len], t));
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    const INV_128: u16 = 3303; // 128^{-1} mod 3329
    for c in a.iter_mut() {
        *c = mlkem_mul_q(*c, INV_128);
    }
    a
}

/// Constant-time NIST FIPS 203 Algorithm 12: BaseCaseMultiply in Z_3329[X]/(X^2 - gamma).
#[inline(always)]
fn mlkem_base_case_mul(a0: u16, a1: u16, b0: u16, b1: u16, gamma: u16) -> (u16, u16) {
    let c0 = mlkem_add_q(
        mlkem_mul_q(a0, b0),
        mlkem_mul_q(mlkem_mul_q(a1, b1), gamma),
    );
    let c1 = mlkem_add_q(mlkem_mul_q(a0, b1), mlkem_mul_q(a1, b0));
    (c0, c1)
}

/// Constant-time NIST FIPS 203 Algorithm 11: MultiplyNTTs.
pub fn mlkem_ntt_mul(f_hat: &MlKemPoly, g_hat: &MlKemPoly) -> MlKemPoly {
    let mut h_hat = [0u16; MLKEM_N];
    for i in 0..128 {
        let (c0, c1) = mlkem_base_case_mul(
            f_hat[2 * i],
            f_hat[2 * i + 1],
            g_hat[2 * i],
            g_hat[2 * i + 1],
            MLKEM_BASECASE_GAMMAS[i],
        );
        h_hat[2 * i] = c0;
        h_hat[2 * i + 1] = c1;
    }
    h_hat
}

/// Constant-time FIPS 203 `Compress_d(x) = round((2^d / 3329) * x) mod 2^d` for `d in 1..=11`.
/// Uses exact Barrett multiplication (`ceil(2^35 / 3329) = 10_321_340`) — zero hardware `/`.
#[inline(always)]
fn mlkem_compress(x: u16, d: usize) -> u16 {
    const COMPRESS_M: u64 = 10_321_340; // ceil(2^35 / 3329), exact for all x < 3329, d <= 11
    let num = ((x as u64) << d) + 1664;
    let q = (num * COMPRESS_M) >> 35;
    let mask = (1u64 << d) - 1;
    (q & mask) as u16
}

#[inline(always)]
fn mlkem_decompress(y: u16, d: usize) -> u16 {
    (((y as u32) * MLKEM_Q + (1u32 << (d - 1))) >> d) as u16
}

fn mlkem_byte_encode(poly: &MlKemPoly, d: usize) -> Vec<u8> {
    let mut out = vec![0u8; 32 * d];
    let mut bit_pos = 0usize;
    for &coeff in poly.iter() {
        let val = coeff as u32;
        for b in 0..d {
            out[bit_pos >> 3] |= (((val >> b) & 1) as u8) << (bit_pos & 7);
            bit_pos += 1;
        }
    }
    out
}

/// FIPS 203 `ByteDecode_d` for `d < 12` (output coefficients strictly `< 2^d < 3329`).
fn mlkem_byte_decode(bytes: &[u8], d: usize) -> MlKemPoly {
    let mut poly = [0u16; MLKEM_N];
    let mut bit_pos = 0usize;
    for coeff in poly.iter_mut() {
        let mut val = 0u32;
        for b in 0..d {
            let bit = (bytes[bit_pos >> 3] >> (bit_pos & 7)) & 1;
            val |= (bit as u32) << b;
            bit_pos += 1;
        }
        *coeff = val as u16;
    }
    poly
}

/// FIPS 203 `ByteDecode_12` with mandatory modulus validation (`0 <= coeff < 3329`).
/// Returns `Err` if any decoded 12-bit coefficient is `>= 3329` (FIPS 203 §7.2 encapsulation-key check).
fn mlkem_byte_decode_12_checked(bytes: &[u8]) -> Result<MlKemPoly, String> {
    if bytes.len() != 384 {
        return Err(format!(
            "MLKEM invalid 12-bit polynomial byte length {} (expected 384)",
            bytes.len()
        ));
    }
    let mut poly = [0u16; MLKEM_N];
    for i in 0..128 {
        let b0 = bytes[3 * i] as u16;
        let b1 = bytes[3 * i + 1] as u16;
        let b2 = bytes[3 * i + 2] as u16;
        let d0 = b0 | ((b1 & 0x0f) << 8);
        let d1 = (b1 >> 4) | (b2 << 4);
        if (d0 as u32) >= MLKEM_Q || (d1 as u32) >= MLKEM_Q {
            return Err(format!(
                "MLKEM malformed key: 12-bit coefficient >= {MLKEM_Q} (modulus validation failed)"
            ));
        }
        poly[2 * i] = d0;
        poly[2 * i + 1] = d1;
    }
    Ok(poly)
}

/// FIPS 203 Algorithm 8: `SamplePolyCBD_eta(PRF_eta(seed, nonce))` using SHAKE256.
fn mlkem_sample_cbd(seed: &[u8; 32], nonce: u8, eta: usize) -> MlKemPoly {
    let mut prf_in = [0u8; 33];
    prf_in[..32].copy_from_slice(seed);
    prf_in[32] = nonce;
    let buf = shake256_xof(&prf_in, 64 * eta);

    let mut poly = [0u16; MLKEM_N];
    for i in 0..MLKEM_N {
        let mut a = 0u16;
        let mut b = 0u16;
        for j in 0..eta {
            let bit_a = 2 * i * eta + j;
            let bit_b = 2 * i * eta + eta + j;
            a += ((buf[bit_a >> 3] >> (bit_a & 7)) & 1) as u16;
            b += ((buf[bit_b >> 3] >> (bit_b & 7)) & 1) as u16;
        }
        poly[i] = mlkem_sub_q(a, b);
    }
    poly
}

/// FIPS 203 Algorithm 7: `SampleNTT(XOF(rho, j, i))` using SHAKE128 rejection sampling (`d1, d2 < 3329`).
fn mlkem_sample_ntt(rho: &[u8; 32], i: u8, j: u8) -> MlKemPoly {
    let mut xof_in = [0u8; 34];
    xof_in[..32].copy_from_slice(rho);
    xof_in[32] = j;
    xof_in[33] = i;
    let mut stream = Shake128Stream::new(&xof_in);

    let mut poly = [0u16; MLKEM_N];
    let mut count = 0usize;
    while count < MLKEM_N {
        let b = stream.next_3_bytes();
        let d1 = (b[0] as u16) | (((b[1] as u16) & 0x0f) << 8);
        let d2 = ((b[1] as u16) >> 4) | ((b[2] as u16) << 4);
        if (d1 as u32) < MLKEM_Q {
            poly[count] = d1;
            count += 1;
        }
        if count < MLKEM_N && (d2 as u32) < MLKEM_Q {
            poly[count] = d2;
            count += 1;
        }
    }
    poly
}

/// FIPS 203 `G(c) = SHA3-512(c) -> (32 bytes, 32 bytes)`.
fn mlkem_g(input: &[u8]) -> ([u8; 32], [u8; 32]) {
    let digest = sha3_512_bytes(input);
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    a.copy_from_slice(&digest[..32]);
    b.copy_from_slice(&digest[32..]);
    (a, b)
}

/// FIPS 203 `J(z || c) = SHAKE256(z || c, 32)`.
fn mlkem_j(z: &[u8; 32], ct: &[u8]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + ct.len());
    buf.extend_from_slice(z);
    buf.extend_from_slice(ct);
    let raw = shake256_xof(&buf, 32);
    let mut out = [0u8; 32];
    out.copy_from_slice(&raw);
    out
}

/// FIPS 203 Algorithm 14: `K-PKE.Encrypt(ek_PKE, m, r)` with mandatory `ek` modulus validation.
fn mlkem_pke_encrypt(
    params: MlKemParams,
    pk: &[u8],
    m: &[u8; 32],
    r: &[u8; 32],
) -> Result<Vec<u8>, String> {
    let k = params.k;
    let mut t_hat = Vec::with_capacity(k);
    for i in 0..k {
        t_hat.push(mlkem_byte_decode_12_checked(&pk[384 * i..384 * (i + 1)])?);
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&pk[384 * k..384 * k + 32]);

    let mut n_ctr = 0u8;
    let mut y_hat = Vec::with_capacity(k);
    for _ in 0..k {
        let yi = mlkem_sample_cbd(r, n_ctr, params.eta1);
        y_hat.push(mlkem_ntt(&yi));
        n_ctr += 1;
    }
    let mut e1 = Vec::with_capacity(k);
    for _ in 0..k {
        e1.push(mlkem_sample_cbd(r, n_ctr, params.eta2));
        n_ctr += 1;
    }
    let e2 = mlkem_sample_cbd(r, n_ctr, params.eta2);

    // u = NTT^{-1}(A_hat^T o y_hat) + e1
    let mut u = vec![[0u16; MLKEM_N]; k];
    for i in 0..k {
        let mut acc_hat = [0u16; MLKEM_N];
        for j in 0..k {
            let a_ji = mlkem_sample_ntt(&rho, j as u8, i as u8);
            let prod = mlkem_ntt_mul(&a_ji, &y_hat[j]);
            acc_hat = mlkem_poly_add(&acc_hat, &prod);
        }
        let u_i = mlkem_intt(&acc_hat);
        u[i] = mlkem_poly_add(&u_i, &e1[i]);
    }

    // mu = Decompress_1(ByteDecode_1(m))
    let m_poly = mlkem_byte_decode(m, 1);
    let mut mu = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        mu[idx] = mlkem_decompress(m_poly[idx], 1);
    }

    // v = NTT^{-1}(t_hat^T o y_hat) + e2 + mu
    let mut ty_hat = [0u16; MLKEM_N];
    for i in 0..k {
        let prod = mlkem_ntt_mul(&t_hat[i], &y_hat[i]);
        ty_hat = mlkem_poly_add(&ty_hat, &prod);
    }
    let v = mlkem_poly_add(&mlkem_poly_add(&mlkem_intt(&ty_hat), &e2), &mu);

    let mut ct = Vec::with_capacity(params.ct_len());
    for i in 0..k {
        let mut u_comp = [0u16; MLKEM_N];
        for idx in 0..MLKEM_N {
            u_comp[idx] = mlkem_compress(u[i][idx], params.du);
        }
        ct.extend_from_slice(&mlkem_byte_encode(&u_comp, params.du));
    }
    let mut v_comp = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        v_comp[idx] = mlkem_compress(v[idx], params.dv);
    }
    ct.extend_from_slice(&mlkem_byte_encode(&v_comp, params.dv));
    Ok(ct)
}

/// Deterministic NIST FIPS 203 `ML-KEM.KeyGen_internal(d, z)`.
pub fn mlkem_keygen_deterministic(
    level: i128,
    d: &[u8; 32],
    z: &[u8; 32],
) -> Result<(Vec<u8>, Vec<u8>), String> {
    let params = MlKemParams::from_level(level)?;
    let k = params.k;

    let mut g_in = [0u8; 33];
    g_in[..32].copy_from_slice(d);
    g_in[32] = k as u8;
    let (rho, sigma) = mlkem_g(&g_in);

    let mut n_ctr = 0u8;
    let mut s_hat = Vec::with_capacity(k);
    for _ in 0..k {
        let si = mlkem_sample_cbd(&sigma, n_ctr, params.eta1);
        s_hat.push(mlkem_ntt(&si));
        n_ctr += 1;
    }
    let mut e_hat = Vec::with_capacity(k);
    for _ in 0..k {
        let ei = mlkem_sample_cbd(&sigma, n_ctr, params.eta1);
        e_hat.push(mlkem_ntt(&ei));
        n_ctr += 1;
    }

    // t_hat = A_hat o s_hat + e_hat
    let mut pk = Vec::with_capacity(params.pk_len());
    for i in 0..k {
        let mut acc = e_hat[i];
        for j in 0..k {
            let a_ij = mlkem_sample_ntt(&rho, i as u8, j as u8);
            let prod = mlkem_ntt_mul(&a_ij, &s_hat[j]);
            acc = mlkem_poly_add(&acc, &prod);
        }
        pk.extend_from_slice(&mlkem_byte_encode(&acc, 12));
    }
    pk.extend_from_slice(&rho);

    let h_pk = sha3_256_bytes(&pk);
    let mut sk = Vec::with_capacity(384 * k + pk.len() + 64);
    for i in 0..k {
        sk.extend_from_slice(&mlkem_byte_encode(&s_hat[i], 12));
    }
    sk.extend_from_slice(&pk);
    sk.extend_from_slice(&h_pk);
    sk.extend_from_slice(z);

    Ok((pk, sk))
}

pub fn mlkem_keygen(level: i128, rng: &mut impl RngCore) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut d = [0u8; 32];
    let mut z = [0u8; 32];
    rng.fill_bytes(&mut d);
    rng.fill_bytes(&mut z);
    mlkem_keygen_deterministic(level, &d, &z)
}

/// Deterministic NIST FIPS 203 `ML-KEM.Encaps_internal(ek, m)` with mandatory `ek` modulus check.
pub fn mlkem_encaps_deterministic(pk: &[u8], m: &[u8; 32]) -> Result<(Vec<u8>, Vec<u8>), String> {
    let params = MlKemParams::from_pk_len(pk.len())?;

    // Mandatory FIPS 203 §7.2 encapsulation-key modulus check before hashing/encrypting.
    for i in 0..params.k {
        let _ = mlkem_byte_decode_12_checked(&pk[384 * i..384 * (i + 1)])?;
    }

    let h_pk = sha3_256_bytes(pk);
    let mut g_in = [0u8; 64];
    g_in[..32].copy_from_slice(m);
    g_in[32..].copy_from_slice(&h_pk);
    let (k_shared, r) = mlkem_g(&g_in);

    let ct = mlkem_pke_encrypt(params, pk, m, &r)?;
    Ok((ct, k_shared.to_vec()))
}

pub fn mlkem_encaps(pk: &[u8], rng: &mut impl RngCore) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut m = [0u8; 32];
    rng.fill_bytes(&mut m);
    mlkem_encaps_deterministic(pk, &m)
}

pub fn mlkem_decaps(sk: &[u8], ct: &[u8]) -> Result<Vec<u8>, String> {
    let params = MlKemParams::from_sk_len(sk.len())?;
    if ct.len() != params.ct_len() {
        return Err(format!(
            "MLKEM invalid ciphertext length {} (expected {})",
            ct.len(),
            params.ct_len()
        ));
    }
    let k = params.k;
    let s_bytes_len = 384 * k;
    let pk_len = params.pk_len();

    let mut s_hat = Vec::with_capacity(k);
    for i in 0..k {
        s_hat.push(mlkem_byte_decode_12_checked(&sk[384 * i..384 * (i + 1)])?);
    }
    let pk = &sk[s_bytes_len..s_bytes_len + pk_len];
    let h_pk = &sk[s_bytes_len + pk_len..s_bytes_len + pk_len + 32];
    if ct_eq_bytes(&sha3_256_bytes(pk), h_pk) == 0 {
        return Err("MLKEM malformed decapsulation key: H(ek) mismatch".to_string());
    }
    let mut z = [0u8; 32];
    z.copy_from_slice(&sk[s_bytes_len + pk_len + 32..s_bytes_len + pk_len + 64]);

    // Decompress ciphertext (u', v')
    let u_chunk = 32 * params.du;
    let mut u_prime = Vec::with_capacity(k);
    for i in 0..k {
        let raw = mlkem_byte_decode(&ct[i * u_chunk..(i + 1) * u_chunk], params.du);
        let mut poly = [0u16; MLKEM_N];
        for idx in 0..MLKEM_N {
            poly[idx] = mlkem_decompress(raw[idx], params.du);
        }
        u_prime.push(poly);
    }
    let v_raw = mlkem_byte_decode(&ct[k * u_chunk..], params.dv);
    let mut v_prime = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        v_prime[idx] = mlkem_decompress(v_raw[idx], params.dv);
    }

    // w = v' - NTT^{-1}(s_hat^T o NTT(u'))
    let mut s_dot_u_hat = [0u16; MLKEM_N];
    for i in 0..k {
        let u_hat_i = mlkem_ntt(&u_prime[i]);
        let prod = mlkem_ntt_mul(&s_hat[i], &u_hat_i);
        s_dot_u_hat = mlkem_poly_add(&s_dot_u_hat, &prod);
    }
    let w = mlkem_poly_sub(&v_prime, &mlkem_intt(&s_dot_u_hat));
    let mut m_bits = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        m_bits[idx] = mlkem_compress(w[idx], 1);
    }
    let m_prime_vec = mlkem_byte_encode(&m_bits, 1);
    let mut m_prime = [0u8; 32];
    m_prime.copy_from_slice(&m_prime_vec);

    // FO transform: re-encrypt and constant-time implicit rejection (zero branch on c == c')
    let mut g_in = [0u8; 64];
    g_in[..32].copy_from_slice(&m_prime);
    g_in[32..].copy_from_slice(h_pk);
    let (k_prime, r_prime) = mlkem_g(&g_in);
    let ct_prime = mlkem_pke_encrypt(params, pk, &m_prime, &r_prime)?;
    let k_bar = mlkem_j(&z, ct);

    let eq_mask = ct_eq_bytes(ct, &ct_prime);
    let mut ss = vec![0u8; 32];
    for i in 0..32 {
        ss[i] = ct_select_u8(eq_mask, k_prime[i], k_bar[i]);
    }
    Ok(ss)
}

fn encode_hash_inputs(args: &[Value]) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    for a in args {
        buf.extend_from_slice(&value_to_bytes_compact(a)?);
    }
    Ok(buf)
}

// ---------------------------------------------------------------------------
// Concrete Ristretto255 SigmaBullets: Schnorr Sigma Proofs + Bulletproofs IPA
// ---------------------------------------------------------------------------

/// `sqrt(-1) = 2^((p-1)/4) mod (2^255 - 19)` in `Fp25519`.
fn fp25519_sqrt_m1() -> Fp25519 {
    static SQRT_M1: OnceLock<Fp25519> = OnceLock::new();
    *SQRT_M1.get_or_init(|| {
        Fp25519::from_u64x4([
            0xc4ee_1b27_4a0e_a0b0,
            0x2f43_1806_ad2f_e478,
            0x2b4d_0099_3dfb_d7a7,
            0x2b83_2480_4fc1_df0b,
        ])
    })
}

/// Compute `z^((p - 5) / 8) = z^(2^252 - 3) mod (2^255 - 19)`.
fn fp25519_pow_p_minus_5_div_8(z: Fp25519) -> Fp25519 {
    // (p - 5) / 8 = 2^252 - 3
    const EXP: [u64; 4] = [
        0xffff_ffff_ffff_fffd,
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
        0x0fff_ffff_ffff_ffff,
    ];
    let mut acc = Fp25519::ONE;
    let mut base = z;
    for limb in EXP {
        for bit in 0..64 {
            if ((limb >> bit) & 1) == 1 {
                acc = acc.mul(base);
            }
            base = base.sqr();
        }
    }
    acc
}

/// RFC 8032 §5.1.3 square root of `u / v mod (2^255 - 19)`.
fn fp25519_sqrt_ratio_i(u: Fp25519, v: Fp25519) -> (bool, Fp25519) {
    let v3 = v.sqr().mul(v);
    let v7 = v3.sqr().mul(v);
    let uv3 = u.mul(v3);
    let uv7 = u.mul(v7);
    let mut x = uv3.mul(fp25519_pow_p_minus_5_div_8(uv7));
    let vx2 = v.mul(x.sqr());
    if vx2 == u {
        (true, x)
    } else if vx2 == u.neg() {
        x = x.mul(fp25519_sqrt_m1());
        (true, x)
    } else {
        (false, Fp25519::ZERO)
    }
}

/// Canonical 32-byte RFC 8032 compressed point encoding for `EdExt`.
fn ed_encode_point(p: EdExt) -> [u8; 32] {
    let (x, y) = p.to_affine();
    let y_limbs = y.to_canonical_u64x4();
    let x_limbs = x.to_canonical_u64x4();
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&y_limbs[i].to_le_bytes());
    }
    out[31] |= ((x_limbs[0] & 1) as u8) << 7;
    out
}

/// Decode a 32-byte compressed point and strictly verify on-curve AND prime-order-`l` subgroup membership.
fn ed_decode_point_subgroup(bytes: &[u8]) -> Result<EdExt, String> {
    if bytes.len() != 32 {
        return Err(format!("expected 32-byte Ristretto255 point, got {}", bytes.len()));
    }
    let key: [u8; 32] = bytes.try_into().unwrap();
    if let Some(hit) = ED_DECODE_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return Ok(hit);
    }
    let sign = (key[31] >> 7) & 1;
    let mut y_bytes = key;
    y_bytes[31] &= 0x7f;

    let mut y_limbs = [0u64; 4];
    for i in 0..4 {
        y_limbs[i] = u64::from_le_bytes(y_bytes[i * 8..(i + 1) * 8].try_into().unwrap());
    }
    // Check y < p = 2^255 - 19
    let mut ge_p = true;
    for i in (0..4).rev() {
        if y_limbs[i] < ED25519_P[i] {
            ge_p = false;
            break;
        } else if y_limbs[i] > ED25519_P[i] {
            break;
        }
    }
    if ge_p {
        return Err("non-canonical y coordinate >= p".to_string());
    }

    let y = Fp25519::from_u64x4(y_limbs);
    let y2 = y.sqr();
    let u = y2.sub(Fp25519::ONE);
    let v = Fp25519::D.mul(y2).add(Fp25519::ONE);
    let (ok, mut x) = fp25519_sqrt_ratio_i(u, v);
    if !ok {
        return Err("point is not on Ed25519/Ristretto255 curve".to_string());
    }
    let x_canon = x.to_canonical_u64x4();
    if x_canon == [0, 0, 0, 0] && sign == 1 {
        return Err("non-canonical sign bit for x == 0".to_string());
    }
    if ((x_canon[0] & 1) as u8) != sign {
        x = x.neg();
    }

    let pt = EdExt::from_affine(x, y);
    // Strict prime-order-l subgroup check: l * P == identity
    let l_p = pt.mul_scalar(&ED25519_L);
    if !(l_p.x == Fp25519::ZERO && l_p.y == l_p.z && l_p.z != Fp25519::ZERO) {
        return Err("point failed prime-order-l subgroup membership check".to_string());
    }
    ED_DECODE_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= ED_POINT_CACHE_CAP {
            map.clear();
        }
        map.insert(key, pt);
    });
    Ok(pt)
}

/// Nothing-up-my-sleeve SHA-256 hash-to-curve into the prime-order-`l` Ristretto255 subgroup.
fn hash_to_ristretto_point(domain: &[u8]) -> EdExt {
    for ctr in 0u32..=u32::MAX {
        let mut h = Sha256::new();
        h.update(domain);
        h.update(ctr.to_le_bytes());
        let mut y_bytes: [u8; 32] = h.finalize().into();
        y_bytes[31] &= 0x7f;

        let mut y_limbs = [0u64; 4];
        for i in 0..4 {
            y_limbs[i] = u64::from_le_bytes(y_bytes[i * 8..(i + 1) * 8].try_into().unwrap());
        }
        let y = Fp25519::from_u64x4(y_limbs);
        let y2 = y.sqr();
        let u = y2.sub(Fp25519::ONE);
        let v = Fp25519::D.mul(y2).add(Fp25519::ONE);
        let (ok, x) = fp25519_sqrt_ratio_i(u, v);
        if ok {
            // Multiply by cofactor 8 to project strictly into the prime-order-l subgroup.
            let cleared = EdExt::from_affine(x, y).double().double().double();
            let (cx, cy) = cleared.to_affine();
            if !(cx == Fp25519::ZERO && cy == Fp25519::ONE) {
                return cleared;
            }
        }
    }
    unreachable!("SHA-256 hash-to-Ristretto255 always succeeds")
}

fn hash_to_ristretto_scalar(domain: &[u8], parts: &[&[u8]]) -> BigInt {
    let mut h = Sha256::new();
    h.update(domain);
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    let digest = h.finalize();
    mod_norm(&BigInt::from_bytes_le(Sign::Plus, &digest), &ristretto_order())
}

fn ed_mul_bigint(pt: EdExt, s: &BigInt) -> EdExt {
    let k = bigint_to_u64x4_mod(s, &ed25519_params().l, &ED25519_L);
    pt.mul_scalar(&k)
}

fn ed_mul_base_bigint(s: &BigInt) -> EdExt {
    let k = bigint_to_u64x4_mod(s, &ed25519_params().l, &ED25519_L);
    ed_mul_base(&k)
}

fn sigma_pedersen_h() -> EdExt {
    static H_GEN: OnceLock<EdExt> = OnceLock::new();
    *H_GEN.get_or_init(|| hash_to_ristretto_point(b"ProofOven::SigmaBullets::Pedersen::H"))
}

fn sigma_ipa_u() -> EdExt {
    static U_GEN: OnceLock<EdExt> = OnceLock::new();
    *U_GEN.get_or_init(|| hash_to_ristretto_point(b"ProofOven::SigmaBullets::IPA::U"))
}

pub(crate) fn ed_encode_value_point(v: &Value) -> Result<[u8; 32], String> {
    let pt = EdPoint::from_value(v)?;
    Ok(ed_encode_point(pt.0))
}

pub(crate) fn ed_decode_subgroup_to_value(bytes: &[u8]) -> Result<Value, String> {
    let pt = ed_decode_point_subgroup(bytes)?;
    Ok(EdPoint(pt).to_value())
}

pub(crate) fn hash_to_ristretto_value(domain: &[u8]) -> Value {
    let pt = if domain == b"ProofOven::SigmaBullets::Pedersen::H" {
        sigma_pedersen_h()
    } else if domain == b"ProofOven::SigmaBullets::IPA::U" {
        sigma_ipa_u()
    } else {
        hash_to_ristretto_point(domain)
    };
    EdPoint(pt).to_value()
}

fn sigma_ipa_generators(n: usize) -> (Vec<EdExt>, Vec<EdExt>) {
    let mut gs = Vec::with_capacity(n);
    let mut hs = Vec::with_capacity(n);
    for i in 0..n {
        gs.push(hash_to_ristretto_point(
            format!("ProofOven::SigmaBullets::IPA::G::{i}").as_bytes(),
        ));
        hs.push(hash_to_ristretto_point(
            format!("ProofOven::SigmaBullets::IPA::H::{i}").as_bytes(),
        ));
    }
    (gs, hs)
}

/// Concrete Ristretto255 Pedersen scalar commitment `C = v * G + r * H`.
pub fn sigma_pedersen_commit(v: &BigInt, r: &BigInt) -> Value {
    let pt = ed_mul_base_bigint(v).add(ed_mul_bigint(sigma_pedersen_h(), r));
    let (x, y) = pt.to_affine();
    make_ristretto_point(x.to_bigint(), y.to_bigint())
}

/// Concrete Ristretto255 Schnorr Sigma Proof of Knowledge (Fiat-Shamir via SHA-256).
///
/// Proves knowledge of witness scalar `w` such that `Y = w * G` bound to `(tag, stmt)`:
/// - `R = k * G`
/// - `c = H("ProofOven::SigmaBullets::Schnorr::chal" || tag || stmt || Y || R) mod l`
/// - `z = k + c * w mod l`
fn build_zkp_proof(tag: &str, stmt: &Value, wit: &Value) -> Result<Value, String> {
    let stmt_bytes = value_to_bytes_compact(stmt)?;
    let wit_bytes = value_to_bytes_compact(wit)?;
    let l = ristretto_order();

    let mut w = hash_to_ristretto_scalar(
        b"ProofOven::SigmaBullets::Schnorr::wit",
        &[tag.as_bytes(), &stmt_bytes, &wit_bytes],
    );
    if w.is_zero() {
        w = BigInt::one();
    }
    let y_pt = ed_mul_base_bigint(&w);
    let y_bytes = ed_encode_point(y_pt);

    let mut k = hash_to_ristretto_scalar(
        b"ProofOven::SigmaBullets::Schnorr::nonce",
        &[tag.as_bytes(), &stmt_bytes, &wit_bytes, &y_bytes],
    );
    if k.is_zero() {
        k = BigInt::one();
    }
    let r_pt = ed_mul_base_bigint(&k);
    let r_bytes = ed_encode_point(r_pt);

    let c = hash_to_ristretto_scalar(
        b"ProofOven::SigmaBullets::Schnorr::chal",
        &[tag.as_bytes(), &stmt_bytes, &y_bytes, &r_bytes],
    );
    let z = mod_norm(&(k + &c * &w), &l);

    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ZKProof".to_string()));
    m.insert(
        "scheme".to_string(),
        Value::Str("SigmaBullets-Ristretto255-Schnorr".to_string()),
    );
    m.insert("tag".to_string(), Value::Str(tag.to_string()));
    m.insert("public_key".to_string(), Value::Bytes(y_bytes.to_vec()));
    m.insert("commit".to_string(), Value::Bytes(r_bytes.to_vec()));
    m.insert(
        "challenge".to_string(),
        Value::Bytes(bigint_to_le_bytes_fixed(&c, 32)),
    );
    m.insert(
        "response".to_string(),
        Value::Bytes(bigint_to_le_bytes_fixed(&z, 32)),
    );
    m.insert("stmt_hash".to_string(), Value::Bytes(sha256_bytes(&stmt_bytes)));
    Ok(Value::Map(m))
}

/// Verify a concrete Ristretto255 Schnorr Sigma Proof:
/// 1. Validates prime-order subgroup membership of `Y` and `R`.
/// 2. Recomputes SHA-256 Fiat-Shamir challenge `c`.
/// 3. Checks the exact Ristretto255 group equation `z * G == R + c * Y`.
fn verify_dleq_proof(
    d_r: &Value,
    pi_s: &Value,
    explicit_tag: Option<&str>,
) -> Result<bool, String> {
    let (Value::Map(dm), Value::Map(pm)) = (d_r, pi_s) else {
        return Ok(false);
    };
    if !matches!(dm.get("__type"), Some(Value::Str(t)) if t == "ThresholdPartialDec")
        || !matches!(pm.get("__type"), Some(Value::Str(t)) if t == "DLEQProof")
    {
        return Ok(false);
    }
    let Some(Value::Str(curve)) = dm.get("curve") else {
        return Ok(false);
    };
    if pm.get("curve").and_then(|v| v.as_str().ok()) != Some(curve.as_str()) {
        return Ok(false);
    }
    let expected_tag = explicit_tag
        .or_else(|| pm.get("tag").and_then(|v| v.as_str().ok()))
        .unwrap_or("threshold_exp/partial_dec");
    if pm.get("tag").and_then(|v| v.as_str().ok()) != Some(expected_tag) {
        return Ok(false);
    }
    let (Some(c1), Some(share), Some(pk_share), Some(a1), Some(a2), Some(c_val), Some(z_val)) = (
        dm.get("c1"),
        dm.get("share"),
        dm.get("pk_share"),
        pm.get("a1"),
        pm.get("a2"),
        pm.get("challenge"),
        pm.get("response"),
    ) else {
        return Ok(false);
    };
    for pt in [c1, share, pk_share, a1, a2] {
        if ec_curve_name(pt) != Some(curve.as_str()) || !ec_is_on_curve(pt).unwrap_or(false) {
            return Ok(false);
        }
    }
    let g = curve_generator(curve);
    let Ok(c_expected) =
        threshold_exp_dleq_challenge(expected_tag, curve, &g, pk_share, c1, share, a1, a2)
    else {
        return Ok(false);
    };
    let Ok(c) = value_to_bigint(c_val) else {
        return Ok(false);
    };
    let Ok(z) = value_to_bigint(z_val) else {
        return Ok(false);
    };
    if c != c_expected {
        return Ok(false);
    }
    let Ok(lhs1) = ec_scalar_mul(&g, &z) else {
        return Ok(false);
    };
    let Ok(rhs1) = ec_add(a1, &ec_scalar_mul(pk_share, &c)?) else {
        return Ok(false);
    };
    let Ok(lhs2) = ec_scalar_mul(c1, &z) else {
        return Ok(false);
    };
    let Ok(rhs2) = ec_add(a2, &ec_scalar_mul(share, &c)?) else {
        return Ok(false);
    };
    Ok(ec_points_equal(&lhs1, &rhs1) && ec_points_equal(&lhs2, &rhs2))
}

fn verify_zkp_proof(tag: &str, stmt: &Value, proof: &Value) -> Result<bool, String> {
    let Value::Map(m) = proof else {
        return Ok(false);
    };
    if matches!(m.get("__type"), Some(Value::Str(t)) if t == "DLEQProof") {
        let d_r_opt = match stmt {
            Value::Map(sm)
                if matches!(sm.get("__type"), Some(Value::Str(t)) if t == "ThresholdPartialDec") =>
            {
                Some(stmt)
            }
            Value::Tuple(xs) => xs.iter().find(|v| {
                matches!(
                    v,
                    Value::Map(sm)
                        if matches!(sm.get("__type"), Some(Value::Str(t)) if t == "ThresholdPartialDec")
                )
            }),
            _ => None,
        };
        return match d_r_opt {
            Some(d_r) => verify_dleq_proof(d_r, proof, None),
            None => Ok(false),
        };
    }
    if !matches!(m.get("__type"), Some(Value::Str(t)) if t == "ZKProof") {
        return Ok(false);
    }
    let Some(Value::Str(ptag)) = m.get("tag") else {
        return Ok(false);
    };
    if ptag != tag {
        return Ok(false);
    }
    let stmt_bytes = value_to_bytes_compact(stmt)?;
    let expected_stmt_hash = sha256_bytes(&stmt_bytes);
    if m.get("stmt_hash").and_then(|v| v.as_bytes().ok()).as_deref()
        != Some(expected_stmt_hash.as_slice())
    {
        return Ok(false);
    }

    let Ok(y_bytes) = m.get("public_key").ok_or(()).and_then(|v| v.as_bytes().map_err(|_| ())) else {
        return Ok(false);
    };
    let Ok(r_bytes) = m.get("commit").ok_or(()).and_then(|v| v.as_bytes().map_err(|_| ())) else {
        return Ok(false);
    };
    let Ok(c_bytes) = m.get("challenge").ok_or(()).and_then(|v| v.as_bytes().map_err(|_| ())) else {
        return Ok(false);
    };
    let Ok(z_bytes) = m.get("response").ok_or(()).and_then(|v| v.as_bytes().map_err(|_| ())) else {
        return Ok(false);
    };
    if c_bytes.len() != 32 || z_bytes.len() != 32 {
        return Ok(false);
    }

    let Ok(y_pt) = ed_decode_point_subgroup(&y_bytes) else {
        return Ok(false);
    };
    let Ok(r_pt) = ed_decode_point_subgroup(&r_bytes) else {
        return Ok(false);
    };

    let c_expected = hash_to_ristretto_scalar(
        b"ProofOven::SigmaBullets::Schnorr::chal",
        &[tag.as_bytes(), &stmt_bytes, &y_bytes, &r_bytes],
    );
    if bigint_to_le_bytes_fixed(&c_expected, 32) != c_bytes {
        return Ok(false);
    }

    let l = ristretto_order();
    let z = BigInt::from_bytes_le(Sign::Plus, &z_bytes);
    if z >= l {
        return Ok(false);
    }

    // Real Ristretto255 Schnorr verification: z * G == R + c * Y
    let lhs = ed_encode_point(ed_mul_base_bigint(&z));
    let rhs = ed_encode_point(r_pt.add(ed_mul_bigint(y_pt, &c_expected)));
    Ok(lhs == rhs)
}

fn parse_ristretto_point_or_bytes(v: &Value, label: &str) -> Result<(EdExt, [u8; 32]), String> {
    if is_ec_point(v) {
        if ec_curve_name(v) != Some("Ristretto255") {
            return Err(format!("{label} must be a Ristretto255 point"));
        }
        if !ec_is_on_curve(v)? {
            return Err(format!("{label} failed Ristretto255 curve/subgroup check"));
        }
        let Value::Map(m) = v else {
            unreachable!();
        };
        let x = Fp25519::from_value(m.get("x").ok_or("missing x")?)?;
        let y = Fp25519::from_value(m.get("y").ok_or("missing y")?)?;
        let pt = EdExt::from_affine(x, y);
        let enc = ed_encode_point(pt);
        return Ok((pt, enc));
    }
    if let Value::Bytes(bs) = v {
        if bs.len() == 32 {
            let pt = ed_decode_point_subgroup(bs)
                .map_err(|e| format!("{label} invalid 32-byte Ristretto255 point: {e}"))?;
            let enc = ed_encode_point(pt);
            return Ok((pt, enc));
        }
    }
    Err(format!(
        "{label} must be a Ristretto255 point or 32-byte encoded subgroup point"
    ))
}

/// Encode a validated Ristretto255 `ECPoint` into its 32-byte little-endian RFC 8032 representation
/// matching the `public_key` / `commit` encoding used in `ZKProof` maps.
pub fn ristretto_point_to_zkp_bytes(v: &Value) -> Result<[u8; 32], String> {
    let (_, enc) = parse_ristretto_point_or_bytes(v, "Ristretto255 point")?;
    Ok(enc)
}

fn parse_ristretto_scalar_val(v: &Value, l: &BigInt, label: &str) -> Result<BigInt, String> {
    match v {
        Value::Bytes(bs) => {
            if bs.len() != 32 {
                return Err(format!("{label} bytes must be 32 bytes (got {})", bs.len()));
            }
            let s = BigInt::from_bytes_le(Sign::Plus, bs);
            if &s >= l {
                return Err(format!("{label} scalar out of range (>= group order)"));
            }
            Ok(s)
        }
        Value::Int(_) | Value::BigInt(_) => Ok(mod_norm(&value_to_bigint(v)?, l)),
        _ => Err(format!("{label} must be an integer or 32-byte LE scalar")),
    }
}

/// Honest-Verifier Zero-Knowledge (HVZK) Schnorr simulator over Ristretto255.
///
/// Samples random challenge `c <-$ Z_l \ {0}` and response `z <-$ Z_l`, then computes
/// `R = z * G - c * pk` without requiring any secret witness. The resulting transcript
/// satisfies `z * G == R + c * pk`.
pub fn sim_prove_zkp_call(pos_args: &[Value], rng: &mut impl RngCore) -> Result<Value, String> {
    let (tag, stmt, pk_val) = match pos_args.len() {
        2 => ("sigma".to_string(), &pos_args[0], &pos_args[1]),
        3 => {
            let t = match &pos_args[0] {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            (t, &pos_args[1], &pos_args[2])
        }
        _ => {
            return Err(
                "ZKP.sim_prove expects (stmt, pk) or (domain, stmt, pk) without a witness"
                    .to_string(),
            );
        }
    };

    let (y_pt, y_bytes) = parse_ristretto_point_or_bytes(pk_val, "ZKP.sim_prove pk")?;
    let stmt_bytes = value_to_bytes_compact(stmt)?;
    let l = ristretto_order();

    let mut c_buf = [0u8; 32];
    rng.fill_bytes(&mut c_buf);
    let mut c = mod_norm(&BigInt::from_bytes_le(Sign::Plus, &c_buf), &l);
    if c.is_zero() {
        c = BigInt::one();
    }

    let mut z_buf = [0u8; 32];
    rng.fill_bytes(&mut z_buf);
    let z = mod_norm(&BigInt::from_bytes_le(Sign::Plus, &z_buf), &l);

    // Compute R = z * G - c * Y so z * G == R + c * Y holds identically without witness knowledge.
    let z_g = ed_mul_base_bigint(&z);
    let c_y = ed_mul_bigint(y_pt, &c);
    let r_pt = z_g.add(c_y.neg());
    let r_bytes = ed_encode_point(r_pt);

    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ZKProof".to_string()));
    m.insert(
        "scheme".to_string(),
        Value::Str("SigmaBullets-Ristretto255-Schnorr-HVZK-Sim".to_string()),
    );
    m.insert("simulated".to_string(), Value::Bool(true));
    m.insert("tag".to_string(), Value::Str(tag));
    m.insert("public_key".to_string(), Value::Bytes(y_bytes.to_vec()));
    m.insert("commit".to_string(), Value::Bytes(r_bytes.to_vec()));
    m.insert(
        "challenge".to_string(),
        Value::Bytes(bigint_to_le_bytes_fixed(&c, 32)),
    );
    m.insert(
        "response".to_string(),
        Value::Bytes(bigint_to_le_bytes_fixed(&z, 32)),
    );
    m.insert("stmt_hash".to_string(), Value::Bytes(sha256_bytes(&stmt_bytes)));
    Ok(Value::Map(m))
}

/// Real Schnorr 2-transcript rewinding witness extractor:
/// `ZKP.extract(stmt, proof1, proof2)` or `ZKP.extract(tag, stmt, proof1, proof2)`.
///
/// Given two valid accepting transcripts `(R, c1, z1)` and `(R, c2, z2)` for the same
/// commitment `R` and public key `Y` with distinct challenges `c1 != c2 (mod l)`,
/// recovers the exact discrete-log witness `x = (z1 - z2) * (c1 - c2)^(-1) mod l`.
fn extract_zkp_call(pos_args: &[Value]) -> Result<Value, String> {
    let (explicit_tag, stmt, proof1, proof2) = match pos_args.len() {
        3 => (None, &pos_args[0], &pos_args[1], &pos_args[2]),
        4 => {
            let t = match &pos_args[0] {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            (Some(t), &pos_args[1], &pos_args[2], &pos_args[3])
        }
        _ => {
            return Err(
                "ZKP.extract expects (stmt, proof1, proof2) or (tag, stmt, proof1, proof2)"
                    .to_string(),
            );
        }
    };

    let (Value::Map(m1), Value::Map(m2)) = (proof1, proof2) else {
        return Err("ZKP.extract requires two proof transcript maps".to_string());
    };
    for (idx, m) in [(1, m1), (2, m2)] {
        if let Some(ty) = m.get("__type") {
            if !matches!(ty, Value::Str(s) if s == "ZKProof") {
                return Err(format!("ZKP.extract: proof{idx} has invalid __type"));
            }
        }
    }
    if let Some(tag) = &explicit_tag {
        for (idx, m) in [(1, m1), (2, m2)] {
            if let Some(ptag) = m.get("tag") {
                if !matches!(ptag, Value::Str(s) if s == tag) {
                    return Err(format!("ZKP.extract: proof{idx} tag mismatch"));
                }
            }
        }
    } else if let (Some(Value::Str(t1)), Some(Value::Str(t2))) = (m1.get("tag"), m2.get("tag")) {
        if t1 != t2 {
            return Err("ZKP.extract: proof1 and proof2 have mismatched tags".to_string());
        }
    }

    let stmt_bytes = value_to_bytes_compact(stmt)?;
    let expected_stmt_hash = sha256_bytes(&stmt_bytes);
    for (idx, m) in [(1, m1), (2, m2)] {
        if let Some(sh) = m.get("stmt_hash") {
            if sh.as_bytes().ok().as_deref() != Some(expected_stmt_hash.as_slice()) {
                return Err(format!(
                    "ZKP.extract: proof{idx} stmt_hash does not match statement"
                ));
            }
        }
    }

    let pk1_val = m1
        .get("public_key")
        .or_else(|| m1.get("pk"))
        .or_else(|| m1.get("Y"))
        .unwrap_or(stmt);
    let pk2_val = m2
        .get("public_key")
        .or_else(|| m2.get("pk"))
        .or_else(|| m2.get("Y"))
        .unwrap_or(stmt);
    let (y1_pt, y1_bytes) = parse_ristretto_point_or_bytes(pk1_val, "ZKP.extract proof1 pk")?;
    let (_y2_pt, y2_bytes) = parse_ristretto_point_or_bytes(pk2_val, "ZKP.extract proof2 pk")?;
    if y1_bytes != y2_bytes {
        return Err("ZKP.extract: proof1 and proof2 have different public keys".to_string());
    }

    let r1_val = m1
        .get("commit")
        .or_else(|| m1.get("R"))
        .ok_or("ZKP.extract: proof1 missing commitment R")?;
    let r2_val = m2
        .get("commit")
        .or_else(|| m2.get("R"))
        .ok_or("ZKP.extract: proof2 missing commitment R")?;
    let (r1_pt, r1_bytes) = parse_ristretto_point_or_bytes(r1_val, "ZKP.extract proof1 R")?;
    let (_r2_pt, r2_bytes) = parse_ristretto_point_or_bytes(r2_val, "ZKP.extract proof2 R")?;
    if r1_bytes != r2_bytes {
        return Err(
            "ZKP.extract: rewinding requires proof1 and proof2 to share the same commitment R"
                .to_string(),
        );
    }

    let l = ristretto_order();
    let c1 = parse_ristretto_scalar_val(
        m1.get("challenge")
            .or_else(|| m1.get("c"))
            .ok_or("ZKP.extract: proof1 missing challenge c")?,
        &l,
        "ZKP.extract proof1 c",
    )?;
    let c2 = parse_ristretto_scalar_val(
        m2.get("challenge")
            .or_else(|| m2.get("c"))
            .ok_or("ZKP.extract: proof2 missing challenge c")?,
        &l,
        "ZKP.extract proof2 c",
    )?;
    let z1 = parse_ristretto_scalar_val(
        m1.get("response")
            .or_else(|| m1.get("z"))
            .ok_or("ZKP.extract: proof1 missing response z")?,
        &l,
        "ZKP.extract proof1 z",
    )?;
    let z2 = parse_ristretto_scalar_val(
        m2.get("response")
            .or_else(|| m2.get("z"))
            .ok_or("ZKP.extract: proof2 missing response z")?,
        &l,
        "ZKP.extract proof2 z",
    )?;

    if c1 == c2 {
        return Err(
            "ZKP.extract: rewinding requires distinct challenges (c1 != c2)".to_string(),
        );
    }

    // Verify both Schnorr transcripts satisfy z_i * G == R + c_i * Y.
    let lhs1 = ed_encode_point(ed_mul_base_bigint(&z1));
    let rhs1 = ed_encode_point(r1_pt.add(ed_mul_bigint(y1_pt, &c1)));
    if lhs1 != rhs1 {
        return Err("ZKP.extract: proof1 failed Schnorr verification equation".to_string());
    }
    let lhs2 = ed_encode_point(ed_mul_base_bigint(&z2));
    let rhs2 = ed_encode_point(r1_pt.add(ed_mul_bigint(y1_pt, &c2)));
    if lhs2 != rhs2 {
        return Err("ZKP.extract: proof2 failed Schnorr verification equation".to_string());
    }

    // Extract x = (z1 - z2) * (c1 - c2)^(-1) mod l.
    let dz = mod_norm(&(z1 - z2), &l);
    let dc = mod_norm(&(c1 - c2), &l);
    let dc_inv = mod_inv_big(&dc, &l)?;
    let x = mod_norm(&(dz * dc_inv), &l);

    // Final algebraic sanity check: x * G == Y.
    if ed_encode_point(ed_mul_base_bigint(&x)) != y1_bytes {
        return Err("ZKP.extract: extracted witness does not match public key".to_string());
    }
    Ok(bigint_to_value(x))
}

fn ed_msm(scalars: &[BigInt], points: &[EdExt]) -> EdExt {
    let mut acc = EdExt::ID;
    for (s, &p) in scalars.iter().zip(points.iter()) {
        acc = acc.add(ed_mul_bigint(p, s));
    }
    acc
}

fn inner_product_mod(a: &[BigInt], b: &[BigInt], l: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for (ai, bi) in a.iter().zip(b.iter()) {
        acc = mod_norm(&(acc + ai * bi), l);
    }
    acc
}

/// Concrete Bulletproofs-style logarithmic-round Inner-Product Argument (IPA) over Ristretto255.
///
/// Commits `P = <a, G_vec> + <b, H_vec> + <a, b> * U` with nothing-up-my-sleeve SHA-256
/// hash-to-curve generators, then folds `log2(n)` rounds producing `(L_i, R_i)` with
/// SHA-256 Fiat-Shamir challenges `u_i` down to `(a_final, b_final)`.
pub fn sigma_prove_ipa(a_in: &[BigInt], b_in: &[BigInt]) -> Result<Value, String> {
    let n = a_in.len();
    if n == 0 || n != b_in.len() || !n.is_power_of_two() {
        return Err(format!(
            "SigmaBullets.prove_ipa requires equal non-empty power-of-two vectors (got {} and {})",
            a_in.len(),
            b_in.len()
        ));
    }
    let l = ristretto_order();
    let mut a: Vec<BigInt> = a_in.iter().map(|x| mod_norm(x, &l)).collect();
    let mut b: Vec<BigInt> = b_in.iter().map(|x| mod_norm(x, &l)).collect();
    let (mut g_vec, mut h_vec) = sigma_ipa_generators(n);
    let u_gen = sigma_ipa_u();

    let ip = inner_product_mod(&a, &b, &l);
    let mut p_cur = ed_msm(&a, &g_vec)
        .add(ed_msm(&b, &h_vec))
        .add(ed_mul_bigint(u_gen, &ip));
    let commit_bytes = ed_encode_point(p_cur);

    let mut l_commits = Vec::new();
    let mut r_commits = Vec::new();
    let mut round = 0u32;

    while a.len() > 1 {
        let half = a.len() / 2;
        let (a_l, a_r) = a.split_at(half);
        let (b_l, b_r) = b.split_at(half);
        let (g_l, g_r) = g_vec.split_at(half);
        let (h_l, h_r) = h_vec.split_at(half);

        let c_l = inner_product_mod(a_l, b_r, &l);
        let c_r = inner_product_mod(a_r, b_l, &l);

        let l_pt = ed_msm(a_l, g_r)
            .add(ed_msm(b_r, h_l))
            .add(ed_mul_bigint(u_gen, &c_l));
        let r_pt = ed_msm(a_r, g_l)
            .add(ed_msm(b_l, h_r))
            .add(ed_mul_bigint(u_gen, &c_r));

        let p_bytes = ed_encode_point(p_cur);
        let l_bytes = ed_encode_point(l_pt);
        let r_bytes = ed_encode_point(r_pt);

        let mut u = hash_to_ristretto_scalar(
            b"ProofOven::SigmaBullets::IPA::round",
            &[&round.to_le_bytes(), &p_bytes, &l_bytes, &r_bytes],
        );
        if u.is_zero() {
            u = BigInt::one();
        }
        let u_inv = mod_inv_big(&u, &l)?;
        let u2 = mod_norm(&(&u * &u), &l);
        let u_inv2 = mod_norm(&(&u_inv * &u_inv), &l);

        let mut a_next = Vec::with_capacity(half);
        let mut b_next = Vec::with_capacity(half);
        let mut g_next = Vec::with_capacity(half);
        let mut h_next = Vec::with_capacity(half);
        for i in 0..half {
            a_next.push(mod_norm(&(&u * &a_l[i] + &u_inv * &a_r[i]), &l));
            b_next.push(mod_norm(&(&u_inv * &b_l[i] + &u * &b_r[i]), &l));
            g_next.push(ed_mul_bigint(g_l[i], &u_inv).add(ed_mul_bigint(g_r[i], &u)));
            h_next.push(ed_mul_bigint(h_l[i], &u).add(ed_mul_bigint(h_r[i], &u_inv)));
        }

        p_cur = ed_mul_bigint(l_pt, &u2)
            .add(p_cur)
            .add(ed_mul_bigint(r_pt, &u_inv2));

        l_commits.push(Value::Bytes(l_bytes.to_vec()));
        r_commits.push(Value::Bytes(r_bytes.to_vec()));

        a = a_next;
        b = b_next;
        g_vec = g_next;
        h_vec = h_next;
        round += 1;
    }

    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("IPAProof".to_string()));
    m.insert(
        "scheme".to_string(),
        Value::Str("SigmaBullets-Ristretto255-IPA".to_string()),
    );
    m.insert("n".to_string(), Value::Int(n as i128));
    m.insert("commitment".to_string(), Value::Bytes(commit_bytes.to_vec()));
    m.insert("inner_product".to_string(), bigint_to_value(ip));
    m.insert("L".to_string(), Value::List(l_commits));
    m.insert("R".to_string(), Value::List(r_commits));
    m.insert("a_final".to_string(), bigint_to_value(a[0].clone()));
    m.insert("b_final".to_string(), bigint_to_value(b[0].clone()));
    Ok(Value::Map(m))
}

/// Verify a concrete Ristretto255 Bulletproofs-style Inner-Product Argument (IPA).
pub fn sigma_verify_ipa(proof: &Value, expected_commit: Option<&[u8]>) -> Result<bool, String> {
    let Value::Map(m) = proof else {
        return Ok(false);
    };
    if !matches!(m.get("__type"), Some(Value::Str(t)) if t == "IPAProof") {
        return Ok(false);
    }
    let Ok(n_i128) = m.get("n").ok_or(()).and_then(|v| v.as_i128().map_err(|_| ())) else {
        return Ok(false);
    };
    if n_i128 <= 0 || !(n_i128 as usize).is_power_of_two() || n_i128 > 4096 {
        return Ok(false);
    }
    let n = n_i128 as usize;
    let rounds = n.trailing_zeros() as usize;

    let Ok(commit_bytes) = m
        .get("commitment")
        .ok_or(())
        .and_then(|v| v.as_bytes().map_err(|_| ()))
    else {
        return Ok(false);
    };
    if let Some(exp) = expected_commit {
        if commit_bytes.as_slice() != exp {
            return Ok(false);
        }
    }
    let Ok(mut p_cur) = ed_decode_point_subgroup(&commit_bytes) else {
        return Ok(false);
    };

    let (Some(Value::List(l_list)), Some(Value::List(r_list))) = (m.get("L"), m.get("R")) else {
        return Ok(false);
    };
    if l_list.len() != rounds || r_list.len() != rounds {
        return Ok(false);
    }

    let Ok(a_final) = m.get("a_final").ok_or(()).and_then(|v| value_to_bigint(v).map_err(|_| ())) else {
        return Ok(false);
    };
    let Ok(b_final) = m.get("b_final").ok_or(()).and_then(|v| value_to_bigint(v).map_err(|_| ())) else {
        return Ok(false);
    };

    let l = ristretto_order();
    let (mut g_vec, mut h_vec) = sigma_ipa_generators(n);
    let u_gen = sigma_ipa_u();

    for round in 0..rounds {
        let Ok(l_bytes) = l_list[round].as_bytes() else {
            return Ok(false);
        };
        let Ok(r_bytes) = r_list[round].as_bytes() else {
            return Ok(false);
        };
        let Ok(l_pt) = ed_decode_point_subgroup(&l_bytes) else {
            return Ok(false);
        };
        let Ok(r_pt) = ed_decode_point_subgroup(&r_bytes) else {
            return Ok(false);
        };

        let p_bytes = ed_encode_point(p_cur);
        let mut u = hash_to_ristretto_scalar(
            b"ProofOven::SigmaBullets::IPA::round",
            &[&(round as u32).to_le_bytes(), &p_bytes, &l_bytes, &r_bytes],
        );
        if u.is_zero() {
            u = BigInt::one();
        }
        let u_inv = mod_inv_big(&u, &l)?;
        let u2 = mod_norm(&(&u * &u), &l);
        let u_inv2 = mod_norm(&(&u_inv * &u_inv), &l);

        let half = g_vec.len() / 2;
        let (g_l, g_r) = g_vec.split_at(half);
        let (h_l, h_r) = h_vec.split_at(half);
        let mut g_next = Vec::with_capacity(half);
        let mut h_next = Vec::with_capacity(half);
        for i in 0..half {
            g_next.push(ed_mul_bigint(g_l[i], &u_inv).add(ed_mul_bigint(g_r[i], &u)));
            h_next.push(ed_mul_bigint(h_l[i], &u).add(ed_mul_bigint(h_r[i], &u_inv)));
        }
        g_vec = g_next;
        h_vec = h_next;

        p_cur = ed_mul_bigint(l_pt, &u2)
            .add(p_cur)
            .add(ed_mul_bigint(r_pt, &u_inv2));
    }

    let ab = mod_norm(&(&a_final * &b_final), &l);
    let rhs = ed_mul_bigint(g_vec[0], &a_final)
        .add(ed_mul_bigint(h_vec[0], &b_final))
        .add(ed_mul_bigint(u_gen, &ab));

    Ok(ed_encode_point(p_cur) == ed_encode_point(rhs))
}

fn parse_threshold_exp_threshold(args: &[Value]) -> Result<String, String> {
    match args {
        [] => Ok("2-of-2".to_string()),
        [Value::Str(raw)] => {
            let Some((t_raw, n_raw)) = raw.split_once("-of-") else {
                return Err(format!(
                    "ElGamal.ThresholdExp: invalid threshold '{raw}' (expected t-of-n)"
                ));
            };
            let t = t_raw.trim().parse::<u32>().map_err(|_| {
                format!("ElGamal.ThresholdExp: invalid threshold '{raw}' (expected t-of-n)")
            })?;
            let n = n_raw.trim().parse::<u32>().map_err(|_| {
                format!("ElGamal.ThresholdExp: invalid threshold '{raw}' (expected t-of-n)")
            })?;
            if t != 2 || n != 2 {
                return Err(format!(
                    "ElGamal.ThresholdExp: unsupported threshold '{raw}' (only 2-of-2 is implemented)"
                ));
            }
            Ok("2-of-2".to_string())
        }
        [t_val, n_val] => {
            let t = t_val.as_i128().map_err(|_| {
                "ElGamal.ThresholdExp: threshold t must be an integer".to_string()
            })?;
            let n = n_val.as_i128().map_err(|_| {
                "ElGamal.ThresholdExp: threshold n must be an integer".to_string()
            })?;
            if t != 2 || n != 2 {
                return Err(format!(
                    "ElGamal.ThresholdExp: unsupported threshold {t}-of-{n} (only 2-of-2 is implemented)"
                ));
            }
            Ok("2-of-2".to_string())
        }
        _ => Err(
            "ElGamal.ThresholdExp(curve?, threshold?) expects a curve and optional threshold"
                .to_string(),
        ),
    }
}

fn make_threshold_exp_instance(curve: &str, threshold: &str) -> Value {
    let prefix = format!("ThresholdExp::{curve}");
    make_namespace(
        "ElGamal.ThresholdExp",
        vec![
            ("curve", Value::Str(curve.to_string())),
            ("threshold", Value::Str(threshold.to_string())),
            ("keygen", make_builtin_fn(&format!("{prefix}::keygen"))),
            ("zero", make_builtin_fn(&format!("{prefix}::zero"))),
            ("encrypt", make_builtin_fn(&format!("{prefix}::encrypt"))),
            (
                "encrypt_batch",
                make_builtin_fn(&format!("{prefix}::encrypt_batch")),
            ),
            ("hom_add", make_builtin_fn(&format!("{prefix}::hom_add"))),
            (
                "rerand_mul",
                make_builtin_fn(&format!("{prefix}::rerand_mul")),
            ),
            (
                "partial_dec_with_proof",
                make_builtin_fn(&format!("{prefix}::partial_dec_with_proof")),
            ),
            (
                "verify_partial_dec",
                make_builtin_fn(&format!("{prefix}::verify_partial_dec")),
            ),
            (
                "combine_dlog_small",
                make_builtin_fn(&format!("{prefix}::combine_dlog_small")),
            ),
        ],
    )
}

fn threshold_exp_sample_scalar(order: &BigInt, rng: &mut impl RngCore) -> BigInt {
    let mut buf = [0u8; 64];
    rng.fill_bytes(&mut buf);
    let mut s = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), order);
    if s.is_zero() {
        s = BigInt::one();
    }
    s
}

fn threshold_exp_value_to_scalar(v: &Value, order: &BigInt) -> Result<BigInt, String> {
    match v {
        Value::Bool(b) => Ok(if *b { BigInt::one() } else { BigInt::zero() }),
        Value::Int(_) | Value::BigInt(_) => Ok(mod_norm(&value_to_bigint(v)?, order)),
        Value::Bytes(bs) => Ok(mod_norm(&BigInt::from_bytes_be(Sign::Plus, bs), order)),
        Value::Str(s) => Ok(mod_norm(
            &BigInt::from_bytes_be(Sign::Plus, s.as_bytes()),
            order,
        )),
        other => Err(format!(
            "ThresholdExp expected scalar value, got {}",
            other.type_name()
        )),
    }
}

fn threshold_exp_extract_ct(v: &Value) -> Result<(String, Value, Value), String> {
    let Value::Map(m) = v else {
        return Err("ThresholdExp expected ciphertext map".to_string());
    };
    let c1 = m
        .get("c1")
        .ok_or("ThresholdExp ciphertext missing c1")?
        .clone();
    let c2 = m
        .get("c2")
        .ok_or("ThresholdExp ciphertext missing c2")?
        .clone();
    let curve = ec_curve_name(&c1)
        .ok_or("ThresholdExp ciphertext c1 must be an EC point")?
        .to_string();
    if ec_curve_name(&c2) != Some(curve.as_str()) {
        return Err("ThresholdExp ciphertext c1/c2 curve mismatch".to_string());
    }
    if !ec_is_on_curve(&c1)? || !ec_is_on_curve(&c2)? {
        return Err("ThresholdExp ciphertext point is not on curve".to_string());
    }
    Ok((curve, c1, c2))
}

fn threshold_exp_dleq_challenge(
    tag: &str,
    curve: &str,
    g: &Value,
    pk_share: &Value,
    c1: &Value,
    share: &Value,
    a1: &Value,
    a2: &Value,
) -> Result<BigInt, String> {
    let mut h = Sha256::new();
    h.update(b"ProofOven::ThresholdExp::ChaumPedersen::DLEQ::v1::");
    h.update((tag.len() as u64).to_le_bytes());
    h.update(tag.as_bytes());
    h.update((curve.len() as u64).to_le_bytes());
    h.update(curve.as_bytes());
    for pt in [g, pk_share, c1, share, a1, a2] {
        let bs = ec_point_to_bytes(pt)?;
        h.update((bs.len() as u64).to_le_bytes());
        h.update(&bs);
    }
    let digest = h.finalize();
    let order = ec_order_for_curve(curve);
    Ok(mod_norm(&BigInt::from_bytes_be(Sign::Plus, &digest), &order))
}

/// Baby-Step Giant-Step discrete-log solver for `gm == m * G` over `0 <= m <= m_max`.
fn ec_bsgs_small(curve: &str, gm: &Value, m_max: u64) -> Result<Option<u64>, String> {
    let g = curve_generator(curve);
    let id = curve_identity(curve);
    if ec_points_equal(gm, &id) {
        return Ok(Some(0));
    }
    let step = ((m_max as f64 + 1.0).sqrt().ceil() as u64).max(1);
    let mut baby: HashMap<Vec<u8>, u64> = HashMap::with_capacity(step as usize + 1);
    let mut cur = id;
    for j in 0..step {
        baby.insert(ec_point_to_bytes(&cur)?, j);
        cur = ec_add(&cur, &g)?;
    }
    let giant_stride = ec_neg(&ec_scalar_mul(&g, &BigInt::from(step))?)?;
    let mut gamma = gm.clone();
    let num_giant = m_max / step + 1;
    for i in 0..=num_giant {
        let key = ec_point_to_bytes(&gamma)?;
        if let Some(&j) = baby.get(&key) {
            let candidate = i * step + j;
            if candidate <= m_max {
                return Ok(Some(candidate));
            }
        }
        gamma = ec_add(&gamma, &giant_stride)?;
    }
    Ok(None)
}

fn call_threshold_exp(
    full_name: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Result<Value, String> {
    let (default_curve, op) = if let Some(rest) = full_name.strip_prefix("ThresholdExp::") {
        rest.split_once("::")
            .ok_or_else(|| format!("malformed ThresholdExp builtin `{full_name}`"))?
    } else if let Some(op) = full_name.strip_prefix("ThresholdExp.") {
        ("Ristretto255", op)
    } else {
        return Err(format!("unknown ThresholdExp builtin `{full_name}`"));
    };

    match op {
        "keygen" => {
            let order = ec_order_for_curve(default_curve);
            let sk_s = threshold_exp_sample_scalar(&order, &mut session.rng);
            let sk_l = threshold_exp_sample_scalar(&order, &mut session.rng);
            let sk_sum = mod_norm(&(&sk_s + &sk_l), &order);
            let g = curve_generator(default_curve);
            let pk = ec_scalar_mul(&g, &sk_sum)?;
            Ok(Value::Tuple(vec![
                pk,
                bigint_to_value(sk_s),
                bigint_to_value(sk_l),
            ]))
        }
        "zero" => {
            let o = curve_identity(default_curve);
            let mut m = BTreeMap::new();
            m.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpCiphertext".to_string()),
            );
            m.insert("curve".to_string(), Value::Str(default_curve.to_string()));
            m.insert("c1".to_string(), o.clone());
            m.insert("c2".to_string(), o);
            Ok(Value::Map(m))
        }
        "encrypt" => {
            if pos_args.len() != 2 {
                return Err("ThresholdExp.encrypt(pk, m) expects 2 arguments".to_string());
            }
            let pk = &pos_args[0];
            let curve = ec_curve_name(pk)
                .ok_or("ThresholdExp.encrypt: pk must be an EC point")?
                .to_string();
            if !ec_is_on_curve(pk)? {
                return Err("ThresholdExp.encrypt: pk is not on curve".to_string());
            }
            let order = ec_order_for_curve(&curve);
            let msg = threshold_exp_value_to_scalar(&pos_args[1], &order)?;
            let r = threshold_exp_sample_scalar(&order, &mut session.rng);
            let g = curve_generator(&curve);
            let c1 = ec_scalar_mul(&g, &r)?;
            let c2 = ec_add(&ec_scalar_mul(&g, &msg)?, &ec_scalar_mul(pk, &r)?)?;

            let mut ct = BTreeMap::new();
            ct.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpCiphertext".to_string()),
            );
            ct.insert("curve".to_string(), Value::Str(curve));
            ct.insert("c1".to_string(), c1);
            ct.insert("c2".to_string(), c2);

            let mut wit = BTreeMap::new();
            wit.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpWitness".to_string()),
            );
            wit.insert("r".to_string(), bigint_to_value(r));
            wit.insert("m".to_string(), bigint_to_value(msg));
            Ok(Value::Tuple(vec![Value::Map(ct), Value::Map(wit)]))
        }
        "encrypt_batch" => {
            if pos_args.len() != 2 {
                return Err("ThresholdExp.encrypt_batch(pk, X) expects 2 arguments".to_string());
            }
            let pk = &pos_args[0];
            let curve = ec_curve_name(pk)
                .ok_or("ThresholdExp.encrypt_batch: pk must be an EC point")?
                .to_string();
            if !ec_is_on_curve(pk)? {
                return Err("ThresholdExp.encrypt_batch: pk is not on curve".to_string());
            }
            let order = ec_order_for_curve(&curve);
            let g = curve_generator(&curve);
            let is_indicator_set = matches!(&pos_args[1], Value::Set(_));
            let items: Vec<Value> = match &pos_args[1] {
                Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs.clone(),
                other => vec![other.clone()],
            };

            let mut cts = Vec::with_capacity(items.len());
            let mut rs = Vec::with_capacity(items.len());
            let mut ms = Vec::with_capacity(items.len());
            let mut sum_c1 = curve_identity(&curve);
            let mut sum_c2 = curve_identity(&curve);

            for item in &items {
                // For a `Set` of opaque element IDs (e.g. PSI-CA `{ 0x02, 0x99 }` or `{ SHA256(...) }`),
                // each element encrypts a cardinality indicator `1`; for a `List`/`Tuple` of values,
                // each entry encrypts its scalar value directly.
                let m_i = if is_indicator_set {
                    BigInt::one()
                } else {
                    threshold_exp_value_to_scalar(item, &order)?
                };
                let r_i = threshold_exp_sample_scalar(&order, &mut session.rng);
                let c1_i = ec_scalar_mul(&g, &r_i)?;
                let c2_i = ec_add(&ec_scalar_mul(&g, &m_i)?, &ec_scalar_mul(pk, &r_i)?)?;
                sum_c1 = ec_add(&sum_c1, &c1_i)?;
                sum_c2 = ec_add(&sum_c2, &c2_i)?;

                let mut ct_i = BTreeMap::new();
                ct_i.insert(
                    "__type".to_string(),
                    Value::Str("ThresholdExpCiphertext".to_string()),
                );
                ct_i.insert("curve".to_string(), Value::Str(curve.clone()));
                ct_i.insert("c1".to_string(), c1_i);
                ct_i.insert("c2".to_string(), c2_i);
                cts.push(Value::Map(ct_i));
                rs.push(bigint_to_value(r_i));
                ms.push(bigint_to_value(m_i));
            }

            let mut ct = BTreeMap::new();
            ct.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpBatchCiphertext".to_string()),
            );
            ct.insert("curve".to_string(), Value::Str(curve));
            ct.insert("size".to_string(), Value::Int(items.len() as i128));
            ct.insert("c1".to_string(), sum_c1);
            ct.insert("c2".to_string(), sum_c2);
            ct.insert("ciphertexts".to_string(), Value::List(cts));

            let mut wit = BTreeMap::new();
            wit.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpBatchWitness".to_string()),
            );
            wit.insert("randomness".to_string(), Value::List(rs));
            wit.insert("messages".to_string(), Value::List(ms));

            Ok(Value::Tuple(vec![Value::Map(ct), Value::Map(wit)]))
        }
        "hom_add" => {
            if pos_args.len() != 2 {
                return Err("ThresholdExp.hom_add(acc, delta) expects 2 arguments".to_string());
            }
            let (curve_a, c1_a, c2_a) = threshold_exp_extract_ct(&pos_args[0])?;
            let (curve_b, c1_b, c2_b) = threshold_exp_extract_ct(&pos_args[1])?;
            if curve_a != curve_b {
                return Err(format!(
                    "ThresholdExp.hom_add curve mismatch: {curve_a} vs {curve_b}"
                ));
            }
            let c1 = ec_add(&c1_a, &c1_b)?;
            let c2 = ec_add(&c2_a, &c2_b)?;
            let mut out = BTreeMap::new();
            out.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpCiphertext".to_string()),
            );
            out.insert("curve".to_string(), Value::Str(curve_a));
            out.insert("c1".to_string(), c1);
            out.insert("c2".to_string(), c2);
            if let (Value::Map(ma), Value::Map(mb)) = (&pos_args[0], &pos_args[1]) {
                if let (Some(Value::List(la)), Some(Value::List(lb))) =
                    (ma.get("ciphertexts"), mb.get("ciphertexts"))
                {
                    if la.len() == lb.len() {
                        let mut merged = Vec::with_capacity(la.len());
                        for (ca, cb) in la.iter().zip(lb.iter()) {
                            let (c_curve, a1, a2) = threshold_exp_extract_ct(ca)?;
                            let (_, b1, b2) = threshold_exp_extract_ct(cb)?;
                            let mut item = BTreeMap::new();
                            item.insert(
                                "__type".to_string(),
                                Value::Str("ThresholdExpCiphertext".to_string()),
                            );
                            item.insert("curve".to_string(), Value::Str(c_curve));
                            item.insert("c1".to_string(), ec_add(&a1, &b1)?);
                            item.insert("c2".to_string(), ec_add(&a2, &b2)?);
                            merged.push(Value::Map(item));
                        }
                        out.insert(
                            "__type".to_string(),
                            Value::Str("ThresholdExpBatchCiphertext".to_string()),
                        );
                        out.insert("size".to_string(), Value::Int(merged.len() as i128));
                        out.insert("ciphertexts".to_string(), Value::List(merged));
                    }
                }
            }
            Ok(Value::Map(out))
        }
        "rerand_mul" => {
            if pos_args.len() != 3 {
                return Err("ThresholdExp.rerand_mul(pk, ct, w) expects 3 arguments".to_string());
            }
            let pk = &pos_args[0];
            let pk_curve = ec_curve_name(pk)
                .ok_or("ThresholdExp.rerand_mul: pk must be an EC point")?
                .to_string();
            if !ec_is_on_curve(pk)? {
                return Err("ThresholdExp.rerand_mul: pk is not on curve".to_string());
            }
            let (ct_curve, c1_in, c2_in) = threshold_exp_extract_ct(&pos_args[1])?;
            if ct_curve != pk_curve {
                return Err(format!(
                    "ThresholdExp.rerand_mul curve mismatch: pk={pk_curve}, ct={ct_curve}"
                ));
            }
            let order = ec_order_for_curve(&ct_curve);
            let g = curve_generator(&ct_curve);

            let (base_c1, base_c2, rho) = if let (Value::Map(cm), Value::List(weights)) =
                (&pos_args[1], &pos_args[2])
            {
                let Some(Value::List(cts)) = cm.get("ciphertexts") else {
                    return Err(
                        "ThresholdExp.rerand_mul: list of weights requires a batch ciphertext"
                            .to_string(),
                    );
                };
                if cts.len() != weights.len() {
                    return Err(format!(
                        "ThresholdExp.rerand_mul: weights length {} != batch size {}",
                        weights.len(),
                        cts.len()
                    ));
                }
                let mut acc_c1 = curve_identity(&ct_curve);
                let mut acc_c2 = curve_identity(&ct_curve);
                for (ct_i, w_val) in cts.iter().zip(weights.iter()) {
                    let (_, ci1, ci2) = threshold_exp_extract_ct(ct_i)?;
                    let w_i = threshold_exp_value_to_scalar(w_val, &order)?;
                    if !w_i.is_zero() {
                        acc_c1 = ec_add(&acc_c1, &ec_scalar_mul(&ci1, &w_i)?)?;
                        acc_c2 = ec_add(&acc_c2, &ec_scalar_mul(&ci2, &w_i)?)?;
                    }
                }
                (
                    acc_c1,
                    acc_c2,
                    threshold_exp_sample_scalar(&order, &mut session.rng),
                )
            } else if matches!(&pos_args[2], Value::Bytes(_)) {
                // Hash/bytes coin (e.g. `w = H(r, C_r)`) serves as ElGamal rerandomization exponent
                // `rho`, preserving the encrypted plaintext exponent `m` while re-blinding `(c1, c2)`.
                let rho = threshold_exp_value_to_scalar(&pos_args[2], &order)?;
                (c1_in, c2_in, rho)
            } else {
                let w = threshold_exp_value_to_scalar(&pos_args[2], &order)?;
                (
                    ec_scalar_mul(&c1_in, &w)?,
                    ec_scalar_mul(&c2_in, &w)?,
                    threshold_exp_sample_scalar(&order, &mut session.rng),
                )
            };

            let c1 = ec_add(&base_c1, &ec_scalar_mul(&g, &rho)?)?;
            let c2 = ec_add(&base_c2, &ec_scalar_mul(pk, &rho)?)?;

            let mut out = BTreeMap::new();
            out.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpCiphertext".to_string()),
            );
            out.insert("curve".to_string(), Value::Str(ct_curve));
            out.insert("c1".to_string(), c1);
            out.insert("c2".to_string(), c2);
            Ok(Value::Map(out))
        }
        "partial_dec_with_proof" => {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err(
                    "ThresholdExp.partial_dec_with_proof(sk_s, ct, tag?) expects 2 or 3 arguments"
                        .to_string(),
                );
            }
            let (curve, c1, c2) = threshold_exp_extract_ct(&pos_args[1])?;
            let order = ec_order_for_curve(&curve);
            let sk_s = mod_norm(&value_to_bigint(&pos_args[0])?, &order);
            let tag = pos_args
                .get(2)
                .and_then(|v| v.as_str().ok())
                .unwrap_or("threshold_exp/partial_dec");

            let g = curve_generator(&curve);
            let pk_share = ec_scalar_mul(&g, &sk_s)?;
            let share = ec_scalar_mul(&c1, &sk_s)?;

            // Chaum-Pedersen DLEQ proof of log_G(pk_share) == log_{c1}(share).
            let k = threshold_exp_sample_scalar(&order, &mut session.rng);
            let a1 = ec_scalar_mul(&g, &k)?;
            let a2 = ec_scalar_mul(&c1, &k)?;
            let c = threshold_exp_dleq_challenge(
                tag, &curve, &g, &pk_share, &c1, &share, &a1, &a2,
            )?;
            let z = mod_norm(&(k + &c * &sk_s), &order);

            let mut d_r = BTreeMap::new();
            d_r.insert(
                "__type".to_string(),
                Value::Str("ThresholdPartialDec".to_string()),
            );
            d_r.insert("curve".to_string(), Value::Str(curve.clone()));
            d_r.insert("c1".to_string(), c1);
            d_r.insert("c2".to_string(), c2);
            d_r.insert("share".to_string(), share);
            d_r.insert("pk_share".to_string(), pk_share.clone());

            let mut pi = BTreeMap::new();
            pi.insert("__type".to_string(), Value::Str("DLEQProof".to_string()));
            pi.insert("curve".to_string(), Value::Str(curve));
            pi.insert("tag".to_string(), Value::Str(tag.to_string()));
            pi.insert("pk_share".to_string(), pk_share);
            pi.insert("a1".to_string(), a1);
            pi.insert("a2".to_string(), a2);
            pi.insert("challenge".to_string(), bigint_to_value(c));
            pi.insert("response".to_string(), bigint_to_value(z));

            Ok(Value::Tuple(vec![Value::Map(d_r), Value::Map(pi)]))
        }
        "verify_partial_dec" => {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err(
                    "ThresholdExp.verify_partial_dec(d_r, pi_s, tag?) expects 2 or 3 arguments"
                        .to_string(),
                );
            }
            let explicit_tag = pos_args.get(2).and_then(|v| v.as_str().ok());
            Ok(Value::Bool(verify_dleq_proof(
                &pos_args[0],
                &pos_args[1],
                explicit_tag,
            )?))
        }
        "combine_dlog_small" => {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err(
                    "ThresholdExp.combine_dlog_small(sk_l, d_r, m_max?) expects 2 or 3 arguments"
                        .to_string(),
                );
            }
            let Value::Map(dm) = &pos_args[1] else {
                return Err(
                    "ThresholdExp.combine_dlog_small: d_r must be a ThresholdPartialDec map"
                        .to_string(),
                );
            };
            let c1 = dm.get("c1").ok_or("ThresholdPartialDec missing c1")?;
            let c2 = dm.get("c2").ok_or("ThresholdPartialDec missing c2")?;
            let share_s = dm.get("share").ok_or("ThresholdPartialDec missing share")?;
            let curve = ec_curve_name(c1)
                .ok_or("ThresholdPartialDec c1 must be an EC point")?
                .to_string();
            if ec_curve_name(c2) != Some(curve.as_str())
                || ec_curve_name(share_s) != Some(curve.as_str())
            {
                return Err("ThresholdPartialDec point curve mismatch".to_string());
            }
            if !ec_is_on_curve(c1)? || !ec_is_on_curve(c2)? || !ec_is_on_curve(share_s)? {
                return Err("ThresholdPartialDec point is not on curve".to_string());
            }
            let m_max = match pos_args.get(2) {
                Some(v) => {
                    let raw = v.as_i128()?;
                    if !(0..=16_777_216).contains(&raw) {
                        return Err(format!(
                            "ThresholdExp.combine_dlog_small: m_max must be in 0..=16777216 (got {raw})"
                        ));
                    }
                    raw as u64
                }
                None => 1024u64,
            };

            let order = ec_order_for_curve(&curve);
            let sk_l = mod_norm(&value_to_bigint(&pos_args[0])?, &order);
            let share_l = ec_scalar_mul(c1, &sk_l)?;
            let combined_mask = ec_add(share_s, &share_l)?;
            let gm = ec_add(c2, &ec_neg(&combined_mask)?)?;

            match ec_bsgs_small(&curve, &gm, m_max)? {
                Some(m) => Ok(Value::Int(m as i128)),
                None => Err(format!(
                    "ThresholdExp.combine_dlog_small: discrete log not found in 0..={m_max}"
                )),
            }
        }
        other => Err(format!("unknown ThresholdExp operation `{other}`")),
    }
}

// ---------------------------------------------------------------------------
// Production Symmetric Primitives: AES-128-GCM, ChaCha20-Poly1305, AES-CMAC,
// AES-CFB / AES-OFB / AES-CTR (NIST SP 800-38A / 38B / 38D, RFC 8439)
// ---------------------------------------------------------------------------

#[inline]
fn aes128_encrypt_block_raw(cipher: &Aes128, block: [u8; 16]) -> [u8; 16] {
    let mut ga = GenericArray::from(block);
    cipher.encrypt_block(&mut ga);
    let mut out = [0u8; 16];
    out.copy_from_slice(&ga);
    out
}

const GHASH_R: u128 = 0xe100_0000_0000_0000_0000_0000_0000_0000u128;

#[inline(always)]
const fn ghash_mul_alpha(v: u128) -> u128 {
    let lsb = v & 1;
    (v >> 1) ^ (GHASH_R & 0u128.wrapping_sub(lsb))
}

const fn build_ghash_reduce4() -> [u128; 16] {
    let mut t = [0u128; 16];
    let mut i = 0usize;
    while i < 16 {
        let mut v = i as u128;
        v = ghash_mul_alpha(v);
        v = ghash_mul_alpha(v);
        v = ghash_mul_alpha(v);
        v = ghash_mul_alpha(v);
        t[i] = v;
        i += 1;
    }
    t
}

/// Compile-time 4-bit reduction table for NIST SP 800-38D bit-reflected GF(2^128).
const GHASH_REDUCE4: [u128; 16] = build_ghash_reduce4();

/// 4-bit Shoup table on the stack for GF(2^128) GHASH multiplication (~6x faster than bit-by-bit).
struct GhashTable([u128; 16]);

impl GhashTable {
    #[inline]
    fn new(h: u128) -> Self {
        let mut m = [0u128; 16];
        m[8] = h;
        m[4] = ghash_mul_alpha(m[8]);
        m[2] = ghash_mul_alpha(m[4]);
        m[1] = ghash_mul_alpha(m[2]);
        m[3] = m[2] ^ m[1];
        m[5] = m[4] ^ m[1];
        m[6] = m[4] ^ m[2];
        m[7] = m[4] ^ m[3];
        m[9] = m[8] ^ m[1];
        m[10] = m[8] ^ m[2];
        m[11] = m[8] ^ m[3];
        m[12] = m[8] ^ m[4];
        m[13] = m[8] ^ m[5];
        m[14] = m[8] ^ m[6];
        m[15] = m[8] ^ m[7];
        Self(m)
    }

    #[inline]
    fn mul(&self, x: u128) -> u128 {
        let mut z = self.0[(x & 0xf) as usize];
        let mut shift = 4u32;
        while shift < 128 {
            z = (z >> 4) ^ GHASH_REDUCE4[(z & 0xf) as usize] ^ self.0[((x >> shift) & 0xf) as usize];
            shift += 4;
        }
        z
    }

    #[inline]
    fn update(&self, acc: &mut u128, data: &[u8]) {
        let mut chunks = data.chunks_exact(16);
        for chunk in &mut chunks {
            let blk: [u8; 16] = chunk.try_into().unwrap();
            *acc = self.mul(*acc ^ u128::from_be_bytes(blk));
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut blk = [0u8; 16];
            blk[..rem.len()].copy_from_slice(rem);
            *acc = self.mul(*acc ^ u128::from_be_bytes(blk));
        }
    }
}

fn gcm_inc32(blk: &mut [u8; 16]) {
    let ctr = u32::from_be_bytes([blk[12], blk[13], blk[14], blk[15]]).wrapping_add(1);
    blk[12..16].copy_from_slice(&ctr.to_be_bytes());
}

fn gcm_gctr(cipher: &Aes128, icb: [u8; 16], data: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; data.len()];
    let mut cb = icb;
    for (in_chunk, out_chunk) in data.chunks(16).zip(out.chunks_mut(16)) {
        let ks = aes128_encrypt_block_raw(cipher, cb);
        for (o, (&b, &k)) in out_chunk.iter_mut().zip(in_chunk.iter().zip(ks.iter())) {
            *o = b ^ k;
        }
        gcm_inc32(&mut cb);
    }
    out
}

fn gcm_j0(ghash: &GhashTable, nonce: &[u8]) -> Result<[u8; 16], String> {
    if nonce.is_empty() {
        return Err("AES_GCM requires a non-empty nonce".to_string());
    }
    if nonce.len() == 12 {
        let mut j0 = [0u8; 16];
        j0[..12].copy_from_slice(nonce);
        j0[15] = 1;
        Ok(j0)
    } else {
        let mut acc = 0u128;
        ghash.update(&mut acc, nonce);
        let mut len_blk = [0u8; 16];
        let bit_len = (nonce.len() as u64).wrapping_mul(8);
        len_blk[8..16].copy_from_slice(&bit_len.to_be_bytes());
        acc = ghash.mul(acc ^ u128::from_be_bytes(len_blk));
        Ok(acc.to_be_bytes())
    }
}

fn gcm_compute_tag(
    cipher: &Aes128,
    ghash: &GhashTable,
    j0: [u8; 16],
    aad: &[u8],
    ct: &[u8],
) -> [u8; 16] {
    let mut s = 0u128;
    ghash.update(&mut s, aad);
    ghash.update(&mut s, ct);
    let mut len_blk = [0u8; 16];
    len_blk[0..8].copy_from_slice(&((aad.len() as u64).wrapping_mul(8)).to_be_bytes());
    len_blk[8..16].copy_from_slice(&((ct.len() as u64).wrapping_mul(8)).to_be_bytes());
    s = ghash.mul(s ^ u128::from_be_bytes(len_blk));
    let e_j0 = aes128_encrypt_block_raw(cipher, j0);
    let s_bytes = s.to_be_bytes();
    let mut tag = [0u8; 16];
    for i in 0..16 {
        tag[i] = e_j0[i] ^ s_bytes[i];
    }
    tag
}

fn aes128_gcm_encrypt(
    key: &[u8; 16],
    nonce: &[u8],
    aad: &[u8],
    pt: &[u8],
) -> Result<(Vec<u8>, [u8; 16]), String> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let h = u128::from_be_bytes(aes128_encrypt_block_raw(&cipher, [0u8; 16]));
    let ghash = GhashTable::new(h);
    let j0 = gcm_j0(&ghash, nonce)?;
    let mut icb = j0;
    gcm_inc32(&mut icb);
    let ct = gcm_gctr(&cipher, icb, pt);
    let tag = gcm_compute_tag(&cipher, &ghash, j0, aad, &ct);
    Ok((ct, tag))
}

fn aes128_gcm_decrypt(
    key: &[u8; 16],
    nonce: &[u8],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
) -> Result<Vec<u8>, String> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let h = u128::from_be_bytes(aes128_encrypt_block_raw(&cipher, [0u8; 16]));
    let ghash = GhashTable::new(h);
    let j0 = gcm_j0(&ghash, nonce)?;
    let expected_tag = gcm_compute_tag(&cipher, &ghash, j0, aad, ct);
    if ct_eq_bytes(&expected_tag, tag) != 0xFF {
        return Err("AES_GCM.decrypt: authentication tag mismatch".to_string());
    }
    let mut icb = j0;
    gcm_inc32(&mut icb);
    Ok(gcm_gctr(&cipher, icb, ct))
}

/// Zero-allocation constant-time Poly1305 (RFC 8439 §2.5) in radix-2^44 (`[u64; 3]` limbs).
struct Poly1305State {
    r0: u64,
    r1: u64,
    r2: u64,
    s1: u64,
    s2: u64,
    h0: u64,
    h1: u64,
    h2: u64,
    pad0: u64,
    pad1: u64,
}

impl Poly1305State {
    #[inline]
    fn new(otk: &[u8; 32]) -> Self {
        let t0 = u64::from_le_bytes(otk[0..8].try_into().unwrap()) & 0x0fff_fffc_0fff_ffff;
        let t1 = u64::from_le_bytes(otk[8..16].try_into().unwrap()) & 0x0fff_fffc_0fff_fffc;
        let r0 = t0 & 0x0fff_ffff_ffff;
        let r1 = ((t0 >> 44) | (t1 << 20)) & 0x0fff_ffff_ffff;
        let r2 = (t1 >> 24) & 0x03ff_ffff_ffff;
        Self {
            r0,
            r1,
            r2,
            s1: r1 * 20,
            s2: r2 * 20,
            h0: 0,
            h1: 0,
            h2: 0,
            pad0: u64::from_le_bytes(otk[16..24].try_into().unwrap()),
            pad1: u64::from_le_bytes(otk[24..32].try_into().unwrap()),
        }
    }

    #[inline(always)]
    fn block_16(&mut self, blk: &[u8; 16]) {
        let t0 = u64::from_le_bytes(blk[0..8].try_into().unwrap());
        let t1 = u64::from_le_bytes(blk[8..16].try_into().unwrap());

        let h0 = self.h0 + (t0 & 0x0fff_ffff_ffff);
        let h1 = self.h1 + (((t0 >> 44) | (t1 << 20)) & 0x0fff_ffff_ffff);
        let h2 = self.h2 + ((t1 >> 24) | (1u64 << 40));

        let r0 = self.r0 as u128;
        let r1 = self.r1 as u128;
        let r2 = self.r2 as u128;
        let s1 = self.s1 as u128;
        let s2 = self.s2 as u128;

        let d0 = (h0 as u128) * r0 + (h1 as u128) * s2 + (h2 as u128) * s1;
        let mut d1 = (h0 as u128) * r1 + (h1 as u128) * r0 + (h2 as u128) * s2;
        let mut d2 = (h0 as u128) * r2 + (h1 as u128) * r1 + (h2 as u128) * r0;

        let c = (d0 >> 44) as u64;
        let mut nh0 = (d0 as u64) & 0x0fff_ffff_ffff;
        d1 += c as u128;
        let c = (d1 >> 44) as u64;
        let mut nh1 = (d1 as u64) & 0x0fff_ffff_ffff;
        d2 += c as u128;
        let c = (d2 >> 42) as u64;
        let nh2 = (d2 as u64) & 0x03ff_ffff_ffff;

        nh0 += c * 5;
        let c = nh0 >> 44;
        nh0 &= 0x0fff_ffff_ffff;
        nh1 += c;

        self.h0 = nh0;
        self.h1 = nh1;
        self.h2 = nh2;
    }

    /// Feed `data` zero-padded to a 16-byte multiple (RFC 8439 §2.8 AEAD construction).
    #[inline]
    fn update_padded_16(&mut self, data: &[u8]) {
        let mut chunks = data.chunks_exact(16);
        for chunk in &mut chunks {
            let blk: [u8; 16] = chunk.try_into().unwrap();
            self.block_16(&blk);
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut blk = [0u8; 16];
            blk[..rem.len()].copy_from_slice(rem);
            self.block_16(&blk);
        }
    }

    #[inline]
    fn finalize(self) -> [u8; 16] {
        let mut h0 = self.h0;
        let mut h1 = self.h1;
        let mut h2 = self.h2;

        let c = h1 >> 44;
        h1 &= 0x0fff_ffff_ffff;
        h2 += c;
        let c = h2 >> 42;
        h2 &= 0x03ff_ffff_ffff;
        h0 += c * 5;
        let c = h0 >> 44;
        h0 &= 0x0fff_ffff_ffff;
        h1 += c;
        let c = h1 >> 44;
        h1 &= 0x0fff_ffff_ffff;
        h2 += c;
        let c = h2 >> 42;
        h2 &= 0x03ff_ffff_ffff;
        h0 += c * 5;
        let c = h0 >> 44;
        h0 &= 0x0fff_ffff_ffff;
        h1 += c;

        // Compute g = h + 5 - 2^130; select g iff h >= 2^130 - 5 (branchless).
        let mut g0 = h0 + 5;
        let c = g0 >> 44;
        g0 &= 0x0fff_ffff_ffff;
        let mut g1 = h1 + c;
        let c = g1 >> 44;
        g1 &= 0x0fff_ffff_ffff;
        let g2 = h2.wrapping_add(c).wrapping_sub(1u64 << 42);

        let mask = (g2 >> 63).wrapping_sub(1);
        h0 = (g0 & mask) | (h0 & !mask);
        h1 = (g1 & mask) | (h1 & !mask);
        h2 = (g2 & mask) | (h2 & !mask);

        let f0 = h0 | (h1 << 44);
        let f1 = (h1 >> 20) | (h2 << 24);

        let (o0, carry) = f0.overflowing_add(self.pad0);
        let o1 = f1.wrapping_add(self.pad1).wrapping_add(carry as u64);

        let mut tag = [0u8; 16];
        tag[0..8].copy_from_slice(&o0.to_le_bytes());
        tag[8..16].copy_from_slice(&o1.to_le_bytes());
        tag
    }
}

fn chacha20_poly1305_tag(otk: &[u8; 32], aad: &[u8], ct: &[u8]) -> [u8; 16] {
    let mut st = Poly1305State::new(otk);
    st.update_padded_16(aad);
    st.update_padded_16(ct);
    let mut len_blk = [0u8; 16];
    len_blk[0..8].copy_from_slice(&(aad.len() as u64).to_le_bytes());
    len_blk[8..16].copy_from_slice(&(ct.len() as u64).to_le_bytes());
    st.block_16(&len_blk);
    st.finalize()
}

fn chacha20_poly1305_encrypt(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    pt: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    let blk0 = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&blk0[..32]);
    let ct = chacha20_xor(key, nonce, 1, pt);
    let tag = chacha20_poly1305_tag(&otk, aad, &ct);
    (ct, tag)
}

fn chacha20_poly1305_decrypt(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
) -> Result<Vec<u8>, String> {
    let blk0 = chacha20_block(key, 0, nonce);
    let mut otk = [0u8; 32];
    otk.copy_from_slice(&blk0[..32]);
    let expected = chacha20_poly1305_tag(&otk, aad, ct);
    if ct_eq_bytes(&expected, tag) != 0xFF {
        return Err("ChaCha20_Poly1305.decrypt: authentication tag mismatch".to_string());
    }
    Ok(chacha20_xor(key, nonce, 1, ct))
}

fn cmac_dbl(b: [u8; 16]) -> [u8; 16] {
    let msb = b[0] >> 7;
    let mut out = [0u8; 16];
    for i in 0..15 {
        out[i] = (b[i] << 1) | (b[i + 1] >> 7);
    }
    out[15] = (b[15] << 1) ^ (0x87 & 0u8.wrapping_sub(msb));
    out
}

fn aes128_cmac(key: &[u8; 16], msg: &[u8]) -> [u8; 16] {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let l = aes128_encrypt_block_raw(&cipher, [0u8; 16]);
    let k1 = cmac_dbl(l);
    let k2 = cmac_dbl(k1);

    let (n_blocks, complete) = if msg.is_empty() {
        (1usize, false)
    } else {
        ((msg.len() + 15) / 16, msg.len() % 16 == 0)
    };

    let mut m_last = [0u8; 16];
    let last_off = (n_blocks - 1) * 16;
    if complete {
        for i in 0..16 {
            m_last[i] = msg[last_off + i] ^ k1[i];
        }
    } else {
        let rem = &msg[last_off..];
        m_last[..rem.len()].copy_from_slice(rem);
        m_last[rem.len()] = 0x80;
        for i in 0..16 {
            m_last[i] ^= k2[i];
        }
    }

    let mut x = [0u8; 16];
    for b_idx in 0..(n_blocks - 1) {
        let off = b_idx * 16;
        let mut y = [0u8; 16];
        for i in 0..16 {
            y[i] = x[i] ^ msg[off + i];
        }
        x = aes128_encrypt_block_raw(&cipher, y);
    }
    let mut y = [0u8; 16];
    for i in 0..16 {
        y[i] = x[i] ^ m_last[i];
    }
    aes128_encrypt_block_raw(&cipher, y)
}

fn aes128_cfb128(data: &[u8], key: &[u8; 16], iv: &[u8; 16], decrypt: bool) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut feedback = *iv;
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        let ks = aes128_encrypt_block_raw(&cipher, feedback);
        let mut next_fb = [0u8; 16];
        for (i, &b) in chunk.iter().enumerate() {
            let y = b ^ ks[i];
            out.push(y);
            next_fb[i] = if decrypt { b } else { y };
        }
        if chunk.len() == 16 {
            feedback = next_fb;
        }
    }
    out
}

fn aes128_ofb128(data: &[u8], key: &[u8; 16], iv: &[u8; 16]) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut state = *iv;
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        state = aes128_encrypt_block_raw(&cipher, state);
        for (i, &b) in chunk.iter().enumerate() {
            out.push(b ^ state[i]);
        }
    }
    out
}

fn aes128_ctr128(data: &[u8], key: &[u8; 16], iv: &[u8; 16]) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut counter = u128::from_be_bytes(*iv);
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks(16) {
        let ks = aes128_encrypt_block_raw(&cipher, counter.to_be_bytes());
        for (i, &b) in chunk.iter().enumerate() {
            out.push(b ^ ks[i]);
        }
        counter = counter.wrapping_add(1);
    }
    out
}

// ---------------------------------------------------------------------------
// Concrete Algebraic Poseidon2 over Goldilocks Field (p = 2^64 - 2^32 + 1)
// Width t = 8, S-box d = 7, R_F = 8 full external rounds, R_P = 22 partial rounds
// ---------------------------------------------------------------------------

const POSEIDON2_GOLDILOCKS_P: u64 = 0xffff_ffff_0000_0001u64;
const POSEIDON2_T: usize = 8;
const POSEIDON2_RF_HALF: usize = 4;
const POSEIDON2_RP: usize = 22;
const POSEIDON2_D_INV: u64 = 10_540_996_611_094_048_183u64; // 7^-1 mod (p - 1)
const POSEIDON2_DIAG: [u64; POSEIDON2_T] = [1, 2, 4, 8, 16, 32, 64, 128];

#[inline(always)]
fn gl_add(a: u64, b: u64) -> u64 {
    let s = (a as u128) + (b as u128);
    (s % (POSEIDON2_GOLDILOCKS_P as u128)) as u64
}

#[inline(always)]
fn gl_sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        POSEIDON2_GOLDILOCKS_P - (b - a)
    }
}

#[inline(always)]
fn gl_mul(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (POSEIDON2_GOLDILOCKS_P as u128)) as u64
}

fn gl_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = gl_mul(acc, base);
        }
        base = gl_mul(base, base);
        exp >>= 1;
    }
    acc
}

#[inline(always)]
fn gl_pow7(x: u64) -> u64 {
    let x2 = gl_mul(x, x);
    let x4 = gl_mul(x2, x2);
    let x6 = gl_mul(x4, x2);
    gl_mul(x6, x)
}

#[inline(always)]
fn gl_inv(x: u64) -> u64 {
    gl_pow(x, POSEIDON2_GOLDILOCKS_P - 2)
}

struct Poseidon2RoundConstants {
    ext_pre: [[u64; POSEIDON2_T]; POSEIDON2_RF_HALF],
    internal: [u64; POSEIDON2_RP],
    ext_post: [[u64; POSEIDON2_T]; POSEIDON2_RF_HALF],
    inv_3: u64,
    inv_35: u64,
    diag_inv: [u64; POSEIDON2_T],
    sm_alpha: u64,
}

fn poseidon2_rc() -> &'static Poseidon2RoundConstants {
    static RC: OnceLock<Poseidon2RoundConstants> = OnceLock::new();
    RC.get_or_init(|| {
        let mut idx = 0u32;
        let mut next_rc = || -> u64 {
            let mut h = blake3::Hasher::new();
            h.update(b"ProofOven::Poseidon2::Goldilocks::t8::RC::");
            h.update(&idx.to_le_bytes());
            idx += 1;
            let out = h.finalize();
            let raw = u64::from_le_bytes(out.as_bytes()[0..8].try_into().unwrap());
            raw % POSEIDON2_GOLDILOCKS_P
        };
        let mut ext_pre = [[0u64; POSEIDON2_T]; POSEIDON2_RF_HALF];
        for r in 0..POSEIDON2_RF_HALF {
            for j in 0..POSEIDON2_T {
                ext_pre[r][j] = next_rc();
            }
        }
        let mut internal = [0u64; POSEIDON2_RP];
        for r in 0..POSEIDON2_RP {
            internal[r] = next_rc();
        }
        let mut ext_post = [[0u64; POSEIDON2_T]; POSEIDON2_RF_HALF];
        for r in 0..POSEIDON2_RF_HALF {
            for j in 0..POSEIDON2_T {
                ext_post[r][j] = next_rc();
            }
        }
        let mut diag_inv = [0u64; POSEIDON2_T];
        let mut sum_inv = 1u64;
        for i in 0..POSEIDON2_T {
            diag_inv[i] = gl_inv(POSEIDON2_DIAG[i]);
            sum_inv = gl_add(sum_inv, diag_inv[i]);
        }
        Poseidon2RoundConstants {
            ext_pre,
            internal,
            ext_post,
            inv_3: gl_inv(3),
            inv_35: gl_inv(35),
            diag_inv,
            sm_alpha: gl_inv(sum_inv),
        }
    })
}

/// 4x4 circulant MDS matrix M_4 = circ(2, 3, 1, 1) over Goldilocks field.
#[inline]
fn poseidon2_m4(x: &mut [u64]) {
    let [a, b, c, d] = [x[0], x[1], x[2], x[3]];
    let s = gl_add(gl_add(a, b), gl_add(c, d));
    // Row 0: 2a + 3b + c + d = s + a + 2b
    x[0] = gl_add(gl_add(s, a), gl_add(b, b));
    // Row 1: a + 2b + 3c + d = s + b + 2c
    x[1] = gl_add(gl_add(s, b), gl_add(c, c));
    // Row 2: a + b + 2c + 3d = s + c + 2d
    x[2] = gl_add(gl_add(s, c), gl_add(d, d));
    // Row 3: 3a + b + c + 2d = s + d + 2a
    x[3] = gl_add(gl_add(s, d), gl_add(a, a));
}

/// Exact inverse of M_4 = circ(2, 3, 1, 1): 35^-1 * circ(-4, 3, -11, 17).
#[inline]
fn poseidon2_m4_inv(x: &mut [u64], inv_35: u64) {
    let p = POSEIDON2_GOLDILOCKS_P;
    let c0 = p - 4;
    let c1 = 3u64;
    let c2 = p - 11;
    let c3 = 17u64;
    let [a, b, c, d] = [x[0], x[1], x[2], x[3]];
    let dot = |v0: u64, v1: u64, v2: u64, v3: u64| -> u64 {
        let t = gl_add(
            gl_add(gl_mul(c0, v0), gl_mul(c1, v1)),
            gl_add(gl_mul(c2, v2), gl_mul(c3, v3)),
        );
        gl_mul(t, inv_35)
    };
    x[0] = dot(a, b, c, d);
    x[1] = dot(b, c, d, a);
    x[2] = dot(c, d, a, b);
    x[3] = dot(d, a, b, c);
}

/// External linear layer M_E = circ(2*M_4, M_4) for t = 8.
fn poseidon2_external_linear(s: &mut [u64; POSEIDON2_T]) {
    poseidon2_m4(&mut s[0..4]);
    poseidon2_m4(&mut s[4..8]);
    for i in 0..4 {
        let sum = gl_add(s[i], s[i + 4]);
        s[i] = gl_add(s[i], sum);
        s[i + 4] = gl_add(s[i + 4], sum);
    }
}

fn poseidon2_external_linear_inv(s: &mut [u64; POSEIDON2_T], rc: &Poseidon2RoundConstants) {
    for i in 0..4 {
        let a = s[i];
        let b = s[i + 4];
        // Inverse of [[2, 1], [1, 2]] is (1/3) * [[2, -1], [-1, 2]]
        s[i] = gl_mul(gl_sub(gl_add(a, a), b), rc.inv_3);
        s[i + 4] = gl_mul(gl_sub(gl_add(b, b), a), rc.inv_3);
    }
    poseidon2_m4_inv(&mut s[0..4], rc.inv_35);
    poseidon2_m4_inv(&mut s[4..8], rc.inv_35);
}

/// Internal linear layer M_I = diag(mu) + J: y_i = mu_i * x_i + sum(x).
fn poseidon2_internal_linear(s: &mut [u64; POSEIDON2_T]) {
    let mut sum = 0u64;
    for &x in s.iter() {
        sum = gl_add(sum, x);
    }
    for i in 0..POSEIDON2_T {
        s[i] = gl_add(gl_mul(POSEIDON2_DIAG[i], s[i]), sum);
    }
}

/// Exact inverse of M_I = diag(mu) + 1*1^T via Sherman-Morrison.
fn poseidon2_internal_linear_inv(s: &mut [u64; POSEIDON2_T], rc: &Poseidon2RoundConstants) {
    let mut w = [0u64; POSEIDON2_T];
    let mut sum_w = 0u64;
    for i in 0..POSEIDON2_T {
        w[i] = gl_mul(rc.diag_inv[i], s[i]);
        sum_w = gl_add(sum_w, w[i]);
    }
    let scale = gl_mul(rc.sm_alpha, sum_w);
    for i in 0..POSEIDON2_T {
        s[i] = gl_sub(w[i], gl_mul(rc.diag_inv[i], scale));
    }
}

pub fn poseidon2_permute(state: &mut [u64; POSEIDON2_T]) {
    let rc = poseidon2_rc();
    for x in state.iter_mut() {
        *x %= POSEIDON2_GOLDILOCKS_P;
    }
    poseidon2_external_linear(state);
    for r in 0..POSEIDON2_RF_HALF {
        for j in 0..POSEIDON2_T {
            state[j] = gl_pow7(gl_add(state[j], rc.ext_pre[r][j]));
        }
        poseidon2_external_linear(state);
    }
    for r in 0..POSEIDON2_RP {
        state[0] = gl_pow7(gl_add(state[0], rc.internal[r]));
        poseidon2_internal_linear(state);
    }
    for r in 0..POSEIDON2_RF_HALF {
        for j in 0..POSEIDON2_T {
            state[j] = gl_pow7(gl_add(state[j], rc.ext_post[r][j]));
        }
        poseidon2_external_linear(state);
    }
}

pub fn poseidon2_permute_inv(state: &mut [u64; POSEIDON2_T]) {
    let rc = poseidon2_rc();
    for x in state.iter_mut() {
        *x %= POSEIDON2_GOLDILOCKS_P;
    }
    for r in (0..POSEIDON2_RF_HALF).rev() {
        poseidon2_external_linear_inv(state, rc);
        for j in 0..POSEIDON2_T {
            state[j] = gl_sub(gl_pow(state[j], POSEIDON2_D_INV), rc.ext_post[r][j]);
        }
    }
    for r in (0..POSEIDON2_RP).rev() {
        poseidon2_internal_linear_inv(state, rc);
        state[0] = gl_sub(gl_pow(state[0], POSEIDON2_D_INV), rc.internal[r]);
    }
    for r in (0..POSEIDON2_RF_HALF).rev() {
        poseidon2_external_linear_inv(state, rc);
        for j in 0..POSEIDON2_T {
            state[j] = gl_sub(gl_pow(state[j], POSEIDON2_D_INV), rc.ext_pre[r][j]);
        }
    }
    poseidon2_external_linear_inv(state, rc);
}

fn poseidon2_sponge_hash(inputs: &[u64]) -> u64 {
    const RATE: usize = 4;
    let mut state = [0u64; POSEIDON2_T];
    // Capacity domain separator encodes input length
    state[RATE] = (inputs.len() as u64) % POSEIDON2_GOLDILOCKS_P;

    let mut padded = Vec::with_capacity(inputs.len() + RATE);
    for &x in inputs {
        padded.push(x % POSEIDON2_GOLDILOCKS_P);
    }
    padded.push(1u64);
    while padded.len() % RATE != 0 {
        padded.push(0u64);
    }
    for chunk in padded.chunks_exact(RATE) {
        for i in 0..RATE {
            state[i] = gl_add(state[i], chunk[i]);
        }
        poseidon2_permute(&mut state);
    }
    state[0]
}

fn value_to_goldilocks_elems(v: &Value, out: &mut Vec<u64>) -> Result<(), String> {
    let p_big = BigInt::from(POSEIDON2_GOLDILOCKS_P);
    match v {
        Value::List(xs) | Value::Tuple(xs) => {
            for x in xs {
                value_to_goldilocks_elems(x, out)?;
            }
            Ok(())
        }
        Value::Int(n) => {
            let m = mod_norm(&BigInt::from(*n), &p_big);
            out.push(m.magnitude().iter_u64_digits().next().unwrap_or(0));
            Ok(())
        }
        Value::Byte(b) => {
            out.push(*b as u64);
            Ok(())
        }
        Value::BigInt(b) | Value::ModInt { val: b, .. } => {
            let m = mod_norm(b, &p_big);
            out.push(m.magnitude().iter_u64_digits().next().unwrap_or(0));
            Ok(())
        }
        Value::Bytes(bs) => {
            for chunk in bs.chunks(7) {
                let mut acc = 0u64;
                for &b in chunk {
                    acc = (acc << 8) | (b as u64);
                }
                out.push(acc % POSEIDON2_GOLDILOCKS_P);
            }
            Ok(())
        }
        Value::Str(s) => {
            for chunk in s.as_bytes().chunks(7) {
                let mut acc = 0u64;
                for &b in chunk {
                    acc = (acc << 8) | (b as u64);
                }
                out.push(acc % POSEIDON2_GOLDILOCKS_P);
            }
            Ok(())
        }
        other => {
            let bs = value_to_bytes_compact(other)?;
            let m = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &bs), &p_big);
            out.push(m.magnitude().iter_u64_digits().next().unwrap_or(0));
            Ok(())
        }
    }
}

fn poseidon2_parse_inputs(args: &[Value]) -> Result<Vec<u64>, String> {
    let mut elems = Vec::new();
    for a in args {
        value_to_goldilocks_elems(a, &mut elems)?;
    }
    Ok(elems)
}

fn poseidon2_parse_state(args: &[Value]) -> Result<[u64; POSEIDON2_T], String> {
    if args.len() != 1 {
        return Err(format!(
            "Poseidon2.permute expects 1 list of {POSEIDON2_T} field elements"
        ));
    }
    let items = match &args[0] {
        Value::List(xs) | Value::Tuple(xs) => xs,
        other => {
            return Err(format!(
                "Poseidon2.permute expects a list of {POSEIDON2_T} integers, got {}",
                other.type_name()
            ));
        }
    };
    if items.len() != POSEIDON2_T {
        return Err(format!(
            "Poseidon2 state width must be {POSEIDON2_T}, got {}",
            items.len()
        ));
    }
    let p_big = BigInt::from(POSEIDON2_GOLDILOCKS_P);
    let mut st = [0u64; POSEIDON2_T];
    for (i, item) in items.iter().enumerate() {
        let bi = mod_norm(&value_to_bigint(item)?, &p_big);
        st[i] = bi.magnitude().iter_u64_digits().next().unwrap_or(0);
    }
    Ok(st)
}

// ---------------------------------------------------------------------------
// Prime Sampling & Goldreich-Levin Hard-Core Predicate Helpers
// ---------------------------------------------------------------------------

fn sample_prime<R: RngCore>(rng: &mut R, bits: usize, blum: bool) -> BigInt {
    let byte_len = (bits + 7) / 8;
    let top_bit_in_first_byte = (bits - 1) % 8;
    // Keep bits 0..=top_bit; `1u8 << 8` would overflow when `bits % 8 == 0`.
    let first_byte_mask = 0xFFu8 >> (7 - top_bit_in_first_byte);
    let mut buf = vec![0u8; byte_len];
    loop {
        rng.fill_bytes(&mut buf);
        buf[0] &= first_byte_mask;
        buf[0] |= 1u8 << top_bit_in_first_byte;
        let last = buf.len() - 1;
        buf[last] |= 1u8;
        if blum {
            buf[last] |= 0x03;
        }
        let mut candidate = BigInt::from_bytes_be(Sign::Plus, &buf);
        let step = BigInt::from(if blum { 4 } else { 2 });
        for _ in 0..256 {
            if is_prime_big(&candidate) {
                return candidate;
            }
            candidate += &step;
        }
    }
}

fn sample_coprime<R: RngCore>(rng: &mut R, n: &BigInt) -> BigInt {
    let byte_len = ((n.bits() as usize) + 7) / 8;
    let mut buf = vec![0u8; byte_len.max(1)];
    loop {
        rng.fill_bytes(&mut buf);
        let r = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), n);
        if r > BigInt::one() && r.gcd(n).is_one() {
            return r;
        }
    }
}

fn goldreich_levin_bit_eval(x: &Value, r: &Value) -> Result<i128, String> {
    match (x, r) {
        (Value::Bytes(xb), Value::Bytes(rb)) => {
            if xb.len() != rb.len() {
                return Err(format!(
                    "goldreich_levin_bit requires equal-length byte strings, got {} and {}",
                    xb.len(),
                    rb.len()
                ));
            }
            let mut parity = 0u32;
            for (&a, &b) in xb.iter().zip(rb.iter()) {
                parity ^= (a & b).count_ones();
            }
            Ok((parity & 1) as i128)
        }
        (Value::List(xl) | Value::Tuple(xl), Value::List(rl) | Value::Tuple(rl)) => {
            if xl.len() != rl.len() {
                return Err(format!(
                    "goldreich_levin_bit requires equal-length bit vectors, got {} and {}",
                    xl.len(),
                    rl.len()
                ));
            }
            let mut parity = 0i128;
            for (a, b) in xl.iter().zip(rl.iter()) {
                parity ^= (a.as_i128()? & 1) & (b.as_i128()? & 1);
            }
            Ok(parity & 1)
        }
        _ => {
            let xi = value_to_bigint(x)?;
            let ri = value_to_bigint(r)?;
            let (_, xb) = xi.to_bytes_le();
            let (_, rb) = ri.to_bytes_le();
            let mut parity = 0u32;
            for (&a, &b) in xb.iter().zip(rb.iter()) {
                parity ^= (a & b).count_ones();
            }
            Ok((parity & 1) as i128)
        }
    }
}

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    // Handle dynamic RandomOracle callable names: `RO:<name>`
    if let Some(oracle_name) = name.strip_prefix("RO:") {
        return Some((|| {
            let data = encode_hash_inputs(pos_args)?;
            let mut out = query_random_oracle(oracle_name, &data, session);
            if let Some(&nbytes) = session.stub_output_bytes.get(oracle_name) {
                if nbytes < out.len() {
                    out.truncate(nbytes);
                }
            }
            if !session.suppress_logs {
                session.record_ro_query(oracle_name, &hex_encode(&data), &hex_encode(&out));
            }
            Ok(Value::Bytes(out))
        })());
    }

    let res = match name {
        "SHA256" => (|| {
            let data: Cow<'_, [u8]> = if pos_args.len() == 1 {
                if let Value::Bytes(bs) = &pos_args[0] {
                    Cow::Borrowed(bs.as_slice())
                } else {
                    Cow::Owned(encode_hash_inputs(pos_args)?)
                }
            } else {
                Cow::Owned(encode_hash_inputs(pos_args)?)
            };
            if session.opts.trace_into_primitives {
                return Ok(Value::Bytes(
                    crate::stdlib::trace_primitives::trace_sha256_to_session(&data, session),
                ));
            }
            Ok(Value::Bytes(sha256_bytes(&data)))
        })(),
        "SHA3_256" => (|| {
            let data: Cow<'_, [u8]> = if pos_args.len() == 1 {
                if let Value::Bytes(bs) = &pos_args[0] {
                    Cow::Borrowed(bs.as_slice())
                } else {
                    Cow::Owned(encode_hash_inputs(pos_args)?)
                }
            } else {
                Cow::Owned(encode_hash_inputs(pos_args)?)
            };
            Ok(Value::Bytes(sha3_256_bytes(&data).to_vec()))
        })(),
        "HMAC_SHA256" => (|| {
            if pos_args.len() != 2 {
                return Err("HMAC_SHA256(key, msg) expects 2 arguments".to_string());
            }
            let key = value_bytes_cow(&pos_args[0])?;
            let msg = value_bytes_cow(&pos_args[1])?;
            Ok(Value::Bytes(hmac_sha256_bytes(&key, &msg).to_vec()))
        })(),
        "BLAKE3" => (|| {
            let data: Cow<'_, [u8]> = if pos_args.len() == 1 {
                if let Value::Bytes(bs) = &pos_args[0] {
                    Cow::Borrowed(bs.as_slice())
                } else {
                    Cow::Owned(encode_hash_inputs(pos_args)?)
                }
            } else {
                Cow::Owned(encode_hash_inputs(pos_args)?)
            };
            Ok(Value::Bytes(blake3::hash(&data).as_bytes().to_vec()))
        })(),
        "ChaCha20.encrypt" | "ChaCha20.decrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(format!(
                    "{name}(key_32, nonce_12, counter_u32, data) expects 4 arguments"
                ));
            }
            let key_vec = pos_args[0].as_bytes()?;
            let nonce_vec = pos_args[1].as_bytes()?;
            let counter_i = pos_args[2].as_i128()?;
            let data = pos_args[3].as_bytes()?;
            let key: [u8; 32] = key_vec
                .try_into()
                .map_err(|_| format!("{name} requires a 32-byte key"))?;
            let nonce: [u8; 12] = nonce_vec
                .try_into()
                .map_err(|_| format!("{name} requires a 12-byte nonce"))?;
            let counter = u32::try_from(counter_i)
                .map_err(|_| format!("{name} counter must fit in u32"))?;
            Ok(Value::Bytes(chacha20_xor(&key, &nonce, counter, &data)))
        })(),
        "MLKEM.keygen" => (|| {
            let level = match pos_args.first() {
                Some(v) => v.as_i128()?,
                None => 768,
            };
            let (pk, sk) = mlkem_keygen(level, &mut session.rng)?;
            Ok(Value::Tuple(vec![Value::Bytes(pk), Value::Bytes(sk)]))
        })(),
        "MLKEM.encaps" => (|| {
            if pos_args.len() != 1 {
                return Err("MLKEM.encaps(pk) expects 1 argument".to_string());
            }
            let pk = pos_args[0].as_bytes()?;
            let (ct, ss) = mlkem_encaps(&pk, &mut session.rng)?;
            Ok(Value::Tuple(vec![Value::Bytes(ct), Value::Bytes(ss)]))
        })(),
        "MLKEM.decaps" => (|| {
            if pos_args.len() != 2 {
                return Err("MLKEM.decaps(sk, ct) expects 2 arguments".to_string());
            }
            let sk = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            let ss = mlkem_decaps(&sk, &ct)?;
            Ok(Value::Bytes(ss))
        })(),
        "Poseidon2" | "Poseidon2.hash" => (|| {
            let elems = poseidon2_parse_inputs(pos_args)?;
            Ok(Value::Int(poseidon2_sponge_hash(&elems) as i128))
        })(),
        "Poseidon2.permute" => (|| {
            let mut st = poseidon2_parse_state(pos_args)?;
            poseidon2_permute(&mut st);
            Ok(Value::List(
                st.into_iter().map(|x| Value::Int(x as i128)).collect(),
            ))
        })(),
        "Poseidon2.permute_inv" => (|| {
            let mut st = poseidon2_parse_state(pos_args)?;
            poseidon2_permute_inv(&mut st);
            Ok(Value::List(
                st.into_iter().map(|x| Value::Int(x as i128)).collect(),
            ))
        })(),
        "RandomOracle" => {
            let tag = pos_args
                .first()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .unwrap_or_else(|| "RO".to_string());
            Ok(Value::BuiltinFn(format!("RO:{tag}")))
        }
        "AES128.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES128.encrypt(key, pt) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let pt = pos_args[1].as_bytes()?;
            if pt.len() != 16 || key.len() != 16 {
                return Err("AES128.encrypt requires 16-byte key and 16-byte pt".to_string());
            }
            if session.opts.trace_into_primitives {
                let pt_arr: [u8; 16] = pt.try_into().unwrap();
                let key_arr: [u8; 16] = key.try_into().unwrap();
                let ct = crate::stdlib::trace_primitives::trace_aes128_to_session(
                    &pt_arr, &key_arr, session,
                );
                return Ok(Value::Bytes(ct.to_vec()));
            }
            let cipher = Aes128::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&pt);
            cipher.encrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES128.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES128.decrypt(key, ct) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            if ct.len() != 16 || key.len() != 16 {
                return Err("AES128.decrypt requires 16-byte key and 16-byte ct".to_string());
            }
            let cipher = Aes128::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&ct);
            cipher.decrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES256.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES256.encrypt(key, pt) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let pt = pos_args[1].as_bytes()?;
            if pt.len() != 16 || key.len() != 32 {
                return Err("AES256.encrypt requires 32-byte key and 16-byte pt".to_string());
            }
            let cipher = Aes256::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&pt);
            cipher.encrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES256.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES256.decrypt(key, ct) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            if ct.len() != 16 || key.len() != 32 {
                return Err("AES256.decrypt requires 32-byte key and 16-byte ct".to_string());
            }
            let cipher = Aes256::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&ct);
            cipher.decrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "P256.order" => Ok(bigint_to_value(p256_order())),
        "P256.generator" => Ok(curve_generator("P256")),
        "P256.identity" => Ok(curve_identity("P256")),
        "P256.is_on_curve" => ec_is_on_curve(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("P256.is_on_curve expects a point".to_string())),
        })
        .map(Value::Bool),
        "P384.order" => Ok(bigint_to_value(p384_order())),
        "P384.prime" => Ok(bigint_to_value(p384_prime())),
        "P384.generator" => Ok(curve_generator("P384")),
        "P384.identity" => Ok(curve_identity("P384")),
        "P384.is_on_curve" => (|| {
            let v = pos_args
                .first()
                .ok_or("P384.is_on_curve expects a point")?;
            if ec_curve_name(v) != Some("P384") {
                return Ok(Value::Bool(false));
            }
            Ok(Value::Bool(ec_is_on_curve(v)?))
        })(),
        "P384.add" => (|| {
            if pos_args.len() != 2 {
                return Err("P384.add(P, Q) expects 2 points".to_string());
            }
            if ec_curve_name(&pos_args[0]) != Some("P384")
                || ec_curve_name(&pos_args[1]) != Some("P384")
            {
                return Err("P384.add expects two P384 points".to_string());
            }
            ec_add(&pos_args[0], &pos_args[1])
        })(),
        "P384.mul" | "P384.scalar_mul" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(k, P) expects 2 arguments"));
            }
            let (pt, scalar_val) = if is_ec_point(&pos_args[0]) && !is_ec_point(&pos_args[1]) {
                (&pos_args[0], &pos_args[1])
            } else if is_ec_point(&pos_args[1]) && !is_ec_point(&pos_args[0]) {
                (&pos_args[1], &pos_args[0])
            } else {
                return Err(format!(
                    "{name} expects one scalar and one P384 point"
                ));
            };
            if ec_curve_name(pt) != Some("P384") {
                return Err(format!("{name} expects a P384 point"));
            }
            let scalar = value_to_bigint(scalar_val)?;
            ec_scalar_mul(pt, &scalar)
        })(),
        "P384.neg" => (|| {
            let v = pos_args.first().ok_or("P384.neg(P) expects 1 point")?;
            if ec_curve_name(v) != Some("P384") {
                return Err("P384.neg expects a P384 point".to_string());
            }
            ec_neg(v)
        })(),
        "P384.to_bytes" => (|| {
            let v = pos_args.first().ok_or("P384.to_bytes(P) expects 1 point")?;
            if ec_curve_name(v) != Some("P384") {
                return Err("P384.to_bytes expects a P384 point".to_string());
            }
            Ok(Value::Bytes(ec_point_to_bytes(v)?))
        })(),
        "P384.from_bytes" => (|| {
            let v = pos_args
                .first()
                .ok_or("P384.from_bytes(bs) expects 1 bytes argument")?;
            let bs = v.as_bytes()?;
            p384_from_bytes(&bs)
        })(),
        "Ristretto255.order" => Ok(bigint_to_value(ristretto_order())),
        "Ristretto255.generator" => Ok(curve_generator("Ristretto255")),
        "Ristretto255.identity" => Ok(curve_identity("Ristretto255")),
        "Ristretto255.is_on_curve" => ec_is_on_curve(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("Ristretto255.is_on_curve expects a point".to_string())),
        })
        .map(Value::Bool),
        "BLS12_381.order" => Ok(bigint_to_value(bls_order())),
        "BLS12_381.g1" | "BLS12_381.generator_g1" => Ok(curve_generator("BLS12_381_G1")),
        "BLS12_381.g2" | "BLS12_381.generator_g2" => Ok(curve_generator("BLS12_381_G2")),
        "BLS12_381.identity_g1" => Ok(curve_identity("BLS12_381_G1")),
        "BLS12_381.identity_g2" => Ok(curve_identity("BLS12_381_G2")),
        "BLS12_381.gt_identity" => Ok(curve_identity("BLS12_381_GT")),
        "BLS12_381.is_gt_identity" => (|| {
            let gt = value_to_bls_gt(
                pos_args
                    .first()
                    .ok_or("BLS12_381.is_gt_identity expects 1 GT element")?,
            )?;
            Ok(Value::Bool(gt.0 == Fq12::ONE))
        })(),
        "BLS12_381.is_on_curve" => ec_is_on_curve(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("BLS12_381.is_on_curve expects a point".to_string())),
        })
        .map(Value::Bool),
        "BLS12_381.scalar_mul_g1" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.scalar_mul_g1(P, s) expects 2 args".to_string());
            }
            let p = value_to_bls_g1_affine(&pos_args[0])?;
            let fr = value_to_bls_fr(&pos_args[1])?;
            Ok(make_bls_g1_point(p.mul_bigint(fr.into_bigint())))
        })(),
        "BLS12_381.scalar_mul_g2" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.scalar_mul_g2(Q, s) expects 2 args".to_string());
            }
            let q = value_to_bls_g2_affine(&pos_args[0])?;
            let fr = value_to_bls_fr(&pos_args[1])?;
            Ok(make_bls_g2_point(q.mul_bigint(fr.into_bigint())))
        })(),
        "BLS12_381.add_g1" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.add_g1(P1, P2) expects 2 args".to_string());
            }
            let p1 = value_to_bls_g1_affine(&pos_args[0])?;
            let p2 = value_to_bls_g1_affine(&pos_args[1])?;
            Ok(make_bls_g1_point(p1.into_group() + p2))
        })(),
        "BLS12_381.add_g2" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.add_g2(Q1, Q2) expects 2 args".to_string());
            }
            let q1 = value_to_bls_g2_affine(&pos_args[0])?;
            let q2 = value_to_bls_g2_affine(&pos_args[1])?;
            Ok(make_bls_g2_point(q1.into_group() + q2))
        })(),
        "BLS12_381.pair" | "BLS12_381.pairing" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.pairing(P, Q) expects 2 points".to_string());
            }
            let p = value_to_bls_g1_affine(&pos_args[0])?;
            let q = value_to_bls_g2_affine(&pos_args[1])?;
            if p == G1Affine::generator() && q == G2Affine::generator() {
                return Ok(make_bls_gt_point(bls_gt_generator()));
            }
            Ok(make_bls_gt_point(Bls12_381::pairing(p, q)))
        })(),
        "BLS12_381.gt_pow" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.gt_pow(gt, s) expects 2 args".to_string());
            }
            let gt = value_to_bls_gt(&pos_args[0])?;
            let fr = value_to_bls_fr(&pos_args[1])?;
            Ok(make_bls_gt_point(gt * fr))
        })(),
        "BLS12_381.gt_mul" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.gt_mul(gt1, gt2) expects 2 args".to_string());
            }
            let gt1 = value_to_bls_gt(&pos_args[0])?;
            let gt2 = value_to_bls_gt(&pos_args[1])?;
            Ok(make_bls_gt_point(gt1 + gt2))
        })(),
        "BLS12_381.pairing_check" => (|| {
            if pos_args.len() != 4 {
                return Err("pairing_check(P1, Q1, P2, Q2) expects 4 points".to_string());
            }
            let p1 = value_to_bls_g1_affine(&pos_args[0])?;
            let q1 = value_to_bls_g2_affine(&pos_args[1])?;
            let p2 = value_to_bls_g1_affine(&pos_args[2])?;
            let q2 = value_to_bls_g2_affine(&pos_args[3])?;
            let prod = Bls12_381::multi_pairing([p1, -p2], [q1, q2]);
            Ok(Value::Bool(prod.0 == Fq12::ONE))
        })(),
        "BLS12_381.hash_to_g1" => (|| {
            if pos_args.is_empty() || pos_args.len() > 2 {
                return Err(
                    "BLS12_381.hash_to_g1(msg, dst?) expects 1 or 2 arguments".to_string(),
                );
            }
            let msg = value_to_bytes_compact(&pos_args[0])?;
            if let Some(dst_val) = pos_args.get(1) {
                let dst = value_to_bytes_compact(dst_val)?;
                let pt = bls_hash_to_g1_affine_with_dst(&msg, &dst)?;
                Ok(make_bls_g1_point(pt.into_group()))
            } else {
                Ok(make_bls_g1_point(bls_hash_to_g1(&msg)))
            }
        })(),
        "BLS12_381.sign" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.sign(sk, msg) expects 2 args".to_string());
            }
            let sk = value_to_bls_fr(&pos_args[0])?;
            let msg = value_to_bytes_compact(&pos_args[1])?;
            let h_m = bls_hash_to_g1_affine(&msg);
            Ok(make_bls_g1_point(h_m.mul_bigint(sk.into_bigint())))
        })(),
        "BLS12_381.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("BLS12_381.verify(pk_g2, msg, sig_g1) expects 3 args".to_string());
            }
            let Ok(pk) = value_to_bls_g2_affine(&pos_args[0]) else {
                return Ok(Value::Bool(false));
            };
            if pk.is_zero() {
                return Ok(Value::Bool(false));
            }
            let msg = value_to_bytes_compact(&pos_args[1])?;
            let Ok(sig) = value_to_bls_g1_affine(&pos_args[2]) else {
                return Ok(Value::Bool(false));
            };
            let h_m = bls_hash_to_g1_affine(&msg);
            // Single final exponentiation via multi_pairing: e(-sig, G2) * e(H(m), pk) == 1_GT.
            let g1s = [BlsG1Prepared::from(-sig), BlsG1Prepared::from(h_m)];
            let g2s = [bls_g2_gen_prepared().clone(), BlsG2Prepared::from(pk)];
            let prod = Bls12_381::multi_pairing(g1s, g2s);
            Ok(Value::Bool(prod.0 == Fq12::ONE))
        })(),
        "Shamir.split" => (|| {
            if pos_args.len() < 3 {
                return Err("Shamir.split(secret, t, n, p?) expects 3 or 4 args".to_string());
            }
            let secret = value_to_bigint(&pos_args[0])?;
            let t = pos_args[1].as_i128()? as usize;
            let n = pos_args[2].as_i128()? as usize;
            if t == 0 || t > n {
                return Err("Shamir.split requires 1 <= t <= n".to_string());
            }
            let p = pos_args
                .get(3)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            let mut coeffs = Vec::with_capacity(t);
            coeffs.push(mod_norm(&secret, &p));
            for _ in 1..t {
                let mut buf = [0u8; 32];
                session.rng.fill_bytes(&mut buf);
                coeffs.push(mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), &p));
            }
            let mut shares = Vec::with_capacity(n);
            for i in 1..=n {
                let x = BigInt::from(i as i128);
                let y = poly_eval_mod(&coeffs, &x, &p);
                shares.push(Value::Tuple(vec![bigint_to_value(x), bigint_to_value(y)]));
            }
            Ok(Value::List(shares))
        })(),
        "Shamir.reconstruct" => (|| {
            if pos_args.is_empty() {
                return Err("Shamir.reconstruct(shares, p?) expects 1 or 2 args".to_string());
            }
            let xs = match &pos_args[0] {
                Value::List(xs) => xs,
                _ => return Err("Shamir.reconstruct shares must be a list".to_string()),
            };
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            let mut pts = Vec::with_capacity(xs.len());
            for item in xs {
                match item {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                        pts.push((value_to_bigint(&t[0])?, value_to_bigint(&t[1])?));
                    }
                    other => return Err(format!("invalid share: {other}")),
                }
            }
            Ok(bigint_to_value(lagrange_interp_at(&pts, &BigInt::zero(), &p)?))
        })(),
        "ElGamal.keygen" => (|| {
            let curve = match pos_args.first() {
                None => "Ristretto255",
                Some(v) => match is_curve_namespace(v) {
                    Some("Ristretto255") => "Ristretto255",
                    Some("P256") => "P256",
                    Some(other) => {
                        return Err(format!(
                            "ElGamal.keygen: unsupported curve '{other}' (supported: Ristretto255, P256)"
                        ));
                    }
                    None => match v {
                        Value::Str(s) if s == "Ristretto255" => "Ristretto255",
                        Value::Str(s) if s == "P256" => "P256",
                        Value::Str(s) => {
                            return Err(format!(
                                "ElGamal.keygen: unsupported curve '{s}' (supported: Ristretto255, P256)"
                            ));
                        }
                        other => {
                            return Err(format!(
                                "ElGamal.keygen: expected a curve namespace (Ristretto255 or P256), got {}",
                                other.type_name()
                            ));
                        }
                    },
                },
            };
            let order = ec_order_for_curve(curve);
            let nbytes = 32;
            let mut buf = vec![0u8; nbytes];
            session.rng.fill_bytes(&mut buf);
            let mut sk = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), &order);
            if sk.is_zero() {
                sk = BigInt::one();
            }
            let g = curve_generator(curve);
            let pk = ec_scalar_mul(&g, &sk)?;
            Ok(Value::Tuple(vec![pk, bigint_to_value(sk)]))
        })(),
        "ElGamal.encrypt" => (|| {
            if pos_args.len() < 2 {
                return Err("ElGamal.encrypt(pk, m) expects 2 args".to_string());
            }
            let pk = &pos_args[0];
            let curve = ec_curve_name(pk).ok_or("ElGamal.encrypt pk must be an EC point")?;
            let m = value_to_bigint(&pos_args[1])?;
            let order = ec_order_for_curve(curve);
            let nbytes = if curve == "P384" { 48 } else { 32 };
            let mut buf = vec![0u8; nbytes];
            session.rng.fill_bytes(&mut buf);
            let r = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), &order);
            let g = curve_generator(curve);
            let c1 = ec_scalar_mul(&g, &r)?;
            let gm = ec_scalar_mul(&g, &m)?;
            let pkr = ec_scalar_mul(pk, &r)?;
            let c2 = ec_add(&gm, &pkr)?;
            Ok(Value::Tuple(vec![c1, c2]))
        })(),
        "ElGamal.decrypt" => (|| {
            if pos_args.len() < 2 {
                return Err("ElGamal.decrypt(sk, ct) expects 2 args".to_string());
            }
            let sk = value_to_bigint(&pos_args[0])?;
            let (c1, c2) = match &pos_args[1] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (&t[0], &t[1]),
                _ => return Err("ElGamal.decrypt ct must be (c1, c2)".to_string()),
            };
            let shared = ec_scalar_mul(c1, &sk)?;
            let gm = ec_add(c2, &ec_neg(&shared)?)?;
            let curve = ec_curve_name(c1).unwrap_or("Ristretto255");
            let g = curve_generator(curve);
            let max_m = pos_args.get(2).and_then(|v| v.as_i128().ok()).unwrap_or(256);
            let mut cur = curve_identity(curve);
            for m in 0..=max_m {
                if ec_points_equal(&cur, &gm) {
                    return Ok(Value::Int(m));
                }
                cur = ec_add(&cur, &g)?;
            }
            Err("ElGamal.decrypt: small discrete log not found in bound".to_string())
        })(),
        "ElGamal.ThresholdExp" => (|| {
            let curve = pos_args
                .first()
                .and_then(is_curve_namespace)
                .unwrap_or("Ristretto255");
            let threshold_args = if pos_args.len() > 1 {
                &pos_args[1..]
            } else {
                &[][..]
            };
            let threshold = parse_threshold_exp_threshold(threshold_args)?;
            Ok(make_threshold_exp_instance(curve, &threshold))
        })(),
        "ZKP.sim_prove" => sim_prove_zkp_call(pos_args, &mut session.rng),
        "ZKP.prove" | "SigmaBullets.prove" => (|| {
            if pos_args.len() == 2 {
                build_zkp_proof("sigma", &pos_args[0], &pos_args[1])
            } else {
                let tag = pos_args
                    .first()
                    .map(|v| match v {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    })
                    .unwrap_or_default();
                let stmt = pos_args.get(1).cloned().unwrap_or(Value::Unit);
                let wit = pos_args.get(2).cloned().unwrap_or(Value::Unit);
                build_zkp_proof(&tag, &stmt, &wit)
            }
        })(),
        "ZKP.verify" | "SigmaBullets.verify" => (|| {
            if pos_args.len() == 2 {
                Ok(Value::Bool(verify_zkp_proof(
                    "sigma",
                    &pos_args[0],
                    &pos_args[1],
                )?))
            } else {
                let tag = pos_args
                    .first()
                    .map(|v| match v {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    })
                    .unwrap_or_default();
                let stmt = pos_args.get(1).cloned().unwrap_or(Value::Unit);
                let proof = pos_args.get(2).cloned().unwrap_or(Value::Unit);
                Ok(Value::Bool(verify_zkp_proof(&tag, &stmt, &proof)?))
            }
        })(),
        "ZKP.extract" => extract_zkp_call(pos_args),
        "SigmaBullets.pedersen_commit" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.pedersen_commit(v, r) expects 2 scalars".to_string());
            }
            let v = value_to_bigint(&pos_args[0])?;
            let r = value_to_bigint(&pos_args[1])?;
            Ok(sigma_pedersen_commit(&v, &r))
        })(),
        "SigmaBullets.prove_ipa" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.prove_ipa(a_vec, b_vec) expects 2 lists".to_string());
            }
            let (Value::List(a_vals), Value::List(b_vals)) = (&pos_args[0], &pos_args[1]) else {
                return Err("SigmaBullets.prove_ipa expects list arguments".to_string());
            };
            let a_vec: Result<Vec<BigInt>, String> = a_vals.iter().map(value_to_bigint).collect();
            let b_vec: Result<Vec<BigInt>, String> = b_vals.iter().map(value_to_bigint).collect();
            sigma_prove_ipa(&a_vec?, &b_vec?)
        })(),
        "SigmaBullets.verify_ipa" => (|| {
            if pos_args.len() == 1 {
                Ok(Value::Bool(sigma_verify_ipa(&pos_args[0], None)?))
            } else if pos_args.len() == 2 {
                let commit_bytes = pos_args[0].as_bytes()?;
                Ok(Value::Bool(sigma_verify_ipa(
                    &pos_args[1],
                    Some(&commit_bytes),
                )?))
            } else {
                Err("SigmaBullets.verify_ipa(proof) expects 1 or 2 args".to_string())
            }
        })(),
        "AES_GCM.encrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "AES_GCM.encrypt(key_16, nonce, aad, pt) expects 4 arguments".to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 16] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "AES_GCM.encrypt requires a 16-byte AES-128 key".to_string())?;
            let nonce = value_bytes_cow(&pos_args[1])?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let pt = value_bytes_cow(&pos_args[3])?;
            let (ct, tag) = aes128_gcm_encrypt(&key, &nonce, &aad, &pt)?;
            Ok(Value::Tuple(vec![
                Value::Bytes(ct),
                Value::Bytes(tag.to_vec()),
            ]))
        })(),
        "AES_GCM.decrypt" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "AES_GCM.decrypt(key_16, nonce, aad, ct, tag_16) expects 5 arguments"
                        .to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 16] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "AES_GCM.decrypt requires a 16-byte AES-128 key".to_string())?;
            let nonce = value_bytes_cow(&pos_args[1])?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let ct = value_bytes_cow(&pos_args[3])?;
            let tag_b = value_bytes_cow(&pos_args[4])?;
            let tag: [u8; 16] = tag_b
                .as_ref()
                .try_into()
                .map_err(|_| "AES_GCM.decrypt requires a 16-byte authentication tag".to_string())?;
            let pt = aes128_gcm_decrypt(&key, &nonce, &aad, &ct, &tag)?;
            Ok(Value::Bytes(pt))
        })(),
        "ChaCha20_Poly1305.encrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "ChaCha20_Poly1305.encrypt(key_32, nonce_12, aad, pt) expects 4 arguments"
                        .to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 32] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.encrypt requires a 32-byte key".to_string())?;
            let nonce_b = value_bytes_cow(&pos_args[1])?;
            let nonce: [u8; 12] = nonce_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.encrypt requires a 12-byte nonce".to_string())?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let pt = value_bytes_cow(&pos_args[3])?;
            let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);
            Ok(Value::Tuple(vec![
                Value::Bytes(ct),
                Value::Bytes(tag.to_vec()),
            ]))
        })(),
        "ChaCha20_Poly1305.decrypt" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "ChaCha20_Poly1305.decrypt(key_32, nonce_12, aad, ct, tag_16) expects 5 arguments"
                        .to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 32] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.decrypt requires a 32-byte key".to_string())?;
            let nonce_b = value_bytes_cow(&pos_args[1])?;
            let nonce: [u8; 12] = nonce_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.decrypt requires a 12-byte nonce".to_string())?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let ct = value_bytes_cow(&pos_args[3])?;
            let tag_b = value_bytes_cow(&pos_args[4])?;
            let tag: [u8; 16] = tag_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.decrypt requires a 16-byte tag".to_string())?;
            let pt = chacha20_poly1305_decrypt(&key, &nonce, &aad, &ct, &tag)?;
            Ok(Value::Bytes(pt))
        })(),
        "AES_CMAC.mac" => (|| {
            if pos_args.len() != 2 {
                return Err("AES_CMAC.mac(key_16, msg) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "AES_CMAC.mac requires a 16-byte AES-128 key".to_string())?;
            let msg = pos_args[1].as_bytes()?;
            Ok(Value::Bytes(aes128_cmac(&key, &msg).to_vec()))
        })(),
        "AES_CMAC.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AES_CMAC.verify(key_16, msg, tag_16) expects 3 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "AES_CMAC.verify requires a 16-byte AES-128 key".to_string())?;
            let msg = pos_args[1].as_bytes()?;
            let tag = pos_args[2].as_bytes()?;
            let expected = aes128_cmac(&key, &msg);
            Ok(Value::Bool(ct_eq_bytes(&expected, &tag) == 0xFF))
        })(),
        "AES_CFB.encrypt" | "AES_CFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{name}(key_16, iv_16, data) expects 3 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let iv: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte IV"))?;
            let data = pos_args[2].as_bytes()?;
            let decrypt = name.ends_with(".decrypt");
            Ok(Value::Bytes(aes128_cfb128(&data, &key, &iv, decrypt)))
        })(),
        "AES_OFB.encrypt" | "AES_OFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{name}(key_16, iv_16, data) expects 3 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let iv: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte IV"))?;
            let data = pos_args[2].as_bytes()?;
            Ok(Value::Bytes(aes128_ofb128(&data, &key, &iv)))
        })(),
        "AES_CTR.encrypt" | "AES_CTR.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{name}(key_16, iv_16, data) expects 3 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let iv: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte IV/counter block"))?;
            let data = pos_args[2].as_bytes()?;
            Ok(Value::Bytes(aes128_ctr128(&data, &key, &iv)))
        })(),
        "Rabin.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "Rabin.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            if bits < 16 || bits > 512 {
                return Err("Rabin.keygen bit length must be in 16..=512".to_string());
            }
            let half = bits / 2;
            let p = sample_prime(&mut session.rng, half, true);
            let mut q = sample_prime(&mut session.rng, bits - half, true);
            while q == p {
                q = sample_prime(&mut session.rng, bits - half, true);
            }
            let n = &p * &q;
            Ok(Value::Tuple(vec![
                bigint_to_value(n),
                Value::Tuple(vec![bigint_to_value(p), bigint_to_value(q)]),
            ]))
        })(),
        "Rabin.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("Rabin.eval(n, x) expects 2 arguments".to_string());
            }
            let n = value_to_bigint(&pos_args[0])?;
            let x = value_to_bigint(&pos_args[1])?;
            if n <= BigInt::one() {
                return Err("Rabin.eval modulus n must be > 1".to_string());
            }
            Ok(bigint_to_value(mod_pow_big(&x, &BigInt::from(2), &n)?))
        })(),
        "Rabin.invert" => (|| {
            let (p, q, y) = if pos_args.len() == 3 {
                (
                    value_to_bigint(&pos_args[0])?,
                    value_to_bigint(&pos_args[1])?,
                    value_to_bigint(&pos_args[2])?,
                )
            } else if pos_args.len() == 2 {
                match &pos_args[0] {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                        value_to_bigint(&t[0])?,
                        value_to_bigint(&t[1])?,
                        value_to_bigint(&pos_args[1])?,
                    ),
                    _ => {
                        return Err(
                            "Rabin.invert(p, q, y) or Rabin.invert((p, q), y) expects primes p, q and y"
                                .to_string(),
                        );
                    }
                }
            } else {
                return Err("Rabin.invert(p, q, y) expects 3 arguments (or ((p, q), y))".to_string());
            };
            let four = BigInt::from(4);
            let three = BigInt::from(3);
            if mod_norm(&p, &four) != three || mod_norm(&q, &four) != three {
                return Err("Rabin.invert requires Blum primes p == q == 3 (mod 4)".to_string());
            }
            let exp_p = (&p + BigInt::one()) >> 2;
            let exp_q = (&q + BigInt::one()) >> 2;
            let rp = mod_pow_big(&y, &exp_p, &p)?;
            let rq = mod_pow_big(&y, &exp_q, &q)?;
            let root = crt_big(&[(rp, p), (rq, q)])?;
            Ok(bigint_to_value(root))
        })(),
        "GoldwasserMicali.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "GoldwasserMicali.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            if bits < 16 || bits > 512 {
                return Err("GoldwasserMicali.keygen bit length must be in 16..=512".to_string());
            }
            let half = bits / 2;
            let p = sample_prime(&mut session.rng, half, false);
            let mut q = sample_prime(&mut session.rng, bits - half, false);
            while q == p {
                q = sample_prime(&mut session.rng, bits - half, false);
            }
            let n = &p * &q;
            let ep = (&p - BigInt::one()) >> 1;
            let eq = (&q - BigInt::one()) >> 1;
            let p_minus_1 = &p - BigInt::one();
            let q_minus_1 = &q - BigInt::one();
            let x = loop {
                let candidate = sample_coprime(&mut session.rng, &n);
                let lp = mod_pow_big(&candidate, &ep, &p)?;
                let lq = mod_pow_big(&candidate, &eq, &q)?;
                if lp == p_minus_1 && lq == q_minus_1 {
                    break candidate;
                }
            };
            let pk = Value::Tuple(vec![bigint_to_value(n), bigint_to_value(x)]);
            let sk = Value::Tuple(vec![bigint_to_value(p), bigint_to_value(q)]);
            Ok(Value::Tuple(vec![pk, sk]))
        })(),
        "GoldwasserMicali.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.encrypt(pk, bit) expects 2 arguments".to_string());
            }
            let (n, x) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (value_to_bigint(&t[0])?, value_to_bigint(&t[1])?)
                }
                _ => return Err("GoldwasserMicali.encrypt pk must be (n, x)".to_string()),
            };
            let bit = match &pos_args[1] {
                Value::Bool(b) => if *b { 1u8 } else { 0u8 },
                other => {
                    let v = other.as_i128()?;
                    if v != 0 && v != 1 {
                        return Err("GoldwasserMicali.encrypt bit must be 0, 1, or Bool".to_string());
                    }
                    v as u8
                }
            };
            let r = sample_coprime(&mut session.rng, &n);
            let r2 = (&r * &r) % &n;
            let ct = if bit == 1 { mod_norm(&(r2 * x), &n) } else { r2 };
            Ok(bigint_to_value(ct))
        })(),
        "GoldwasserMicali.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let p = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => value_to_bigint(&t[0])?,
                _ => return Err("GoldwasserMicali.decrypt sk must be (p, q)".to_string()),
            };
            let ct = value_to_bigint(&pos_args[1])?;
            let ep = (&p - BigInt::one()) >> 1;
            let legendre = mod_pow_big(&ct, &ep, &p)?;
            Ok(Value::Int(if legendre.is_one() { 0 } else { 1 }))
        })(),
        "Paillier.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "Paillier.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            if bits < 16 || bits > 512 {
                return Err("Paillier.keygen bit length must be in 16..=512".to_string());
            }
            let half = bits / 2;
            let (n, lambda, mu) = loop {
                let p = sample_prime(&mut session.rng, half, false);
                let mut q = sample_prime(&mut session.rng, bits - half, false);
                while q == p {
                    q = sample_prime(&mut session.rng, bits - half, false);
                }
                let n = &p * &q;
                let pm1 = &p - BigInt::one();
                let qm1 = &q - BigInt::one();
                let lambda = pm1.lcm(&qm1);
                if n.gcd(&lambda).is_one() {
                    let mu = mod_inv_big(&lambda, &n)?;
                    break (n, lambda, mu);
                }
            };
            let g = &n + BigInt::one();
            let pk = Value::Tuple(vec![bigint_to_value(n.clone()), bigint_to_value(g)]);
            let sk = Value::Tuple(vec![
                bigint_to_value(n),
                bigint_to_value(lambda),
                bigint_to_value(mu),
            ]);
            Ok(Value::Tuple(vec![pk, sk]))
        })(),
        "Paillier.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.encrypt(pk, m) expects 2 arguments".to_string());
            }
            let (n, g) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (value_to_bigint(&t[0])?, value_to_bigint(&t[1])?)
                }
                _ => return Err("Paillier.encrypt pk must be (n, g)".to_string()),
            };
            let m = mod_norm(&value_to_bigint(&pos_args[1])?, &n);
            let n2 = &n * &n;
            let r = sample_coprime(&mut session.rng, &n);
            let gm = mod_pow_big(&g, &m, &n2)?;
            let rn = mod_pow_big(&r, &n, &n2)?;
            let ct = (gm * rn) % &n2;
            Ok(bigint_to_value(ct))
        })(),
        "Paillier.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let (n, lambda, mu) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 3 => (
                    value_to_bigint(&t[0])?,
                    value_to_bigint(&t[1])?,
                    value_to_bigint(&t[2])?,
                ),
                _ => return Err("Paillier.decrypt sk must be (n, lambda, mu)".to_string()),
            };
            let ct = value_to_bigint(&pos_args[1])?;
            let n2 = &n * &n;
            let u = mod_pow_big(&ct, &lambda, &n2)?;
            let l = (u - BigInt::one()) / &n;
            let m = mod_norm(&(l * mu), &n);
            Ok(bigint_to_value(m))
        })(),
        "goldreich_levin_bit" => (|| {
            if pos_args.len() != 2 {
                return Err("goldreich_levin_bit(x, r) expects 2 arguments".to_string());
            }
            Ok(Value::Int(goldreich_levin_bit_eval(&pos_args[0], &pos_args[1])?))
        })(),
        other if other.starts_with("ThresholdExp.") || other.starts_with("ThresholdExp::") => {
            call_threshold_exp(other, pos_args, session)
        }
        _ => return None,
    };
    Some(res)
}

#[cfg(test)]
mod ec_fast_tests {
    use super::*;
    use crate::stdlib::math::mod_inv_big;

    fn next_u64(state: &mut u64) -> u64 {
        let mut x = *state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *state = x;
        x
    }

    fn rand_bigint_256(state: &mut u64) -> BigInt {
        let limbs = [
            next_u64(state),
            next_u64(state),
            next_u64(state),
            next_u64(state),
        ];
        u64x4_to_bigint(limbs)
    }

    fn p256_check_eq_bigint(pt: &Value) {
        let Value::Map(m) = pt else {
            panic!("not an EC point");
        };
        if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
            return;
        }
        let params = p256_params();
        let b = parse_raw_bigint("0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b")
            .unwrap();
        let x = value_to_bigint(m.get("x").unwrap()).unwrap();
        let y = value_to_bigint(m.get("y").unwrap()).unwrap();
        assert!(x >= BigInt::zero() && x < params.p);
        assert!(y >= BigInt::zero() && y < params.p);
        let lhs = mod_norm(&(&y * &y), &params.p);
        let rhs = mod_norm(&(&x * &x * &x - BigInt::from(3) * &x + &b), &params.p);
        assert_eq!(lhs, rhs, "P256 point failed BigInt curve equation");
        assert!(ec_is_on_curve(pt).unwrap());
    }

    fn ed25519_check_eq_bigint(pt: &Value) {
        let Value::Map(m) = pt else {
            panic!("not an EC point");
        };
        let params = ed25519_params();
        let d = mod_norm(
            &(BigInt::from(-121665) * mod_inv_big(&BigInt::from(121666), &params.p).unwrap()),
            &params.p,
        );
        let x = value_to_bigint(m.get("x").unwrap()).unwrap();
        let y = value_to_bigint(m.get("y").unwrap()).unwrap();
        assert!(x >= BigInt::zero() && x < params.p);
        assert!(y >= BigInt::zero() && y < params.p);
        let x2 = mod_norm(&(&x * &x), &params.p);
        let y2 = mod_norm(&(&y * &y), &params.p);
        let lhs = mod_norm(&(&y2 - &x2), &params.p);
        let rhs = mod_norm(&(BigInt::one() + &d * &x2 * &y2), &params.p);
        assert_eq!(lhs, rhs, "Ed25519 point failed BigInt curve equation");
        assert!(ec_is_on_curve(pt).unwrap());
    }

    #[test]
    fn test_constants_match_bigint() {
        let p256 = p256_params();
        assert_eq!(u64x4_to_bigint(P256_P), p256.p);
        assert_eq!(u64x4_to_bigint(P256_N), p256.n);
        let b = parse_raw_bigint("0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b")
            .unwrap();
        assert_eq!(Fp256::B.to_bigint(), b);
        assert_eq!(Fp256::GX.to_bigint(), p256.gx);
        assert_eq!(Fp256::GY.to_bigint(), p256.gy);
        assert_eq!(Fp256::ONE.to_bigint(), BigInt::one());
        assert_eq!(Fp256::ZERO.to_bigint(), BigInt::zero());

        let ed = ed25519_params();
        assert_eq!(u64x4_to_bigint(ED25519_P), ed.p);
        assert_eq!(u64x4_to_bigint(ED25519_L), ed.l);
        assert_eq!(Fp25519::BX.to_bigint(), ed.bx);
        assert_eq!(Fp25519::BY.to_bigint(), ed.by);
        let d = mod_norm(
            &(BigInt::from(-121665) * mod_inv_big(&BigInt::from(121666), &ed.p).unwrap()),
            &ed.p,
        );
        let two_d = mod_norm(&(BigInt::from(2) * &d), &ed.p);
        assert_eq!(Fp25519::D.to_bigint(), d);
        assert_eq!(Fp25519::TWO_D.to_bigint(), two_d);
        assert_eq!(Fp25519::ONE.to_bigint(), BigInt::one());
        assert_eq!(Fp25519::ZERO.to_bigint(), BigInt::zero());
    }

    #[test]
    fn test_fixed_base_tables_match_windowed_mul() {
        let mut rng = 0xfeed_face_dead_c0deu64;
        let p256_g = P256Proj::from_affine(Fp256::GX, Fp256::GY);
        let ed_b = EdExt::from_affine(Fp25519::BX, Fp25519::BY);

        let edge_scalars = [
            [0, 0, 0, 0],
            [1, 0, 0, 0],
            [2, 0, 0, 0],
            [15, 0, 0, 0],
            [16, 0, 0, 0],
            [0x123456, 0, 0, 0],
            [P256_N[0] - 1, P256_N[1], P256_N[2], P256_N[3]],
            [ED25519_L[0] - 1, ED25519_L[1], ED25519_L[2], ED25519_L[3]],
        ];

        for k in edge_scalars {
            assert_eq!(p256_mul_base(&k).to_affine(), p256_g.mul_scalar(&k).to_affine());
            assert_eq!(ed_mul_base(&k).to_affine(), ed_b.mul_scalar(&k).to_affine());
        }
        for _ in 0..16 {
            let k = [
                next_u64(&mut rng),
                next_u64(&mut rng),
                next_u64(&mut rng),
                next_u64(&mut rng) & 0x0fff_ffff_ffff_ffff,
            ];
            assert_eq!(p256_mul_base(&k).to_affine(), p256_g.mul_scalar(&k).to_affine());
            assert_eq!(ed_mul_base(&k).to_affine(), ed_b.mul_scalar(&k).to_affine());
        }
    }

    #[test]
    fn test_fp256_arithmetic_against_bigint() {
        let p = &p256_params().p;
        let mut rng = 0x1234_5678_9abc_def0u64;
        let mut vals = vec![
            BigInt::zero(),
            BigInt::one(),
            BigInt::from(2),
            p - BigInt::one(),
            p - BigInt::from(2),
            p - BigInt::from(3),
            BigInt::from(u64::MAX),
            (BigInt::one() << 128) - BigInt::one(),
            (BigInt::one() << 192) - BigInt::one(),
            BigInt::from(-1),
            BigInt::from(-123456789i64),
            p + BigInt::from(42),
        ];
        for _ in 0..48 {
            vals.push(rand_bigint_256(&mut rng));
        }

        for a_raw in &vals {
            let a_big = mod_norm(a_raw, p);
            let a = Fp256::from_bigint(a_raw);
            assert_eq!(a.to_bigint(), a_big);
            assert_eq!(a.neg().to_bigint(), mod_norm(&(-&a_big), p));
            assert_eq!(a.double().to_bigint(), mod_norm(&(BigInt::from(2) * &a_big), p));
            assert_eq!(a.sqr().to_bigint(), mod_norm(&(&a_big * &a_big), p));

            if !a_big.is_zero() {
                let inv_fp = a.inv();
                let inv_big = mod_inv_big(&a_big, p).unwrap();
                assert_eq!(inv_fp.to_bigint(), inv_big);
                assert_eq!(a.mul(inv_fp), Fp256::ONE);
            } else {
                assert_eq!(a.inv(), Fp256::ZERO);
            }
        }

        for i in 0..vals.len() {
            let a_big = mod_norm(&vals[i], p);
            let b_big = mod_norm(&vals[(i * 7 + 3) % vals.len()], p);
            let a = Fp256::from_bigint(&vals[i]);
            let b = Fp256::from_bigint(&vals[(i * 7 + 3) % vals.len()]);
            assert_eq!(a.add(b).to_bigint(), mod_norm(&(&a_big + &b_big), p));
            assert_eq!(a.sub(b).to_bigint(), mod_norm(&(&a_big - &b_big), p));
            assert_eq!(a.mul(b).to_bigint(), mod_norm(&(&a_big * &b_big), p));
        }
    }

    #[test]
    fn test_fp25519_arithmetic_against_bigint() {
        let p = &ed25519_params().p;
        let mut rng = 0xfedc_ba98_7654_3210u64;
        let mut vals = vec![
            BigInt::zero(),
            BigInt::one(),
            BigInt::from(2),
            BigInt::from(19),
            p - BigInt::one(),
            p - BigInt::from(2),
            p - BigInt::from(19),
            (BigInt::one() << 51) - BigInt::one(),
            BigInt::one() << 51,
            (BigInt::one() << 255) - BigInt::from(20),
            BigInt::from(-1),
            BigInt::from(-987654321i64),
            p + BigInt::from(100),
        ];
        for _ in 0..48 {
            vals.push(rand_bigint_256(&mut rng));
        }

        for a_raw in &vals {
            let a_big = mod_norm(a_raw, p);
            let a = Fp25519::from_bigint(a_raw);
            assert_eq!(a.to_bigint(), a_big);
            assert_eq!(a.neg().to_bigint(), mod_norm(&(-&a_big), p));
            assert_eq!(a.double().to_bigint(), mod_norm(&(BigInt::from(2) * &a_big), p));
            assert_eq!(a.sqr().to_bigint(), mod_norm(&(&a_big * &a_big), p));

            if !a_big.is_zero() {
                let inv_fp = a.inv();
                let inv_big = mod_inv_big(&a_big, p).unwrap();
                assert_eq!(inv_fp.to_bigint(), inv_big);
                assert_eq!(a.mul(inv_fp), Fp25519::ONE);
            } else {
                assert_eq!(a.inv(), Fp25519::ZERO);
            }
        }

        for i in 0..vals.len() {
            let a_big = mod_norm(&vals[i], p);
            let b_big = mod_norm(&vals[(i * 11 + 5) % vals.len()], p);
            let a = Fp25519::from_bigint(&vals[i]);
            let b = Fp25519::from_bigint(&vals[(i * 11 + 5) % vals.len()]);
            assert_eq!(a.add(b).to_bigint(), mod_norm(&(&a_big + &b_big), p));
            assert_eq!(a.sub(b).to_bigint(), mod_norm(&(&a_big - &b_big), p));
            assert_eq!(a.mul(b).to_bigint(), mod_norm(&(&a_big * &b_big), p));
        }
    }

    #[test]
    fn test_p256_curve_identities() {
        let g = curve_generator("P256");
        let o = curve_identity("P256");
        let n = p256_order();

        p256_check_eq_bigint(&g);
        let g2 = ec_scalar_mul(&g, &BigInt::from(2)).unwrap();
        let g2_add = ec_add(&g, &g).unwrap();
        assert!(ec_points_equal(&g2, &g2_add));
        p256_check_eq_bigint(&g2);

        let g3 = ec_scalar_mul(&g, &BigInt::from(3)).unwrap();
        let g3_add = ec_add(&g2, &g).unwrap();
        assert!(ec_points_equal(&g3, &g3_add));
        p256_check_eq_bigint(&g3);

        let g_big = ec_scalar_mul(&g, &BigInt::from(1_234_567)).unwrap();
        p256_check_eq_bigint(&g_big);

        // Order & identity laws
        assert!(ec_points_equal(&ec_scalar_mul(&g, &BigInt::zero()).unwrap(), &o));
        assert!(ec_points_equal(&ec_scalar_mul(&g, &BigInt::one()).unwrap(), &g));
        assert!(ec_points_equal(&ec_scalar_mul(&g, &n).unwrap(), &o));
        let n_minus_1_g = ec_scalar_mul(&g, &(&n - BigInt::one())).unwrap();
        p256_check_eq_bigint(&n_minus_1_g);
        assert!(ec_points_equal(&ec_add(&n_minus_1_g, &g).unwrap(), &o));
        assert!(ec_points_equal(&ec_neg(&g).unwrap(), &n_minus_1_g));
        assert!(ec_points_equal(&ec_add(&ec_neg(&g_big).unwrap(), &g_big).unwrap(), &o));
        assert!(ec_points_equal(&ec_add(&o, &g).unwrap(), &g));
        assert!(ec_points_equal(&ec_add(&g, &o).unwrap(), &g));
        assert!(ec_points_equal(&ec_scalar_mul(&o, &BigInt::from(42)).unwrap(), &o));

        // Negative scalars
        let neg5 = ec_scalar_mul(&g, &BigInt::from(-5)).unwrap();
        let pos5 = ec_scalar_mul(&g, &BigInt::from(5)).unwrap();
        assert!(ec_points_equal(&ec_add(&neg5, &pos5).unwrap(), &o));

        // Homomorphism a*G + b*G == (a+b)*G for 256-bit random scalars
        let mut rng = 0xdead_beef_cafe_babeu64;
        for _ in 0..8 {
            let a = rand_bigint_256(&mut rng);
            let b = rand_bigint_256(&mut rng);
            let pa = ec_scalar_mul(&g, &a).unwrap();
            let pb = ec_scalar_mul(&g, &b).unwrap();
            let p_sum = ec_add(&pa, &pb).unwrap();
            let p_ab = ec_scalar_mul(&g, &(&a + &b)).unwrap();
            p256_check_eq_bigint(&p_ab);
            assert!(ec_points_equal(&p_sum, &p_ab));
        }
    }

    #[test]
    fn test_ristretto255_curve_identities_and_schnorr() {
        let b = curve_generator("Ristretto255");
        let o = curve_identity("Ristretto255");
        let l = ristretto_order();

        ed25519_check_eq_bigint(&b);
        let b2 = ec_scalar_mul(&b, &BigInt::from(2)).unwrap();
        let b2_add = ec_add(&b, &b).unwrap();
        assert!(ec_points_equal(&b2, &b2_add));
        ed25519_check_eq_bigint(&b2);

        // Verify dedicated EdExt::double matches complete EdExt::add(P, P)
        let params = ed25519_params();
        let b_ext = EdExt::from_affine(
            Fp25519::from_bigint(&params.bx),
            Fp25519::from_bigint(&params.by),
        );
        let (dx, dy) = b_ext.double().to_affine();
        let (ax, ay) = b_ext.add(b_ext).to_affine();
        assert_eq!(dx, ax);
        assert_eq!(dy, ay);

        let b3 = ec_scalar_mul(&b, &BigInt::from(3)).unwrap();
        let b3_add = ec_add(&b2, &b).unwrap();
        assert!(ec_points_equal(&b3, &b3_add));
        ed25519_check_eq_bigint(&b3);

        let b_hex = ec_scalar_mul(&b, &BigInt::from(0x123456)).unwrap();
        ed25519_check_eq_bigint(&b_hex);

        // Order & identity laws
        assert!(ec_points_equal(&ec_scalar_mul(&b, &BigInt::zero()).unwrap(), &o));
        assert!(ec_points_equal(&ec_scalar_mul(&b, &BigInt::one()).unwrap(), &b));
        assert!(ec_points_equal(&ec_scalar_mul(&b, &l).unwrap(), &o));
        let l_minus_1_b = ec_scalar_mul(&b, &(&l - BigInt::one())).unwrap();
        ed25519_check_eq_bigint(&l_minus_1_b);
        assert!(ec_points_equal(&ec_add(&l_minus_1_b, &b).unwrap(), &o));
        assert!(ec_points_equal(&ec_neg(&b).unwrap(), &l_minus_1_b));
        assert!(ec_points_equal(&ec_add(&ec_neg(&b_hex).unwrap(), &b_hex).unwrap(), &o));

        // Negative scalars
        let neg5 = ec_scalar_mul(&b, &BigInt::from(-5)).unwrap();
        let pos5 = ec_scalar_mul(&b, &BigInt::from(5)).unwrap();
        assert!(ec_points_equal(&ec_add(&neg5, &pos5).unwrap(), &o));

        // Homomorphism a*B + b*B == (a+b)*B & Schnorr verification g^(r + c*sk) == g^r + (g^sk)^c
        let mut rng = 0x1122_3344_5566_7788u64;
        for _ in 0..8 {
            let sk = rand_bigint_256(&mut rng);
            let r = rand_bigint_256(&mut rng);
            let c = rand_bigint_256(&mut rng);

            let pk = ec_scalar_mul(&b, &sk).unwrap();
            let commit = ec_scalar_mul(&b, &r).unwrap();
            let z = mod_norm(&(&r + &c * &sk), &l);
            let lhs = ec_scalar_mul(&b, &z).unwrap();
            let rhs = ec_add(&commit, &ec_scalar_mul(&pk, &c).unwrap()).unwrap();
            ed25519_check_eq_bigint(&lhs);
            assert!(ec_points_equal(&lhs, &rhs), "Schnorr equation failed");
        }
    }

    #[test]
    fn test_ristretto255_rejects_small_subgroup_torsion_points() {
        let params = ed25519_params();
        let b = curve_generator("Ristretto255");
        let o = curve_identity("Ristretto255");
        let b_12345 = ec_scalar_mul(&b, &BigInt::from(12345)).unwrap();

        // Prime-order-l subgroup elements must be accepted.
        assert_eq!(ec_is_on_curve(&o).unwrap(), true);
        assert_eq!(ec_is_on_curve(&b).unwrap(), true);
        assert_eq!(ec_is_on_curve(&b_12345).unwrap(), true);

        // Exact Ed25519 order-2 torsion point (0, p - 1): satisfies -x^2 + y^2 == 1 + d*x^2*y^2
        // on the full curve, but is NOT in the prime-order-l subgroup.
        let torsion_order2 = make_ristretto_point(BigInt::zero(), &params.p - BigInt::one());
        let x = Fp25519::ZERO;
        let y = Fp25519::from_bigint(&(&params.p - BigInt::one()));
        assert_eq!(
            y.sqr().sub(x.sqr()),
            Fp25519::ONE.add(Fp25519::D.mul(x.sqr()).mul(y.sqr())),
            "order-2 torsion point must satisfy full curve equation"
        );
        assert_eq!(
            ec_is_on_curve(&torsion_order2).unwrap(),
            false,
            "order-2 torsion point (0, p - 1) must be rejected by Ristretto255 prime-order subgroup check"
        );

        // Mixed-order point B + (0, p - 1) of order 2*l must also be rejected.
        let mixed_order = ec_add(&b, &torsion_order2).unwrap();
        assert_eq!(
            ec_is_on_curve(&mixed_order).unwrap(),
            false,
            "mixed-order point B + T2 must be rejected by prime-order subgroup check"
        );
    }

    #[test]
    fn test_ct_primitives_and_complete_p256_ed25519_edge_cases() {
        // 1. Constant-time primitives
        assert_eq!(ct_eq_u64(0, 0), u64::MAX);
        assert_eq!(ct_eq_u64(42, 42), u64::MAX);
        assert_eq!(ct_eq_u64(u64::MAX, u64::MAX), u64::MAX);
        assert_eq!(ct_eq_u64(0, 1), 0);
        assert_eq!(ct_eq_u64(1, 0), 0);
        assert_eq!(ct_eq_u64(0, 1u64 << 63), 0);
        assert_eq!(ct_eq_u64(u64::MAX, u64::MAX - 1), 0);
        assert_eq!(ct_select_u64(u64::MAX, 0xaaaa, 0xbbbb), 0xaaaa);
        assert_eq!(ct_select_u64(0, 0xaaaa, 0xbbbb), 0xbbbb);
        assert_eq!(ct_eq_bytes(b"hello", b"hello"), 0xFF);
        assert_eq!(ct_eq_bytes(b"hello", b"hellx"), 0x00);
        assert_eq!(ct_eq_bytes(b"hello", b"hell"), 0x00);
        assert_eq!(ct_select_u8(0xFF, 0x12, 0x34), 0x12);
        assert_eq!(ct_select_u8(0x00, 0x12, 0x34), 0x34);

        assert!(u64x4_lt_ct(&[0, 0, 0, 0], &[1, 0, 0, 0]));
        assert!(!u64x4_lt_ct(&[1, 0, 0, 0], &[1, 0, 0, 0]));
        assert!(!u64x4_lt_ct(&[2, 0, 0, 0], &[1, 0, 0, 0]));
        assert!(u64x4_lt_ct(&[u64::MAX, 0, 0, 0], &[0, 1, 0, 0]));
        assert!(!u64x4_lt_ct(&[0, 1, 0, 0], &[u64::MAX, 0, 0, 0]));
        assert!(u64x4_lt_ct(&[0, 0, 0, 0], &P256_P));
        assert!(!u64x4_lt_ct(&P256_P, &P256_P));

        // 2. Complete branchless P-256 projective addition edge cases
        let g = P256Proj::from_affine(Fp256::GX, Fp256::GY);
        let neg_g = P256Proj::from_affine(Fp256::GX, Fp256::GY.neg());
        let o = P256Proj::INF;

        // P + P == 2P (both via complete add and via dedicated complete double)
        assert_eq!(g.add(g).to_affine(), g.double().to_affine());
        let p7 = g.mul_scalar(&[7, 0, 0, 0]);
        assert_eq!(p7.add(p7).to_affine(), p7.double().to_affine());
        assert_eq!(p7.add(p7).to_affine(), g.mul_scalar(&[14, 0, 0, 0]).to_affine());

        // P + (-P) == O (with nonzero Y so subsequent ops on result remain valid!)
        let sum_inv = g.add(neg_g);
        assert_eq!(sum_inv.to_affine(), None);
        assert_eq!(sum_inv.add(g).to_affine(), g.to_affine());
        assert_eq!(g.add(sum_inv).to_affine(), g.to_affine());
        assert_eq!(sum_inv.double().to_affine(), None);
        assert_eq!(sum_inv.add(sum_inv).to_affine(), None);

        // O + P == P, P + O == P, O + O == O, 2*O == O
        assert_eq!(o.add(g).to_affine(), g.to_affine());
        assert_eq!(g.add(o).to_affine(), g.to_affine());
        assert_eq!(o.add(o).to_affine(), None);
        assert_eq!(o.double().to_affine(), None);

        // 0 * G == O, n * G == O, k * O == O
        assert_eq!(g.mul_scalar(&[0, 0, 0, 0]).to_affine(), None);
        assert_eq!(p256_mul_base(&[0, 0, 0, 0]).to_affine(), None);
        assert_eq!(g.mul_scalar(&P256_N).to_affine(), None);
        assert_eq!(p256_mul_base(&P256_N).to_affine(), None);
        assert_eq!(o.mul_scalar(&[12345, 0, 0, 0]).to_affine(), None);

        // 3. Constant-time Ed25519 edge cases
        let b = EdExt::from_affine(Fp25519::BX, Fp25519::BY);
        let neg_b = EdExt::from_affine(Fp25519::BX.neg(), Fp25519::BY);
        let id = EdExt::ID;

        assert_eq!(b.add(b).to_affine(), b.double().to_affine());
        assert_eq!(b.add(neg_b).to_affine(), id.to_affine());
        assert_eq!(id.add(b).to_affine(), b.to_affine());
        assert_eq!(b.add(id).to_affine(), b.to_affine());
        assert_eq!(id.add(id).to_affine(), id.to_affine());
        assert_eq!(b.mul_scalar(&[0, 0, 0, 0]).to_affine(), id.to_affine());
        assert_eq!(ed_mul_base(&[0, 0, 0, 0]).to_affine(), id.to_affine());
        assert_eq!(b.mul_scalar(&ED25519_L).to_affine(), id.to_affine());
        assert_eq!(ed_mul_base(&ED25519_L).to_affine(), id.to_affine());
        assert_eq!(id.mul_scalar(&[98765, 0, 0, 0]).to_affine(), id.to_affine());

        // 4. Exhaustive check of branchless Barrett ML-KEM compression vs exact integer division
        for d in [1usize, 4, 5, 10, 11] {
            let mask = (1u32 << d) - 1;
            for x in 0u16..(MLKEM_Q as u16) {
                let expected = (((((x as u32) << d) + 1664) / MLKEM_Q) & mask) as u16;
                assert_eq!(mlkem_compress(x, d), expected, "compress mismatch at x={x}, d={d}");
            }
        }
    }

    #[test]
    fn test_shoup_ghash_and_donna64_poly1305_match_reference() {
        // Reference bit-by-bit NIST SP 800-38D Algorithm 1 GHASH multiply
        fn ghash_mul_ref(x: u128, y: u128) -> u128 {
            const R: u128 = 0xe100_0000_0000_0000_0000_0000_0000_0000u128;
            let mut z = 0u128;
            let mut v = y;
            for i in 0..128 {
                if ((x >> (127 - i)) & 1) == 1 {
                    z ^= v;
                }
                let lsb = v & 1;
                v >>= 1;
                if lsb == 1 {
                    v ^= R;
                }
            }
            z
        }

        // Reference BigInt RFC 8439 Poly1305
        fn poly1305_aead_ref(otk: &[u8; 32], aad: &[u8], ct: &[u8]) -> [u8; 16] {
            let mut r_bytes = [0u8; 16];
            r_bytes.copy_from_slice(&otk[0..16]);
            r_bytes[3] &= 15;
            r_bytes[7] &= 15;
            r_bytes[11] &= 15;
            r_bytes[15] &= 15;
            r_bytes[4] &= 252;
            r_bytes[8] &= 252;
            r_bytes[12] &= 252;
            let r = BigInt::from_bytes_le(Sign::Plus, &r_bytes);
            let s = BigInt::from_bytes_le(Sign::Plus, &otk[16..32]);
            let p = (BigInt::one() << 130) - BigInt::from(5);

            let aad_pad = (16 - (aad.len() % 16)) % 16;
            let ct_pad = (16 - (ct.len() % 16)) % 16;
            let mut msg = Vec::new();
            msg.extend_from_slice(aad);
            msg.resize(msg.len() + aad_pad, 0);
            msg.extend_from_slice(ct);
            msg.resize(msg.len() + ct_pad, 0);
            msg.extend_from_slice(&(aad.len() as u64).to_le_bytes());
            msg.extend_from_slice(&(ct.len() as u64).to_le_bytes());

            let mut acc = BigInt::zero();
            for chunk in msg.chunks(16) {
                let mut buf = [0u8; 17];
                buf[..chunk.len()].copy_from_slice(chunk);
                buf[chunk.len()] = 0x01;
                let n = BigInt::from_bytes_le(Sign::Plus, &buf[..chunk.len() + 1]);
                acc = ((acc + n) * &r) % &p;
            }
            acc += s;
            let le = crate::stdlib::bigint_to_le_bytes_fixed(&acc, 16);
            le.try_into().unwrap()
        }

        let mut rng = 0xa1b2_c3d4_e5f6_7890u64;
        // Test 4-bit Shoup GHASH against reference across edge values and 64 random pairs
        let edges = [0u128, 1, 1 << 127, 1 << 126, u128::MAX, 0xe100_0000_0000_0000_0000_0000_0000_0000];
        for &h in &edges {
            let tbl = GhashTable::new(h);
            for &x in &edges {
                assert_eq!(tbl.mul(x), ghash_mul_ref(x, h));
            }
        }
        for _ in 0..64 {
            let h = ((next_u64(&mut rng) as u128) << 64) | (next_u64(&mut rng) as u128);
            let tbl = GhashTable::new(h);
            let x = ((next_u64(&mut rng) as u128) << 64) | (next_u64(&mut rng) as u128);
            assert_eq!(tbl.mul(x), ghash_mul_ref(x, h));
        }

        // Test Donna-64 Poly1305 against BigInt reference across edge lengths & 0xFF saturation
        for aad_len in [0usize, 1, 15, 16, 17, 32] {
            for ct_len in [0usize, 1, 15, 16, 17, 31, 64, 127] {
                let mut otk = [0u8; 32];
                for chunk in otk.chunks_mut(8) {
                    chunk.copy_from_slice(&next_u64(&mut rng).to_le_bytes());
                }
                let mut aad = vec![0u8; aad_len];
                for b in &mut aad {
                    *b = next_u64(&mut rng) as u8;
                }
                let mut ct = vec![0u8; ct_len];
                for b in &mut ct {
                    *b = next_u64(&mut rng) as u8;
                }
                assert_eq!(
                    chacha20_poly1305_tag(&otk, &aad, &ct),
                    poly1305_aead_ref(&otk, &aad, &ct),
                    "Poly1305 mismatch at aad_len={aad_len}, ct_len={ct_len}"
                );
            }
        }
        // Saturation edge case: all-0xFF otk, aad, ct
        let ff_otk = [0xffu8; 32];
        let ff_data = [0xffu8; 64];
        assert_eq!(
            chacha20_poly1305_tag(&ff_otk, &ff_data, &ff_data),
            poly1305_aead_ref(&ff_otk, &ff_data, &ff_data)
        );
    }
}
