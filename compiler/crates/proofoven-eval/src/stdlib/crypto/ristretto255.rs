use super::ed25519::EdExt;
use super::fp25519::{ED25519_L, ED25519_P, Fp25519};
use super::sigma_ristretto::{fp25519_sqrt_m1, fp25519_sqrt_ratio_i};
use num_bigint::BigInt;
use std::sync::OnceLock;

/// `1 / sqrt(a - d) = 1 / sqrt(-1 - d) mod (2^255 - 19)` (RFC 9496 §4.1).
fn invsqrt_a_minus_d() -> Fp25519 {
    static VAL: OnceLock<Fp25519> = OnceLock::new();
    *VAL.get_or_init(|| {
        Fp25519([
            0x0000_fdaa_805d_40ea,
            0x0002_eb48_2e57_d339,
            0x0000_0761_0274_bc58,
            0x0006_510b_613d_c8ff,
            0x0007_86c8_905c_faff,
        ])
    })
}

/// `8^{-1} mod l` for projecting an RFC 9496 decoded coset representative onto
/// the prime-order-`l` subgroup `G_l` while preserving its equivalence class.
const INV8_MOD_L: [u64; 4] = [
    0x6106_e529_e2dc_2f79,
    0x07d3_9db3_7d1c_dad0,
    0x0000_0000_0000_0000,
    0x0600_0000_0000_0000,
];

#[inline]
fn is_neg(x: Fp25519) -> bool {
    (x.to_canonical_u64x4()[0] & 1) == 1
}

#[inline]
fn read_u64_le(bytes: &[u8], offset: usize) -> u64 {
    let mut buf = [0u8; 8];
    buf.copy_from_slice(&bytes[offset..offset + 8]);
    u64::from_le_bytes(buf)
}

#[inline]
fn limbs_ge_p(limbs: &[u64; 4]) -> bool {
    for i in (0..4).rev() {
        if limbs[i] < ED25519_P[i] {
            return false;
        } else if limbs[i] > ED25519_P[i] {
            return true;
        }
    }
    true
}

/// Canonical 32-byte RFC 9496 §4.3.2 Ristretto255 encoding of an extended point.
pub(super) fn ristretto_encode_ext(p: EdExt) -> [u8; 32] {
    let sqrt_m1 = fp25519_sqrt_m1();
    let u1 = p.z.add(p.y).mul(p.z.sub(p.y));
    let u2 = p.x.mul(p.y);
    let (_, inv_s) = fp25519_sqrt_ratio_i(Fp25519::ONE, u1.mul(u2.sqr()));
    let den1 = inv_s.mul(u1);
    let den2 = inv_s.mul(u2);
    let z_inv = den1.mul(den2).mul(p.t);

    let (x, mut y, den_inv) = if is_neg(p.t.mul(z_inv)) {
        (p.y.mul(sqrt_m1), p.x.mul(sqrt_m1), den1.mul(invsqrt_a_minus_d()))
    } else {
        (p.x, p.y, den2)
    };
    if is_neg(x.mul(z_inv)) {
        y = y.neg();
    }
    let mut s = p.z.sub(y).mul(den_inv);
    if is_neg(s) {
        s = s.neg();
    }
    let limbs = s.to_canonical_u64x4();
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&limbs[i].to_le_bytes());
    }
    out
}

/// Canonical 32-byte RFC 9496 §4.3.2 Ristretto255 encoding from affine coordinates.
pub fn ristretto_encode(x: BigInt, y: BigInt) -> [u8; 32] {
    let px = Fp25519::from_bigint(&x);
    let py = Fp25519::from_bigint(&y);
    ristretto_encode_ext(EdExt::from_affine(px, py))
}

/// Canonical 32-byte RFC 9496 §4.3.1 Ristretto255 decoding returning a validated
/// prime-order-`l` subgroup point (rejecting non-canonical, odd, out-of-range, and invalid inputs).
pub(super) fn ristretto_decode_ext(bytes: &[u8]) -> Result<EdExt, String> {
    if bytes.len() != 32 {
        return Err(format!(
            "Ristretto255 decode: expected 32 bytes, got {}",
            bytes.len()
        ));
    }
    let limbs = [
        read_u64_le(bytes, 0),
        read_u64_le(bytes, 8),
        read_u64_le(bytes, 16),
        read_u64_le(bytes, 24),
    ];
    if limbs_ge_p(&limbs) {
        return Err("Ristretto255 decode: non-canonical encoding (>= p)".to_string());
    }
    if (limbs[0] & 1) == 1 {
        return Err("Ristretto255 decode: non-canonical negative encoding".to_string());
    }
    let s = Fp25519::from_u64x4(limbs);
    let ss = s.sqr();
    let u1 = Fp25519::ONE.sub(ss);
    let u2 = Fp25519::ONE.add(ss);
    let u2_sqr = u2.sqr();
    let v = Fp25519::D.mul(u1.sqr()).neg().sub(u2_sqr);
    let (ok, inv_s) = fp25519_sqrt_ratio_i(Fp25519::ONE, v.mul(u2_sqr));
    let dx = inv_s.mul(u2);
    let dy = inv_s.mul(dx).mul(v);
    let mut x = s.double().mul(dx);
    if is_neg(x) {
        x = x.neg();
    }
    let y = u1.mul(dy);
    let t = x.mul(y);
    if !ok || is_neg(t) || y == Fp25519::ZERO {
        return Err("Ristretto255 decode: invalid Ristretto255 point encoding".to_string());
    }
    let raw = EdExt::from_affine(x, y);
    // Project coset representative P = Q + T (T in E[8]) into prime-order-l subgroup G_l.
    let pt = raw.double().double().double().mul_scalar(&INV8_MOD_L);
    let l_p = pt.mul_scalar(&ED25519_L);
    if !(l_p.x == Fp25519::ZERO && l_p.y == l_p.z && l_p.z != Fp25519::ZERO) {
        return Err("Ristretto255 decode: point failed prime-order subgroup check".to_string());
    }
    Ok(pt)
}

/// Decode a canonical 32-byte RFC 9496 Ristretto255 encoding into an `ECPoint` `Value`.
pub fn ristretto_decode(bytes: &[u8]) -> Result<crate::value::Value, String> {
    let pt = ristretto_decode_ext(bytes)?;
    let (x, y) = pt.to_affine();
    Ok(super::ec_point::make_ristretto_point(
        x.to_bigint(),
        y.to_bigint(),
    ))
}
