use crate::stdlib::math::mod_norm;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use sha2::Digest;
use sha2::Sha256;
use std::sync::OnceLock;
use super::bls12_381::{ED_DECODE_CACHE, ED_POINT_CACHE_CAP};
use super::ct_limbs::bigint_to_u64x4_mod;
use super::curve_params::{ed25519_params, ristretto_order};
use super::ec_point::{EdPoint, make_ristretto_point};
use super::ed25519::{EdExt, ed_mul_base};
use super::fp25519::{ED25519_L, ED25519_P, Fp25519};

// ---------------------------------------------------------------------------
// Concrete Ristretto255 SigmaBullets: Schnorr Sigma Proofs + Bulletproofs IPA
// ---------------------------------------------------------------------------

/// `sqrt(-1) = 2^((p-1)/4) mod (2^255 - 19)` in `Fp25519`.
pub(super) fn fp25519_sqrt_m1() -> Fp25519 {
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
pub(super) fn fp25519_sqrt_ratio_i(u: Fp25519, v: Fp25519) -> (bool, Fp25519) {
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
pub(super) fn ed_encode_point(p: EdExt) -> [u8; 32] {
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
pub(super) fn ed_decode_point_subgroup(bytes: &[u8]) -> Result<EdExt, String> {
    if bytes.len() != 32 {
        return Err(format!("expected 32-byte Ristretto255 point, got {}", bytes.len()));
    }
    let mut key = [0u8; 32];
    key.copy_from_slice(bytes);
    if let Some(hit) = ED_DECODE_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return Ok(hit);
    }
    let sign = (key[31] >> 7) & 1;
    let mut y_bytes = key;
    y_bytes[31] &= 0x7f;

    let mut y_limbs = [0u64; 4];
    for i in 0..4 {
        let mut limb_buf = [0u8; 8];
        limb_buf.copy_from_slice(&y_bytes[i * 8..(i + 1) * 8]);
        y_limbs[i] = u64::from_le_bytes(limb_buf);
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
            let mut limb_buf = [0u8; 8];
            limb_buf.copy_from_slice(&y_bytes[i * 8..(i + 1) * 8]);
            y_limbs[i] = u64::from_le_bytes(limb_buf);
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
    EdExt::from_affine(Fp25519::BX, Fp25519::BY)
}

pub(super) fn hash_to_ristretto_scalar(domain: &[u8], parts: &[&[u8]]) -> BigInt {
    let mut h = Sha256::new();
    h.update(domain);
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    let digest = h.finalize();
    mod_norm(&BigInt::from_bytes_le(Sign::Plus, &digest), &ristretto_order())
}

pub(super) fn ed_mul_bigint(pt: EdExt, s: &BigInt) -> EdExt {
    let k = bigint_to_u64x4_mod(s, &ed25519_params().l, &ED25519_L);
    pt.mul_scalar(&k)
}

pub(super) fn ed_mul_base_bigint(s: &BigInt) -> EdExt {
    let k = bigint_to_u64x4_mod(s, &ed25519_params().l, &ED25519_L);
    ed_mul_base(&k)
}

fn sigma_pedersen_h() -> EdExt {
    static H_GEN: OnceLock<EdExt> = OnceLock::new();
    *H_GEN.get_or_init(|| hash_to_ristretto_point(b"ProofOven::SigmaBullets::Pedersen::H"))
}

pub(super) fn sigma_ipa_u() -> EdExt {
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

pub(super) fn sigma_ipa_generators(n: usize) -> (Vec<EdExt>, Vec<EdExt>) {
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

