//! ECDSA/Schnorr curve helpers and independent signature-recovery verifiers.

use super::bigint_json::parse_bigint;
use super::math_util::{mod_inv, mod_norm};
use super::types_targets::{EcdsaHnpTarget, EcdsaPublicKey, EcdsaSample};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LeakMode {
    Msb,
    Lsb,
}

fn secp256k1_params() -> (BigInt, BigInt, BigInt, BigInt) {
    let p = parse_bigint("0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f")
        .expect("valid secp256k1 p");
    let q = parse_bigint("0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141")
        .expect("valid secp256k1 q");
    let gx = parse_bigint("0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
        .expect("valid secp256k1 gx");
    let gy = parse_bigint("0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8")
        .expect("valid secp256k1 gy");
    (p, q, gx, gy)
}

fn secp256k1_add(
    a: Option<(BigInt, BigInt)>,
    b: Option<(BigInt, BigInt)>,
    p: &BigInt,
) -> Option<(BigInt, BigInt)> {
    let Some((x1, y1)) = a else { return b };
    let Some((x2, y2)) = b else { return Some((x1, y1)) };
    if x1 == x2 {
        if mod_norm(&(&y1 + &y2), p).is_zero() {
            return None;
        }
        let num = mod_norm(&(BigInt::from(3u32) * &x1 * &x1), p);
        let den_inv = mod_inv(&(BigInt::from(2u32) * &y1), p)?;
        let m = mod_norm(&(num * den_inv), p);
        let x3 = mod_norm(&(&m * &m - &x1 - &x2), p);
        let y3 = mod_norm(&(&m * (&x1 - &x3) - &y1), p);
        Some((x3, y3))
    } else {
        let num = mod_norm(&(&y2 - &y1), p);
        let den_inv = mod_inv(&(&x2 - &x1), p)?;
        let m = mod_norm(&(num * den_inv), p);
        let x3 = mod_norm(&(&m * &m - &x1 - &x2), p);
        let y3 = mod_norm(&(&m * (&x1 - &x3) - &y1), p);
        Some((x3, y3))
    }
}

fn secp256k1_mul_g(k: &BigInt) -> Option<(BigInt, BigInt)> {
    let (p, q, gx, gy) = secp256k1_params();
    let mut scalar = mod_norm(k, &q);
    if scalar.is_zero() {
        return None;
    }
    let mut acc: Option<(BigInt, BigInt)> = None;
    let mut addend = Some((gx, gy));
    while !scalar.is_zero() {
        if scalar.is_odd() {
            acc = secp256k1_add(acc, addend.clone(), &p);
        }
        addend = secp256k1_add(addend.clone(), addend, &p);
        scalar >>= 1usize;
    }
    acc
}

fn known_ecdsa_curve_for_order(q: &BigInt) -> Option<&'static str> {
    use proofoven_eval::stdlib::crypto::ec_order_for_curve;
    if *q == ec_order_for_curve("P256") {
        return Some("P256");
    }
    if *q == ec_order_for_curve("P384") {
        return Some("P384");
    }
    if *q == secp256k1_params().1 {
        return Some("secp256k1");
    }
    None
}

fn ecdsa_point_matches_pk(pk: &EcdsaPublicKey, d: &BigInt) -> bool {
    if pk.curve.eq_ignore_ascii_case("secp256k1") {
        if pk.inf {
            return secp256k1_mul_g(d).is_none();
        }
        let (Some(px), Some(py)) = (&pk.x, &pk.y) else {
            return false;
        };
        let Some((lx, ly)) = secp256k1_mul_g(d) else {
            return false;
        };
        let (p, _, _, _) = secp256k1_params();
        return mod_norm(&lx, &p) == mod_norm(px, &p) && mod_norm(&ly, &p) == mod_norm(py, &p);
    }
    use proofoven_eval::stdlib::crypto::{curve_generator, ec_points_equal, ec_scalar_mul};
    use proofoven_eval::Value;
    let mut map = BTreeMap::new();
    map.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    map.insert("curve".to_string(), Value::Str(pk.curve.clone()));
    map.insert("inf".to_string(), Value::Bool(pk.inf));
    if let Some(x) = &pk.x {
        map.insert("x".to_string(), Value::BigInt(x.clone()));
    }
    if let Some(y) = &pk.y {
        map.insert("y".to_string(), Value::BigInt(y.clone()));
    }
    if let Some(exp) = &pk.exp {
        map.insert("exp".to_string(), Value::BigInt(exp.clone()));
    }
    let point_val = Value::Map(map);
    let generator = curve_generator(&pk.curve);
    let Ok(lhs) = ec_scalar_mul(&generator, d) else {
        return false;
    };
    ec_points_equal(&lhs, &point_val)
}

fn ecdsa_r_matches_nonce(curve: &str, q: &BigInt, k: &BigInt, r: &BigInt) -> bool {
    let k_norm = mod_norm(k, q);
    if k_norm.is_zero() {
        return false;
    }
    if curve == "secp256k1" {
        return secp256k1_mul_g(&k_norm).is_some_and(|(x, _)| mod_norm(&x, q) == mod_norm(r, q));
    }
    use proofoven_eval::stdlib::crypto::{curve_generator, ec_scalar_mul};
    use proofoven_eval::Value;
    let generator = curve_generator(curve);
    let Ok(Value::Map(m)) = ec_scalar_mul(&generator, &k_norm) else {
        return false;
    };
    if matches!(m.get("inf"), Some(Value::Bool(true))) {
        return false;
    }
    matches!(m.get("x"), Some(Value::BigInt(x)) if mod_norm(x, q) == mod_norm(r, q))
}

pub(super) fn verify_ecdsa_hnp_candidate(
    target: &EcdsaHnpTarget,
    leak_mode: LeakMode,
    leaked_bits: usize,
    d: &BigInt,
) -> bool {
    let q = &target.curve_order_q;
    if d <= &BigInt::zero() || d >= q {
        return false;
    }
    let q_bits = q.bits() as usize;
    let two_l = BigInt::one() << leaked_bits;
    let mask = &two_l - BigInt::one();
    for smp in &target.samples {
        let Some(s_inv) = mod_inv(&smp.s, q) else {
            return false;
        };
        let k = mod_norm(&(&s_inv * (&smp.z + &smp.r * d)), q);
        if k.is_zero() {
            return false;
        }
        let leaked = smp.leaked_value.clone().unwrap_or_else(BigInt::zero);
        match leak_mode {
            LeakMode::Msb => {
                let shift = q_bits.saturating_sub(leaked_bits);
                if (&k >> shift) != leaked {
                    return false;
                }
            }
            LeakMode::Lsb => {
                if (&k & &mask) != mod_norm(&leaked, &two_l) {
                    return false;
                }
            }
        }
    }
    if let Some(pk) = &target.public_key
        && !ecdsa_point_matches_pk(pk, d)
    {
        return false;
    }
    true
}

#[inline]
pub(super) fn is_well_formed_ecdsa_sample(s: &EcdsaSample, q: &BigInt) -> bool {
    s.r > BigInt::zero() && s.r < *q && s.s > BigInt::zero() && s.s < *q
}

/// Independent verifier for ECDSA nonce-reuse key recovery (supporting both
/// same-nonce `k_b = k_a` and BIP-62/RFC-6979 low-S negated `k_b = q - k_a`).
/// Requires the candidate pair `(cand_i, cand_j)` itself to be well-formed and
/// verified, while skipping unrelated malformed samples (`r` or `s` outside `(0, q)`
/// or non-invertible `s`). On known curves (`P256`, `P384`, `secp256k1`) verifies
/// `r == (k*G).x mod q` even when `public_key` is omitted.
pub(super) fn verify_ecdsa_nonce_reuse_candidate(
    target: &EcdsaHnpTarget,
    cand_i: usize,
    cand_j: usize,
    d: &BigInt,
) -> Option<bool> {
    let q = &target.curve_order_q;
    if d <= &BigInt::zero() || d >= q {
        return None;
    }
    let ca = target.samples.get(cand_i)?;
    let cb = target.samples.get(cand_j)?;
    if ca.r != cb.r
        || !is_well_formed_ecdsa_sample(ca, q)
        || !is_well_formed_ecdsa_sample(cb, q)
    {
        return None;
    }
    let known_curve = known_ecdsa_curve_for_order(q);
    let mut matched_cand = false;
    let mut curve_verified = false;
    for i in 0..target.samples.len() {
        let a = &target.samples[i];
        if !is_well_formed_ecdsa_sample(a, q) {
            continue;
        }
        let Some(sa_inv) = mod_inv(&a.s, q) else {
            continue;
        };
        let ka = mod_norm(&(&sa_inv * (&a.z + &a.r * d)), q);
        if ka.is_zero() {
            if i == cand_i || i == cand_j {
                return None;
            }
            continue;
        }
        let neg_ka = mod_norm(&(-&ka), q);
        for (j, b) in target.samples.iter().enumerate().skip(i + 1) {
            if a.r != b.r {
                continue;
            }
            if !is_well_formed_ecdsa_sample(b, q) {
                if (i == cand_i && j == cand_j) || (i == cand_j && j == cand_i) {
                    return None;
                }
                continue;
            }
            let Some(sb_inv) = mod_inv(&b.s, q) else {
                if (i == cand_i && j == cand_j) || (i == cand_j && j == cand_i) {
                    return None;
                }
                continue;
            };
            let kb = mod_norm(&(&sb_inv * (&b.z + &b.r * d)), q);
            if kb != ka && kb != neg_ka {
                return None;
            }
            if let Some(curve) = known_curve {
                if !ecdsa_r_matches_nonce(curve, q, &ka, &a.r) {
                    return None;
                }
                curve_verified = true;
            }
            if (i == cand_i && j == cand_j) || (i == cand_j && j == cand_i) {
                matched_cand = true;
            }
        }
    }
    if !matched_cand {
        return None;
    }
    if let Some(pk) = &target.public_key {
        if !ecdsa_point_matches_pk(pk, d) {
            return None;
        }
        return Some(true);
    }
    Some(curve_verified)
}

/// Verified Schnorr nonce-reuse check (`s = ±k + z*d mod q` or `s = ±k - z*d mod q`,
/// covering BIP-340 even-Y nonce negation). Only accepts candidates independently
/// confirmed by `public_key` (`d*G == pk`) or a known curve nonce x-coordinate
/// (`(k*G).x mod q == r`).
pub(super) fn verify_schnorr_nonce_reuse_candidate(
    target: &EcdsaHnpTarget,
    d: &BigInt,
    negate_challenge: bool,
) -> bool {
    let q = &target.curve_order_q;
    if d <= &BigInt::zero() || d >= q {
        return false;
    }
    let known_curve = known_ecdsa_curve_for_order(q);
    let mut verified_by_group = false;
    if let Some(pk) = &target.public_key {
        if !ecdsa_point_matches_pk(pk, d) {
            return false;
        }
        verified_by_group = true;
    }
    let mut matched_pair = false;
    for i in 0..target.samples.len() {
        let a = &target.samples[i];
        if a.r <= BigInt::zero() || a.r >= *q {
            continue;
        }
        let ka = if negate_challenge {
            mod_norm(&(&a.s + &a.z * d), q)
        } else {
            mod_norm(&(&a.s - &a.z * d), q)
        };
        let neg_ka = mod_norm(&(-&ka), q);
        for b in target.samples.iter().skip(i + 1) {
            if a.r != b.r {
                continue;
            }
            if ka.is_zero() {
                return false;
            }
            let kb = if negate_challenge {
                mod_norm(&(&b.s + &b.z * d), q)
            } else {
                mod_norm(&(&b.s - &b.z * d), q)
            };
            if kb != ka && kb != neg_ka {
                return false;
            }
            if target.public_key.is_none()
                && let Some(curve) = known_curve
            {
                // (-k*G).x == (k*G).x, so this check holds for both +k and -k.
                if !ecdsa_r_matches_nonce(curve, q, &ka, &a.r) {
                    return false;
                }
                verified_by_group = true;
            }
            matched_pair = true;
        }
    }
    matched_pair && verified_by_group
}

