use crate::stdlib::bigint_to_le_bytes_fixed;
use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::stdlib::value_to_bytes_compact;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use std::collections::BTreeMap;
use super::curve_params::ristretto_order;
use super::ec_ops::{curve_generator, ec_add, ec_curve_name, ec_is_on_curve, ec_points_equal, ec_scalar_mul};
use super::ec_point::is_ec_point;
use super::ed25519::EdExt;
use super::fp25519::Fp25519;
use super::hashes::sha256_bytes;
use super::sigma_ristretto::{ed_decode_point_subgroup, ed_encode_point, ed_mul_base_bigint, ed_mul_bigint, hash_to_ristretto_scalar};
use super::threshold_exp::threshold_exp_dleq_challenge;

/// Concrete Ristretto255 Schnorr Sigma Proof of Knowledge (Fiat-Shamir via SHA-256).
///
/// Proves knowledge of witness scalar `w` such that `Y = w * G` bound to `(tag, stmt)`:
/// - `R = k * G`
/// - `c = H("ProofOven::SigmaBullets::Schnorr::chal" || tag || stmt || Y || R) mod l`
/// - `z = k + c * w mod l`
pub(super) fn build_zkp_proof(tag: &str, stmt: &Value, wit: &Value) -> Result<Value, String> {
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
pub(super) fn verify_dleq_proof(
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

pub(super) fn verify_zkp_proof(tag: &str, stmt: &Value, proof: &Value) -> Result<bool, String> {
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

pub(super) fn parse_ristretto_point_or_bytes(v: &Value, label: &str) -> Result<(EdExt, [u8; 32]), String> {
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

