use crate::stdlib::bigint_to_le_bytes_fixed;
use crate::stdlib::bigint_to_value;
use crate::stdlib::math::mod_inv_big;
use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::stdlib::value_to_bytes_compact;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use rand::RngCore;
use std::collections::BTreeMap;
use super::curve_params::ristretto_order;
use super::hashes::sha256_bytes;
use super::sigma_ristretto::{ed_encode_point, ed_mul_base_bigint, ed_mul_bigint};
use super::zkp::parse_ristretto_point_or_bytes;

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
pub(super) fn extract_zkp_call(pos_args: &[Value]) -> Result<Value, String> {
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

