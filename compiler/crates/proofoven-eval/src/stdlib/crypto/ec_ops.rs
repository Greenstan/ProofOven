use ark_bls12_381::Fq12;
use ark_bls12_381::G1Affine;
use ark_bls12_381::G1Projective;
use ark_bls12_381::G2Affine;
use ark_bls12_381::G2Projective;
use ark_ec::AffineRepr;
use ark_ec::PrimeGroup;
use ark_ec::pairing::PairingOutput;
use ark_ff::Field as ArkField;
use ark_ff::PrimeField as ArkPrimeField;
use crate::stdlib::bigint_to_be_bytes_fixed;
use crate::stdlib::text_bytes::hex_encode;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use super::bls12_381::{ED_POINT_CACHE_CAP, ED_VALID_POINT_CACHE, bigint_to_bls_fr, bls_gt_generator, make_bls_g1_point, make_bls_g2_point, make_bls_gt_point, value_to_bls_g1_affine, value_to_bls_g2_affine, value_to_bls_gt};
use super::ct_limbs::{bigint_to_u64x4_mod, bigint_to_u64x6_mod};
use super::curve_params::{bls_order, ed25519_params, p256_order, p256_params, p384_order, p384_params, ristretto_order};
use super::ec_point::{make_p256_point, make_p384_point, make_ristretto_point};
use super::ed25519::{EdExt, ed_mul_base};
use super::fp25519::{ED25519_L, Fp25519};
use super::p256_curve::{P256Proj, p256_mul_base};
use super::p256_field::{Fp256, P256_N};
use super::p384::{Fp384, P384Proj, P384_N};
use super::ristretto255::ristretto_encode_ext;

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

pub fn ec_is_identity(v: &Value) -> bool {
    let Value::Map(m) = v else {
        return false;
    };
    if !matches!(m.get("__type"), Some(Value::Str(t)) if t == "ECPoint") {
        return false;
    }
    let curve = m.get("curve").and_then(|c| c.as_str().ok()).unwrap_or("");
    match curve {
        "P256" | "P384" => m.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false),
        "Ristretto255" => {
            if m.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                return true;
            }
            let (Some(xv), Some(yv)) = (m.get("x"), m.get("y")) else {
                return false;
            };
            let (Ok(x), Ok(y)) = (value_to_bigint(xv), value_to_bigint(yv)) else {
                return false;
            };
            x.is_zero() && y.is_one()
        }
        "BLS12_381_G1" => value_to_bls_g1_affine(v).map(|p| p.is_zero()).unwrap_or(false),
        "BLS12_381_G2" => value_to_bls_g2_affine(v).map(|q| q.is_zero()).unwrap_or(false),
        "BLS12_381_GT" => value_to_bls_gt(v).map(|gt| gt.0 == Fq12::ONE).unwrap_or(false),
        _ => false,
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
            Ok(ristretto_encode_ext(EdExt::from_affine(x, y)).to_vec())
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
    if !matches!(m.get("__type"), Some(Value::Str(t)) if t == "ECPoint") {
        return Ok(false);
    }
    let curve = m.get("curve").and_then(|v| v.as_str().ok()).unwrap_or("");
    match curve {
        "P256" => {
            if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
                return Ok(true);
            }
            let x_big = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y_big = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let p = &p256_params().p;
            if x_big.sign() == Sign::Minus || &x_big >= p || y_big.sign() == Sign::Minus || &y_big >= p {
                return Ok(false);
            }
            let x = Fp256::from_bigint(&x_big);
            let y = Fp256::from_bigint(&y_big);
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
            if m.get("inf").and_then(|v| v.as_bool().ok()).unwrap_or(false) {
                return Ok(false);
            }
            let x_big = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y_big = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let p = &ed25519_params().p;
            if x_big.sign() == Sign::Minus || &x_big >= p || y_big.sign() == Sign::Minus || &y_big >= p {
                return Ok(false);
            }
            let x = Fp25519::from_bigint(&x_big);
            let y = Fp25519::from_bigint(&y_big);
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
            let x = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y = Fp256::from_value(m.get("y").ok_or("missing y")?)?;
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
            let x = Fp25519::from_value(m.get("x").ok_or("missing x")?)?;
            let y = value_to_bigint(m.get("y").ok_or("missing y")?)?;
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
                    Fp256::from_value(ma.get("x").ok_or("missing x")?)?,
                    Fp256::from_value(ma.get("y").ok_or("missing y")?)?,
                )
            };
            let pb = if mb.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                P256Proj::INF
            } else {
                P256Proj::from_affine(
                    Fp256::from_value(mb.get("x").ok_or("missing x")?)?,
                    Fp256::from_value(mb.get("y").ok_or("missing y")?)?,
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
                Fp25519::from_value(ma.get("x").ok_or("missing x")?)?,
                Fp25519::from_value(ma.get("y").ok_or("missing y")?)?,
            );
            let pb = EdExt::from_affine(
                Fp25519::from_value(mb.get("x").ok_or("missing x")?)?,
                Fp25519::from_value(mb.get("y").ok_or("missing y")?)?,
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
            let bx = Fp256::from_value(m.get("x").ok_or("missing x")?)?;
            let by = Fp256::from_value(m.get("y").ok_or("missing y")?)?;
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
            let bx = Fp25519::from_value(m.get("x").ok_or("missing x")?)?;
            let by = Fp25519::from_value(m.get("y").ok_or("missing y")?)?;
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

