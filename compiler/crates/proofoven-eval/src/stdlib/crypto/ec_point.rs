use crate::stdlib::bigint_to_value;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use std::collections::BTreeMap;
use super::ct_limbs::bigint_to_u64x4_mod;
use super::curve_params::{ed25519_params, p384_params};
use super::ed25519::{EdExt, ed_batch_to_affine, ed_mul_base};
use super::fp25519::{ED25519_L, Fp25519};
use super::p384::Fp384;

/// Internal opaque handle for Ristretto255 extended points shared with `stdlib::frontier`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EdPoint(pub(super) EdExt);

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
        if !matches!(m.get("__type"), Some(Value::Str(t)) if t == "ECPoint")
            || !matches!(m.get("curve"), Some(Value::Str(c)) if c == "Ristretto255")
        {
            return Err("expected Ristretto255 EC point".to_string());
        }
        if !super::ec_ops::ec_is_on_curve(v)? {
            return Err("Ristretto255 EC point failed curve/subgroup validation".to_string());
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
        pts.iter()
            .map(|p| super::ristretto255::ristretto_encode_ext(p.0))
            .collect()
    }

    pub(crate) fn batch_to_values_and_be_bytes(pts: &[Self]) -> (Vec<Value>, Vec<[u8; 32]>) {
        let raw: Vec<EdExt> = pts.iter().map(|p| p.0).collect();
        let aff = ed_batch_to_affine(&raw);
        let mut vals = Vec::with_capacity(aff.len());
        let mut bytes = Vec::with_capacity(aff.len());
        for (pt, (x, y)) in raw.iter().zip(aff) {
            bytes.push(super::ristretto255::ristretto_encode_ext(*pt));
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

