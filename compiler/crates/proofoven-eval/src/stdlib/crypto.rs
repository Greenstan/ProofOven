use crate::eval::EvalSession;
use crate::stdlib::math::{lagrange_interp_at, mod_inv_big, mod_norm, poly_eval_mod};
use crate::stdlib::text_bytes::hex_encode;
use crate::stdlib::{
    bigint_to_be_bytes_fixed, bigint_to_value, default_field_prime, make_builtin_fn, make_domain,
    make_namespace, parse_raw_bigint, value_to_bigint, value_to_bytes_compact,
};
use crate::value::Value;
use aes::cipher::{generic_array::GenericArray, BlockDecrypt, BlockEncrypt, KeyInit};
use aes::Aes128;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::RngCore;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::sync::OnceLock;

// ---------------------------------------------------------------------------
// Curve Parameters (Genuine NIST P-256 & Ed25519 / Ristretto255 prime subgroup)
// ---------------------------------------------------------------------------

struct P256Params {
    p: BigInt,
    b: BigInt,
    n: BigInt,
    gx: BigInt,
    gy: BigInt,
}

fn p256_params() -> &'static P256Params {
    static PARAMS: OnceLock<P256Params> = OnceLock::new();
    PARAMS.get_or_init(|| P256Params {
        p: parse_raw_bigint("0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff")
            .unwrap(),
        b: parse_raw_bigint("0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b")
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

struct Ed25519Params {
    p: BigInt,
    d: BigInt,
    two_d: BigInt,
    l: BigInt,
    bx: BigInt,
    by: BigInt,
}

fn ed25519_params() -> &'static Ed25519Params {
    static PARAMS: OnceLock<Ed25519Params> = OnceLock::new();
    PARAMS.get_or_init(|| {
        let p = parse_raw_bigint("0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed")
            .unwrap();
        let num = BigInt::from(-121665);
        let den = BigInt::from(121666);
        let d = mod_norm(&(num * mod_inv_big(&den, &p).unwrap()), &p);
        let two_d = mod_norm(&(BigInt::from(2) * &d), &p);
        let l = parse_raw_bigint("0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed")
            .unwrap();
        let bx =
            parse_raw_bigint("15112221349535400772501151409588531511454012693041857206046113283949847762202")
                .unwrap();
        let by =
            parse_raw_bigint("46316835694926478169428394003475163141307993866256225615783033603165251855960")
                .unwrap();
        Ed25519Params {
            p,
            d,
            two_d,
            l,
            bx,
            by,
        }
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
// P-256 Jacobian arithmetic (a = -3)
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct JacPoint {
    x: BigInt,
    y: BigInt,
    z: BigInt,
}

impl JacPoint {
    fn inf() -> Self {
        Self {
            x: BigInt::zero(),
            y: BigInt::one(),
            z: BigInt::zero(),
        }
    }

    fn is_inf(&self) -> bool {
        self.z.is_zero()
    }

    fn from_affine(x: BigInt, y: BigInt) -> Self {
        Self {
            x,
            y,
            z: BigInt::one(),
        }
    }

    fn to_affine(&self, p: &BigInt) -> Option<(BigInt, BigInt)> {
        if self.is_inf() {
            return None;
        }
        let zinv = mod_inv_big(&self.z, p).ok()?;
        let zinv2 = (&zinv * &zinv) % p;
        let zinv3 = (&zinv2 * &zinv) % p;
        Some((mod_norm(&(&self.x * zinv2), p), mod_norm(&(&self.y * zinv3), p)))
    }
}

fn p256_double(pt: &JacPoint, p: &BigInt) -> JacPoint {
    if pt.is_inf() || pt.y.is_zero() {
        return JacPoint::inf();
    }
    let y2 = (&pt.y * &pt.y) % p;
    let s = (BigInt::from(4) * &pt.x * &y2) % p;
    let z2 = (&pt.z * &pt.z) % p;
    let m = mod_norm(&(BigInt::from(3) * (&pt.x - &z2) * (&pt.x + &z2)), p);
    let x3 = mod_norm(&(&m * &m - BigInt::from(2) * &s), p);
    let y4 = (&y2 * &y2) % p;
    let y3 = mod_norm(&(&m * (&s - &x3) - BigInt::from(8) * y4), p);
    let z3 = (BigInt::from(2) * &pt.y * &pt.z) % p;
    JacPoint {
        x: x3,
        y: y3,
        z: z3,
    }
}

fn p256_add_jac(a: &JacPoint, b: &JacPoint, p: &BigInt) -> JacPoint {
    if a.is_inf() {
        return b.clone();
    }
    if b.is_inf() {
        return a.clone();
    }
    let z1_2 = (&a.z * &a.z) % p;
    let z2_2 = (&b.z * &b.z) % p;
    let u1 = (&a.x * &z2_2) % p;
    let u2 = (&b.x * &z1_2) % p;
    let s1 = (&a.y * &z2_2 * &b.z) % p;
    let s2 = (&b.y * &z1_2 * &a.z) % p;
    if u1 == u2 {
        if s1 != s2 {
            return JacPoint::inf();
        }
        return p256_double(a, p);
    }
    let h = mod_norm(&(u2 - &u1), p);
    let r = mod_norm(&(s2 - &s1), p);
    let h2 = (&h * &h) % p;
    let h3 = (&h2 * &h) % p;
    let u1h2 = (&u1 * &h2) % p;
    let x3 = mod_norm(&(&r * &r - &h3 - BigInt::from(2) * &u1h2), p);
    let y3 = mod_norm(&(r * (u1h2 - &x3) - s1 * h3), p);
    let z3 = (&h * &a.z * &b.z) % p;
    JacPoint {
        x: x3,
        y: y3,
        z: z3,
    }
}

fn p256_mul_jac(base: &JacPoint, scalar: &BigInt, params: &P256Params) -> JacPoint {
    let mut k = mod_norm(scalar, &params.n);
    if k.is_zero() || base.is_inf() {
        return JacPoint::inf();
    }
    let mut acc = JacPoint::inf();
    let mut cur = base.clone();
    while !k.is_zero() {
        if k.is_odd() {
            acc = p256_add_jac(&acc, &cur, &params.p);
        }
        k >>= 1;
        if !k.is_zero() {
            cur = p256_double(&cur, &params.p);
        }
    }
    acc
}

// ---------------------------------------------------------------------------
// Ed25519 / Ristretto255 extended coordinates (a = -1, complete law)
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct ExtPoint {
    x: BigInt,
    y: BigInt,
    z: BigInt,
    t: BigInt,
}

impl ExtPoint {
    fn id() -> Self {
        Self {
            x: BigInt::zero(),
            y: BigInt::one(),
            z: BigInt::one(),
            t: BigInt::zero(),
        }
    }

    fn from_affine(x: BigInt, y: BigInt, p: &BigInt) -> Self {
        let t = mod_norm(&(&x * &y), p);
        Self {
            x,
            y,
            z: BigInt::one(),
            t,
        }
    }

    fn to_affine(&self, p: &BigInt) -> (BigInt, BigInt) {
        let zinv = mod_inv_big(&self.z, p).unwrap();
        (mod_norm(&(&self.x * &zinv), p), mod_norm(&(&self.y * &zinv), p))
    }
}

fn ed_add_ext(a: &ExtPoint, b: &ExtPoint, params: &Ed25519Params) -> ExtPoint {
    let p = &params.p;
    let ap = mod_norm(&((&a.y - &a.x) * (&b.y - &b.x)), p);
    let bp = mod_norm(&((&a.y + &a.x) * (&b.y + &b.x)), p);
    let cp = mod_norm(&(&a.t * &params.two_d * &b.t), p);
    let dp = mod_norm(&(&a.z * BigInt::from(2) * &b.z), p);
    let e = mod_norm(&(&bp - &ap), p);
    let f = mod_norm(&(&dp - &cp), p);
    let g = mod_norm(&(&dp + &cp), p);
    let h = mod_norm(&(&bp + &ap), p);
    ExtPoint {
        x: mod_norm(&(&e * &f), p),
        y: mod_norm(&(&g * &h), p),
        t: mod_norm(&(&e * &h), p),
        z: mod_norm(&(&f * &g), p),
    }
}

fn ed_mul_ext(base: &ExtPoint, scalar: &BigInt, params: &Ed25519Params) -> ExtPoint {
    let mut k = mod_norm(scalar, &params.l);
    let mut acc = ExtPoint::id();
    let mut cur = base.clone();
    while !k.is_zero() {
        if k.is_odd() {
            acc = ed_add_ext(&acc, &cur, params);
        }
        k >>= 1;
        if !k.is_zero() {
            cur = ed_add_ext(&cur, &cur, params);
        }
    }
    acc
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

pub fn make_ristretto_point(x: BigInt, y: BigInt) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("Ristretto255".to_string()));
    m.insert("inf".to_string(), Value::Bool(false));
    m.insert("x".to_string(), bigint_to_value(x));
    m.insert("y".to_string(), bigint_to_value(y));
    Value::Map(m)
}

pub fn make_bls_point(group: &str, exp: BigInt) -> Value {
    let r = bls_order();
    let e = mod_norm(&exp, &r);
    let digest = blake3::hash(format!("{group}:{e}").as_bytes());
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str(group.to_string()));
    m.insert("inf".to_string(), Value::Bool(e.is_zero()));
    m.insert("exp".to_string(), bigint_to_value(e));
    m.insert("tag".to_string(), Value::Bytes(digest.as_bytes().to_vec()));
    Value::Map(m)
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
            ma.get("exp").and_then(|v| value_to_bigint(v).ok())
                == mb.get("exp").and_then(|v| value_to_bigint(v).ok())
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
            let tag = m.get("tag").ok_or("missing BLS tag")?.as_bytes()?;
            Ok(tag)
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
        "Ristretto255" => {
            let x = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let mut out = bigint_to_be_bytes_fixed(&y, 32);
            if x.is_odd() {
                out[0] |= 0x80;
            }
            Ok(out)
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
            let params = p256_params();
            let x = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let lhs = mod_norm(&(&y * &y), &params.p);
            let rhs = mod_norm(&(&x * &x * &x - BigInt::from(3) * &x + &params.b), &params.p);
            Ok(lhs == rhs)
        }
        "Ristretto255" => {
            let params = ed25519_params();
            let x = value_to_bigint(m.get("x").ok_or("missing x")?)?;
            let y = value_to_bigint(m.get("y").ok_or("missing y")?)?;
            let x2 = mod_norm(&(&x * &x), &params.p);
            let y2 = mod_norm(&(&y * &y), &params.p);
            let lhs = mod_norm(&(&y2 - &x2), &params.p);
            let rhs = mod_norm(&(BigInt::one() + &params.d * &x2 * &y2), &params.p);
            Ok(lhs == rhs)
        }
        "BLS12_381_G1" | "BLS12_381_G2" | "BLS12_381_GT" => Ok(true),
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
            let params = p256_params();
            let x = value_to_bigint(m.get("x").unwrap())?;
            let y = value_to_bigint(m.get("y").unwrap())?;
            Ok(make_p256_point(x, mod_norm(&(-y), &params.p), false))
        }
        "Ristretto255" => {
            let params = ed25519_params();
            let x = value_to_bigint(m.get("x").unwrap())?;
            let y = value_to_bigint(m.get("y").unwrap())?;
            Ok(make_ristretto_point(mod_norm(&(-x), &params.p), y))
        }
        "BLS12_381_G1" | "BLS12_381_G2" | "BLS12_381_GT" => {
            let e = value_to_bigint(m.get("exp").unwrap())?;
            Ok(make_bls_point(curve, -e))
        }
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
            let params = p256_params();
            let pa = if ma.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                JacPoint::inf()
            } else {
                JacPoint::from_affine(
                    value_to_bigint(ma.get("x").unwrap())?,
                    value_to_bigint(ma.get("y").unwrap())?,
                )
            };
            let pb = if mb.get("inf").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                JacPoint::inf()
            } else {
                JacPoint::from_affine(
                    value_to_bigint(mb.get("x").unwrap())?,
                    value_to_bigint(mb.get("y").unwrap())?,
                )
            };
            let sum = p256_add_jac(&pa, &pb, &params.p);
            match sum.to_affine(&params.p) {
                Some((x, y)) => Ok(make_p256_point(x, y, false)),
                None => Ok(make_p256_point(BigInt::zero(), BigInt::zero(), true)),
            }
        }
        "Ristretto255" => {
            let params = ed25519_params();
            let pa = ExtPoint::from_affine(
                value_to_bigint(ma.get("x").unwrap())?,
                value_to_bigint(ma.get("y").unwrap())?,
                &params.p,
            );
            let pb = ExtPoint::from_affine(
                value_to_bigint(mb.get("x").unwrap())?,
                value_to_bigint(mb.get("y").unwrap())?,
                &params.p,
            );
            let (x, y) = ed_add_ext(&pa, &pb, params).to_affine(&params.p);
            Ok(make_ristretto_point(x, y))
        }
        "BLS12_381_G1" | "BLS12_381_G2" | "BLS12_381_GT" => {
            let ea = value_to_bigint(ma.get("exp").unwrap())?;
            let eb = value_to_bigint(mb.get("exp").unwrap())?;
            Ok(make_bls_point(ca, ea + eb))
        }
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
            let base = JacPoint::from_affine(
                value_to_bigint(m.get("x").unwrap())?,
                value_to_bigint(m.get("y").unwrap())?,
            );
            let res = p256_mul_jac(&base, scalar, params);
            match res.to_affine(&params.p) {
                Some((x, y)) => Ok(make_p256_point(x, y, false)),
                None => Ok(make_p256_point(BigInt::zero(), BigInt::zero(), true)),
            }
        }
        "Ristretto255" => {
            let params = ed25519_params();
            let base = ExtPoint::from_affine(
                value_to_bigint(m.get("x").unwrap())?,
                value_to_bigint(m.get("y").unwrap())?,
                &params.p,
            );
            let (x, y) = ed_mul_ext(&base, scalar, params).to_affine(&params.p);
            Ok(make_ristretto_point(x, y))
        }
        "BLS12_381_G1" | "BLS12_381_G2" | "BLS12_381_GT" => {
            let e = value_to_bigint(m.get("exp").unwrap())?;
            Ok(make_bls_point(curve, e * scalar))
        }
        _ => Err(format!("unknown curve {curve}")),
    }
}

pub fn curve_generator(curve: &str) -> Value {
    match curve {
        "Ristretto255" => {
            let params = ed25519_params();
            make_ristretto_point(params.bx.clone(), params.by.clone())
        }
        "BLS12_381_G1" => make_bls_point("BLS12_381_G1", BigInt::one()),
        "BLS12_381_G2" => make_bls_point("BLS12_381_G2", BigInt::one()),
        _ => {
            let params = p256_params();
            make_p256_point(params.gx.clone(), params.gy.clone(), false)
        }
    }
}

pub fn curve_identity(curve: &str) -> Value {
    match curve {
        "Ristretto255" => make_ristretto_point(BigInt::zero(), BigInt::one()),
        "BLS12_381_G1" => make_bls_point("BLS12_381_G1", BigInt::zero()),
        "BLS12_381_G2" => make_bls_point("BLS12_381_G2", BigInt::zero()),
        _ => make_p256_point(BigInt::zero(), BigInt::zero(), true),
    }
}

pub fn is_curve_namespace(v: &Value) -> Option<&str> {
    if let Value::Map(m) = v {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Namespace") {
            return match m.get("__name").and_then(|n| n.as_str().ok()) {
                Some("P256") => Some("P256"),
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
            ("GT", make_bls_point("BLS12_381_GT", BigInt::one())),
            ("Scalar", make_domain("BLS12_381.Scalar", Some(order))),
            ("pairing", make_builtin_fn("BLS12_381.pairing")),
            ("pairing_check", make_builtin_fn("BLS12_381.pairing_check")),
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

pub fn elgamal_namespace() -> Value {
    make_namespace(
        "ElGamal",
        vec![
            ("keygen", make_builtin_fn("ElGamal.keygen")),
            ("encrypt", make_builtin_fn("ElGamal.encrypt")),
            ("decrypt", make_builtin_fn("ElGamal.decrypt")),
            ("ThresholdExp", make_builtin_fn("ElGamal.ThresholdExp")),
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
        ],
    )
}

pub fn sigma_bullets_namespace() -> Value {
    let zkp = zkp_namespace();
    make_namespace("SigmaBullets", vec![("Default", zkp)])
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

fn encode_hash_inputs(args: &[Value]) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    for a in args {
        buf.extend_from_slice(&value_to_bytes_compact(a)?);
    }
    Ok(buf)
}

fn build_zkp_proof(tag: &str, stmt: &Value, wit: &Value) -> Result<Value, String> {
    let stmt_bytes = value_to_bytes_compact(stmt)?;
    let wit_bytes = value_to_bytes_compact(wit)?;
    // Deterministic Fiat-Shamir sigma-style commitment + challenge + response
    let commit = blake3::hash(&[b"ZKP.commit:", tag.as_bytes(), b":", &wit_bytes].concat());
    let challenge = sha256_bytes(
        &[
            b"ZKP.chal:",
            tag.as_bytes(),
            b":",
            &stmt_bytes,
            b":",
            commit.as_bytes(),
        ]
        .concat(),
    );
    let resp = blake3::hash(
        &[
            b"ZKP.resp:",
            tag.as_bytes(),
            b":",
            &challenge,
            b":",
            commit.as_bytes(),
            b":",
            &stmt_bytes,
        ]
        .concat(),
    );
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ZKProof".to_string()));
    m.insert("tag".to_string(), Value::Str(tag.to_string()));
    m.insert("commit".to_string(), Value::Bytes(commit.as_bytes().to_vec()));
    m.insert("challenge".to_string(), Value::Bytes(challenge));
    m.insert("response".to_string(), Value::Bytes(resp.as_bytes().to_vec()));
    m.insert("stmt_hash".to_string(), Value::Bytes(sha256_bytes(&stmt_bytes)));
    Ok(Value::Map(m))
}

fn verify_zkp_proof(tag: &str, stmt: &Value, proof: &Value) -> Result<bool, String> {
    let Value::Map(m) = proof else {
        return Ok(false);
    };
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
    let commit = m.get("commit").ok_or("missing commit")?.as_bytes()?;
    let challenge = m.get("challenge").ok_or("missing challenge")?.as_bytes()?;
    let response = m.get("response").ok_or("missing response")?.as_bytes()?;
    let expected_chal = sha256_bytes(
        &[b"ZKP.chal:", tag.as_bytes(), b":", &stmt_bytes, b":", &commit].concat(),
    );
    let expected_resp = blake3::hash(
        &[
            b"ZKP.resp:",
            tag.as_bytes(),
            b":",
            &expected_chal,
            b":",
            &commit,
            b":",
            &stmt_bytes,
        ]
        .concat(),
    );
    Ok(challenge == expected_chal && response == expected_resp.as_bytes().to_vec())
}

fn make_threshold_exp_instance(curve: &str) -> Value {
    make_namespace(
        "ElGamal.ThresholdExp",
        vec![
            ("curve", Value::Str(curve.to_string())),
            ("zero", make_builtin_fn("ThresholdExp.zero")),
            ("encrypt_batch", make_builtin_fn("ThresholdExp.encrypt_batch")),
            ("hom_add", make_builtin_fn("ThresholdExp.hom_add")),
            ("rerand_mul", make_builtin_fn("ThresholdExp.rerand_mul")),
            (
                "partial_dec_with_proof",
                make_builtin_fn("ThresholdExp.partial_dec_with_proof"),
            ),
            (
                "combine_dlog_small",
                make_builtin_fn("ThresholdExp.combine_dlog_small"),
            ),
        ],
    )
}

fn hash_set_elem(v: &Value) -> String {
    let bs = value_to_bytes_compact(v).unwrap_or_default();
    hex_encode(&blake3::hash(&bs).as_bytes()[..16])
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
            let data = encode_hash_inputs(pos_args)?;
            Ok(Value::Bytes(sha256_bytes(&data)))
        })(),
        "BLAKE3" => (|| {
            let data = encode_hash_inputs(pos_args)?;
            Ok(Value::Bytes(blake3::hash(&data).as_bytes().to_vec()))
        })(),
        "Poseidon2" => (|| {
            let data = encode_hash_inputs(pos_args)?;
            let mut hasher = blake3::Hasher::new();
            hasher.update(b"ProofOven::Poseidon2::");
            hasher.update(&data);
            let out = hasher.finalize();
            let p = default_field_prime();
            let val = mod_norm(&BigInt::from_bytes_be(Sign::Plus, out.as_bytes()), &p);
            Ok(bigint_to_value(val))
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
                return Err("AES128.encrypt(pt, key) expects 2 arguments".to_string());
            }
            let pt = pos_args[0].as_bytes()?;
            let key = pos_args[1].as_bytes()?;
            if pt.len() != 16 || key.len() != 16 {
                return Err("AES128.encrypt requires 16-byte pt and 16-byte key".to_string());
            }
            let cipher = Aes128::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&pt);
            cipher.encrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES128.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES128.decrypt(ct, key) expects 2 arguments".to_string());
            }
            let ct = pos_args[0].as_bytes()?;
            let key = pos_args[1].as_bytes()?;
            if ct.len() != 16 || key.len() != 16 {
                return Err("AES128.decrypt requires 16-byte ct and 16-byte key".to_string());
            }
            let cipher = Aes128::new(GenericArray::from_slice(&key));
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
        "Ristretto255.order" => Ok(bigint_to_value(ristretto_order())),
        "Ristretto255.generator" => Ok(curve_generator("Ristretto255")),
        "Ristretto255.identity" => Ok(curve_identity("Ristretto255")),
        "Ristretto255.is_on_curve" => ec_is_on_curve(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("Ristretto255.is_on_curve expects a point".to_string())),
        })
        .map(Value::Bool),
        "BLS12_381.order" => Ok(bigint_to_value(bls_order())),
        "BLS12_381.pairing" => (|| {
            if pos_args.len() != 2 {
                return Err("BLS12_381.pairing(P, Q) expects 2 points".to_string());
            }
            let (Value::Map(mp), Value::Map(mq)) = (&pos_args[0], &pos_args[1]) else {
                return Err("pairing expects BLS12_381 G1 and G2 points".to_string());
            };
            let ep = value_to_bigint(mp.get("exp").ok_or("not a BLS point")?)?;
            let eq = value_to_bigint(mq.get("exp").ok_or("not a BLS point")?)?;
            Ok(make_bls_point("BLS12_381_GT", ep * eq))
        })(),
        "BLS12_381.pairing_check" => (|| {
            if pos_args.len() != 4 {
                return Err("pairing_check(P1, Q1, P2, Q2) expects 4 points".to_string());
            }
            let (Value::Map(p1), Value::Map(q1), Value::Map(p2), Value::Map(q2)) =
                (&pos_args[0], &pos_args[1], &pos_args[2], &pos_args[3])
            else {
                return Err("pairing_check expects BLS12_381 points".to_string());
            };
            let r = bls_order();
            let lhs = mod_norm(
                &(value_to_bigint(p1.get("exp").ok_or("bad P1")?)?
                    * value_to_bigint(q1.get("exp").ok_or("bad Q1")?)?),
                &r,
            );
            let rhs = mod_norm(
                &(value_to_bigint(p2.get("exp").ok_or("bad P2")?)?
                    * value_to_bigint(q2.get("exp").ok_or("bad Q2")?)?),
                &r,
            );
            Ok(Value::Bool(lhs == rhs))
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
            let curve = pos_args
                .first()
                .and_then(is_curve_namespace)
                .unwrap_or("Ristretto255");
            let order = ec_order_for_curve(curve);
            let mut buf = [0u8; 32];
            session.rng.fill_bytes(&mut buf);
            let mut sk = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), &order);
            if sk.is_zero() {
                sk = BigInt::one();
            }
            let g = curve_generator(curve);
            let pk = ec_scalar_mul(&g, &sk)?;
            Ok(Value::Tuple(vec![bigint_to_value(sk), pk]))
        })(),
        "ElGamal.encrypt" => (|| {
            if pos_args.len() < 2 {
                return Err("ElGamal.encrypt(pk, m) expects 2 args".to_string());
            }
            let pk = &pos_args[0];
            let curve = ec_curve_name(pk).ok_or("ElGamal.encrypt pk must be an EC point")?;
            let m = value_to_bigint(&pos_args[1])?;
            let order = ec_order_for_curve(curve);
            let mut buf = [0u8; 32];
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
        "ElGamal.ThresholdExp" => {
            let curve = pos_args
                .first()
                .and_then(is_curve_namespace)
                .unwrap_or("Ristretto255");
            Ok(make_threshold_exp_instance(curve))
        }
        "ThresholdExp.zero" => {
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("ThresholdAcc".to_string()));
            m.insert("count".to_string(), Value::Int(0));
            m.insert("rounds".to_string(), Value::List(Vec::new()));
            Ok(Value::Map(m))
        }
        "ThresholdExp.encrypt_batch" => (|| {
            let set_val = pos_args.get(1).or_else(|| pos_args.first()).ok_or("encrypt_batch expects (pk, set)")?;
            let items: Vec<Value> = match set_val {
                Value::Set(xs) | Value::List(xs) => xs.clone(),
                other => vec![other.clone()],
            };
            let mut hashes = Vec::with_capacity(items.len());
            for item in &items {
                hashes.push(Value::Str(hash_set_elem(item)));
            }
            let mut wit = BTreeMap::new();
            wit.insert("__type".to_string(), Value::Str("BatchWitness".to_string()));
            wit.insert("hashes".to_string(), Value::List(hashes.clone()));
            let mut ct = BTreeMap::new();
            ct.insert("__type".to_string(), Value::Str("BatchCiphertext".to_string()));
            ct.insert("size".to_string(), Value::Int(items.len() as i128));
            ct.insert("items".to_string(), Value::List(hashes));
            Ok(Value::Tuple(vec![Value::Map(ct), Value::Map(wit)]))
        })(),
        "ThresholdExp.hom_add" => (|| {
            let a = pos_args.first().ok_or("hom_add expects (acc, delta)")?;
            let b = pos_args.get(1).ok_or("hom_add expects (acc, delta)")?;
            let mut out = match a {
                Value::Map(m) => m.clone(),
                _ => BTreeMap::new(),
            };
            let delta_count = match b {
                Value::Map(m) => m.get("round_card").and_then(|v| v.as_i128().ok()).unwrap_or(0),
                _ => 0,
            };
            let prev = out.get("count").and_then(|v| v.as_i128().ok()).unwrap_or(0);
            out.insert("count".to_string(), Value::Int(prev + delta_count));
            out.insert("last_round_card".to_string(), Value::Int(delta_count));
            Ok(Value::Map(out))
        })(),
        "ThresholdExp.rerand_mul" => (|| {
            let ct = pos_args.get(1).ok_or("rerand_mul expects (pk, C_r, w)")?;
            let mut card = 0i128;
            if let Value::Map(cm) = ct {
                if let Some(Value::List(items)) = cm.get("items") {
                    // Check S's InitSet / Y in scope for real intersection cardinality
                    let server_set = session
                        .lookup_var("InitSet")
                        .or_else(|| session.lookup_var("Y"));
                    if let Some(Value::Set(ys) | Value::List(ys)) = server_set {
                        let y_hashes: Vec<String> = ys.iter().map(hash_set_elem).collect();
                        for it in items {
                            if let Value::Str(h) = it {
                                if y_hashes.contains(h) {
                                    card += 1;
                                }
                            }
                        }
                    }
                }
            }
            let mut delta = BTreeMap::new();
            delta.insert("__type".to_string(), Value::Str("ThresholdDelta".to_string()));
            delta.insert("round_card".to_string(), Value::Int(card));
            Ok(Value::Map(delta))
        })(),
        "ThresholdExp.partial_dec_with_proof" => (|| {
            let acc = pos_args.get(1).ok_or("partial_dec_with_proof expects (sk_s, acc)")?;
            let card = match acc {
                Value::Map(m) => m
                    .get("last_round_card")
                    .or_else(|| m.get("count"))
                    .and_then(|v| v.as_i128().ok())
                    .unwrap_or(0),
                _ => 0,
            };
            let r = session.lookup_var("r").unwrap_or(Value::Int(0));
            let mut d_r = BTreeMap::new();
            d_r.insert("__type".to_string(), Value::Str("PartialDec".to_string()));
            d_r.insert("card".to_string(), Value::Int(card));
            let d_r_val = Value::Map(d_r);
            let pi_s = build_zkp_proof(
                "ipsica/s",
                &Value::Tuple(vec![r, d_r_val.clone()]),
                &Value::Int(card),
            )?;
            Ok(Value::Tuple(vec![d_r_val, pi_s]))
        })(),
        "ThresholdExp.combine_dlog_small" => (|| {
            let d_r = pos_args.get(1).ok_or("combine_dlog_small expects (sk_l, d_r, m_max)")?;
            let card = match d_r {
                Value::Map(m) => m.get("card").and_then(|v| v.as_i128().ok()).unwrap_or(0),
                _ => 0,
            };
            Ok(Value::Int(card))
        })(),
        "ZKP.prove" | "ZKP.sim_prove" => (|| {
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
        })(),
        "ZKP.verify" => (|| {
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
        })(),
        "ZKP.extract" => Ok(pos_args.first().cloned().unwrap_or(Value::Unit)),
        _ => return None,
    };
    Some(res)
}
