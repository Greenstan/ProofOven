use super::number_theory::{mod_norm, require_positive_modulus};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;

pub fn gf_mul_u8(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    p
}

#[inline]
fn gf_poly_deg_u128(x: u128) -> i32 {
    if x == 0 {
        -1
    } else {
        127 - x.leading_zeros() as i32
    }
}

fn gf_poly_mod_u128(mut a: u128, m: u128) -> u128 {
    let dm = gf_poly_deg_u128(m);
    while a != 0 && gf_poly_deg_u128(a) >= dm {
        let shift = (gf_poly_deg_u128(a) - dm) as u32;
        a ^= m << shift;
    }
    a
}

fn gf_poly_gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = gf_poly_mod_u128(a, b);
        a = b;
        b = r;
    }
    a
}

fn gf_poly_mul_mod_u128(mut a: u128, mut b: u128, m: u128) -> u128 {
    let n = gf_poly_deg_u128(m) as u32;
    let top = 1u128 << n;
    let mut res = 0u128;
    while b != 0 {
        if b & 1 != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a & top != 0 {
            a ^= m;
        }
    }
    res
}

/// STD-11: Rabin irreducibility test for a monic GF(2) polynomial of degree `deg`
/// whose low `deg` bits are `low` (the implied x^deg term is supplied by caller).
pub fn gf_poly_is_irreducible(deg: u8, low: u64) -> bool {
    if deg == 0 || deg > 64 {
        return false;
    }
    if deg == 1 {
        return true;
    }
    let n = deg as u32;
    if low & 1 == 0 {
        return false;
    }
    let mask: u128 = (1u128 << n) - 1;
    let m = (1u128 << n) | ((low as u128) & mask);
    let xpoly = 2u128 % m;
    let mut powers: Vec<u128> = Vec::with_capacity(n as usize + 1);
    powers.push(xpoly);
    for _ in 1..=n {
        let prev = powers[powers.len() - 1];
        powers.push(gf_poly_mul_mod_u128(prev, prev, m));
    }
    if powers[n as usize] != xpoly {
        return false;
    }
    let mut temp = n;
    let mut primes = Vec::new();
    let mut d = 2u32;
    while d * d <= temp {
        if temp % d == 0 {
            primes.push(d);
            while temp % d == 0 {
                temp /= d;
            }
        }
        d += 1;
    }
    if temp > 1 {
        primes.push(temp);
    }
    for q in primes {
        let k = n / q;
        let g = gf_poly_gcd_u128(powers[k as usize] ^ xpoly, m);
        if g != 1 {
            return false;
        }
    }
    true
}

/// Validate that `full_poly` has exact degree `deg` (leading bit `1 << deg`, no higher bits,
/// constant bit `1` for `deg > 1`) and is irreducible over `GF(2)`.
pub fn gf_poly_is_irreducible_full(deg: u8, full_poly: u128) -> Result<bool, String> {
    if deg == 0 || deg > 64 {
        return Err(format!("GF(2^n) supports 1 <= n <= 64, got n = {deg}"));
    }
    let top = 1u128 << deg;
    let limit = top << 1;
    if (full_poly & top) == 0 || full_poly >= limit {
        let actual_deg = gf_poly_deg_u128(full_poly);
        return Err(format!(
            "GF(2^{deg}) polynomial 0x{full_poly:x} has degree {actual_deg}, expected degree {deg} (top bit 0x{top:x} must be present and no higher bits allowed)"
        ));
    }
    let low = (full_poly - top) as u64;
    if deg > 1 && (low & 1) == 0 {
        return Ok(false);
    }
    Ok(gf_poly_is_irreducible(deg, low))
}

pub fn gf_mask(deg: u8) -> u64 {
    if deg >= 64 {
        u64::MAX
    } else if deg == 0 {
        0
    } else {
        (1u64 << deg) - 1
    }
}

pub fn gf_mul_poly(mut a: u64, mut b: u64, deg: u8, poly: u64) -> u64 {
    if deg == 0 || deg > 64 {
        return 0;
    }
    let mask = gf_mask(deg);
    let hi_bit: u64 = 1u64 << (deg - 1);
    let red: u64 = poly & mask;
    a &= mask;
    b &= mask;
    let mut p: u64 = 0;
    for _ in 0..deg {
        if (b & 1) != 0 {
            p ^= a;
        }
        let carry = (a & hi_bit) != 0;
        a = a.wrapping_shl(1) & mask;
        if carry {
            a ^= red;
        }
        b >>= 1;
    }
    p
}

pub fn gf_inv_poly(a: u64, deg: u8, poly: u64) -> Result<u64, String> {
    if deg == 0 || deg > 64 {
        return Err(format!("GF(2^n) supports 1 <= n <= 64, got n = {deg}"));
    }
    let mask = gf_mask(deg);
    let a = a & mask;
    if a == 0 {
        return Err("division by zero in GF(2^n): 0 has no multiplicative inverse".to_string());
    }
    if a == 1 {
        return Ok(1);
    }
    let full_poly: u128 = (1u128 << deg) | ((poly & mask) as u128);
    let mut r0: u128 = full_poly;
    let mut r1: u128 = a as u128;
    let mut t0: u128 = 0;
    let mut t1: u128 = 1;
    while r1 != 0 {
        let d0 = 127 - r0.leading_zeros();
        let d1 = 127 - r1.leading_zeros();
        if d0 < d1 {
            std::mem::swap(&mut r0, &mut r1);
            std::mem::swap(&mut t0, &mut t1);
            continue;
        }
        let shift = d0 - d1;
        r0 ^= r1 << shift;
        t0 ^= t1 << shift;
        if r0 == 0 {
            break;
        }
    }
    if r1 != 1 {
        return Err(format!(
            "element 0x{a:x} is not invertible modulo 0x{full_poly:x} in GF(2^{deg})"
        ));
    }
    Ok((t1 as u64) & mask)
}

pub fn gf_pow_poly(base: u64, exp: &BigInt, deg: u8, poly: u64) -> Result<u64, String> {
    if deg == 0 || deg > 64 {
        return Err(format!("GF(2^n) supports 1 <= n <= 64, got n = {deg}"));
    }
    let mask = gf_mask(deg);
    let b = base & mask;
    if exp.is_negative() {
        let inv = gf_inv_poly(b, deg, poly)?;
        return gf_pow_poly(inv, &(-exp), deg, poly);
    }
    if exp.is_zero() {
        return Ok(1);
    }
    if b == 0 {
        return Ok(0);
    }
    let order_m1: BigInt = (BigInt::from(1u8) << (deg as usize)) - 1u8;
    let mut e = if !order_m1.is_zero() {
        exp % &order_m1
    } else {
        exp.clone()
    };
    let mut acc: u64 = 1;
    let mut cur: u64 = b;
    while !e.is_zero() {
        if e.is_odd() {
            acc = gf_mul_poly(acc, cur, deg, poly);
        }
        e >>= 1;
        if !e.is_zero() {
            cur = gf_mul_poly(cur, cur, deg, poly);
        }
    }
    Ok(acc)
}

pub fn gf_rotl(val: u64, deg: u8, shift: i128) -> u64 {
    if deg == 0 || deg > 64 {
        return val;
    }
    let mask = gf_mask(deg);
    let v = val & mask;
    let s = shift.rem_euclid(deg as i128) as u32;
    if s == 0 {
        return v;
    }
    if deg == 64 {
        v.rotate_left(s)
    } else {
        ((v << s) | (v >> ((deg as u32) - s))) & mask
    }
}

pub fn gf_rotr(val: u64, deg: u8, shift: i128) -> u64 {
    if deg == 0 || deg > 64 {
        return val;
    }
    let mask = gf_mask(deg);
    let v = val & mask;
    let s = shift.rem_euclid(deg as i128) as u32;
    if s == 0 {
        return v;
    }
    if deg == 64 {
        v.rotate_right(s)
    } else {
        ((v >> s) | (v << ((deg as u32) - s))) & mask
    }
}

pub fn make_gf_field(deg: u8, poly: u64) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("GFField".to_string()));
    m.insert("deg".to_string(), Value::Int(deg as i128));
    m.insert("poly".to_string(), Value::Int(poly as i128));
    m.insert(
        "order".to_string(),
        bigint_to_value(BigInt::from(1u8) << (deg as usize)),
    );
    Value::Map(m)
}

pub fn make_mod_ring(modulus: BigInt) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ModRing".to_string()));
    m.insert("modulus".to_string(), bigint_to_value(modulus));
    Value::Map(m)
}

pub fn extract_gf_desc(v: &Value) -> Option<(u8, u64)> {
    if let Value::Map(m) = v {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
            let deg_i = m.get("deg")?.as_i128().ok()?;
            if !(1..=64).contains(&deg_i) {
                return None;
            }
            let deg = deg_i as u8;
            let poly = u64::try_from(m.get("poly")?.as_i128().ok()?).ok()?;
            return Some((deg, poly));
        }
    }
    None
}

pub fn extract_mod_ring_desc(v: &Value) -> Option<BigInt> {
    if let Value::Map(m) = v {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
            let modulus = value_to_bigint(m.get("modulus")?).ok()?;
            return Some(modulus);
        }
    }
    None
}

pub fn coerce_to_gf(v: &Value, deg: u8, poly: u64) -> Result<Value, String> {
    if deg == 0 || deg > 64 {
        return Err(format!("GF(2^n) supports 1 <= n <= 64, got n = {deg}"));
    }
    let mask = gf_mask(deg);
    let val = match v {
        Value::GfElem { val, deg: d1, poly: p1 } => {
            if *d1 != deg || *p1 != poly {
                return Err(format!(
                    "cannot coerce GF(2^{d1}, 0x{p1:x}) element into GF(2^{deg}, 0x{poly:x})"
                ));
            }
            *val & mask
        }
        Value::Byte(b) => (*b as u64) & mask,
        Value::Int(n) => (*n as u64) & mask,
        Value::BigInt(b) => {
            let m = BigInt::from(1u8) << (deg as usize);
            mod_norm(b, &m).to_u64().unwrap_or(0) & mask
        }
        Value::ModInt { val, .. } => {
            let m = BigInt::from(1u8) << (deg as usize);
            mod_norm(val, &m).to_u64().unwrap_or(0) & mask
        }
        other => return Err(format!("GF(2^{deg}) cannot coerce {}", other.type_name())),
    };
    Ok(Value::GfElem { val, deg, poly })
}

pub fn coerce_to_mod_int(v: &Value, modulus: &BigInt) -> Result<Value, String> {
    require_positive_modulus(modulus)?;
    let x = value_to_bigint(v)?;
    Ok(Value::ModInt {
        val: mod_norm(&x, modulus),
        modulus: modulus.clone(),
    })
}

pub fn coerce_into_field_desc(desc: &Value, v: &Value) -> Result<Value, String> {
    if let Some((deg, poly)) = extract_gf_desc(desc) {
        return coerce_to_gf(v, deg, poly);
    }
    if let Some(modulus) = extract_mod_ring_desc(desc) {
        return coerce_to_mod_int(v, &modulus);
    }
    Err(format!(
        "expected GF or Z field/ring descriptor, got {}",
        desc.type_name()
    ))
}
