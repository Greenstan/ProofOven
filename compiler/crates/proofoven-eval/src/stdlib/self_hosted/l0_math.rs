use crate::stdlib::math::mod_norm;
use crate::stdlib::{bigint_to_value, value_to_bytes_compact};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::{One, ToPrimitive, Zero};
use std::collections::BTreeSet;

// ===========================================================================
// Layer-0 Internal Helper Builtins (`__l0_*`) Called by Embedded `.oven` Modules
// ===========================================================================

/// Fast stack Montgomery 128-bit arithmetic for Layer-0 repeated squaring kernel (`VDF` & `TLP`).
#[derive(Clone, Copy)]
struct Mont128 {
    n: u128,
    n0: u64,
    n1: u64,
    n_prime: u64,
    r2: [u64; 2],
}

impl Mont128 {
    fn from_bigint(n_big: &BigInt) -> Option<Self> {
        let n = n_big.to_u128()?;
        if n < 3 || (n & 1) == 0 {
            return None;
        }
        let n0 = n as u64;
        let n1 = (n >> 64) as u64;
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(n0.wrapping_mul(inv)));
        }
        let n_prime = inv.wrapping_neg();
        let mut r2 = 0u128.wrapping_sub(n) % n;
        for _ in 0..128 {
            if r2 >= n - r2 {
                r2 -= n - r2;
            } else {
                r2 <<= 1;
            }
        }
        Some(Self {
            n,
            n0,
            n1,
            n_prime,
            r2: [r2 as u64, (r2 >> 64) as u64],
        })
    }

    #[inline(always)]
    fn mac_u64(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
        let r = (a as u128) + (b as u128) * (c as u128) + (carry as u128);
        (r as u64, (r >> 64) as u64)
    }

    #[inline(always)]
    fn adc_u64(a: u64, b: u64, carry: u64) -> (u64, u64) {
        let r = (a as u128) + (b as u128) + (carry as u128);
        (r as u64, (r >> 64) as u64)
    }

    #[inline(always)]
    fn mul(&self, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
        let (t0, c) = Self::mac_u64(0, a[0], b[0], 0);
        let (t1, t2) = Self::mac_u64(0, a[0], b[1], c);
        let m = t0.wrapping_mul(self.n_prime);
        let (_, c) = Self::mac_u64(t0, m, self.n0, 0);
        let (t0, c) = Self::mac_u64(t1, m, self.n1, c);
        let (t1, t2) = Self::adc_u64(t2, c, 0);

        let (t0, c) = Self::mac_u64(t0, a[1], b[0], 0);
        let (t1, c) = Self::mac_u64(t1, a[1], b[1], c);
        let (t2, t3) = Self::adc_u64(t2, c, 0);
        let m = t0.wrapping_mul(self.n_prime);
        let (_, c) = Self::mac_u64(t0, m, self.n0, 0);
        let (t0, c) = Self::mac_u64(t1, m, self.n1, c);
        let (t1, c) = Self::adc_u64(t2, c, 0);
        let t2 = t3 + c;

        let val = (t0 as u128) | ((t1 as u128) << 64);
        let res = if t2 != 0 || val >= self.n {
            val.wrapping_sub(self.n)
        } else {
            val
        };
        [res as u64, (res >> 64) as u64]
    }

    #[inline(always)]
    fn sqr(&self, a: [u64; 2]) -> [u64; 2] {
        self.mul(a, a)
    }

    #[inline]
    fn to_mont(&self, x: u128) -> [u64; 2] {
        let x = x % self.n;
        self.mul([x as u64, (x >> 64) as u64], self.r2)
    }

    #[inline]
    fn from_mont(&self, a: [u64; 2]) -> u128 {
        let r = self.mul(a, [1, 0]);
        (r[0] as u128) | ((r[1] as u128) << 64)
    }
}

pub(super) fn seq_square_mod(g: &BigInt, t: u64, n: &BigInt) -> BigInt {
    let g_norm = mod_norm(g, n);
    if let Some(mont) = Mont128::from_bigint(n) {
        let mut cur = mont.to_mont(g_norm.to_u128().unwrap_or(0));
        for _ in 0..t {
            cur = mont.sqr(cur);
        }
        return BigInt::from(mont.from_mont(cur));
    }
    let mut cur = g_norm;
    for _ in 0..t {
        cur = (&cur * &cur) % n;
    }
    cur
}

pub(super) fn wesolowski_pi_mod(g: &BigInt, l: &BigInt, t: u64, n: &BigInt) -> BigInt {
    let g_norm = mod_norm(g, n);
    if let Some(mont) = Mont128::from_bigint(n) {
        let g_m = mont.to_mont(g_norm.to_u128().unwrap_or(0));
        let mut pi_m = mont.to_mont(1);
        if let Some(l_u128) = l.to_u128() {
            let mut r = 1u128;
            for _ in 0..t {
                let hi = r >> 127;
                let r2 = r << 1;
                pi_m = mont.sqr(pi_m);
                if hi != 0 || r2 >= l_u128 {
                    r = r2.wrapping_sub(l_u128);
                    pi_m = mont.mul(pi_m, g_m);
                } else {
                    r = r2;
                }
            }
        } else {
            let mut r = BigInt::one();
            for _ in 0..t {
                r <<= 1;
                pi_m = mont.sqr(pi_m);
                if r >= *l {
                    r -= l;
                    pi_m = mont.mul(pi_m, g_m);
                }
            }
        }
        return BigInt::from(mont.from_mont(pi_m));
    }
    let mut pi = BigInt::one();
    if let Some(l_u128) = l.to_u128() {
        let mut r = 1u128;
        for _ in 0..t {
            let hi = r >> 127;
            let r2 = r << 1;
            pi = (&pi * &pi) % n;
            if hi != 0 || r2 >= l_u128 {
                r = r2.wrapping_sub(l_u128);
                pi = (&pi * &g_norm) % n;
            } else {
                r = r2;
            }
        }
    } else {
        let mut r = BigInt::one();
        for _ in 0..t {
            r <<= 1;
            pi = (&pi * &pi) % n;
            if r >= *l {
                r -= l;
                pi = (&pi * &g_norm) % n;
            }
        }
    }
    pi
}

pub(super) fn encode_typed_msg_l0(v: &Value) -> Result<Vec<u8>, String> {
    match v {
        Value::Bytes(bs) => {
            let mut out = Vec::with_capacity(1 + bs.len());
            out.push(0x01);
            out.extend_from_slice(bs);
            Ok(out)
        }
        Value::Str(s) => {
            let mut out = Vec::with_capacity(1 + s.len());
            out.push(0x02);
            out.extend_from_slice(s.as_bytes());
            Ok(out)
        }
        Value::Int(n) => {
            let bi = BigInt::from(*n);
            let (sign, mag) = bi.to_bytes_be();
            let mut out = Vec::with_capacity(2 + mag.len());
            out.push(0x03);
            out.push(if sign == Sign::Minus { 1 } else { 0 });
            out.extend_from_slice(&mag);
            Ok(out)
        }
        Value::BigInt(bi) => {
            let (sign, mag) = bi.to_bytes_be();
            let mut out = Vec::with_capacity(2 + mag.len());
            out.push(0x03);
            out.push(if sign == Sign::Minus { 1 } else { 0 });
            out.extend_from_slice(&mag);
            Ok(out)
        }
        Value::Bool(b) => Ok(vec![0x04, if *b { 1 } else { 0 }]),
        other => {
            let bs = value_to_bytes_compact(other)?;
            let mut out = Vec::with_capacity(1 + bs.len());
            out.push(0x01);
            out.extend_from_slice(&bs);
            Ok(out)
        }
    }
}

pub(super) fn decode_typed_msg_l0(raw: &[u8]) -> Value {
    let Some((&tag, payload)) = raw.split_first() else {
        return Value::Unit;
    };
    match tag {
        0x01 => Value::Bytes(payload.to_vec()),
        0x02 => std::str::from_utf8(payload)
            .map(|s| Value::Str(s.to_string()))
            .unwrap_or(Value::Unit),
        0x03 => {
            let Some((&neg, mag)) = payload.split_first() else {
                return Value::Unit;
            };
            let sign = if neg == 1 { Sign::Minus } else { Sign::Plus };
            let bi = if mag.is_empty() {
                BigInt::zero()
            } else {
                BigInt::from_bytes_be(sign, mag)
            };
            bigint_to_value(bi)
        }
        0x04 => payload
            .first()
            .map(|&b| Value::Bool(b != 0))
            .unwrap_or(Value::Unit),
        _ => Value::Unit,
    }
}

pub(super) fn parse_recipient_ids_l0(v: &Value, n: usize) -> Result<Vec<Value>, String> {
    let items = match v {
        Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs,
        _ => {
            return Err("BroadcastEnc recipient_set must be a list or set of user IDs".to_string());
        }
    };
    let mut ids = BTreeSet::new();
    for item in items {
        let id = item.as_i128()?;
        let uid = usize::try_from(id)
            .map_err(|_| format!("recipient user_id {id} out of range 1..={n}"))?;
        if uid < 1 || uid > n {
            return Err(format!("recipient user_id {id} out of range 1..={n}"));
        }
        ids.insert(uid);
    }
    Ok(ids.into_iter().map(|i| Value::Int(i as i128)).collect())
}
