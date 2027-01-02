use crate::stdlib::math::{is_prime_big, mod_norm, mod_pow_big};
use crate::stdlib::bigint_to_value;
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, ToPrimitive};
use rand::RngCore;

use super::utils::{aead_open, aead_seal, decode_typed_msg, encode_typed_msg, sha256_chunks};

// ===========================================================================
// 6. VDF (Wesolowski 2019) & TLP (RSW 1996 Time-Lock Puzzle)
// ===========================================================================

const MAX_SEQUENTIAL_SQUARINGS: u64 = 5_000_000;

/// Zero-allocation stack Montgomery arithmetic for odd moduli `3 <= n < 2^128` (`VDF` & `TLP`).
#[derive(Clone, Copy)]
pub(super) struct Mont128 {
    n: u128,
    n0: u64,
    n1: u64,
    n_prime: u64, // -n0^{-1} mod 2^64
    r2: [u64; 2], // 2^256 mod n
}

impl Mont128 {
    pub(super) fn from_bigint(n_big: &BigInt) -> Option<Self> {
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
        // r2 = 2^256 mod n computed via 128 overflow-free doublings of (2^128 mod n).
        let mut r2 = 0u128.wrapping_sub(n) % n;
        for _ in 0..128 {
            if r2 >= n - r2 {
                r2 = r2 - (n - r2);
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
    pub(super) fn mul(&self, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
        // CIOS 2-limb Montgomery multiplication: (a * b) * 2^-128 mod n.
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
    pub(super) fn sqr(&self, a: [u64; 2]) -> [u64; 2] {
        self.mul(a, a)
    }

    #[inline]
    pub(super) fn to_mont(&self, x: u128) -> [u64; 2] {
        let x = x % self.n;
        self.mul([x as u64, (x >> 64) as u64], self.r2)
    }

    #[inline]
    pub(super) fn from_mont(&self, a: [u64; 2]) -> u128 {
        let r = self.mul(a, [1, 0]);
        (r[0] as u128) | ((r[1] as u128) << 64)
    }
}

/// Deterministic 128-bit prime challenge `l = H_prime(g, y, T)` for Wesolowski VDF.
pub(super) fn vdf_challenge_prime(g: &BigInt, y: &BigInt, t: u64) -> BigInt {
    let (_, g_be) = g.to_bytes_be();
    let (_, y_be) = y.to_bytes_be();
    let digest = sha256_chunks(&[
        b"ProofOven::Wesolowski::H_prime::",
        &(g_be.len() as u32).to_be_bytes(),
        &g_be,
        &(y_be.len() as u32).to_be_bytes(),
        &y_be,
        &t.to_be_bytes(),
    ]);
    let mut seed = [0u8; 16];
    seed.copy_from_slice(&digest[..16]);
    seed[0] |= 0x80; // ensure 128-bit magnitude
    seed[15] |= 0x01; // ensure odd
    let mut cand = BigInt::from_bytes_be(Sign::Plus, &seed);
    let two = BigInt::from(2u32);
    while !is_prime_big(&cand) {
        cand += &two;
    }
    cand
}

/// Deterministic 128-bit prime challenge `l = H_prime(g, y, T, N)` for Wesolowski VDF.
pub(super) fn vdf_challenge_prime_with_mod(g: &BigInt, y: &BigInt, t: u64, n: &BigInt) -> BigInt {
    let (_, g_be) = g.to_bytes_be();
    let (_, y_be) = y.to_bytes_be();
    let (_, n_be) = n.to_bytes_be();
    let digest = sha256_chunks(&[
        b"ProofOven::Wesolowski::H_prime_N::",
        &(g_be.len() as u32).to_be_bytes(),
        &g_be,
        &(y_be.len() as u32).to_be_bytes(),
        &y_be,
        &t.to_be_bytes(),
        &(n_be.len() as u32).to_be_bytes(),
        &n_be,
    ]);
    let mut seed = [0u8; 16];
    seed.copy_from_slice(&digest[..16]);
    seed[0] |= 0x80; // ensure 128-bit magnitude
    seed[15] |= 0x01; // ensure odd
    let mut cand = BigInt::from_bytes_be(Sign::Plus, &seed);
    let two = BigInt::from(2u32);
    while !is_prime_big(&cand) {
        cand += &two;
    }
    cand
}

pub(super) fn vdf_eval(g_in: &BigInt, t: u64, n: &BigInt) -> Result<Value, String> {
    if *n < BigInt::from(15u32) || n.is_even() || is_prime_big(n) {
        return Err("VDF.eval requires odd composite modulus N >= 15".to_string());
    }
    if t == 0 || t > MAX_SEQUENTIAL_SQUARINGS {
        return Err(format!("VDF.eval requires 1 <= T <= {MAX_SEQUENTIAL_SQUARINGS}"));
    }
    let one = BigInt::one();
    if g_in <= &one || g_in >= n || !g_in.gcd(n).is_one() {
        return Err("VDF.eval requires 1 < g < N with gcd(g, N) == 1".to_string());
    }
    let g = mod_norm(g_in, n);

    if let Some(mont) = Mont128::from_bigint(n) {
        let g_u128 = g.to_u128().unwrap_or(0);
        let g_m = mont.to_mont(g_u128);
        let mut y_m = g_m;
        for _ in 0..t {
            y_m = mont.sqr(y_m);
        }
        let y = BigInt::from(mont.from_mont(y_m));
        let l = vdf_challenge_prime_with_mod(&g, &y, t, n);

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
                if r >= l {
                    r -= &l;
                    pi_m = mont.mul(pi_m, g_m);
                }
            }
        }
        let pi = BigInt::from(mont.from_mont(pi_m));
        return Ok(Value::Tuple(vec![bigint_to_value(y), bigint_to_value(pi)]));
    }

    // 1. Sequential squaring: y = g^(2^T) mod N
    let mut y = g.clone();
    for _ in 0..t {
        y = (&y * &y) % n;
    }

    // 2. Prime challenge l = H_prime(g, y, T, N)
    let l = vdf_challenge_prime_with_mod(&g, &y, t, n);

    // 3. Long-division proof pi = g^(floor(2^T / l)) mod N in O(T) mults, O(log N) memory
    let mut pi = BigInt::one();
    if let Some(l_u128) = l.to_u128() {
        let mut r = 1u128;
        for _ in 0..t {
            let hi = r >> 127;
            let r2 = r << 1;
            pi = (&pi * &pi) % n;
            if hi != 0 || r2 >= l_u128 {
                r = r2.wrapping_sub(l_u128);
                pi = (&pi * &g) % n;
            } else {
                r = r2;
            }
        }
    } else {
        let mut r = BigInt::one();
        for _ in 0..t {
            r <<= 1;
            pi = (&pi * &pi) % n;
            if r >= l {
                r -= &l;
                pi = (&pi * &g) % n;
            }
        }
    }

    Ok(Value::Tuple(vec![bigint_to_value(y), bigint_to_value(pi)]))
}

pub(super) fn vdf_verify(g_in: &BigInt, y_in: &BigInt, pi_in: &BigInt, t: u64, n: &BigInt) -> Result<Value, String> {
    if *n < BigInt::from(3u32) {
        return Err("VDF.verify requires modulus N >= 3".to_string());
    }
    let one = BigInt::one();
    if n.is_even() || is_prime_big(n) || t == 0 {
        return Ok(Value::Bool(false));
    }
    if g_in <= &one || g_in >= n || !g_in.gcd(n).is_one() {
        return Ok(Value::Bool(false));
    }
    if y_in <= &one || y_in >= n || !y_in.gcd(n).is_one() {
        return Ok(Value::Bool(false));
    }
    if pi_in < &one || pi_in >= n || !pi_in.gcd(n).is_one() {
        return Ok(Value::Bool(false));
    }
    let l = vdf_challenge_prime_with_mod(g_in, y_in, t, n);

    // Fast O(log T) verification: pi^l * g^(2^T mod l) == y (mod N)
    let r = mod_pow_big(&BigInt::from(2u32), &BigInt::from(t), &l)?;
    let pi_l = mod_pow_big(pi_in, &l, n)?;
    let g_r = mod_pow_big(g_in, &r, n)?;
    let lhs = (pi_l * g_r) % n;
    Ok(Value::Bool(lhs == *y_in))
}

pub(super) fn tlp_setup(p: &BigInt, q: &BigInt) -> Result<Value, String> {
    if *p < BigInt::from(3u32) || *q < BigInt::from(3u32) || p == q {
        return Err("TLP.setup(p, q) requires distinct odd primes p, q >= 3".to_string());
    }
    if !is_prime_big(p) || !is_prime_big(q) {
        return Err("TLP.setup(p, q) requires prime p and q".to_string());
    }
    let n = p * q;
    let phi_n = (p - BigInt::one()) * (q - BigInt::one());
    Ok(Value::Tuple(vec![bigint_to_value(n), bigint_to_value(phi_n)]))
}

fn tlp_derive_key(n: &BigInt, a: &BigInt, k_int: &BigInt, t: u64) -> ([u8; 32], [u8; 12]) {
    let (_, n_be) = n.to_bytes_be();
    let (_, a_be) = a.to_bytes_be();
    let (_, k_be) = k_int.to_bytes_be();
    let key = sha256_chunks(&[
        b"ProofOven::RSW::TLP::key::",
        &(n_be.len() as u32).to_be_bytes(),
        &n_be,
        &(a_be.len() as u32).to_be_bytes(),
        &a_be,
        &t.to_be_bytes(),
        &(k_be.len() as u32).to_be_bytes(),
        &k_be,
    ]);
    let nonce_h = sha256_chunks(&[b"ProofOven::RSW::TLP::nonce::", &key]);
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&nonce_h[..12]);
    (key, nonce)
}

pub(super) fn tlp_lock(
    msg: &Value,
    t: u64,
    n: &BigInt,
    phi_opt: Option<&BigInt>,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    if *n < BigInt::from(15u32) || n.is_even() || is_prime_big(n) {
        return Err("TLP.lock requires odd composite modulus N >= 15".to_string());
    }
    if phi_opt.is_none() && t > MAX_SEQUENTIAL_SQUARINGS {
        return Err(format!("TLP.lock T={t} exceeds limit {MAX_SEQUENTIAL_SQUARINGS}"));
    }
    // Sample random base a in [2, N - 2] with gcd(a, N) == 1
    let n_bytes = ((n.bits() + 7) / 8).max(4) as usize;
    let mut buf = vec![0u8; n_bytes];
    let n_minus_3 = n - BigInt::from(3u32);
    let a = loop {
        rng.fill_bytes(&mut buf);
        let cand = BigInt::from(2u32) + mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), &n_minus_3);
        if cand.gcd(n).is_one() {
            break cand;
        }
    };

    let k_int = if let Some(phi_n) = phi_opt {
        let e = mod_pow_big(&BigInt::from(2u32), &BigInt::from(t), phi_n)?;
        mod_pow_big(&a, &e, n)?
    } else if let Some(mont) = Mont128::from_bigint(n) {
        let mut cur = mont.to_mont(a.to_u128().unwrap_or(0));
        for _ in 0..t {
            cur = mont.sqr(cur);
        }
        BigInt::from(mont.from_mont(cur))
    } else {
        let mut cur = a.clone();
        for _ in 0..t {
            cur = (&cur * &cur) % n;
        }
        cur
    };

    let (key, nonce) = tlp_derive_key(n, &a, &k_int, t);
    let encoded_msg = encode_typed_msg(msg)?;
    let (body, tag) = aead_seal(&key, &nonce, b"RSW-TLP-v1", &t.to_be_bytes(), &encoded_msg);
    let mut c_enc = Vec::with_capacity(32 + body.len());
    c_enc.extend_from_slice(&tag);
    c_enc.extend_from_slice(&body);

    Ok(Value::Tuple(vec![bigint_to_value(a), Value::Bytes(c_enc)]))
}

fn tlp_open_with_k(a: &BigInt, c_enc: &[u8], t: u64, n: &BigInt, k_int: &BigInt) -> Value {
    if c_enc.len() < 32 {
        return Value::Unit;
    }
    let (tag, body) = c_enc.split_at(32);
    let (key, nonce) = tlp_derive_key(n, a, k_int, t);
    let Some(pt) = aead_open(&key, &nonce, b"RSW-TLP-v1", &t.to_be_bytes(), body, tag) else {
        return Value::Unit;
    };
    decode_typed_msg(&pt).unwrap_or(Value::Unit)
}

pub(super) fn tlp_unlock(a_in: &BigInt, c_enc: &[u8], t: u64, n: &BigInt) -> Result<Value, String> {
    if *n < BigInt::from(15u32) || n.is_even() || is_prime_big(n) {
        return Err("TLP.unlock requires odd composite modulus N >= 15".to_string());
    }
    if t > MAX_SEQUENTIAL_SQUARINGS {
        return Err(format!("TLP.unlock T={t} exceeds limit {MAX_SEQUENTIAL_SQUARINGS}"));
    }
    if a_in <= &BigInt::one() || a_in >= n || !a_in.gcd(n).is_one() {
        return Ok(Value::Unit);
    }
    let a = a_in.clone();
    let k_int = if let Some(mont) = Mont128::from_bigint(n) {
        let mut cur = mont.to_mont(a.to_u128().unwrap_or(0));
        for _ in 0..t {
            cur = mont.sqr(cur);
        }
        BigInt::from(mont.from_mont(cur))
    } else {
        let mut k_int = a.clone();
        for _ in 0..t {
            k_int = (&k_int * &k_int) % n;
        }
        k_int
    };
    Ok(tlp_open_with_k(&a, c_enc, t, n, &k_int))
}

pub(super) fn tlp_trapdoor_unlock(
    a_in: &BigInt,
    c_enc: &[u8],
    t: u64,
    n: &BigInt,
    phi_n: &BigInt,
) -> Result<Value, String> {
    if *n < BigInt::from(15u32) || n.is_even() || is_prime_big(n) || *phi_n < BigInt::from(2u32) {
        return Err("TLP.trapdoor_unlock requires valid odd composite N and phi_N".to_string());
    }
    if a_in <= &BigInt::one() || a_in >= n || !a_in.gcd(n).is_one() {
        return Ok(Value::Unit);
    }
    if !mod_pow_big(a_in, phi_n, n)?.is_one()
        || !mod_pow_big(&BigInt::from(2u32), phi_n, n)?.is_one()
    {
        return Ok(Value::Unit);
    }
    let a = a_in.clone();
    let e = mod_pow_big(&BigInt::from(2u32), &BigInt::from(t), phi_n)?;
    let k_int = mod_pow_big(&a, &e, n)?;
    Ok(tlp_open_with_k(&a, c_enc, t, n, &k_int))
}

