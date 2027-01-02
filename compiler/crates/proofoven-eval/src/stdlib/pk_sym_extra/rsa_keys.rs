use crate::stdlib::math::{mod_inv_big, mod_norm};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::RngCore;
use std::collections::BTreeMap;
use std::sync::OnceLock;

pub(super) const RSA_DEFAULT_BITS: usize = 2048;
const RSA_MIN_BITS: usize = 2048;
const RSA_INSECURE_MIN_BITS: usize = 512;
const RSA_MAX_BITS: usize = 4096;
const RSA_PUBLIC_E: u64 = 65537;
pub(super) const SHA256_LEN: usize = 32;

/// Odd primes up to 8191 (1027 primes) for fast trial-division sieving during prime generation.
fn small_odd_primes() -> &'static [u64] {
    static PRIMES: OnceLock<Vec<u64>> = OnceLock::new();
    PRIMES.get_or_init(|| {
        const LIMIT: usize = 8192;
        let mut is_comp = [false; LIMIT];
        let mut out = Vec::with_capacity(1030);
        for p in 3..LIMIT {
            if p % 2 == 0 || is_comp[p] {
                continue;
            }
            out.push(p as u64);
            let mut m = p * p;
            while m < LIMIT {
                is_comp[m] = true;
                m += p;
            }
        }
        out
    })
}

/// Fast allocation-free `big_endian_bytes mod m` for `m <= 65537` (processes 4 bytes per step).
#[inline]
fn rem_bytes_be_u64(bytes: &[u8], m: u64) -> u64 {
    let mut acc: u64 = 0;
    let mut chunks = bytes.chunks_exact(4);
    for c in chunks.by_ref() {
        let w = u32::from_be_bytes([c[0], c[1], c[2], c[3]]) as u64;
        acc = ((acc << 32) | w) % m;
    }
    for &b in chunks.remainder() {
        acc = ((acc << 8) | (b as u64)) % m;
    }
    acc
}

/// Strong Miller-Rabin primality test over `BigUint`: base-2 fast reject + 5 fixed bases + 2 random bases
/// (8 total rounds; Damgard-Landrock-Pomerance random-prime error < 2^-80 for >= 256-bit primes).
fn is_probable_prime_rsa<R: RngCore>(n: &BigUint, rng: &mut R) -> bool {
    let three = BigUint::from(3u32);
    if n <= &three {
        return n == &BigUint::from(2u32) || n == &three;
    }
    if n.is_even() {
        return false;
    }
    let one = BigUint::one();
    let n_minus_1: BigUint = n - &one;
    let s = n_minus_1.trailing_zeros().unwrap_or(0) as usize;
    let d: BigUint = &n_minus_1 >> s;

    let check_base = |a: &BigUint| -> bool {
        let mut x = a.modpow(&d, n);
        if x == one || x == n_minus_1 {
            return true;
        }
        for _ in 0..(s - 1) {
            x = (&x * &x) % n;
            if x == n_minus_1 {
                return true;
            }
        }
        false
    };

    // Fast base-2 reject eliminates almost all composites in a single modpow.
    if !check_base(&BigUint::from(2u32)) {
        return false;
    }

    const FIXED_BASES: [u32; 5] = [3, 5, 7, 11, 13];
    for b in FIXED_BASES {
        let ba = BigUint::from(b);
        if &ba >= n {
            break;
        }
        if !check_base(&ba) {
            return false;
        }
    }

    // 2 random witness bases in [2, n - 2]
    let n_minus_3: BigUint = n - BigUint::from(3u32);
    if n_minus_3 > one {
        let byte_len = ((n.bits() as usize) + 7) / 8;
        let mut buf = vec![0u8; byte_len];
        for _ in 0..2 {
            rng.fill_bytes(&mut buf);
            let r = BigUint::from_bytes_be(&buf) % &n_minus_3;
            let a = r + BigUint::from(2u32);
            if !check_base(&a) {
                return false;
            }
        }
    }
    true
}

/// Generate a random prime `p` of exact bit length `bits` with `gcd(p - 1, RSA_PUBLIC_E) == 1`.
/// Sets the top two bits (`>= 3 * 2^{bits-2}`) so that `p * q` always has exact bit length `p_bits + q_bits`.
fn generate_rsa_prime<R: RngCore>(rng: &mut R, bits: usize) -> BigInt {
    let primes = small_odd_primes();
    let byte_len = (bits + 7) / 8;
    let top_bit = (bits - 1) % 8;
    let first_byte_mask = 0xFFu8 >> (7 - top_bit);
    let mut buf = vec![0u8; byte_len];
    let mut rem = vec![0u64; primes.len()];

    loop {
        rng.fill_bytes(&mut buf);
        buf[0] &= first_byte_mask;
        // Set bit (bits - 1)
        buf[0] |= 1u8 << top_bit;
        // Set bit (bits - 2) so p * q >= 9/16 * 2^{p_bits + q_bits} > 2^{p_bits + q_bits - 1}
        if top_bit > 0 {
            buf[0] |= 1u8 << (top_bit - 1);
        } else if buf.len() > 1 {
            buf[1] |= 0x80u8;
        }
        let last = buf.len() - 1;
        buf[last] |= 1u8;

        for (i, &p) in primes.iter().enumerate() {
            rem[i] = rem_bytes_be_u64(&buf, p);
        }
        let rem_e = rem_bytes_be_u64(&buf, RSA_PUBLIC_E);
        let base = BigUint::from_bytes_be(&buf);

        for step in 0u64..4096 {
            let delta = step * 2;
            // Require (p - 1) % e != 0  <=>  p % e != 1
            if (rem_e + delta) % RSA_PUBLIC_E == 1 {
                continue;
            }
            let mut divisible = false;
            for (i, &p) in primes.iter().enumerate() {
                if (rem[i] + delta) % p == 0 {
                    divisible = true;
                    break;
                }
            }
            if divisible {
                continue;
            }
            let cand = &base + delta;
            if cand.bits() as usize != bits {
                break;
            }
            if is_probable_prime_rsa(&cand, rng) {
                return BigInt::from(cand);
            }
        }
    }
}

pub fn rsa_keygen<R: RngCore>(bits: usize, rng: &mut R) -> Result<Value, String> {
    rsa_keygen_checked(bits, false, rng)
}

pub fn rsa_keygen_checked<R: RngCore>(
    bits: usize,
    allow_insecure_bits: bool,
    rng: &mut R,
) -> Result<Value, String> {
    if bits > RSA_MAX_BITS {
        return Err(format!(
            "RSA modulus size must be at most {RSA_MAX_BITS} bits (got {bits})"
        ));
    }
    if bits < RSA_MIN_BITS {
        if !allow_insecure_bits {
            return Err(format!(
                "RSA modulus size must be at least {RSA_MIN_BITS} bits (got {bits}); pass allow_insecure_bits=true only for toy/educational demos"
            ));
        }
        if bits < RSA_INSECURE_MIN_BITS {
            return Err(format!(
                "RSA modulus size must be at least {RSA_INSECURE_MIN_BITS} bits even with allow_insecure_bits=true (got {bits})"
            ));
        }
    }
    let e = BigInt::from(RSA_PUBLIC_E);
    let p_bits = bits / 2;
    let q_bits = bits - p_bits;

    loop {
        let p = generate_rsa_prime(rng, p_bits);
        let q = generate_rsa_prime(rng, q_bits);
        if p == q {
            continue;
        }
        let n = &p * &q;
        if n.bits() as usize != bits {
            continue;
        }
        let phi = (&p - BigInt::one()) * (&q - BigInt::one());
        if !e.gcd(&phi).is_one() {
            continue;
        }
        let Ok(d) = mod_inv_big(&e, &phi) else {
            continue;
        };

        let mut pk = BTreeMap::new();
        pk.insert("n".to_string(), bigint_to_value(n.clone()));
        pk.insert("e".to_string(), bigint_to_value(e.clone()));
        pk.insert("bits".to_string(), Value::Int(bits as i128));

        let mut sk = BTreeMap::new();
        sk.insert("n".to_string(), bigint_to_value(n));
        sk.insert("e".to_string(), bigint_to_value(e));
        sk.insert("d".to_string(), bigint_to_value(d));
        sk.insert("p".to_string(), bigint_to_value(p));
        sk.insert("q".to_string(), bigint_to_value(q));
        sk.insert("bits".to_string(), Value::Int(bits as i128));

        return Ok(Value::Tuple(vec![Value::Map(pk), Value::Map(sk)]));
    }
}

pub(super) struct RsaPublicKey {
    pub(super) n: BigInt,
    pub(super) e: BigInt,
    pub(super) bits: usize,
}

pub(super) struct RsaSecretKey {
    pub(super) n: BigInt,
    pub(super) d: BigInt,
    pub(super) bits: usize,
    pub(super) crt: Option<(BigInt, BigInt, BigInt, BigInt, BigInt)>, // (p, q, dp, dq, qinv)
}

impl RsaSecretKey {
    pub(super) fn modpow_d(&self, c: &BigInt) -> BigInt {
        if let Some((p, q, dp, dq, qinv)) = &self.crt {
            let m1 = (c % p).modpow(dp, p);
            let m2 = (c % q).modpow(dq, q);
            let diff = mod_norm(&(&m1 - &m2), p);
            let h = mod_norm(&(qinv * &diff), p);
            &m2 + &h * q
        } else {
            c.modpow(&self.d, &self.n)
        }
    }
}

pub(super) fn extract_rsa_pk(val: &Value, fn_name: &str) -> Result<RsaPublicKey, String> {
    let Value::Map(m) = val else {
        return Err(format!("{fn_name} expects pk Map {{ n, e, bits? }}"));
    };
    let n = value_to_bigint(
        m.get("n")
            .ok_or_else(|| format!("{fn_name}: pk missing field 'n'"))?,
    )?;
    let e = value_to_bigint(
        m.get("e")
            .ok_or_else(|| format!("{fn_name}: pk missing field 'e'"))?,
    )?;
    if n <= BigInt::one() || n.is_even() || e < BigInt::from(3u32) || e.is_even() || e >= n {
        return Err(format!("{fn_name}: invalid RSA public key (n, e)"));
    }
    let n_bits = n.bits() as usize;
    let bits = match m.get("bits") {
        Some(v) => {
            let b = v.as_i128()?;
            if b <= 0 {
                return Err(format!("{fn_name}: invalid pk.bits"));
            }
            (b as usize).max(n_bits)
        }
        None => n_bits,
    };
    Ok(RsaPublicKey { n, e, bits })
}

pub(super) fn extract_rsa_sk(val: &Value, fn_name: &str) -> Result<RsaSecretKey, String> {
    let Value::Map(m) = val else {
        return Err(format!("{fn_name} expects sk Map {{ n, d, ... }}"));
    };
    let n = value_to_bigint(
        m.get("n")
            .ok_or_else(|| format!("{fn_name}: sk missing field 'n'"))?,
    )?;
    let d = value_to_bigint(
        m.get("d")
            .ok_or_else(|| format!("{fn_name}: sk missing field 'd'"))?,
    )?;
    if n <= BigInt::one() || n.is_even() || d <= BigInt::zero() || d >= n {
        return Err(format!("{fn_name}: invalid RSA secret key (n, d)"));
    }
    let n_bits = n.bits() as usize;
    let bits = match m.get("bits") {
        Some(v) => {
            let b = v.as_i128()?;
            if b <= 0 {
                return Err(format!("{fn_name}: invalid sk.bits"));
            }
            (b as usize).max(n_bits)
        }
        None => n_bits,
    };

    let crt = match (m.get("p"), m.get("q")) {
        (Some(pv), Some(qv)) => {
            let p = value_to_bigint(pv)?;
            let q = value_to_bigint(qv)?;
            if p > BigInt::one() && q > BigInt::one() && (&p * &q) == n {
                let p1 = &p - BigInt::one();
                let q1 = &q - BigInt::one();
                let dp = mod_norm(&d, &p1);
                let dq = mod_norm(&d, &q1);
                mod_inv_big(&q, &p).ok().map(|qinv| (p, q, dp, dq, qinv))
            } else {
                None
            }
        }
        _ => None,
    };

    Ok(RsaSecretKey { n, d, bits, crt })
}
