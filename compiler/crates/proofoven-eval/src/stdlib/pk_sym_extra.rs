#![forbid(unsafe_code)]

//! Concrete, pure-Rust, `wasm32`-compatible implementations of:
//! 1. `RSA_OAEP` (`std.pk.RSA_OAEP`) — RFC 8017 §7.1 RSAES-OAEP with SHA-256 & MGF1-SHA256.
//! 2. `RSA_PSS` (`std.pk.RSA_PSS`) — RFC 8017 §8.1 / §9.1 RSASSA-PSS with SHA-256 & MGF1-SHA256.
//! 3. `SPECK` (`std.crypto.SPECK`) — Beaulieu et al. (NSA 2013) ARX block cipher
//!    (SPECK-32/64, SPECK-64/128, SPECK-128/128).
//! 4. `Ascon` (`std.crypto.Ascon`) — NIST SP 800-232 Ascon-AEAD128 & Ascon-Hash256.

use crate::eval::EvalSession;
use crate::stdlib::math::{mod_inv_big, mod_norm};
use crate::stdlib::{
    bigint_to_be_bytes_fixed, bigint_to_value, make_builtin_fn, make_namespace, value_to_bigint,
};
use crate::value::Value;
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Zero};
use rand::RngCore;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::sync::OnceLock;

// ===========================================================================
// Namespace Constructors (`std.pk.*`, `std.crypto.*`, and top-level globals)
// ===========================================================================

pub fn rsa_oaep_namespace() -> Value {
    make_namespace(
        "RSA_OAEP",
        vec![
            ("keygen", make_builtin_fn("RSA_OAEP.keygen")),
            ("encrypt", make_builtin_fn("RSA_OAEP.encrypt")),
            ("decrypt", make_builtin_fn("RSA_OAEP.decrypt")),
        ],
    )
}

pub fn rsa_pss_namespace() -> Value {
    make_namespace(
        "RSA_PSS",
        vec![
            ("keygen", make_builtin_fn("RSA_PSS.keygen")),
            ("sign", make_builtin_fn("RSA_PSS.sign")),
            ("verify", make_builtin_fn("RSA_PSS.verify")),
        ],
    )
}

pub fn speck_namespace() -> Value {
    make_namespace(
        "SPECK",
        vec![
            ("encrypt", make_builtin_fn("SPECK.encrypt")),
            ("decrypt", make_builtin_fn("SPECK.decrypt")),
            ("encrypt_32_64", make_builtin_fn("SPECK.encrypt_32_64")),
            ("decrypt_32_64", make_builtin_fn("SPECK.decrypt_32_64")),
            ("encrypt_64_128", make_builtin_fn("SPECK.encrypt_64_128")),
            ("decrypt_64_128", make_builtin_fn("SPECK.decrypt_64_128")),
            ("encrypt_128_128", make_builtin_fn("SPECK.encrypt_128_128")),
            ("decrypt_128_128", make_builtin_fn("SPECK.decrypt_128_128")),
            ("encrypt_round", make_builtin_fn("SPECK.encrypt_round")),
        ],
    )
}

pub fn ascon_namespace() -> Value {
    make_namespace(
        "Ascon",
        vec![
            ("encrypt", make_builtin_fn("Ascon.encrypt")),
            ("decrypt", make_builtin_fn("Ascon.decrypt")),
            ("seal", make_builtin_fn("Ascon.seal")),
            ("open", make_builtin_fn("Ascon.open")),
            ("hash", make_builtin_fn("Ascon.hash")),
        ],
    )
}

// ===========================================================================
// Constant-Time Helpers
// ===========================================================================

#[inline]
fn ct_eq_u8(a: u8, b: u8) -> u8 {
    let x = (a ^ b) as u16;
    (((x.wrapping_sub(1)) >> 8) & 1) as u8
}

#[inline]
fn ct_eq_slice(a: &[u8], b: &[u8]) -> u8 {
    if a.len() != b.len() {
        return 0;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    ct_eq_u8(diff, 0)
}

fn find_named<'a>(named_args: &'a [(String, Value)], key: &str) -> Option<&'a Value> {
    named_args.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

// ===========================================================================
// 1 & 2. RSA Keygen, MGF1-SHA256, RSA-OAEP (RFC 8017 §7.1), RSA-PSS (§8.1/§9.1)
// ===========================================================================

const RSA_DEFAULT_BITS: usize = 2048;
const RSA_MIN_BITS: usize = 2048;
const RSA_INSECURE_MIN_BITS: usize = 512;
const RSA_MAX_BITS: usize = 4096;
const RSA_PUBLIC_E: u64 = 65537;
const SHA256_LEN: usize = 32;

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

struct RsaPublicKey {
    n: BigInt,
    e: BigInt,
    bits: usize,
}

struct RsaSecretKey {
    n: BigInt,
    d: BigInt,
    bits: usize,
    crt: Option<(BigInt, BigInt, BigInt, BigInt, BigInt)>, // (p, q, dp, dq, qinv)
}

impl RsaSecretKey {
    fn modpow_d(&self, c: &BigInt) -> BigInt {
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

fn extract_rsa_pk(val: &Value, fn_name: &str) -> Result<RsaPublicKey, String> {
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
    if n <= BigInt::one() || e <= BigInt::one() || e >= n {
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

fn extract_rsa_sk(val: &Value, fn_name: &str) -> Result<RsaSecretKey, String> {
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
    if n <= BigInt::one() || d <= BigInt::zero() {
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

/// RFC 8017 Appendix B.2.1 MGF1 with SHA-256.
pub fn mgf1_sha256(seed: &[u8], mask_len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(mask_len + SHA256_LEN);
    let mut counter: u32 = 0;
    while out.len() < mask_len {
        let mut h = Sha256::new();
        h.update(seed);
        h.update(counter.to_be_bytes());
        out.extend_from_slice(&h.finalize());
        counter = counter.wrapping_add(1);
    }
    out.truncate(mask_len);
    out
}

/// RFC 8017 §7.1.1 RSAES-OAEP-ENCRYPT (SHA-256 + MGF1-SHA256) with explicit 32-byte seed.
pub fn rsa_oaep_encrypt_with_seed(
    n: &BigInt,
    e: &BigInt,
    k: usize,
    msg: &[u8],
    label: &[u8],
    seed: &[u8; SHA256_LEN],
) -> Result<Vec<u8>, String> {
    if k < 2 * SHA256_LEN + 2 {
        return Err(format!(
            "RSA_OAEP.encrypt: modulus too small ({k} bytes; need at least {} bytes)",
            2 * SHA256_LEN + 2
        ));
    }
    let max_msg_len = k - 2 * SHA256_LEN - 2;
    if msg.len() > max_msg_len {
        return Err(format!(
            "RSA_OAEP.encrypt: message too long ({} bytes > max {max_msg_len} bytes)",
            msg.len()
        ));
    }

    let l_hash: [u8; SHA256_LEN] = Sha256::digest(label).into();
    let db_len = k - SHA256_LEN - 1;
    let ps_len = db_len - SHA256_LEN - 1 - msg.len();

    let mut db = Vec::with_capacity(db_len);
    db.extend_from_slice(&l_hash);
    db.resize(SHA256_LEN + ps_len, 0u8);
    db.push(0x01);
    db.extend_from_slice(msg);

    let db_mask = mgf1_sha256(seed, db_len);
    let mut masked_db = vec![0u8; db_len];
    for i in 0..db_len {
        masked_db[i] = db[i] ^ db_mask[i];
    }

    let seed_mask = mgf1_sha256(&masked_db, SHA256_LEN);
    let mut masked_seed = [0u8; SHA256_LEN];
    for i in 0..SHA256_LEN {
        masked_seed[i] = seed[i] ^ seed_mask[i];
    }

    let mut em = Vec::with_capacity(k);
    em.push(0x00);
    em.extend_from_slice(&masked_seed);
    em.extend_from_slice(&masked_db);

    let m = BigInt::from_bytes_be(Sign::Plus, &em);
    if &m >= n {
        return Err("RSA_OAEP.encrypt: encoded message representative out of range".to_string());
    }
    let c = m.modpow(e, n);
    Ok(bigint_to_be_bytes_fixed(&c, k))
}

/// RFC 8017 §7.1.2 RSAES-OAEP-DECRYPT (SHA-256 + MGF1-SHA256).
/// Constant-style validation: returns `None` on ANY padding, label, or length error without leaking cause.
fn rsa_oaep_decrypt_core(
    sk: &RsaSecretKey,
    ct: &[u8],
    label: &[u8],
) -> Option<Vec<u8>> {
    let k = (sk.bits + 7) / 8;
    if k < 2 * SHA256_LEN + 2 || ct.len() != k {
        return None;
    }
    let c = BigInt::from_bytes_be(Sign::Plus, ct);
    if c >= sk.n {
        return None;
    }
    let m = sk.modpow_d(&c);
    let em = bigint_to_be_bytes_fixed(&m, k);

    let l_hash: [u8; SHA256_LEN] = Sha256::digest(label).into();
    let y = em[0];
    let masked_seed = &em[1..1 + SHA256_LEN];
    let masked_db = &em[1 + SHA256_LEN..];
    let db_len = k - SHA256_LEN - 1;

    let seed_mask = mgf1_sha256(masked_db, SHA256_LEN);
    let mut seed = [0u8; SHA256_LEN];
    for i in 0..SHA256_LEN {
        seed[i] = masked_seed[i] ^ seed_mask[i];
    }

    let db_mask = mgf1_sha256(&seed, db_len);
    let mut db = vec![0u8; db_len];
    for i in 0..db_len {
        db[i] = masked_db[i] ^ db_mask[i];
    }

    // Constant-time validation across Y, lHash', PS, and 0x01 separator
    let mut valid = ct_eq_u8(y, 0x00);
    valid &= ct_eq_slice(&db[..SHA256_LEN], &l_hash);

    let mut found_one: u8 = 0;
    let mut bad_ps: u8 = 0;
    let mut sep_idx: usize = 0;
    for (i, &b) in db[SHA256_LEN..].iter().enumerate() {
        let is_zero = ct_eq_u8(b, 0x00);
        let is_one = ct_eq_u8(b, 0x01);
        let not_found = 1u8 ^ found_one;
        bad_ps |= not_found & (1u8 ^ is_zero) & (1u8 ^ is_one);
        let first_one = not_found & is_one;
        let mask = 0usize.wrapping_sub(first_one as usize);
        sep_idx = (sep_idx & !mask) | ((SHA256_LEN + i) & mask);
        found_one |= first_one;
    }
    valid &= found_one & (1u8 ^ bad_ps);

    if valid != 1 {
        return None;
    }
    Some(db[sep_idx + 1..].to_vec())
}

/// RFC 8017 §8.1.1 / §9.1.1 RSASSA-PSS-SIGN (SHA-256 + MGF1-SHA256) with explicit salt.
fn rsa_pss_sign_with_salt(
    sk: &RsaSecretKey,
    msg: &[u8],
    salt: &[u8],
) -> Result<Vec<u8>, String> {
    let mod_bits = sk.n.bits() as usize;
    let em_bits = mod_bits.saturating_sub(1);
    let em_len = (em_bits + 7) / 8;
    let k = (sk.bits + 7) / 8;
    let s_len = salt.len();

    if em_len < SHA256_LEN + s_len + 2 {
        return Err(format!(
            "RSA_PSS.sign: modulus too small for salt_len={s_len} (em_len={em_len})"
        ));
    }

    let m_hash: [u8; SHA256_LEN] = Sha256::digest(msg).into();
    let mut m_prime = Vec::with_capacity(8 + SHA256_LEN + s_len);
    m_prime.extend_from_slice(&[0u8; 8]);
    m_prime.extend_from_slice(&m_hash);
    m_prime.extend_from_slice(salt);
    let h: [u8; SHA256_LEN] = Sha256::digest(&m_prime).into();

    let db_len = em_len - SHA256_LEN - 1;
    let ps_len = db_len - s_len - 1;
    let mut db = Vec::with_capacity(db_len);
    db.resize(ps_len, 0u8);
    db.push(0x01);
    db.extend_from_slice(salt);

    let db_mask = mgf1_sha256(&h, db_len);
    let mut masked_db = vec![0u8; db_len];
    for i in 0..db_len {
        masked_db[i] = db[i] ^ db_mask[i];
    }

    let top_zero_bits = 8 * em_len - em_bits;
    if top_zero_bits > 0 {
        masked_db[0] &= 0xFFu8 >> top_zero_bits;
    }

    let mut em = Vec::with_capacity(em_len);
    em.extend_from_slice(&masked_db);
    em.extend_from_slice(&h);
    em.push(0xBC);

    let m = BigInt::from_bytes_be(Sign::Plus, &em);
    if m >= sk.n {
        return Err("RSA_PSS.sign: encoded message representative out of range".to_string());
    }
    let s = sk.modpow_d(&m);
    Ok(bigint_to_be_bytes_fixed(&s, k))
}

/// RFC 8017 §8.1.2 / §9.1.2 RSASSA-PSS-VERIFY (SHA-256 + MGF1-SHA256).
fn rsa_pss_verify_core(
    pk: &RsaPublicKey,
    msg: &[u8],
    sig: &[u8],
    salt_len: usize,
) -> bool {
    let mod_bits = pk.n.bits() as usize;
    let em_bits = mod_bits.saturating_sub(1);
    let em_len = (em_bits + 7) / 8;
    let k = (pk.bits + 7) / 8;

    if sig.len() != k || em_len < SHA256_LEN + salt_len + 2 {
        return false;
    }
    let s = BigInt::from_bytes_be(Sign::Plus, sig);
    if s >= pk.n {
        return false;
    }
    let m = s.modpow(&pk.e, &pk.n);
    if (m.bits() as usize) > em_len * 8 {
        return false;
    }
    let em = bigint_to_be_bytes_fixed(&m, em_len);

    let db_len = em_len - SHA256_LEN - 1;
    let masked_db = &em[..db_len];
    let h = &em[db_len..db_len + SHA256_LEN];
    let trailer = em[em_len - 1];

    let mut valid = ct_eq_u8(trailer, 0xBC);

    let top_zero_bits = 8 * em_len - em_bits;
    if top_zero_bits > 0 {
        let top_mask = 0xFFu8 << (8 - top_zero_bits);
        valid &= ct_eq_u8(masked_db[0] & top_mask, 0x00);
    }

    let db_mask = mgf1_sha256(h, db_len);
    let mut db = vec![0u8; db_len];
    for i in 0..db_len {
        db[i] = masked_db[i] ^ db_mask[i];
    }
    if top_zero_bits > 0 {
        db[0] &= 0xFFu8 >> top_zero_bits;
    }

    let ps_len = db_len - salt_len - 1;
    let mut ps_or = 0u8;
    for &b in &db[..ps_len] {
        ps_or |= b;
    }
    valid &= ct_eq_u8(ps_or, 0x00);
    valid &= ct_eq_u8(db[ps_len], 0x01);

    let salt = &db[ps_len + 1..];
    let m_hash: [u8; SHA256_LEN] = Sha256::digest(msg).into();
    let mut m_prime = Vec::with_capacity(8 + SHA256_LEN + salt_len);
    m_prime.extend_from_slice(&[0u8; 8]);
    m_prime.extend_from_slice(&m_hash);
    m_prime.extend_from_slice(salt);
    let h_prime: [u8; SHA256_LEN] = Sha256::digest(&m_prime).into();

    valid &= ct_eq_slice(h, &h_prime);
    valid == 1
}

// ===========================================================================
// 3. SPECK ARX Block Cipher (Beaulieu et al., NSA 2013, ePrint 2013/404)
// ===========================================================================
// Byte ordering follows the official NSA / Linux / ISO little-endian word convention:
// - Block bytes = y_le || x_le   (so paper's `(x, y)` has `y` in low bytes, `x` in high bytes)
// - Key bytes   = k0_le || l0_le || ... || l_{m-2}_le
//   (so paper's `(l_{m-2}, ..., l_0, k_0)` has `k_0` in low bytes).

#[inline]
fn speck16_round(x: u16, y: u16, k: u16) -> (u16, u16) {
    let x1 = x.rotate_right(7).wrapping_add(y) ^ k;
    let y1 = y.rotate_left(2) ^ x1;
    (x1, y1)
}

#[inline]
fn speck16_inv_round(x: u16, y: u16, k: u16) -> (u16, u16) {
    let y0 = (y ^ x).rotate_right(2);
    let x0 = (x ^ k).wrapping_sub(y0).rotate_left(7);
    (x0, y0)
}

fn speck_32_64_expand(key: &[u8; 8]) -> [u16; 22] {
    let mut k = u16::from_le_bytes([key[0], key[1]]);
    let mut l = [
        u16::from_le_bytes([key[2], key[3]]),
        u16::from_le_bytes([key[4], key[5]]),
        u16::from_le_bytes([key[6], key[7]]),
    ];
    let mut rk = [0u16; 22];
    rk[0] = k;
    for i in 0..21usize {
        let (l_next, k_next) = speck16_round(l[i % 3], k, i as u16);
        l[i % 3] = l_next;
        k = k_next;
        rk[i + 1] = k;
    }
    rk
}

pub fn speck_32_64_encrypt(key: &[u8; 8], pt: &[u8; 4]) -> [u8; 4] {
    let rk = speck_32_64_expand(key);
    let mut y = u16::from_le_bytes([pt[0], pt[1]]);
    let mut x = u16::from_le_bytes([pt[2], pt[3]]);
    for &k in &rk {
        let (nx, ny) = speck16_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 4];
    out[0..2].copy_from_slice(&y.to_le_bytes());
    out[2..4].copy_from_slice(&x.to_le_bytes());
    out
}

pub fn speck_32_64_decrypt(key: &[u8; 8], ct: &[u8; 4]) -> [u8; 4] {
    let rk = speck_32_64_expand(key);
    let mut y = u16::from_le_bytes([ct[0], ct[1]]);
    let mut x = u16::from_le_bytes([ct[2], ct[3]]);
    for &k in rk.iter().rev() {
        let (nx, ny) = speck16_inv_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 4];
    out[0..2].copy_from_slice(&y.to_le_bytes());
    out[2..4].copy_from_slice(&x.to_le_bytes());
    out
}

#[inline]
pub fn speck32_round(x: u32, y: u32, k: u32) -> (u32, u32) {
    let x1 = x.rotate_right(8).wrapping_add(y) ^ k;
    let y1 = y.rotate_left(3) ^ x1;
    (x1, y1)
}

#[inline]
fn speck32_inv_round(x: u32, y: u32, k: u32) -> (u32, u32) {
    let y0 = (y ^ x).rotate_right(3);
    let x0 = (x ^ k).wrapping_sub(y0).rotate_left(8);
    (x0, y0)
}

fn speck_64_128_expand(key: &[u8; 16]) -> [u32; 27] {
    let mut k = u32::from_le_bytes([key[0], key[1], key[2], key[3]]);
    let mut l = [
        u32::from_le_bytes([key[4], key[5], key[6], key[7]]),
        u32::from_le_bytes([key[8], key[9], key[10], key[11]]),
        u32::from_le_bytes([key[12], key[13], key[14], key[15]]),
    ];
    let mut rk = [0u32; 27];
    rk[0] = k;
    for i in 0..26usize {
        let (l_next, k_next) = speck32_round(l[i % 3], k, i as u32);
        l[i % 3] = l_next;
        k = k_next;
        rk[i + 1] = k;
    }
    rk
}

pub fn speck_64_128_encrypt(key: &[u8; 16], pt: &[u8; 8]) -> [u8; 8] {
    let rk = speck_64_128_expand(key);
    let mut y = u32::from_le_bytes([pt[0], pt[1], pt[2], pt[3]]);
    let mut x = u32::from_le_bytes([pt[4], pt[5], pt[6], pt[7]]);
    for &k in &rk {
        let (nx, ny) = speck32_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 8];
    out[0..4].copy_from_slice(&y.to_le_bytes());
    out[4..8].copy_from_slice(&x.to_le_bytes());
    out
}

pub fn speck_64_128_decrypt(key: &[u8; 16], ct: &[u8; 8]) -> [u8; 8] {
    let rk = speck_64_128_expand(key);
    let mut y = u32::from_le_bytes([ct[0], ct[1], ct[2], ct[3]]);
    let mut x = u32::from_le_bytes([ct[4], ct[5], ct[6], ct[7]]);
    for &k in rk.iter().rev() {
        let (nx, ny) = speck32_inv_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 8];
    out[0..4].copy_from_slice(&y.to_le_bytes());
    out[4..8].copy_from_slice(&x.to_le_bytes());
    out
}

#[inline]
fn speck64_round(x: u64, y: u64, k: u64) -> (u64, u64) {
    let x1 = x.rotate_right(8).wrapping_add(y) ^ k;
    let y1 = y.rotate_left(3) ^ x1;
    (x1, y1)
}

#[inline]
fn speck64_inv_round(x: u64, y: u64, k: u64) -> (u64, u64) {
    let y0 = (y ^ x).rotate_right(3);
    let x0 = (x ^ k).wrapping_sub(y0).rotate_left(8);
    (x0, y0)
}

fn speck_128_128_expand(key: &[u8; 16]) -> [u64; 32] {
    let mut k = u64::from_le_bytes([
        key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7],
    ]);
    let mut l = u64::from_le_bytes([
        key[8], key[9], key[10], key[11], key[12], key[13], key[14], key[15],
    ]);
    let mut rk = [0u64; 32];
    rk[0] = k;
    for i in 0..31usize {
        let (l_next, k_next) = speck64_round(l, k, i as u64);
        l = l_next;
        k = k_next;
        rk[i + 1] = k;
    }
    rk
}

pub fn speck_128_128_encrypt(key: &[u8; 16], pt: &[u8; 16]) -> [u8; 16] {
    let rk = speck_128_128_expand(key);
    let mut y = u64::from_le_bytes([
        pt[0], pt[1], pt[2], pt[3], pt[4], pt[5], pt[6], pt[7],
    ]);
    let mut x = u64::from_le_bytes([
        pt[8], pt[9], pt[10], pt[11], pt[12], pt[13], pt[14], pt[15],
    ]);
    for &k in &rk {
        let (nx, ny) = speck64_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 16];
    out[0..8].copy_from_slice(&y.to_le_bytes());
    out[8..16].copy_from_slice(&x.to_le_bytes());
    out
}

pub fn speck_128_128_decrypt(key: &[u8; 16], ct: &[u8; 16]) -> [u8; 16] {
    let rk = speck_128_128_expand(key);
    let mut y = u64::from_le_bytes([
        ct[0], ct[1], ct[2], ct[3], ct[4], ct[5], ct[6], ct[7],
    ]);
    let mut x = u64::from_le_bytes([
        ct[8], ct[9], ct[10], ct[11], ct[12], ct[13], ct[14], ct[15],
    ]);
    for &k in rk.iter().rev() {
        let (nx, ny) = speck64_inv_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 16];
    out[0..8].copy_from_slice(&y.to_le_bytes());
    out[8..16].copy_from_slice(&x.to_le_bytes());
    out
}

// ===========================================================================
// 4. Ascon (NIST SP 800-232: Ascon-AEAD128 & Ascon-Hash256)
// ===========================================================================

const ASCON_AEAD128_IV: u64 = 0x0000_1000_808c_0001;
const ASCON_HASH256_IV: u64 = 0x0000_0801_00cc_0002;
const ASCON_RC: [u64; 12] = [
    0xf0, 0xe1, 0xd2, 0xc3, 0xb4, 0xa5, 0x96, 0x87, 0x78, 0x69, 0x5a, 0x4b,
];

#[inline]
fn ascon_permute(s: &mut [u64; 5], rounds: usize) {
    let start = 12 - rounds;
    for &rc in &ASCON_RC[start..12] {
        // 1. Constant addition p_C
        s[2] ^= rc;

        // 2. Substitution layer p_S (5-bit S-box, bit-sliced)
        s[0] ^= s[4];
        s[4] ^= s[3];
        s[2] ^= s[1];
        let t0 = !s[0] & s[1];
        let t1 = !s[1] & s[2];
        let t2 = !s[2] & s[3];
        let t3 = !s[3] & s[4];
        let t4 = !s[4] & s[0];
        s[0] ^= t1;
        s[1] ^= t2;
        s[2] ^= t3;
        s[3] ^= t4;
        s[4] ^= t0;
        s[1] ^= s[0];
        s[0] ^= s[4];
        s[3] ^= s[2];
        s[2] = !s[2];

        // 3. Linear diffusion layer p_L
        s[0] ^= s[0].rotate_right(19) ^ s[0].rotate_right(28);
        s[1] ^= s[1].rotate_right(61) ^ s[1].rotate_right(39);
        s[2] ^= s[2].rotate_right(1) ^ s[2].rotate_right(6);
        s[3] ^= s[3].rotate_right(10) ^ s[3].rotate_right(17);
        s[4] ^= s[4].rotate_right(7) ^ s[4].rotate_right(41);
    }
}

#[inline]
fn load_le_u64(bytes: &[u8]) -> u64 {
    let mut buf = [0u8; 8];
    buf[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(buf)
}

#[inline]
fn low_bytes_mask(n: usize) -> u64 {
    if n >= 8 {
        u64::MAX
    } else if n == 0 {
        0
    } else {
        (1u64 << (8 * n)) - 1
    }
}

fn ascon_aead128_init(key: &[u8; 16], nonce: &[u8; 16], aad: &[u8]) -> ([u64; 5], u64, u64) {
    let k0 = u64::from_le_bytes(key[0..8].try_into().unwrap());
    let k1 = u64::from_le_bytes(key[8..16].try_into().unwrap());
    let n0 = u64::from_le_bytes(nonce[0..8].try_into().unwrap());
    let n1 = u64::from_le_bytes(nonce[8..16].try_into().unwrap());

    let mut s = [ASCON_AEAD128_IV, k0, k1, n0, n1];
    ascon_permute(&mut s, 12);
    s[3] ^= k0;
    s[4] ^= k1;

    // Associated Data (only if non-empty)
    if !aad.is_empty() {
        let mut chunks = aad.chunks_exact(16);
        for blk in chunks.by_ref() {
            s[0] ^= load_le_u64(&blk[0..8]);
            s[1] ^= load_le_u64(&blk[8..16]);
            ascon_permute(&mut s, 8);
        }
        let rem = chunks.remainder();
        if rem.len() < 8 {
            s[0] ^= load_le_u64(rem) ^ (1u64 << (8 * rem.len()));
        } else {
            s[0] ^= load_le_u64(&rem[0..8]);
            let r2 = &rem[8..];
            s[1] ^= load_le_u64(r2) ^ (1u64 << (8 * r2.len()));
        }
        ascon_permute(&mut s, 8);
    }

    // Domain separation (always executed, SP 800-232 §4.1.2)
    s[4] ^= 1u64 << 63;

    (s, k0, k1)
}

/// NIST SP 800-232 Ascon-AEAD128 authenticated encryption.
pub fn ascon_aead128_encrypt(
    key: &[u8; 16],
    nonce: &[u8; 16],
    aad: &[u8],
    pt: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    let (mut s, k0, k1) = ascon_aead128_init(key, nonce, aad);
    let mut ct = Vec::with_capacity(pt.len());

    let mut chunks = pt.chunks_exact(16);
    for blk in chunks.by_ref() {
        s[0] ^= load_le_u64(&blk[0..8]);
        s[1] ^= load_le_u64(&blk[8..16]);
        ct.extend_from_slice(&s[0].to_le_bytes());
        ct.extend_from_slice(&s[1].to_le_bytes());
        ascon_permute(&mut s, 8);
    }
    let rem = chunks.remainder();
    if rem.len() < 8 {
        s[0] ^= load_le_u64(rem);
        ct.extend_from_slice(&s[0].to_le_bytes()[..rem.len()]);
        s[0] ^= 1u64 << (8 * rem.len());
    } else {
        s[0] ^= load_le_u64(&rem[0..8]);
        ct.extend_from_slice(&s[0].to_le_bytes());
        let r2 = &rem[8..];
        s[1] ^= load_le_u64(r2);
        ct.extend_from_slice(&s[1].to_le_bytes()[..r2.len()]);
        s[1] ^= 1u64 << (8 * r2.len());
    }

    // Finalization
    s[2] ^= k0;
    s[3] ^= k1;
    ascon_permute(&mut s, 12);
    let t0 = s[3] ^ k0;
    let t1 = s[4] ^ k1;

    let mut tag = [0u8; 16];
    tag[0..8].copy_from_slice(&t0.to_le_bytes());
    tag[8..16].copy_from_slice(&t1.to_le_bytes());
    (ct, tag)
}

/// NIST SP 800-232 Ascon-AEAD128 authenticated decryption with constant-time tag verification.
pub fn ascon_aead128_decrypt(
    key: &[u8; 16],
    nonce: &[u8; 16],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
) -> Option<Vec<u8>> {
    let (mut s, k0, k1) = ascon_aead128_init(key, nonce, aad);
    let mut pt = Vec::with_capacity(ct.len());

    let mut chunks = ct.chunks_exact(16);
    for blk in chunks.by_ref() {
        let c0 = load_le_u64(&blk[0..8]);
        let c1 = load_le_u64(&blk[8..16]);
        pt.extend_from_slice(&(s[0] ^ c0).to_le_bytes());
        pt.extend_from_slice(&(s[1] ^ c1).to_le_bytes());
        s[0] = c0;
        s[1] = c1;
        ascon_permute(&mut s, 8);
    }
    let rem = chunks.remainder();
    if rem.len() < 8 {
        let c0 = load_le_u64(rem);
        let p0 = s[0] ^ c0;
        pt.extend_from_slice(&p0.to_le_bytes()[..rem.len()]);
        s[0] = (s[0] & !low_bytes_mask(rem.len())) | c0;
        s[0] ^= 1u64 << (8 * rem.len());
    } else {
        let c0 = load_le_u64(&rem[0..8]);
        pt.extend_from_slice(&(s[0] ^ c0).to_le_bytes());
        s[0] = c0;
        let r2 = &rem[8..];
        let c1 = load_le_u64(r2);
        let p1 = s[1] ^ c1;
        pt.extend_from_slice(&p1.to_le_bytes()[..r2.len()]);
        s[1] = (s[1] & !low_bytes_mask(r2.len())) | c1;
        s[1] ^= 1u64 << (8 * r2.len());
    }

    // Finalization
    s[2] ^= k0;
    s[3] ^= k1;
    ascon_permute(&mut s, 12);
    let t0 = s[3] ^ k0;
    let t1 = s[4] ^ k1;

    let mut expected_tag = [0u8; 16];
    expected_tag[0..8].copy_from_slice(&t0.to_le_bytes());
    expected_tag[8..16].copy_from_slice(&t1.to_le_bytes());

    if ct_eq_slice(&expected_tag, tag) == 1 {
        Some(pt)
    } else {
        None
    }
}

/// NIST SP 800-232 Ascon-Hash256 (32-byte digest).
pub fn ascon_hash256(msg: &[u8]) -> [u8; 32] {
    let mut s = [ASCON_HASH256_IV, 0, 0, 0, 0];
    ascon_permute(&mut s, 12);

    let mut chunks = msg.chunks_exact(8);
    for blk in chunks.by_ref() {
        s[0] ^= load_le_u64(blk);
        ascon_permute(&mut s, 12);
    }
    let rem = chunks.remainder();
    s[0] ^= load_le_u64(rem) ^ (1u64 << (8 * rem.len()));
    ascon_permute(&mut s, 12);

    let mut out = [0u8; 32];
    for i in 0..4 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&s[0].to_le_bytes());
        if i < 3 {
            ascon_permute(&mut s, 12);
        }
    }
    out
}

// ===========================================================================
// Builtin Dispatcher
// ===========================================================================

pub fn call(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        // --- RSA_OAEP & RSA_PSS keygen ---
        "RSA_OAEP.keygen" | "RSA_PSS.keygen" => (|| {
            if pos_args.len() > 2 {
                return Err(format!(
                    "{name}(bits?, allow_insecure_bits?) expects 0, 1, or 2 arguments"
                ));
            }
            let bits = if let Some(v) = pos_args.first().or_else(|| find_named(named_args, "bits"))
            {
                let b = v.as_i128()?;
                if b < 0 {
                    return Err(format!("{name}: bits must be positive, got {b}"));
                }
                b as usize
            } else {
                RSA_DEFAULT_BITS
            };
            let allow_insecure_bits = match pos_args
                .get(1)
                .or_else(|| find_named(named_args, "allow_insecure_bits"))
            {
                Some(v) => v.as_bool()?,
                None => false,
            };
            rsa_keygen_checked(bits, allow_insecure_bits, &mut session.rng)
        })(),

        // --- RSA_OAEP ---
        "RSA_OAEP.encrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_OAEP.encrypt(pk, msg, label?) expects 2 or 3 arguments".to_string());
            }
            let pk = extract_rsa_pk(&pos_args[0], "RSA_OAEP.encrypt")?;
            let msg = pos_args[1].as_bytes()?;
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Vec::new(),
                Some(v) => v.as_bytes()?,
            };
            let mut seed = [0u8; SHA256_LEN];
            session.rng.fill_bytes(&mut seed);
            let k = (pk.bits + 7) / 8;
            let ct = rsa_oaep_encrypt_with_seed(&pk.n, &pk.e, k, &msg, &label, &seed)?;
            Ok(Value::Bytes(ct))
        })(),
        "RSA_OAEP.decrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_OAEP.decrypt(sk, ct, label?) expects 2 or 3 arguments".to_string());
            }
            let sk = extract_rsa_sk(&pos_args[0], "RSA_OAEP.decrypt")?;
            let ct = pos_args[1].as_bytes()?;
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Vec::new(),
                Some(v) => v.as_bytes()?,
            };
            match rsa_oaep_decrypt_core(&sk, &ct, &label) {
                Some(pt) => Ok(Value::Bytes(pt)),
                None => Ok(Value::Unit),
            }
        })(),

        // --- RSA_PSS ---
        "RSA_PSS.sign" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err(
                    "RSA_PSS.sign(sk, msg, salt_len?) expects 2 or 3 arguments".to_string()
                );
            }
            let sk = extract_rsa_sk(&pos_args[0], "RSA_PSS.sign")?;
            let msg = pos_args[1].as_bytes()?;
            let salt_len = match pos_args
                .get(2)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => SHA256_LEN,
                Some(v) => {
                    let s = v.as_i128()?;
                    if s < 0 {
                        return Err(format!("RSA_PSS.sign: salt_len must be >= 0, got {s}"));
                    }
                    s as usize
                }
            };
            let mut salt = vec![0u8; salt_len];
            session.rng.fill_bytes(&mut salt);
            let sig = rsa_pss_sign_with_salt(&sk, &msg, &salt)?;
            Ok(Value::Bytes(sig))
        })(),
        "RSA_PSS.verify" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "RSA_PSS.verify(pk, msg, sig, salt_len?) expects 3 or 4 arguments".to_string(),
                );
            }
            let pk = extract_rsa_pk(&pos_args[0], "RSA_PSS.verify")?;
            let msg = pos_args[1].as_bytes()?;
            let sig = pos_args[2].as_bytes()?;
            let salt_len = match pos_args
                .get(3)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => SHA256_LEN,
                Some(v) => {
                    let s = v.as_i128()?;
                    if s < 0 {
                        return Ok(Value::Bool(false));
                    }
                    s as usize
                }
            };
            Ok(Value::Bool(rsa_pss_verify_core(&pk, &msg, &sig, salt_len)))
        })(),

        // --- SPECK ---
        "SPECK.encrypt_32_64" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt_32_64(key8, pt4) expects 2 arguments".to_string());
            }
            let key: [u8; 8] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_32_64 requires an 8-byte key".to_string())?;
            let pt: [u8; 4] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_32_64 requires a 4-byte block".to_string())?;
            Ok(Value::Bytes(speck_32_64_encrypt(&key, &pt).to_vec()))
        })(),
        "SPECK.decrypt_32_64" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt_32_64(key8, ct4) expects 2 arguments".to_string());
            }
            let key: [u8; 8] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_32_64 requires an 8-byte key".to_string())?;
            let ct: [u8; 4] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_32_64 requires a 4-byte block".to_string())?;
            Ok(Value::Bytes(speck_32_64_decrypt(&key, &ct).to_vec()))
        })(),
        "SPECK.encrypt_64_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt_64_128(key16, pt8) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_64_128 requires a 16-byte key".to_string())?;
            let pt: [u8; 8] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_64_128 requires an 8-byte block".to_string())?;
            Ok(Value::Bytes(speck_64_128_encrypt(&key, &pt).to_vec()))
        })(),
        "SPECK.decrypt_64_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt_64_128(key16, ct8) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_64_128 requires a 16-byte key".to_string())?;
            let ct: [u8; 8] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_64_128 requires an 8-byte block".to_string())?;
            Ok(Value::Bytes(speck_64_128_decrypt(&key, &ct).to_vec()))
        })(),
        "SPECK.encrypt_128_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt_128_128(key16, pt16) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_128_128 requires a 16-byte key".to_string())?;
            let pt: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_128_128 requires a 16-byte block".to_string())?;
            Ok(Value::Bytes(speck_128_128_encrypt(&key, &pt).to_vec()))
        })(),
        "SPECK.decrypt_128_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt_128_128(key16, ct16) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_128_128 requires a 16-byte key".to_string())?;
            let ct: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_128_128 requires a 16-byte block".to_string())?;
            Ok(Value::Bytes(speck_128_128_decrypt(&key, &ct).to_vec()))
        })(),
        "SPECK.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt(key, pt) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let pt = pos_args[1].as_bytes()?;
            match (key.len(), pt.len()) {
                (8, 4) => {
                    let k: [u8; 8] = key.try_into().unwrap();
                    let p: [u8; 4] = pt.try_into().unwrap();
                    Ok(Value::Bytes(speck_32_64_encrypt(&k, &p).to_vec()))
                }
                (16, 8) => {
                    let k: [u8; 16] = key.try_into().unwrap();
                    let p: [u8; 8] = pt.try_into().unwrap();
                    Ok(Value::Bytes(speck_64_128_encrypt(&k, &p).to_vec()))
                }
                (16, 16) => {
                    let k: [u8; 16] = key.try_into().unwrap();
                    let p: [u8; 16] = pt.try_into().unwrap();
                    Ok(Value::Bytes(speck_128_128_encrypt(&k, &p).to_vec()))
                }
                (kl, bl) => Err(format!(
                    "SPECK.encrypt unsupported (key_len={kl}, block_len={bl}); expected (8,4), (16,8), or (16,16)"
                )),
            }
        })(),
        "SPECK.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt(key, ct) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            match (key.len(), ct.len()) {
                (8, 4) => {
                    let k: [u8; 8] = key.try_into().unwrap();
                    let c: [u8; 4] = ct.try_into().unwrap();
                    Ok(Value::Bytes(speck_32_64_decrypt(&k, &c).to_vec()))
                }
                (16, 8) => {
                    let k: [u8; 16] = key.try_into().unwrap();
                    let c: [u8; 8] = ct.try_into().unwrap();
                    Ok(Value::Bytes(speck_64_128_decrypt(&k, &c).to_vec()))
                }
                (16, 16) => {
                    let k: [u8; 16] = key.try_into().unwrap();
                    let c: [u8; 16] = ct.try_into().unwrap();
                    Ok(Value::Bytes(speck_128_128_decrypt(&k, &c).to_vec()))
                }
                (kl, bl) => Err(format!(
                    "SPECK.decrypt unsupported (key_len={kl}, block_len={bl}); expected (8,4), (16,8), or (16,16)"
                )),
            }
        })(),
        "SPECK.encrypt_round" => (|| {
            if pos_args.len() != 3 {
                return Err("SPECK.encrypt_round(x, y, k) expects 3 arguments".to_string());
            }
            let x = pos_args[0].as_i128()? as u32;
            let y = pos_args[1].as_i128()? as u32;
            let k = pos_args[2].as_i128()? as u32;
            let (nx, ny) = speck32_round(x, y, k);
            Ok(Value::Tuple(vec![
                Value::Int(nx as i128),
                Value::Int(ny as i128),
            ]))
        })(),

        // --- Ascon ---
        "Ascon.encrypt" | "Ascon.seal" => (|| {
            if pos_args.len() != 4 {
                return Err(format!("{name}(key16, nonce16, aad, pt) expects 4 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let nonce: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte nonce"))?;
            let aad = pos_args[2].as_bytes()?;
            let pt = pos_args[3].as_bytes()?;
            let (ct, tag) = ascon_aead128_encrypt(&key, &nonce, &aad, &pt);
            Ok(Value::Tuple(vec![
                Value::Bytes(ct),
                Value::Bytes(tag.to_vec()),
            ]))
        })(),
        "Ascon.decrypt" | "Ascon.open" => (|| {
            if pos_args.len() != 5 {
                return Err(format!(
                    "{name}(key16, nonce16, aad, ct, tag16) expects 5 arguments"
                ));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let nonce: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte nonce"))?;
            let aad = pos_args[2].as_bytes()?;
            let ct = pos_args[3].as_bytes()?;
            let tag_bytes = pos_args[4].as_bytes()?;
            if tag_bytes.len() != 16 {
                return Ok(Value::Unit);
            }
            let tag: [u8; 16] = tag_bytes.try_into().unwrap();
            match ascon_aead128_decrypt(&key, &nonce, &aad, &ct, &tag) {
                Some(pt) => Ok(Value::Bytes(pt)),
                None => Ok(Value::Unit),
            }
        })(),
        "Ascon.hash" => (|| {
            if pos_args.len() != 1 {
                return Err("Ascon.hash(msg) expects 1 argument".to_string());
            }
            let msg = pos_args[0].as_bytes()?;
            Ok(Value::Bytes(ascon_hash256(&msg).to_vec()))
        })(),

        _ => return None,
    };
    Some(res)
}
