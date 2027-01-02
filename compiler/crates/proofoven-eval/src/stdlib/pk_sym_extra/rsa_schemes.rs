use super::rsa_keys::{RsaPublicKey, RsaSecretKey, SHA256_LEN};
use super::{ct_eq_slice, ct_eq_u8};
use crate::stdlib::bigint_to_be_bytes_fixed;
use num_bigint::{BigInt, Sign};
use sha2::{Digest, Sha256};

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
pub(super) fn rsa_oaep_decrypt_core(
    sk: &RsaSecretKey,
    ct: &[u8],
    label: &[u8],
) -> Option<Vec<u8>> {
    let k = (sk.bits + 7) / 8;
    if k < 2 * SHA256_LEN + 2 || ct.len() != k {
        return None;
    }
    let c = BigInt::from_bytes_be(Sign::Plus, ct);
    if c <= BigInt::from(0u32) || c >= sk.n {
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
pub(super) fn rsa_pss_sign_with_salt(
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
pub(super) fn rsa_pss_verify_core(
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
    if s <= BigInt::from(0u32) || s >= pk.n {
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
