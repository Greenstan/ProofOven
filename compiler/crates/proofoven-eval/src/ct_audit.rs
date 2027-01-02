//! Assembly-level constant-time audit entrypoints (`#[inline(never)]`).
//!
//! Each exported `ct_audit_*` function wraps a real secret-handling cryptographic
//! primitive with `std::hint::black_box` barriers so release builds emit distinct,
//! inspectable symbols in `libproofoven_eval.rlib` for automated disassembly verification
//! (`scripts/check_binary_ct.sh`) and `dudect` Welch's *t*-test timing analysis.
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32-unknown-unknown` compatible.

use crate::eval::EvalSession;
use crate::stdlib::crypto::{self, ec_curve_name, ec_scalar_mul, mlkem_decaps};
use crate::stdlib::pk_sym_extra::{
    ascon_aead128_encrypt, mgf1_sha256, speck_128_128_encrypt,
};
use crate::value::{EvalOptions, Value};
use aes::cipher::{generic_array::GenericArray, BlockEncrypt, KeyInit};
use aes::Aes128;
use num_bigint::BigInt;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::hint::black_box;

const OAEP_SHA256_LEN: usize = 32;

thread_local! {
    static AUDIT_SESSION: RefCell<EvalSession> =
        RefCell::new(EvalSession::new(EvalOptions::default()));
}

#[inline(never)]
fn with_audit_session<R>(f: impl FnOnce(&mut EvalSession) -> R) -> R {
    AUDIT_SESSION.with(|cell| {
        let mut session = cell.borrow_mut();
        f(&mut session)
    })
}

#[inline(always)]
fn ct_eq_u8(a: u8, b: u8) -> u8 {
    let x = (a ^ b) as u16;
    (((x.wrapping_sub(1)) >> 8) & 1) as u8
}

#[inline(always)]
fn ct_eq_slice_32(a: &[u8], b: &[u8; OAEP_SHA256_LEN]) -> u8 {
    let mut diff = 0u8;
    for i in 0..OAEP_SHA256_LEN {
        diff |= a[i] ^ b[i];
    }
    ct_eq_u8(diff, 0)
}

/// Constant-time NIST P-256 scalar multiplication audit entrypoint.
#[inline(never)]
pub fn ct_audit_p256_scalar_mul(pt: &Value, scalar: &BigInt) -> Result<Value, String> {
    if ec_curve_name(pt) != Some("P256") {
        return Err("ct_audit_p256_scalar_mul requires a P256 point".to_string());
    }
    let res = ec_scalar_mul(black_box(pt), black_box(scalar))?;
    Ok(black_box(res))
}

/// Constant-time Ristretto255 scalar multiplication audit entrypoint.
#[inline(never)]
pub fn ct_audit_ristretto255_scalar_mul(pt: &Value, scalar: &BigInt) -> Result<Value, String> {
    if ec_curve_name(pt) != Some("Ristretto255") {
        return Err("ct_audit_ristretto255_scalar_mul requires a Ristretto255 point".to_string());
    }
    let res = ec_scalar_mul(black_box(pt), black_box(scalar))?;
    Ok(black_box(res))
}

/// Constant-time ML-KEM-768 decapsulation (with implicit rejection) audit entrypoint.
#[inline(never)]
pub fn ct_audit_mlkem768_decaps(sk: &[u8], ct: &[u8]) -> Result<Vec<u8>, String> {
    let ss = mlkem_decaps(black_box(sk), black_box(ct))?;
    Ok(black_box(ss))
}

/// Constant-time AES-128 single-block encryption audit entrypoint.
#[inline(never)]
pub fn ct_audit_aes128_encrypt(key: &[u8; 16], block: &[u8; 16]) -> [u8; 16] {
    let cipher = Aes128::new(GenericArray::from_slice(black_box(key)));
    let mut ga = GenericArray::clone_from_slice(black_box(block));
    cipher.encrypt_block(&mut ga);
    let mut out = [0u8; 16];
    out.copy_from_slice(&ga);
    black_box(out)
}

/// Constant-time AES-128-GCM authenticated encryption audit entrypoint.
#[inline(never)]
pub fn ct_audit_aes_gcm_encrypt(
    key: &[u8; 16],
    nonce: &[u8; 12],
    aad: &[u8],
    pt: &[u8],
) -> Result<(Vec<u8>, [u8; 16]), String> {
    let args = [
        Value::Bytes(black_box(key).to_vec()),
        Value::Bytes(black_box(nonce).to_vec()),
        Value::Bytes(black_box(aad).to_vec()),
        Value::Bytes(black_box(pt).to_vec()),
    ];
    let val = with_audit_session(|session| {
        crypto::call("AES_GCM.encrypt", &args, &[], session)
            .unwrap_or_else(|| Err("AES_GCM.encrypt builtin missing".to_string()))
    })?;
    match val {
        Value::Tuple(mut items) if items.len() == 2 => {
            let tag_val = items
                .pop()
                .ok_or_else(|| "AES_GCM.encrypt missing tag element".to_string())?;
            let ct_val = items
                .pop()
                .ok_or_else(|| "AES_GCM.encrypt missing ciphertext element".to_string())?;
            let tag_bytes = tag_val.as_bytes()?;
            let ct = ct_val.as_bytes()?;
            let tag: [u8; 16] = tag_bytes
                .try_into()
                .map_err(|_| "AES_GCM.encrypt returned invalid tag length".to_string())?;
            Ok(black_box((ct, tag)))
        }
        other => Err(format!(
            "AES_GCM.encrypt unexpected return value: {}",
            other.type_name()
        )),
    }
}

/// Constant-time ChaCha20-Poly1305 authenticated encryption audit entrypoint.
#[inline(never)]
pub fn ct_audit_chacha20_poly1305_encrypt(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    pt: &[u8],
) -> Result<(Vec<u8>, [u8; 16]), String> {
    let args = [
        Value::Bytes(black_box(key).to_vec()),
        Value::Bytes(black_box(nonce).to_vec()),
        Value::Bytes(black_box(aad).to_vec()),
        Value::Bytes(black_box(pt).to_vec()),
    ];
    let val = with_audit_session(|session| {
        crypto::call("ChaCha20_Poly1305.encrypt", &args, &[], session)
            .unwrap_or_else(|| Err("ChaCha20_Poly1305.encrypt builtin missing".to_string()))
    })?;
    match val {
        Value::Tuple(mut items) if items.len() == 2 => {
            let tag_val = items
                .pop()
                .ok_or_else(|| "ChaCha20_Poly1305.encrypt missing tag element".to_string())?;
            let ct_val = items
                .pop()
                .ok_or_else(|| "ChaCha20_Poly1305.encrypt missing ciphertext element".to_string())?;
            let tag_bytes = tag_val.as_bytes()?;
            let ct = ct_val.as_bytes()?;
            let tag: [u8; 16] = tag_bytes
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.encrypt returned invalid tag length".to_string())?;
            Ok(black_box((ct, tag)))
        }
        other => Err(format!(
            "ChaCha20_Poly1305.encrypt unexpected return value: {}",
            other.type_name()
        )),
    }
}

/// Constant-time SPECK-128/128 ARX block encryption audit entrypoint.
#[inline(never)]
pub fn ct_audit_speck128_encrypt(key: &[u8; 16], pt: &[u8; 16]) -> [u8; 16] {
    black_box(speck_128_128_encrypt(black_box(key), black_box(pt)))
}

/// Constant-time NIST SP 800-232 Ascon-AEAD128 encryption audit entrypoint.
#[inline(never)]
pub fn ct_audit_ascon_aead_encrypt(
    key: &[u8; 16],
    nonce: &[u8; 16],
    aad: &[u8],
    pt: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    black_box(ascon_aead128_encrypt(
        black_box(key),
        black_box(nonce),
        black_box(aad),
        black_box(pt),
    ))
}

/// Branchless RFC 8017 §7.1.2 RSA-OAEP (SHA-256 + MGF1-SHA256) unpadding audit entrypoint.
///
/// Takes the decrypted `k`-byte encoded message `em` (where `k >= 2 * 32 + 2` is the public
/// RSA modulus byte length) and `label`, and performs MGF1 unmasking plus constant-time
/// validation across `Y`, `lHash'`, `PS`, and the first `0x01` separator byte without
/// branching on secret padding contents.
///
/// Returns `(valid, sep_idx, db)` where `valid == 1` iff the OAEP encoding is valid
/// (otherwise `valid == 0`), and when valid the recovered plaintext slice is `&db[sep_idx + 1..]`.
#[inline(never)]
pub fn ct_audit_rsa_oaep_unpad(em: &[u8], label: &[u8]) -> (u8, usize, Vec<u8>) {
    let em = black_box(em);
    let label = black_box(label);
    let k = em.len();
    if k < 2 * OAEP_SHA256_LEN + 2 {
        return black_box((0u8, 0usize, Vec::new()));
    }

    let l_hash: [u8; OAEP_SHA256_LEN] = Sha256::digest(label).into();
    let y = em[0];
    let masked_seed = &em[1..1 + OAEP_SHA256_LEN];
    let masked_db = &em[1 + OAEP_SHA256_LEN..];
    let db_len = k - OAEP_SHA256_LEN - 1;

    let seed_mask = mgf1_sha256(masked_db, OAEP_SHA256_LEN);
    let mut seed = [0u8; OAEP_SHA256_LEN];
    for i in 0..OAEP_SHA256_LEN {
        seed[i] = masked_seed[i] ^ seed_mask[i];
    }

    let db_mask = mgf1_sha256(&seed, db_len);
    let mut db = vec![0u8; db_len];
    for i in 0..db_len {
        db[i] = masked_db[i] ^ db_mask[i];
    }

    // Branchless validation across Y == 0x00, db[..32] == lHash, PS == 0x00*, and 0x01 separator.
    let mut valid = ct_eq_u8(y, 0x00);
    valid &= ct_eq_slice_32(&db[..OAEP_SHA256_LEN], &l_hash);

    let mut found_one: u8 = 0;
    let mut bad_ps: u8 = 0;
    let mut sep_idx: usize = 0;
    for (i, &b) in db[OAEP_SHA256_LEN..].iter().enumerate() {
        let is_zero = ct_eq_u8(b, 0x00);
        let is_one = ct_eq_u8(b, 0x01);
        let not_found = 1u8 ^ found_one;
        bad_ps |= not_found & (1u8 ^ is_zero) & (1u8 ^ is_one);
        let first_one = not_found & is_one;
        let mask = 0usize.wrapping_sub(first_one as usize);
        sep_idx = (sep_idx & !mask) | ((OAEP_SHA256_LEN + i) & mask);
        found_one |= first_one;
    }
    valid &= found_one & (1u8 ^ bad_ps);

    black_box((valid, sep_idx, db))
}
