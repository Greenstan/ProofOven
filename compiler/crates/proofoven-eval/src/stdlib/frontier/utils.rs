use crate::stdlib::crypto::{chacha20_xor, hmac_sha256_bytes, ristretto_order};
use crate::stdlib::math::mod_norm;
use crate::stdlib::{bigint_to_value, value_to_bytes_compact};
use crate::value::Value;
use ark_bls12_381::{Bls12_381, Fr as BlsFr};
use ark_ec::pairing::PairingOutput;
use ark_ff::{PrimeField as ArkPrimeField, Zero as ArkZero};
use ark_serialize::CanonicalSerialize;
use num_bigint::{BigInt, Sign};
use rand::RngCore;
use sha2::{Digest, Sha256};

// ===========================================================================
// Shared Safe Cryptographic Utilities
// ===========================================================================

#[inline]
pub(super) fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

pub(super) fn sha256_chunks(chunks: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for c in chunks {
        h.update(c);
    }
    let out = h.finalize();
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&out);
    arr
}

pub(super) fn hash_to_ristretto_scalar(domain: &[u8], data: &[u8]) -> BigInt {
    let mut h0 = Sha256::new();
    h0.update(domain);
    h0.update(b"::0::");
    h0.update(data);
    let d0 = h0.finalize();

    let mut h1 = Sha256::new();
    h1.update(domain);
    h1.update(b"::1::");
    h1.update(data);
    let d1 = h1.finalize();

    let mut wide = [0u8; 64];
    wide[..32].copy_from_slice(&d0);
    wide[32..].copy_from_slice(&d1);
    let l = ristretto_order();
    mod_norm(&BigInt::from_bytes_be(Sign::Plus, &wide), &l)
}

pub(super) fn sample_ristretto_scalar_nonzero(rng: &mut impl RngCore) -> BigInt {
    let l = ristretto_order();
    let mut wide = [0u8; 64];
    loop {
        rng.fill_bytes(&mut wide);
        let s = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &wide), &l);
        if !s.is_zero() {
            return s;
        }
    }
}

pub(super) fn sample_bls_fr_nonzero(rng: &mut impl RngCore) -> BlsFr {
    let mut wide = [0u8; 64];
    loop {
        rng.fill_bytes(&mut wide);
        let s = BlsFr::from_le_bytes_mod_order(&wide);
        if !s.is_zero() {
            return s;
        }
    }
}

pub(super) fn bigint_to_bls_fr(n: &BigInt) -> BlsFr {
    let l = crate::stdlib::crypto::bls_order();
    let norm = mod_norm(n, &l);
    let (_, le) = norm.to_bytes_le();
    BlsFr::from_le_bytes_mod_order(&le)
}

pub(super) fn bls_fr_to_bigint(fr: BlsFr) -> BigInt {
    let mut buf = Vec::new();
    fr.into_bigint().serialize_uncompressed(&mut buf).expect("fr serialize");
    BigInt::from_bytes_le(Sign::Plus, &buf)
}

pub(super) fn serialize_bls_gt_bytes(gt: PairingOutput<Bls12_381>) -> Vec<u8> {
    let mut buf = Vec::new();
    gt.0.serialize_compressed(&mut buf).expect("gt serialize");
    buf
}

/// Encode a `Value` (`Bytes`, `Str`, `Int`, `BigInt`, `Bool`) with a 1-byte type tag so
/// authenticated decryption preserves exact ProofOven value types (`Str` vs `Bytes` vs `Int`).
pub(super) fn encode_typed_msg(v: &Value) -> Result<Vec<u8>, String> {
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

pub(super) fn decode_typed_msg(raw: &[u8]) -> Option<Value> {
    let (&tag, payload) = raw.split_first()?;
    match tag {
        0x01 => Some(Value::Bytes(payload.to_vec())),
        0x02 => std::str::from_utf8(payload)
            .ok()
            .map(|s| Value::Str(s.to_string())),
        0x03 => {
            let (&neg, mag) = payload.split_first()?;
            let sign = if neg == 1 { Sign::Minus } else { Sign::Plus };
            let bi = if mag.is_empty() {
                BigInt::zero()
            } else {
                BigInt::from_bytes_be(sign, mag)
            };
            Some(bigint_to_value(bi))
        }
        0x04 => payload.first().map(|&b| Value::Bool(b != 0)),
        _ => None,
    }
}

/// Encrypt-then-MAC AEAD using ChaCha20 + HMAC-SHA256 with explicit 12-byte nonce and AAD.
pub(super) fn aead_seal(
    key: &[u8; 32],
    nonce: &[u8; 12],
    domain: &[u8],
    aad: &[u8],
    plaintext: &[u8],
) -> (Vec<u8>, [u8; 32]) {
    let enc_key = sha256_chunks(&[b"ProofOven::FrontierAEAD::enc::", domain, key]);
    let mac_key = sha256_chunks(&[b"ProofOven::FrontierAEAD::mac::", domain, key]);
    let body = chacha20_xor(&enc_key, nonce, 1, plaintext);
    let mut mac_in = Vec::with_capacity(domain.len() + aad.len() + nonce.len() + body.len() + 16);
    mac_in.extend_from_slice(&(domain.len() as u32).to_be_bytes());
    mac_in.extend_from_slice(domain);
    mac_in.extend_from_slice(&(aad.len() as u32).to_be_bytes());
    mac_in.extend_from_slice(aad);
    mac_in.extend_from_slice(nonce);
    mac_in.extend_from_slice(&(body.len() as u32).to_be_bytes());
    mac_in.extend_from_slice(&body);
    let tag = hmac_sha256_bytes(&mac_key, &mac_in);
    (body, tag)
}

pub(super) fn aead_open(
    key: &[u8; 32],
    nonce: &[u8; 12],
    domain: &[u8],
    aad: &[u8],
    body: &[u8],
    tag: &[u8],
) -> Option<Vec<u8>> {
    if tag.len() != 32 {
        return None;
    }
    let enc_key = sha256_chunks(&[b"ProofOven::FrontierAEAD::enc::", domain, key]);
    let mac_key = sha256_chunks(&[b"ProofOven::FrontierAEAD::mac::", domain, key]);
    let mut mac_in = Vec::with_capacity(domain.len() + aad.len() + nonce.len() + body.len() + 16);
    mac_in.extend_from_slice(&(domain.len() as u32).to_be_bytes());
    mac_in.extend_from_slice(domain);
    mac_in.extend_from_slice(&(aad.len() as u32).to_be_bytes());
    mac_in.extend_from_slice(aad);
    mac_in.extend_from_slice(nonce);
    mac_in.extend_from_slice(&(body.len() as u32).to_be_bytes());
    mac_in.extend_from_slice(body);
    let expected = hmac_sha256_bytes(&mac_key, &mac_in);
    if !ct_eq_bytes(&expected, tag) {
        return None;
    }
    Some(chacha20_xor(&enc_key, nonce, 1, body))
}

pub(super) fn xor32(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

