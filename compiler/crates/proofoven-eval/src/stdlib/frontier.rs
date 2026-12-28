#![forbid(unsafe_code)]

//! Phase 5 Frontier Cryptographic Standard Library (`std.adv.*`).
//!
//! Concrete, pure-Rust, `wasm32`-compatible implementations of advanced / frontier
//! cryptographic primitives:
//! 1. `TraitorTracing` — PLBE / Boneh–Sahai–Waters index-hiding traitor tracing over Ristretto255.
//! 2. `BroadcastEnc` — Public-key Complete Subtree (NNL01 / BGW05-style) Subset-Cover broadcast encryption.
//! 3. `IPFE` — Abdalla–Bourse–De Caro–Pointcheval (ABDP15) DDH Inner-Product Functional Encryption with BSGS.
//! 4. `ABE` — Bethencourt–Sahai–Waters (BSW07) Threshold CP-ABE over BLS12-381 Type-3 pairings (collusion-resistant).
//! 5. `PuncturedPRF` & `iO` — Goldreich–Goldwasser–Micali (GGM) binary-tree punctured PRF + Sahai–Waters iO/PKE model.
//! 6. `VDF` & `TLP` — Wesolowski (2019) Verifiable Delay Function + Rivest–Shamir–Wagner (1996) Time-Lock Puzzle.
//! 7. `FROST` & `AdaptorSig` — 2-Round Commitment-Binding Threshold Schnorr + Schnorr Adaptor Signatures over Ristretto255.
//! 8. `PathORAM` — Stefanov et al. (2013) binary-tree Path ORAM with stash & bottom-up eviction.

use crate::eval::EvalSession;
use crate::stdlib::crypto::{
    bls_hash_to_g1, chacha20_xor, curve_generator, ec_add, ec_is_on_curve, ec_point_to_bytes,
    ec_points_equal, ec_scalar_mul, hmac_sha256_bytes, make_bls_g1_point, make_bls_g2_point,
    make_bls_gt_point, ristretto_order, value_to_bls_g1_affine, value_to_bls_g2,
    value_to_bls_g2_affine, value_to_bls_gt, EdPoint,
};
use crate::stdlib::math::{
    is_prime_big, mod_inv_big, mod_norm, mod_pow_big, poly_eval_mod,
};
use crate::stdlib::{
    bigint_to_value, make_builtin_fn, make_namespace,
    value_to_bigint, value_to_bytes_compact, value_key_string, values_equal,
};
use crate::value::Value;
use ark_bls12_381::{Bls12_381, Fr as BlsFr, G1Projective, G2Projective};
use ark_ec::pairing::{Pairing, PairingOutput};
use ark_ec::PrimeGroup;
use ark_ff::{Field as ArkField, One as ArkOne, PrimeField as ArkPrimeField, Zero as ArkZero};
use ark_serialize::CanonicalSerialize;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive};
use rand::RngCore;
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Mutex, OnceLock};

// ===========================================================================
// Namespace Constructors (`std.adv.*` and top-level globals)
// ===========================================================================

pub fn traitor_tracing_namespace() -> Value {
    make_namespace(
        "TraitorTracing",
        vec![
            ("setup", make_builtin_fn("TraitorTracing.setup")),
            ("keygen", make_builtin_fn("TraitorTracing.keygen")),
            ("encrypt", make_builtin_fn("TraitorTracing.encrypt")),
            ("encrypt_index", make_builtin_fn("TraitorTracing.encrypt_index")),
            ("decrypt", make_builtin_fn("TraitorTracing.decrypt")),
            ("trace_keys", make_builtin_fn("TraitorTracing.trace_keys")),
        ],
    )
}

pub fn broadcast_enc_namespace() -> Value {
    make_namespace(
        "BroadcastEnc",
        vec![
            ("setup", make_builtin_fn("BroadcastEnc.setup")),
            ("keygen", make_builtin_fn("BroadcastEnc.keygen")),
            ("encrypt", make_builtin_fn("BroadcastEnc.encrypt")),
            ("decrypt", make_builtin_fn("BroadcastEnc.decrypt")),
        ],
    )
}

pub fn ipfe_namespace() -> Value {
    make_namespace(
        "IPFE",
        vec![
            ("setup", make_builtin_fn("IPFE.setup")),
            ("keygen", make_builtin_fn("IPFE.keygen")),
            ("encrypt", make_builtin_fn("IPFE.encrypt")),
            ("decrypt", make_builtin_fn("IPFE.decrypt")),
        ],
    )
}

pub fn abe_namespace() -> Value {
    make_namespace(
        "ABE",
        vec![
            ("setup", make_builtin_fn("ABE.setup")),
            ("keygen", make_builtin_fn("ABE.keygen")),
            ("encrypt", make_builtin_fn("ABE.encrypt")),
            ("decrypt", make_builtin_fn("ABE.decrypt")),
        ],
    )
}

pub fn punctured_prf_namespace() -> Value {
    make_namespace(
        "PuncturedPRF",
        vec![
            ("keygen", make_builtin_fn("PuncturedPRF.keygen")),
            ("eval", make_builtin_fn("PuncturedPRF.eval")),
            ("puncture", make_builtin_fn("PuncturedPRF.puncture")),
            ("eval_punctured", make_builtin_fn("PuncturedPRF.eval_punctured")),
        ],
    )
}

pub fn io_namespace() -> Value {
    make_namespace(
        "iO",
        vec![
            ("obfuscate", make_builtin_fn("iO.obfuscate")),
            ("eval", make_builtin_fn("iO.eval")),
            ("check_equiv", make_builtin_fn("iO.check_equiv")),
            ("sw_pke_keygen", make_builtin_fn("iO.sw_pke_keygen")),
            ("sw_pke_encrypt", make_builtin_fn("iO.sw_pke_encrypt")),
            ("sw_pke_decrypt", make_builtin_fn("iO.sw_pke_decrypt")),
        ],
    )
}

pub fn vdf_namespace() -> Value {
    make_namespace(
        "VDF",
        vec![
            ("eval", make_builtin_fn("VDF.eval")),
            ("verify", make_builtin_fn("VDF.verify")),
            ("challenge_prime", make_builtin_fn("VDF.challenge_prime")),
        ],
    )
}

pub fn tlp_namespace() -> Value {
    make_namespace(
        "TLP",
        vec![
            ("setup", make_builtin_fn("TLP.setup")),
            ("lock", make_builtin_fn("TLP.lock")),
            ("unlock", make_builtin_fn("TLP.unlock")),
            ("trapdoor_unlock", make_builtin_fn("TLP.trapdoor_unlock")),
        ],
    )
}

pub fn frost_namespace() -> Value {
    make_namespace(
        "FROST",
        vec![
            ("keygen", make_builtin_fn("FROST.keygen")),
            ("nonce_commit", make_builtin_fn("FROST.nonce_commit")),
            ("sign_share", make_builtin_fn("FROST.sign_share")),
            ("aggregate", make_builtin_fn("FROST.aggregate")),
            ("verify", make_builtin_fn("FROST.verify")),
        ],
    )
}

pub fn adaptor_sig_namespace() -> Value {
    make_namespace(
        "AdaptorSig",
        vec![
            ("keygen", make_builtin_fn("AdaptorSig.keygen")),
            ("gen_statement", make_builtin_fn("AdaptorSig.gen_statement")),
            ("pre_sign", make_builtin_fn("AdaptorSig.pre_sign")),
            ("pre_verify", make_builtin_fn("AdaptorSig.pre_verify")),
            ("adapt", make_builtin_fn("AdaptorSig.adapt")),
            ("verify", make_builtin_fn("AdaptorSig.verify")),
            ("extract", make_builtin_fn("AdaptorSig.extract")),
        ],
    )
}

pub fn path_oram_namespace() -> Value {
    make_namespace(
        "PathORAM",
        vec![
            ("init", make_builtin_fn("PathORAM.init")),
            ("access", make_builtin_fn("PathORAM.access")),
        ],
    )
}

// ===========================================================================
// Shared Safe Cryptographic Utilities
// ===========================================================================

#[inline]
fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn sha256_chunks(chunks: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for c in chunks {
        h.update(c);
    }
    let out = h.finalize();
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&out);
    arr
}

fn hash_to_ristretto_scalar(domain: &[u8], data: &[u8]) -> BigInt {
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

fn sample_ristretto_scalar_nonzero(rng: &mut impl RngCore) -> BigInt {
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

fn sample_bls_fr_nonzero(rng: &mut impl RngCore) -> BlsFr {
    let mut wide = [0u8; 64];
    loop {
        rng.fill_bytes(&mut wide);
        let s = BlsFr::from_le_bytes_mod_order(&wide);
        if !s.is_zero() {
            return s;
        }
    }
}

fn bigint_to_bls_fr(n: &BigInt) -> BlsFr {
    let l = crate::stdlib::crypto::bls_order();
    let norm = mod_norm(n, &l);
    let (_, le) = norm.to_bytes_le();
    BlsFr::from_le_bytes_mod_order(&le)
}

fn bls_fr_to_bigint(fr: BlsFr) -> BigInt {
    let mut buf = Vec::new();
    fr.into_bigint().serialize_uncompressed(&mut buf).expect("fr serialize");
    BigInt::from_bytes_le(Sign::Plus, &buf)
}

fn serialize_bls_gt_bytes(gt: PairingOutput<Bls12_381>) -> Vec<u8> {
    let mut buf = Vec::new();
    gt.0.serialize_compressed(&mut buf).expect("gt serialize");
    buf
}

/// Encode a `Value` (`Bytes`, `Str`, `Int`, `BigInt`, `Bool`) with a 1-byte type tag so
/// authenticated decryption preserves exact ProofOven value types (`Str` vs `Bytes` vs `Int`).
fn encode_typed_msg(v: &Value) -> Result<Vec<u8>, String> {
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

fn decode_typed_msg(raw: &[u8]) -> Option<Value> {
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
fn aead_seal(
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

fn aead_open(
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

fn xor32(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

// ===========================================================================
// 1. TraitorTracing (PLBE / Boneh–Sahai–Waters Concrete Traitor Tracing)
// ===========================================================================

fn tt_setup(n: usize, rng: &mut impl RngCore) -> Result<Value, String> {
    if n == 0 || n > 64 {
        return Err("TraitorTracing.setup(n) requires 1 <= n <= 64".to_string());
    }
    let mut user_sks = Vec::with_capacity(n);
    let mut pk_pts = Vec::with_capacity(n);
    for _ in 0..n {
        let sk = sample_ristretto_scalar_nonzero(rng);
        pk_pts.push(EdPoint::mul_base(&sk));
        user_sks.push(bigint_to_value(sk));
    }
    let user_pks = EdPoint::batch_to_values(&pk_pts);
    let mut pk_map = BTreeMap::new();
    pk_map.insert("__type".to_string(), Value::Str("TraitorTracingPK".to_string()));
    pk_map.insert("n".to_string(), Value::Int(n as i128));
    pk_map.insert("user_pks".to_string(), Value::List(user_pks.clone()));

    let mut msk_map = BTreeMap::new();
    msk_map.insert("__type".to_string(), Value::Str("TraitorTracingMSK".to_string()));
    msk_map.insert("n".to_string(), Value::Int(n as i128));
    msk_map.insert("user_sks".to_string(), Value::List(user_sks));
    msk_map.insert("user_pks".to_string(), Value::List(user_pks));

    Ok(Value::Tuple(vec![Value::Map(pk_map), Value::Map(msk_map)]))
}

fn tt_keygen(msk: &Value, idx: usize) -> Result<Value, String> {
    let Value::Map(m) = msk else {
        return Err("TraitorTracing.keygen expects msk map".to_string());
    };
    let n = m
        .get("n")
        .ok_or("TraitorTracing msk missing n")?
        .as_i128()? as usize;
    if idx < 1 || idx > n {
        return Err(format!("TraitorTracing.keygen idx must be in 1..={n}, got {idx}"));
    }
    let Value::List(sks) = m.get("user_sks").ok_or("TraitorTracing msk missing user_sks")? else {
        return Err("invalid user_sks in msk".to_string());
    };
    let Value::List(pks) = m.get("user_pks").ok_or("TraitorTracing msk missing user_pks")? else {
        return Err("invalid user_pks in msk".to_string());
    };
    let mut sk_map = BTreeMap::new();
    sk_map.insert("__type".to_string(), Value::Str("TraitorTracingSK".to_string()));
    sk_map.insert("idx".to_string(), Value::Int(idx as i128));
    sk_map.insert("n".to_string(), Value::Int(n as i128));
    sk_map.insert("sk".to_string(), sks[idx - 1].clone());
    sk_map.insert("pk".to_string(), pks[idx - 1].clone());
    Ok(Value::Map(sk_map))
}

fn tt_encrypt_index_inner(
    pk: &Value,
    msg: &Value,
    cutoff_i: usize,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(m) = pk else {
        return Err("TraitorTracing.encrypt_index expects pk map".to_string());
    };
    let n = m
        .get("n")
        .ok_or("TraitorTracing pk missing n")?
        .as_i128()? as usize;
    if cutoff_i < 1 || cutoff_i > n + 1 {
        return Err(format!(
            "TraitorTracing.encrypt_index cutoff_i must be in 1..={}, got {cutoff_i}",
            n + 1
        ));
    }
    let Value::List(user_pks) = m.get("user_pks").ok_or("TraitorTracing pk missing user_pks")? else {
        return Err("invalid user_pks in pk".to_string());
    };
    if user_pks.len() != n {
        return Err("TraitorTracing pk user_pks length mismatch".to_string());
    }

    let mut dek = [0u8; 32];
    rng.fill_bytes(&mut dek);
    let mut nonce = [0u8; 12];
    rng.fill_bytes(&mut nonce);
    let encoded_msg = encode_typed_msg(msg)?;
    let (body, aead_tag) = aead_seal(&dek, &nonce, b"PLBE-v1", &(n as u32).to_be_bytes(), &encoded_msg);

    let active_count = n.saturating_sub(cutoff_i - 1);
    let mut all_pts = Vec::with_capacity(n + active_count);
    let mut r_list = Vec::with_capacity(n);
    for _ in 0..n {
        let r_j = sample_ristretto_scalar_nonzero(rng);
        all_pts.push(EdPoint::mul_base(&r_j));
        r_list.push(r_j);
    }
    for j in cutoff_i..=n {
        let pk_pt = EdPoint::from_value(&user_pks[j - 1])?;
        all_pts.push(pk_pt.mul_scalar(&r_list[j - 1]));
    }
    // Normalize all c1_j and shared_j in a single Montgomery batch inversion.
    let (all_vals, all_bytes) = EdPoint::batch_to_values_and_be_bytes(&all_pts);

    let mut slots = Vec::with_capacity(n);
    let mut shared_idx = n;
    for j in 1..=n {
        let c1_j = all_vals[j - 1].clone();
        let c1_bytes = &all_bytes[j - 1];
        let (wrapped_key, slot_tag) = if j >= cutoff_i {
            let shared_bytes = &all_bytes[shared_idx];
            shared_idx += 1;
            let mask = sha256_chunks(&[
                b"ProofOven::PLBE::slot::",
                &(j as u32).to_be_bytes(),
                c1_bytes,
                shared_bytes,
            ]);
            let wrapped = xor32(&dek, &mask);
            let mut tag_in = [0u8; 4 + 32 + 32];
            tag_in[0..4].copy_from_slice(&(j as u32).to_be_bytes());
            tag_in[4..36].copy_from_slice(&wrapped);
            tag_in[36..68].copy_from_slice(&aead_tag);
            let stag = hmac_sha256_bytes(&mask, &tag_in);
            (wrapped, stag)
        } else {
            // Indistinguishable random garbage under DDH (index-hiding invariant)
            let mut rand_w = [0u8; 32];
            let mut rand_t = [0u8; 32];
            rng.fill_bytes(&mut rand_w);
            rng.fill_bytes(&mut rand_t);
            (rand_w, rand_t)
        };
        let mut slot = BTreeMap::new();
        slot.insert("c1".to_string(), c1_j);
        slot.insert("wrapped".to_string(), Value::Bytes(wrapped_key.to_vec()));
        slot.insert("slot_tag".to_string(), Value::Bytes(slot_tag.to_vec()));
        slots.push(Value::Map(slot));
    }

    // Notice `cutoff_i` is intentionally NOT stored in the ciphertext!
    let mut ct = BTreeMap::new();
    ct.insert("__type".to_string(), Value::Str("TraitorTracingCT".to_string()));
    ct.insert("n".to_string(), Value::Int(n as i128));
    ct.insert("slots".to_string(), Value::List(slots));
    ct.insert("nonce".to_string(), Value::Bytes(nonce.to_vec()));
    ct.insert("body".to_string(), Value::Bytes(body));
    ct.insert("tag".to_string(), Value::Bytes(aead_tag.to_vec()));
    Ok(Value::Map(ct))
}

fn tt_decrypt_inner(sk: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("TraitorTracing.decrypt expects sk map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("TraitorTracing.decrypt expects ct map".to_string());
    };
    let idx = sm.get("idx").ok_or("sk missing idx")?.as_i128()? as usize;
    let x_idx = value_to_bigint(sm.get("sk").ok_or("sk missing scalar")?)?;
    let n = cm.get("n").ok_or("ct missing n")?.as_i128()? as usize;
    if idx < 1 || idx > n {
        return Ok(Value::Unit);
    }
    let Value::List(slots) = cm.get("slots").ok_or("ct missing slots")? else {
        return Ok(Value::Unit);
    };
    let Some(Value::Map(slot)) = slots.get(idx - 1) else {
        return Ok(Value::Unit);
    };
    let Some(c1_j) = slot.get("c1") else {
        return Ok(Value::Unit);
    };
    if !ec_is_on_curve(c1_j).unwrap_or(false) {
        return Ok(Value::Unit);
    }
    let Ok(wrapped) = slot.get("wrapped").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(slot_tag) = slot.get("slot_tag").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(nonce_vec) = cm.get("nonce").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(body) = cm.get("body").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(aead_tag) = cm.get("tag").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    if wrapped.len() != 32 || slot_tag.len() != 32 || nonce_vec.len() != 12 || aead_tag.len() != 32 {
        return Ok(Value::Unit);
    }

    let shared_pt = EdPoint::from_value(c1_j)?.mul_scalar(&x_idx);
    let c1_bytes = ec_point_to_bytes(c1_j)?;
    let shared_bytes = EdPoint::batch_to_be_bytes(&[shared_pt])[0];
    let mask = sha256_chunks(&[
        b"ProofOven::PLBE::slot::",
        &(idx as u32).to_be_bytes(),
        &c1_bytes,
        &shared_bytes,
    ]);

    let mut tag_in = [0u8; 4 + 32 + 32];
    tag_in[0..4].copy_from_slice(&(idx as u32).to_be_bytes());
    tag_in[4..36].copy_from_slice(&wrapped);
    tag_in[36..68].copy_from_slice(&aead_tag);
    let expected_stag = hmac_sha256_bytes(&mask, &tag_in);
    if !ct_eq_bytes(&expected_stag, &slot_tag) {
        return Ok(Value::Unit);
    }

    let mut w_arr = [0u8; 32];
    w_arr.copy_from_slice(&wrapped);
    let dek = xor32(&w_arr, &mask);
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&nonce_vec);

    let Some(pt) = aead_open(&dek, &nonce, b"PLBE-v1", &(n as u32).to_be_bytes(), &body, &aead_tag) else {
        return Ok(Value::Unit);
    };
    Ok(decode_typed_msg(&pt).unwrap_or(Value::Unit))
}

/// Deterministic PLBE binary-search traitor tracing using ONLY black-box `encrypt_index` + `decrypt`.
fn tt_trace_keys(
    pk: &Value,
    msk: &Value,
    traitor_sks: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("TraitorTracing.trace_keys expects pk map".to_string());
    };
    let Value::Map(mm) = msk else {
        return Err("TraitorTracing.trace_keys expects msk map".to_string());
    };
    let n = pm.get("n").ok_or("pk missing n")?.as_i128()? as usize;
    let msk_n = mm.get("n").ok_or("msk missing n")?.as_i128()? as usize;
    if n != msk_n || n == 0 {
        return Err("TraitorTracing.trace_keys: pk and msk user count mismatch".to_string());
    }

    let keys: Vec<Value> = match traitor_sks {
        Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs.clone(),
        Value::Map(_) => vec![traitor_sks.clone()],
        _ => return Err("TraitorTracing.trace_keys expects a list of traitor secret keys".to_string()),
    };
    if keys.is_empty() {
        return Ok(Value::Unit);
    }

    // Black-box pirate decoder oracle: attempts decryption with the colluding keys
    // without inspecting any key's index field.
    let mut pirate_succeeds_at = |cutoff: usize| -> Result<bool, String> {
        let mut probe_bytes = [0u8; 16];
        rng.fill_bytes(&mut probe_bytes);
        let probe = Value::Bytes(probe_bytes.to_vec());
        let ct = tt_encrypt_index_inner(pk, &probe, cutoff, rng)?;
        for sk in &keys {
            let dec = tt_decrypt_inner(sk, &ct)?;
            if values_equal(&dec, &probe) {
                return Ok(true);
            }
        }
        Ok(false)
    };

    // Check PLBE boundary invariants: p(1) must be 1, p(n + 1) must be 0.
    if !pirate_succeeds_at(1)? {
        return Ok(Value::Unit);
    }
    if pirate_succeeds_at(n + 1)? {
        return Err("PLBE invariant violated: pirate decrypted cutoff n+1".to_string());
    }

    // Binary search for exact jump point i* in [1, n] where p(i*) == 1 and p(i* + 1) == 0.
    let mut lo: usize = 1;
    let mut hi: usize = n + 1;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if pirate_succeeds_at(mid)? {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Ok(Value::Int(lo as i128))
}

// ===========================================================================
// 2. BroadcastEnc (Public-Key Complete Subtree Subset-Cover Broadcast Encryption)
// ===========================================================================

fn bc_setup(n: usize, rng: &mut impl RngCore) -> Result<Value, String> {
    if n == 0 || n > 256 {
        return Err("BroadcastEnc.setup(n) requires 1 <= n <= 256".to_string());
    }
    let m_leaves = n.next_power_of_two().max(2);
    let total_nodes = 2 * m_leaves - 1; // 1-indexed: 1..=total_nodes

    let mut node_sks = Vec::with_capacity(total_nodes);
    let mut node_pts = Vec::with_capacity(total_nodes);
    for _ in 0..total_nodes {
        let sk = sample_ristretto_scalar_nonzero(rng);
        node_pts.push(EdPoint::mul_base(&sk));
        node_sks.push(bigint_to_value(sk));
    }
    let node_pks = EdPoint::batch_to_values(&node_pts);

    let mut pk = BTreeMap::new();
    pk.insert("__type".to_string(), Value::Str("BroadcastEncPK".to_string()));
    pk.insert("n".to_string(), Value::Int(n as i128));
    pk.insert("tree_leaves".to_string(), Value::Int(m_leaves as i128));
    pk.insert("node_pks".to_string(), Value::List(node_pks));

    let mut msk = BTreeMap::new();
    msk.insert("__type".to_string(), Value::Str("BroadcastEncMSK".to_string()));
    msk.insert("n".to_string(), Value::Int(n as i128));
    msk.insert("tree_leaves".to_string(), Value::Int(m_leaves as i128));
    msk.insert("node_sks".to_string(), Value::List(node_sks));

    Ok(Value::Tuple(vec![Value::Map(pk), Value::Map(msk)]))
}

fn bc_keygen(msk: &Value, user_id: usize) -> Result<Value, String> {
    let Value::Map(mm) = msk else {
        return Err("BroadcastEnc.keygen expects msk map".to_string());
    };
    let n = mm.get("n").ok_or("msk missing n")?.as_i128()? as usize;
    let m_leaves = mm.get("tree_leaves").ok_or("msk missing tree_leaves")?.as_i128()? as usize;
    if user_id < 1 || user_id > n {
        return Err(format!("BroadcastEnc.keygen user_id must be in 1..={n}, got {user_id}"));
    }
    let Value::List(node_sks) = mm.get("node_sks").ok_or("msk missing node_sks")? else {
        return Err("invalid node_sks".to_string());
    };

    // Give user ONLY the O(log n) node secret keys along leaf(user_id) -> root(1).
    let mut path_keys = BTreeMap::new();
    let mut cur = m_leaves + user_id - 1;
    while cur >= 1 {
        path_keys.insert(cur.to_string(), node_sks[cur - 1].clone());
        cur /= 2;
    }

    let mut sk = BTreeMap::new();
    sk.insert("__type".to_string(), Value::Str("BroadcastEncSK".to_string()));
    sk.insert("user_id".to_string(), Value::Int(user_id as i128));
    sk.insert("n".to_string(), Value::Int(n as i128));
    sk.insert("tree_leaves".to_string(), Value::Int(m_leaves as i128));
    sk.insert("path_keys".to_string(), Value::Map(path_keys));
    Ok(Value::Map(sk))
}

fn parse_recipient_ids(v: &Value, n: usize) -> Result<BTreeSet<usize>, String> {
    let items = match v {
        Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs,
        _ => return Err("BroadcastEnc recipient_set must be a list or set of user IDs".to_string()),
    };
    let mut ids = BTreeSet::new();
    for item in items {
        let id = item.as_i128()?;
        if id < 1 || (id as usize) > n {
            return Err(format!("recipient user_id {id} out of range 1..={n}"));
        }
        ids.insert(id as usize);
    }
    Ok(ids)
}

fn encode_recipient_aad(ids: &BTreeSet<usize>) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + 4 * ids.len());
    out.extend_from_slice(&(ids.len() as u32).to_be_bytes());
    for &id in ids {
        out.extend_from_slice(&(id as u32).to_be_bytes());
    }
    out
}

/// Complete Subtree (NNL01) minimal cover: partitions `authorized` leaves into disjoint
/// maximal complete subtrees containing ZERO unauthorized/revoked leaves.
fn complete_subtree_cover(m_leaves: usize, authorized: &BTreeSet<usize>) -> Vec<usize> {
    fn rec(
        node: usize,
        lo_leaf: usize,
        hi_leaf: usize,
        authorized: &BTreeSet<usize>,
        out: &mut Vec<usize>,
    ) -> (bool, bool) {
        // Returns (has_authorized, has_revoked)
        if lo_leaf == hi_leaf {
            let is_auth = authorized.contains(&lo_leaf);
            return (is_auth, !is_auth);
        }
        let mid = lo_leaf + (hi_leaf - lo_leaf) / 2;
        let (l_auth, l_rev) = rec(2 * node, lo_leaf, mid, authorized, out);
        let (r_auth, r_rev) = rec(2 * node + 1, mid + 1, hi_leaf, authorized, out);
        let any_auth = l_auth || r_auth;
        let any_rev = l_rev || r_rev;
        if any_auth && any_rev {
            // Split: any child that is purely authorized becomes a cover root!
            if l_auth && !l_rev {
                out.push(2 * node);
            }
            if r_auth && !r_rev {
                out.push(2 * node + 1);
            }
        }
        (any_auth, any_rev)
    }

    let mut cover = Vec::new();
    let (any_auth, any_rev) = rec(1, 1, m_leaves, authorized, &mut cover);
    if any_auth && !any_rev {
        cover.push(1);
    }
    cover.sort_unstable();
    cover
}

fn bc_encrypt(
    pk: &Value,
    recipient_set: &Value,
    msg: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("BroadcastEnc.encrypt expects pk map".to_string());
    };
    let n = pm.get("n").ok_or("pk missing n")?.as_i128()? as usize;
    let m_leaves = pm.get("tree_leaves").ok_or("pk missing tree_leaves")?.as_i128()? as usize;
    let Value::List(node_pks) = pm.get("node_pks").ok_or("pk missing node_pks")? else {
        return Err("invalid node_pks".to_string());
    };
    let recipients = parse_recipient_ids(recipient_set, n)?;
    let aad = encode_recipient_aad(&recipients);

    let mut dek = [0u8; 32];
    rng.fill_bytes(&mut dek);
    let mut nonce = [0u8; 12];
    rng.fill_bytes(&mut nonce);
    let encoded_msg = encode_typed_msg(msg)?;
    let (body, aead_tag) = aead_seal(&dek, &nonce, b"BroadcastCS-v1", &aad, &encoded_msg);

    let cover = complete_subtree_cover(m_leaves, &recipients);
    let ephem = sample_ristretto_scalar_nonzero(rng);
    let mut pts = Vec::with_capacity(1 + cover.len());
    pts.push(EdPoint::mul_base(&ephem));
    for &node_id in &cover {
        let pk_pt = EdPoint::from_value(&node_pks[node_id - 1])?;
        pts.push(pk_pt.mul_scalar(&ephem));
    }
    let (mut vals, bytes) = EdPoint::batch_to_values_and_be_bytes(&pts);
    let c0 = vals.swap_remove(0);
    let c0_bytes = &bytes[0];

    let mut hdr = BTreeMap::new();
    for (idx, node_id) in cover.iter().enumerate() {
        let shared_bytes = &bytes[idx + 1];
        let mask = sha256_chunks(&[
            b"ProofOven::BroadcastCS::wrap::",
            &(*node_id as u32).to_be_bytes(),
            c0_bytes,
            shared_bytes,
            &aad,
        ]);
        let wrapped = xor32(&dek, &mask);
        let mut tag_in = Vec::with_capacity(4 + 32 + 32 + aad.len());
        tag_in.extend_from_slice(&(*node_id as u32).to_be_bytes());
        tag_in.extend_from_slice(&wrapped);
        tag_in.extend_from_slice(&aead_tag);
        tag_in.extend_from_slice(&aad);
        let htag = hmac_sha256_bytes(&mask, &tag_in);

        let mut entry = BTreeMap::new();
        entry.insert("wrapped".to_string(), Value::Bytes(wrapped.to_vec()));
        entry.insert("htag".to_string(), Value::Bytes(htag.to_vec()));
        hdr.insert(node_id.to_string(), Value::Map(entry));
    }

    let mut ct = BTreeMap::new();
    ct.insert("__type".to_string(), Value::Str("BroadcastEncCT".to_string()));
    ct.insert("n".to_string(), Value::Int(n as i128));
    ct.insert("c0".to_string(), c0);
    ct.insert("cover_size".to_string(), Value::Int(cover.len() as i128));
    ct.insert("header".to_string(), Value::Map(hdr));
    ct.insert("nonce".to_string(), Value::Bytes(nonce.to_vec()));
    ct.insert("body".to_string(), Value::Bytes(body));
    ct.insert("tag".to_string(), Value::Bytes(aead_tag.to_vec()));
    Ok(Value::Map(ct))
}

fn bc_decrypt(sk: &Value, recipient_set: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("BroadcastEnc.decrypt expects sk map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("BroadcastEnc.decrypt expects ct map".to_string());
    };
    let user_id = sm.get("user_id").ok_or("sk missing user_id")?.as_i128()? as usize;
    let m_leaves = sm.get("tree_leaves").ok_or("sk missing tree_leaves")?.as_i128()? as usize;
    let n = cm.get("n").ok_or("ct missing n")?.as_i128()? as usize;
    let Value::Map(path_keys) = sm.get("path_keys").ok_or("sk missing path_keys")? else {
        return Ok(Value::Unit);
    };
    let Value::Map(hdr) = cm.get("header").ok_or("ct missing header")? else {
        return Ok(Value::Unit);
    };
    let Some(c0) = cm.get("c0") else {
        return Ok(Value::Unit);
    };
    if !ec_is_on_curve(c0).unwrap_or(false) {
        return Ok(Value::Unit);
    }

    let Ok(recipients) = parse_recipient_ids(recipient_set, n) else {
        return Ok(Value::Unit);
    };
    if !recipients.contains(&user_id) {
        return Ok(Value::Unit);
    }
    let aad = encode_recipient_aad(&recipients);

    let Ok(nonce_vec) = cm.get("nonce").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(body) = cm.get("body").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(aead_tag) = cm.get("tag").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    if nonce_vec.len() != 12 || aead_tag.len() != 32 {
        return Ok(Value::Unit);
    }

    // Walk up the user's path to find the unique cover node in the ciphertext header.
    let c0_bytes = ec_point_to_bytes(c0)?;
    let mut cur = m_leaves + user_id - 1;
    while cur >= 1 {
        let key_str = cur.to_string();
        if let (Some(Value::Map(entry)), Some(sk_val)) = (hdr.get(&key_str), path_keys.get(&key_str)) {
            let sk_node = value_to_bigint(sk_val)?;
            let shared_pt = EdPoint::from_value(c0)?.mul_scalar(&sk_node);
            let shared_bytes = EdPoint::batch_to_be_bytes(&[shared_pt])[0];
            let mask = sha256_chunks(&[
                b"ProofOven::BroadcastCS::wrap::",
                &(cur as u32).to_be_bytes(),
                &c0_bytes,
                &shared_bytes,
                &aad,
            ]);
            let Ok(wrapped) = entry.get("wrapped").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
                return Ok(Value::Unit);
            };
            let Ok(htag) = entry.get("htag").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
                return Ok(Value::Unit);
            };
            if wrapped.len() != 32 || htag.len() != 32 {
                return Ok(Value::Unit);
            }
            let mut tag_in = Vec::with_capacity(4 + 32 + 32 + aad.len());
            tag_in.extend_from_slice(&(cur as u32).to_be_bytes());
            tag_in.extend_from_slice(&wrapped);
            tag_in.extend_from_slice(&aead_tag);
            tag_in.extend_from_slice(&aad);
            let expected_htag = hmac_sha256_bytes(&mask, &tag_in);
            if !ct_eq_bytes(&expected_htag, &htag) {
                return Ok(Value::Unit);
            }
            let mut w_arr = [0u8; 32];
            w_arr.copy_from_slice(&wrapped);
            let dek = xor32(&w_arr, &mask);
            let mut nonce = [0u8; 12];
            nonce.copy_from_slice(&nonce_vec);
            let Some(pt) = aead_open(&dek, &nonce, b"BroadcastCS-v1", &aad, &body, &aead_tag) else {
                return Ok(Value::Unit);
            };
            return Ok(decode_typed_msg(&pt).unwrap_or(Value::Unit));
        }
        cur /= 2;
    }
    Ok(Value::Unit)
}

// ===========================================================================
// 3. IPFE (ABDP15 DDH Inner-Product Functional Encryption over Ristretto255)
// ===========================================================================

const IPFE_BSGS_BOUND: i64 = 100_000;
const IPFE_BSGS_STEP: i64 = 448; // 448^2 = 200,704 > 2 * 100,000 + 1

struct BsgsTable {
    baby: HashMap<[u8; 32], i64>,
    shift_pos: EdPoint, // +BOUND * G
    giant_neg: EdPoint, // -STEP * G
}

fn ipfe_bsgs_table() -> &'static BsgsTable {
    static TABLE: OnceLock<BsgsTable> = OnceLock::new();
    TABLE.get_or_init(|| {
        let g = EdPoint::generator();
        let mut pts = Vec::with_capacity(IPFE_BSGS_STEP as usize);
        let mut cur = EdPoint::ID;
        for _ in 0..IPFE_BSGS_STEP {
            pts.push(cur);
            cur = cur.add(g);
        }
        // Single Montgomery batch inversion for all 448 baby-step points.
        let encoded = EdPoint::batch_to_be_bytes(&pts);
        let mut baby = HashMap::with_capacity(IPFE_BSGS_STEP as usize);
        for (j, arr) in encoded.into_iter().enumerate() {
            baby.insert(arr, j as i64);
        }
        let shift_pos = EdPoint::mul_base(&BigInt::from(IPFE_BSGS_BOUND));
        let giant_neg = cur.neg(); // cur == IPFE_BSGS_STEP * G
        BsgsTable {
            baby,
            shift_pos,
            giant_neg,
        }
    })
}

/// Solve `target == x * G` for `x in [-bound, bound]` using the shared batched BSGS table.
pub(crate) fn ipfe_bsgs_solve(target: EdPoint, bound: i64) -> Option<i64> {
    if bound < 0 {
        return None;
    }
    let eff_bound = bound.min(IPFE_BSGS_BOUND);
    let tbl = ipfe_bsgs_table();
    let mut cur = target.add(tbl.shift_pos);
    const BATCH: usize = 32;
    let mut batch_pts = Vec::with_capacity(BATCH);
    let mut i: i64 = 0;
    while i <= IPFE_BSGS_STEP {
        batch_pts.clear();
        let count = ((IPFE_BSGS_STEP - i + 1) as usize).min(BATCH);
        for _ in 0..count {
            batch_pts.push(cur);
            cur = cur.add(tbl.giant_neg);
        }
        let encoded = EdPoint::batch_to_be_bytes(&batch_pts);
        for (offset, arr) in encoded.iter().enumerate() {
            if let Some(&j) = tbl.baby.get(arr) {
                let shifted_val = (i + offset as i64) * IPFE_BSGS_STEP + j;
                let val = shifted_val - IPFE_BSGS_BOUND;
                if (-eff_bound..=eff_bound).contains(&val) {
                    return Some(val);
                }
            }
        }
        i += count as i64;
    }
    None
}

fn ipfe_setup(dim: usize, rng: &mut impl RngCore) -> Result<Value, String> {
    if dim == 0 || dim > 128 {
        return Err("IPFE.setup(dim) requires 1 <= dim <= 128".to_string());
    }
    let mut s_vec = Vec::with_capacity(dim);
    let mut h_pts = Vec::with_capacity(dim);
    for _ in 0..dim {
        let s_i = sample_ristretto_scalar_nonzero(rng);
        h_pts.push(EdPoint::mul_base(&s_i));
        s_vec.push(bigint_to_value(s_i));
    }
    let h_vec = EdPoint::batch_to_values(&h_pts);
    let mut pk = BTreeMap::new();
    pk.insert("__type".to_string(), Value::Str("IPFE_PK".to_string()));
    pk.insert("dim".to_string(), Value::Int(dim as i128));
    pk.insert("h".to_string(), Value::List(h_vec));

    let mut msk = BTreeMap::new();
    msk.insert("__type".to_string(), Value::Str("IPFE_MSK".to_string()));
    msk.insert("dim".to_string(), Value::Int(dim as i128));
    msk.insert("s".to_string(), Value::List(s_vec));

    Ok(Value::Tuple(vec![Value::Map(pk), Value::Map(msk)]))
}

fn parse_int_vec(v: &Value, expected_dim: usize, name: &str) -> Result<Vec<BigInt>, String> {
    let xs = match v {
        Value::List(xs) | Value::Tuple(xs) => xs,
        _ => return Err(format!("{name} must be a list/tuple of integers")),
    };
    if xs.len() != expected_dim {
        return Err(format!(
            "{name} dimension mismatch: expected {expected_dim}, got {}",
            xs.len()
        ));
    }
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(value_to_bigint(x)?);
    }
    Ok(out)
}

fn ipfe_keygen(msk: &Value, y_vec: &Value) -> Result<Value, String> {
    let Value::Map(mm) = msk else {
        return Err("IPFE.keygen expects msk map".to_string());
    };
    let dim = mm.get("dim").ok_or("msk missing dim")?.as_i128()? as usize;
    let Value::List(s_vals) = mm.get("s").ok_or("msk missing s")? else {
        return Err("invalid s vector in msk".to_string());
    };
    let y = parse_int_vec(y_vec, dim, "IPFE.keygen y_vec")?;
    let l = ristretto_order();

    let mut acc = BigInt::zero();
    for i in 0..dim {
        let s_i = value_to_bigint(&s_vals[i])?;
        acc = mod_norm(&(acc + &s_i * &y[i]), &l);
    }

    let mut sk = BTreeMap::new();
    sk.insert("__type".to_string(), Value::Str("IPFE_SK".to_string()));
    sk.insert("dim".to_string(), Value::Int(dim as i128));
    sk.insert(
        "y".to_string(),
        Value::List(y.into_iter().map(bigint_to_value).collect()),
    );
    sk.insert("sk_y".to_string(), bigint_to_value(acc));
    Ok(Value::Map(sk))
}

fn ipfe_encrypt(pk: &Value, x_vec: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("IPFE.encrypt expects pk map".to_string());
    };
    let dim = pm.get("dim").ok_or("pk missing dim")?.as_i128()? as usize;
    let Value::List(h_vals) = pm.get("h").ok_or("pk missing h")? else {
        return Err("invalid h vector in pk".to_string());
    };
    let x = parse_int_vec(x_vec, dim, "IPFE.encrypt x_vec")?;

    let r = sample_ristretto_scalar_nonzero(rng);
    let g_pt = EdPoint::generator();
    let mut pts = Vec::with_capacity(dim + 1);
    pts.push(EdPoint::mul_base(&r));
    for i in 0..dim {
        let h_i = EdPoint::from_value(&h_vals[i])?;
        let rh_i = h_i.mul_scalar(&r);
        let gx_i = g_pt.mul_public_scalar(&x[i]);
        pts.push(rh_i.add(gx_i));
    }
    let mut vals = EdPoint::batch_to_values(&pts);
    let ct0 = vals.remove(0);
    let cts = vals;

    let mut ct = BTreeMap::new();
    ct.insert("__type".to_string(), Value::Str("IPFE_CT".to_string()));
    ct.insert("dim".to_string(), Value::Int(dim as i128));
    ct.insert("ct0".to_string(), ct0);
    ct.insert("cts".to_string(), Value::List(cts));
    Ok(Value::Map(ct))
}

fn ipfe_decrypt(sk_y: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk_y else {
        return Err("IPFE.decrypt expects sk_y map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("IPFE.decrypt expects ct map".to_string());
    };
    let dim = sm.get("dim").ok_or("sk_y missing dim")?.as_i128()? as usize;
    let ct_dim = cm.get("dim").ok_or("ct missing dim")?.as_i128()? as usize;
    if dim != ct_dim {
        return Err(format!("IPFE.decrypt dimension mismatch: sk={dim} vs ct={ct_dim}"));
    }
    let y = parse_int_vec(sm.get("y").ok_or("sk_y missing y")?, dim, "sk_y.y")?;
    let sk_scalar = value_to_bigint(sm.get("sk_y").ok_or("sk_y missing sk_y")?)?;
    let ct0 = cm.get("ct0").ok_or("ct missing ct0")?;
    let Value::List(cts) = cm.get("cts").ok_or("ct missing cts")? else {
        return Err("ct missing cts list".to_string());
    };
    if cts.len() != dim {
        return Err("ct.cts length mismatch".to_string());
    }

    // Compute num = sum_i y_i * ct_i and den = sk_y * ct0 directly in extended coordinates.
    let mut num = EdPoint::ID;
    for i in 0..dim {
        if !y[i].is_zero() {
            let ct_pt = EdPoint::from_value(&cts[i])?;
            num = num.add(ct_pt.mul_public_scalar(&y[i]));
        }
    }
    let den = EdPoint::from_value(ct0)?.mul_scalar(&sk_scalar);
    let target = num.add(den.neg());

    // Batched Baby-Step Giant-Step over [-IPFE_BSGS_BOUND, IPFE_BSGS_BOUND]
    // (32 giant steps per single Montgomery batch inversion).
    if let Some(val) = ipfe_bsgs_solve(target, IPFE_BSGS_BOUND) {
        return Ok(Value::Int(val as i128));
    }
    Err(format!(
        "IPFE.decrypt: discrete log outside [-{IPFE_BSGS_BOUND}, {IPFE_BSGS_BOUND}]"
    ))
}

// ===========================================================================
// 4. ABE (Bethencourt–Sahai–Waters Threshold CP-ABE over BLS12-381 Pairings)
// ===========================================================================

fn canonical_attr(v: &Value) -> String {
    match v {
        Value::Str(s) => s.clone(),
        other => other.to_display_string(),
    }
}

fn parse_attr_list(v: &Value, name: &str) -> Result<Vec<String>, String> {
    let xs = match v {
        Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs,
        _ => return Err(format!("{name} must be a list or set of attributes")),
    };
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        let s = canonical_attr(x);
        if seen.insert(s.clone()) {
            out.push(s);
        }
    }
    Ok(out)
}

fn abe_hash_attr_g1(attr: &str) -> G1Projective {
    let mut buf = Vec::with_capacity(24 + attr.len());
    buf.extend_from_slice(b"ProofOven::ABE::attr::");
    buf.extend_from_slice(attr.as_bytes());
    bls_hash_to_g1(&buf)
}

fn abe_setup(rng: &mut impl RngCore) -> Result<Value, String> {
    let alpha = sample_bls_fr_nonzero(rng);
    let beta = sample_bls_fr_nonzero(rng);

    let g1 = G1Projective::generator();
    let g2 = G2Projective::generator();
    let h2 = g2 * beta;
    let egg_alpha = Bls12_381::pairing(g1, g2) * alpha;

    let mut pk = BTreeMap::new();
    pk.insert("__type".to_string(), Value::Str("ABE_PK".to_string()));
    pk.insert("h2".to_string(), make_bls_g2_point(h2));
    pk.insert("egg_alpha".to_string(), make_bls_gt_point(egg_alpha));

    let mut msk = BTreeMap::new();
    msk.insert("__type".to_string(), Value::Str("ABE_MSK".to_string()));
    msk.insert("alpha".to_string(), bigint_to_value(bls_fr_to_bigint(alpha)));
    msk.insert("beta".to_string(), bigint_to_value(bls_fr_to_bigint(beta)));

    Ok(Value::Tuple(vec![Value::Map(pk), Value::Map(msk)]))
}

fn abe_keygen(msk: &Value, attrs_val: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let Value::Map(mm) = msk else {
        return Err("ABE.keygen expects msk map".to_string());
    };
    let alpha = bigint_to_bls_fr(&value_to_bigint(mm.get("alpha").ok_or("msk missing alpha")?)?);
    let beta = bigint_to_bls_fr(&value_to_bigint(mm.get("beta").ok_or("msk missing beta")?)?);
    let beta_inv = beta.inverse().ok_or("ABE msk beta is zero")?;
    let attrs = parse_attr_list(attrs_val, "ABE.keygen attrs")?;

    // Fresh per-user randomizer r_u mathematically prevents collusion between distinct users!
    let r_u = sample_bls_fr_nonzero(rng);
    let g1 = G1Projective::generator();
    let g2 = G2Projective::generator();
    let d_point = g1 * ((alpha + r_u) * beta_inv);

    let mut attr_keys = BTreeMap::new();
    for attr in &attrs {
        let r_a = sample_bls_fr_nonzero(rng);
        let h_a = abe_hash_attr_g1(attr);
        let d_a = g1 * r_u + h_a * r_a;
        let dp_a = g2 * r_a;

        let mut ak = BTreeMap::new();
        ak.insert("d_a".to_string(), make_bls_g1_point(d_a));
        ak.insert("dp_a".to_string(), make_bls_g2_point(dp_a));
        attr_keys.insert(attr.clone(), Value::Map(ak));
    }

    let mut sk = BTreeMap::new();
    sk.insert("__type".to_string(), Value::Str("ABE_SK".to_string()));
    sk.insert("D".to_string(), make_bls_g1_point(d_point));
    sk.insert(
        "attrs".to_string(),
        Value::List(attrs.into_iter().map(Value::Str).collect()),
    );
    sk.insert("attr_keys".to_string(), Value::Map(attr_keys));
    Ok(Value::Map(sk))
}

fn abe_encrypt(
    pk: &Value,
    required_attrs_val: &Value,
    threshold: usize,
    msg: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("ABE.encrypt expects pk map".to_string());
    };
    let h2 = value_to_bls_g2(pm.get("h2").ok_or("pk missing h2")?)?;
    let egg_alpha = value_to_bls_gt(pm.get("egg_alpha").ok_or("pk missing egg_alpha")?)?;
    let required_attrs = parse_attr_list(required_attrs_val, "ABE.encrypt required_attrs")?;
    let m = required_attrs.len();
    if threshold == 0 || threshold > m {
        return Err(format!(
            "ABE.encrypt requires 1 <= threshold <= len(required_attrs) (got threshold={threshold}, len={m})"
        ));
    }

    // Shamir LSSS polynomial P(X) over BLS12-381 Fr of degree (threshold - 1) with P(0) = s
    let s = sample_bls_fr_nonzero(rng);
    let mut coeffs = Vec::with_capacity(threshold);
    coeffs.push(s);
    for _ in 1..threshold {
        coeffs.push(sample_bls_fr_nonzero(rng));
    }

    let c_point = h2 * s;
    let kem_gt = egg_alpha * s;
    let kem_bytes = serialize_bls_gt_bytes(kem_gt);
    let dek = sha256_chunks(&[b"ProofOven::ABE::kem::", &kem_bytes]);

    let g2 = G2Projective::generator();
    let mut policy_shares = Vec::with_capacity(m);
    let mut aad = Vec::new();
    aad.extend_from_slice(&(threshold as u32).to_be_bytes());
    for (idx0, attr) in required_attrs.iter().enumerate() {
        let x = BlsFr::from((idx0 + 1) as u64);
        // Evaluate P(x) via Horner's method
        let mut q_i = BlsFr::zero();
        for c in coeffs.iter().rev() {
            q_i = q_i * x + *c;
        }
        let c_i = g2 * q_i;
        let cp_i = abe_hash_attr_g1(attr) * q_i;

        aad.extend_from_slice(&(attr.len() as u32).to_be_bytes());
        aad.extend_from_slice(attr.as_bytes());

        let mut share = BTreeMap::new();
        share.insert("index".to_string(), Value::Int((idx0 + 1) as i128));
        share.insert("attr".to_string(), Value::Str(attr.clone()));
        share.insert("c_i".to_string(), make_bls_g2_point(c_i));
        share.insert("cp_i".to_string(), make_bls_g1_point(cp_i));
        policy_shares.push(Value::Map(share));
    }

    let mut nonce = [0u8; 12];
    rng.fill_bytes(&mut nonce);
    let encoded_msg = encode_typed_msg(msg)?;
    let (body, tag) = aead_seal(&dek, &nonce, b"ABE-BSW07-v1", &aad, &encoded_msg);

    let mut ct = BTreeMap::new();
    ct.insert("__type".to_string(), Value::Str("ABE_CT".to_string()));
    ct.insert("threshold".to_string(), Value::Int(threshold as i128));
    ct.insert("C".to_string(), make_bls_g2_point(c_point));
    ct.insert("policy_shares".to_string(), Value::List(policy_shares));
    ct.insert("nonce".to_string(), Value::Bytes(nonce.to_vec()));
    ct.insert("body".to_string(), Value::Bytes(body));
    ct.insert("tag".to_string(), Value::Bytes(tag.to_vec()));
    Ok(Value::Map(ct))
}

fn abe_decrypt(sk: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("ABE.decrypt expects sk map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("ABE.decrypt expects ct map".to_string());
    };
    let Some(Ok(d_point)) = sm.get("D").map(value_to_bls_g1_affine) else {
        return Ok(Value::Unit);
    };
    let Value::Map(attr_keys) = sm.get("attr_keys").ok_or("sk missing attr_keys")? else {
        return Ok(Value::Unit);
    };
    let threshold = cm.get("threshold").ok_or("ct missing threshold")?.as_i128()? as usize;
    let Some(Ok(c_point)) = cm.get("C").map(value_to_bls_g2_affine) else {
        return Ok(Value::Unit);
    };
    let Value::List(policy_shares) = cm.get("policy_shares").ok_or("ct missing policy_shares")? else {
        return Ok(Value::Unit);
    };
    let Ok(nonce_vec) = cm.get("nonce").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(body) = cm.get("body").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(tag) = cm.get("tag").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    if nonce_vec.len() != 12 || tag.len() != 32 || threshold == 0 {
        return Ok(Value::Unit);
    }

    // Reconstruct AAD and collect matching attributes up to threshold
    let mut aad = Vec::new();
    aad.extend_from_slice(&(threshold as u32).to_be_bytes());
    let mut matched = Vec::with_capacity(threshold);

    for share_val in policy_shares {
        let Value::Map(sh) = share_val else {
            return Ok(Value::Unit);
        };
        let Ok(attr) = sh.get("attr").ok_or("").and_then(|v| v.as_str().map_err(|_| "")) else {
            return Ok(Value::Unit);
        };
        aad.extend_from_slice(&(attr.len() as u32).to_be_bytes());
        aad.extend_from_slice(attr.as_bytes());

        if matched.len() < threshold {
            if let Some(Value::Map(ak)) = attr_keys.get(attr) {
                let Ok(idx) = sh.get("index").ok_or("").and_then(|v| v.as_i128().map_err(|_| "")) else {
                    return Ok(Value::Unit);
                };
                let Some(Ok(c_i)) = sh.get("c_i").map(value_to_bls_g2_affine) else {
                    return Ok(Value::Unit);
                };
                let Some(Ok(cp_i)) = sh.get("cp_i").map(value_to_bls_g1_affine) else {
                    return Ok(Value::Unit);
                };
                let Some(Ok(d_a)) = ak.get("d_a").map(value_to_bls_g1_affine) else {
                    return Ok(Value::Unit);
                };
                let Some(Ok(dp_a)) = ak.get("dp_a").map(value_to_bls_g2_affine) else {
                    return Ok(Value::Unit);
                };
                matched.push((BlsFr::from(idx as u64), d_a, dp_a, c_i, cp_i));
            }
        }
    }

    if matched.len() < threshold {
        return Ok(Value::Unit);
    }

    // Collapse e(D, C) / prod_i (e(D_a, C_i) / e(C'_i, D'_a))^{lambda_i} into a single multi_pairing:
    // e(D, C) * prod_i (e((-lambda_i) * D_a, C_i) * e(lambda_i * C'_i, D'_a)).
    let mut g1_terms = Vec::with_capacity(1 + 2 * matched.len());
    let mut g2_terms = Vec::with_capacity(1 + 2 * matched.len());
    g1_terms.push(G1Projective::from(d_point));
    g2_terms.push(G2Projective::from(c_point));
    for (i, (x_i, d_a, dp_a, c_i, cp_i)) in matched.iter().enumerate() {
        let mut num = BlsFr::one();
        let mut den = BlsFr::one();
        for (j, (x_j, _, _, _, _)) in matched.iter().enumerate() {
            if i != j {
                num *= -*x_j;
                den *= *x_i - *x_j;
            }
        }
        let Some(den_inv) = den.inverse() else {
            return Ok(Value::Unit);
        };
        let lambda_i = num * den_inv;
        g1_terms.push(G1Projective::from(*d_a) * (-lambda_i));
        g2_terms.push(G2Projective::from(*c_i));
        g1_terms.push(G1Projective::from(*cp_i) * lambda_i);
        g2_terms.push(G2Projective::from(*dp_a));
    }

    let egg_alpha_s = Bls12_381::multi_pairing(g1_terms, g2_terms);
    let kem_bytes = serialize_bls_gt_bytes(egg_alpha_s);
    let dek = sha256_chunks(&[b"ProofOven::ABE::kem::", &kem_bytes]);

    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&nonce_vec);
    let Some(pt) = aead_open(&dek, &nonce, b"ABE-BSW07-v1", &aad, &body, &tag) else {
        return Ok(Value::Unit);
    };
    Ok(decode_typed_msg(&pt).unwrap_or(Value::Unit))
}

// ===========================================================================
// 5. PuncturedPRF (GGM Binary-Tree Punctured PRF) & iO (Circuit Model + SW-PKE)
// ===========================================================================

const GGM_DEPTH: usize = 128; // 128-bit input digest path

#[inline]
fn ggm_prg(seed: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let left = sha256_chunks(&[b"ProofOven::GGM::L::", seed]);
    let right = sha256_chunks(&[b"ProofOven::GGM::R::", seed]);
    (left, right)
}

fn ggm_path_bytes(x: &Value) -> Result<[u8; 16], String> {
    let canonical = value_key_string(x);
    let digest = sha256_chunks(&[b"ProofOven::GGM::path::", canonical.as_bytes()]);
    let mut path = [0u8; 16];
    path.copy_from_slice(&digest[..16]);
    Ok(path)
}

#[inline]
fn path_bit(path: &[u8; 16], depth: usize) -> u8 {
    let byte = path[depth / 8];
    let shift = 7 - (depth % 8);
    (byte >> shift) & 1
}

fn extract_pprf_seed(k: &Value) -> Result<[u8; 32], String> {
    let bytes = match k {
        Value::Bytes(bs) => bs.clone(),
        Value::Map(m) => m
            .get("seed")
            .ok_or("PuncturedPRF key map missing seed")?
            .as_bytes()?,
        _ => return Err("PuncturedPRF expects 32-byte key".to_string()),
    };
    if bytes.len() != 32 {
        return Err(format!("PuncturedPRF key must be 32 bytes, got {}", bytes.len()));
    }
    let mut seed = [0u8; 32];
    seed.copy_from_slice(&bytes);
    Ok(seed)
}

fn pprf_eval_raw(seed: &[u8; 32], path: &[u8; 16]) -> [u8; 32] {
    let mut cur = *seed;
    for d in 0..GGM_DEPTH {
        let (l, r) = ggm_prg(&cur);
        cur = if path_bit(path, d) == 0 { l } else { r };
    }
    cur
}

fn pprf_keygen(rng: &mut impl RngCore) -> Value {
    let mut seed = [0u8; 32];
    rng.fill_bytes(&mut seed);
    Value::Bytes(seed.to_vec())
}

fn pprf_eval(k: &Value, x: &Value) -> Result<Value, String> {
    let seed = extract_pprf_seed(k)?;
    let path = ggm_path_bytes(x)?;
    Ok(Value::Bytes(pprf_eval_raw(&seed, &path).to_vec()))
}

fn pprf_puncture(k: &Value, x_star: &Value) -> Result<Value, String> {
    let seed = extract_pprf_seed(k)?;
    let p_star = ggm_path_bytes(x_star)?;

    let mut copath = Vec::with_capacity(GGM_DEPTH);
    let mut cur = seed;
    for d in 0..GGM_DEPTH {
        let (l, r) = ggm_prg(&cur);
        if path_bit(&p_star, d) == 0 {
            copath.push(Value::Bytes(r.to_vec()));
            cur = l;
        } else {
            copath.push(Value::Bytes(l.to_vec()));
            cur = r;
        }
    }

    let mut kp = BTreeMap::new();
    kp.insert("__type".to_string(), Value::Str("PuncturedPRFKey".to_string()));
    kp.insert("depth".to_string(), Value::Int(GGM_DEPTH as i128));
    kp.insert("punctured_path".to_string(), Value::Bytes(p_star.to_vec()));
    kp.insert("copath".to_string(), Value::List(copath));
    Ok(Value::Map(kp))
}

fn pprf_eval_punctured(k_punct: &Value, x: &Value) -> Result<Value, String> {
    let Value::Map(km) = k_punct else {
        return Err("PuncturedPRF.eval_punctured expects punctured key map".to_string());
    };
    let p_star_vec = km
        .get("punctured_path")
        .ok_or("punctured key missing punctured_path")?
        .as_bytes()?;
    if p_star_vec.len() != 16 {
        return Err("invalid punctured_path length".to_string());
    }
    let mut p_star = [0u8; 16];
    p_star.copy_from_slice(&p_star_vec);
    let Value::List(copath) = km.get("copath").ok_or("punctured key missing copath")? else {
        return Err("punctured key missing copath list".to_string());
    };
    if copath.len() != GGM_DEPTH {
        return Err("invalid copath depth".to_string());
    }

    let path = ggm_path_bytes(x)?;
    // Find the first bit depth where `path` diverges from `p_star`.
    let mut diverge: Option<usize> = None;
    for d in 0..GGM_DEPTH {
        if path_bit(&path, d) != path_bit(&p_star, d) {
            diverge = Some(d);
            break;
        }
    }
    let Some(d0) = diverge else {
        // Punctured point: mathematically uncomputable from copath -> return None (Unit)
        return Ok(Value::Unit);
    };

    let sub_seed_vec = copath[d0].as_bytes()?;
    if sub_seed_vec.len() != 32 {
        return Err("invalid copath node length".to_string());
    }
    let mut cur = [0u8; 32];
    cur.copy_from_slice(&sub_seed_vec);

    for d in (d0 + 1)..GGM_DEPTH {
        let (l, r) = ggm_prg(&cur);
        cur = if path_bit(&path, d) == 0 { l } else { r };
    }
    Ok(Value::Bytes(cur.to_vec()))
}

// --- iO Circuit Obfuscation Model & Sahai–Waters PKE Helper ---

fn io_key_digest(salt: &[u8], x: &Value) -> String {
    let k = value_key_string(x);
    let d = sha256_chunks(&[b"ProofOven::iO::key::", salt, k.as_bytes()]);
    crate::stdlib::text_bytes::hex_encode(&d[..16])
}

fn io_extract_raw_table(spec: &Value) -> Result<Vec<(Value, Value)>, String> {
    match spec {
        Value::Map(m) => {
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ObfuscatedCircuit") {
                return Err("already an obfuscated circuit".to_string());
            }
            if let Some(tbl) = m.get("table") {
                return io_extract_raw_table(tbl);
            }
            let mut pairs = Vec::with_capacity(m.len());
            for (k, v) in m {
                if k.starts_with("__") {
                    continue;
                }
                // Support numeric string keys cleanly as both Int and Str if parsed
                if let Ok(n) = k.parse::<i128>() {
                    pairs.push((Value::Int(n), v.clone()));
                }
                pairs.push((Value::Str(k.clone()), v.clone()));
            }
            Ok(pairs)
        }
        Value::List(xs) => {
            // Check if list of (input, output) 2-tuples/2-lists or indexed output table
            let all_pairs = !xs.is_empty()
                && xs.iter().all(|item| {
                    matches!(item, Value::Tuple(t) if t.len() == 2)
                });
            let mut pairs = Vec::with_capacity(xs.len());
            if all_pairs {
                for item in xs {
                    if let Value::Tuple(t) = item {
                        pairs.push((t[0].clone(), t[1].clone()));
                    }
                }
            } else {
                for (i, item) in xs.iter().enumerate() {
                    pairs.push((Value::Int(i as i128), item.clone()));
                }
            }
            Ok(pairs)
        }
        _ => Err("iO.obfuscate expects a Map or List circuit truth table/spec".to_string()),
    }
}

fn io_obfuscate(tag: &Value, spec: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let tag_str = match tag {
        Value::Str(s) => s.clone(),
        other => other.to_display_string(),
    };
    let pairs = io_extract_raw_table(spec)?;
    let mut salt = [0u8; 32];
    rng.fill_bytes(&mut salt);

    // Canonicalize into salted-key lookup table so two equivalent circuits with different
    // syntactic structures produce indistinguishable obfuscated representations.
    let mut entries = BTreeMap::new();
    for (k, v) in &pairs {
        let dk = io_key_digest(&salt, k);
        entries.insert(dk, v.clone());
    }

    let mut obf = BTreeMap::new();
    obf.insert("__type".to_string(), Value::Str("ObfuscatedCircuit".to_string()));
    obf.insert("tag".to_string(), Value::Str(tag_str));
    obf.insert("salt".to_string(), Value::Bytes(salt.to_vec()));
    obf.insert("size".to_string(), Value::Int(entries.len() as i128));
    obf.insert("entries".to_string(), Value::Map(entries));
    Ok(Value::Map(obf))
}

fn io_eval_any(circuit: &Value, x: &Value) -> Result<Value, String> {
    match circuit {
        Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ObfuscatedCircuit") => {
            let salt = m.get("salt").ok_or("obf missing salt")?.as_bytes()?;
            let Value::Map(entries) = m.get("entries").ok_or("obf missing entries")? else {
                return Err("obf missing entries map".to_string());
            };
            let dk = io_key_digest(&salt, x);
            Ok(entries.get(&dk).cloned().unwrap_or(Value::Unit))
        }
        Value::Map(m) => {
            if let Some(tbl) = m.get("table") {
                return io_eval_any(tbl, x);
            }
            let k_str = match x {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            Ok(m.get(&k_str).cloned().unwrap_or(Value::Unit))
        }
        Value::List(xs) => {
            let all_pairs = !xs.is_empty()
                && xs.iter().all(|item| matches!(item, Value::Tuple(t) if t.len() == 2));
            if all_pairs {
                for item in xs {
                    if let Value::Tuple(t) = item {
                        if values_equal(&t[0], x) {
                            return Ok(t[1].clone());
                        }
                    }
                }
                Ok(Value::Unit)
            } else {
                let idx = x.as_i128()?;
                if idx >= 0 && (idx as usize) < xs.len() {
                    Ok(xs[idx as usize].clone())
                } else {
                    Ok(Value::Unit)
                }
            }
        }
        _ => Err("iO.eval expects an ObfuscatedCircuit or circuit table".to_string()),
    }
}

fn io_check_equiv(c0: &Value, c1: &Value, domain: &Value) -> Result<Value, String> {
    let inputs: Vec<Value> = match domain {
        Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs.clone(),
        Value::Int(n) if *n >= 0 => (0..*n).map(Value::Int).collect(),
        _ => return Err("iO.check_equiv domain must be a list/set of inputs or non-negative int".to_string()),
    };
    for x in &inputs {
        let y0 = io_eval_any(c0, x)?;
        let y1 = io_eval_any(c1, x)?;
        if !values_equal(&y0, &y1) {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}

/// Process-wide opaque evaluator table for Sahai–Waters iO PKE obfuscated programs.
///
/// Maps a one-way SHA-256 handle (`obf_handle`) stored in `SW_PKE_PK` to the private PRF key
/// held strictly inside the opaque obfuscated evaluator. Public keys therefore never contain
/// `sk.prf_key`, and the evaluator only exposes the Sahai–Waters program `r -> (PRG(r), F(k, PRG(r)))`
/// (never raw `k` or arbitrary-tag PRF evaluation).
fn sw_pke_obf_table() -> &'static Mutex<HashMap<[u8; 32], [u8; 32]>> {
    static TABLE: OnceLock<Mutex<HashMap<[u8; 32], [u8; 32]>>> = OnceLock::new();
    TABLE.get_or_init(|| Mutex::new(HashMap::new()))
}

pub(crate) fn sw_pke_register_obf_program(k: &[u8; 32]) -> [u8; 32] {
    let handle = sha256_chunks(&[b"ProofOven::SW-PKE::obf_handle::", k]);
    let mut guard = sw_pke_obf_table().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(handle, *k);
    handle
}

pub(crate) fn sw_pke_has_obf_program(handle: &[u8]) -> Result<[u8; 32], String> {
    if handle.len() != 32 {
        return Err("invalid SW_PKE_PK key".to_string());
    }
    let mut h = [0u8; 32];
    h.copy_from_slice(handle);
    let guard = sw_pke_obf_table().lock().unwrap_or_else(|e| e.into_inner());
    if !guard.contains_key(&h) {
        return Err("invalid SW_PKE_PK key".to_string());
    }
    Ok(h)
}

pub(crate) fn sw_pke_eval_obf_program(handle: &[u8; 32], r: &[u8]) -> Result<([u8; 32], [u8; 32]), String> {
    if r.len() != 16 {
        return Err("SW-PKE obfuscated program expects 16-byte PRG seed".to_string());
    }
    let k = {
        let guard = sw_pke_obf_table().lock().unwrap_or_else(|e| e.into_inner());
        guard
            .get(handle)
            .copied()
            .ok_or_else(|| "invalid SW_PKE_PK key".to_string())?
    };
    // Expanding PRG: 128-bit seed r -> 256-bit tag t = PRG(r), then pad_key = PPRF(k, path(t)).
    let t = sha256_chunks(&[b"ProofOven::SW-PKE::PRG::", r]);
    let t_val = Value::Bytes(t.to_vec());
    let path = ggm_path_bytes(&t_val)?;
    let pad_key = pprf_eval_raw(&k, &path);
    Ok((t, pad_key))
}

/// Sahai–Waters (2014) PKE helper built from Punctured PRF + PRG + opaque iO program handle.
fn io_sw_pke_keygen(rng: &mut impl RngCore) -> Value {
    let mut k = [0u8; 32];
    rng.fill_bytes(&mut k);
    let pk_commit = sha256_chunks(&[b"ProofOven::SW-PKE::pk::", &k]);
    let obf_handle = sw_pke_register_obf_program(&k);

    let mut pk = BTreeMap::new();
    pk.insert("__type".to_string(), Value::Str("SW_PKE_PK".to_string()));
    pk.insert("pk_commit".to_string(), Value::Bytes(pk_commit.to_vec()));
    pk.insert("obf_handle".to_string(), Value::Bytes(obf_handle.to_vec()));

    let mut sk = BTreeMap::new();
    sk.insert("__type".to_string(), Value::Str("SW_PKE_SK".to_string()));
    sk.insert("prf_key".to_string(), Value::Bytes(k.to_vec()));

    Value::Tuple(vec![Value::Map(pk), Value::Map(sk)])
}

fn io_sw_pke_encrypt(pk: &Value, msg: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("iO.sw_pke_encrypt expects pk from iO.sw_pke_keygen".to_string());
    };
    let handle_vec = pm
        .get("obf_handle")
        .ok_or("SW_PKE_PK missing obfuscated PRF program handle")?
        .as_bytes()?;
    let handle = sw_pke_has_obf_program(&handle_vec)?;

    let mut r = [0u8; 16];
    rng.fill_bytes(&mut r);
    let (t, pad_key) = sw_pke_eval_obf_program(&handle, &r)?;
    let t_val = Value::Bytes(t.to_vec());

    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&t[..12]);
    let encoded_msg = encode_typed_msg(msg)?;
    let (body, mac_tag) = aead_seal(&pad_key, &nonce, b"SW-PKE-v1", &t, &encoded_msg);

    let mut ct = BTreeMap::new();
    ct.insert("__type".to_string(), Value::Str("SW_PKE_CT".to_string()));
    ct.insert("t".to_string(), t_val);
    ct.insert("body".to_string(), Value::Bytes(body));
    ct.insert("tag".to_string(), Value::Bytes(mac_tag.to_vec()));
    Ok(Value::Map(ct))
}

fn io_sw_pke_decrypt(sk: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("iO.sw_pke_decrypt expects sk from iO.sw_pke_keygen".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("iO.sw_pke_decrypt expects ct map".to_string());
    };
    let k_vec = sm.get("prf_key").ok_or("SW_PKE_SK missing prf_key")?.as_bytes()?;
    if k_vec.len() != 32 {
        return Ok(Value::Unit);
    }
    let mut k = [0u8; 32];
    k.copy_from_slice(&k_vec);

    let Some(t_val) = cm.get("t") else {
        return Ok(Value::Unit);
    };
    let Ok(t_bytes) = t_val.as_bytes() else {
        return Ok(Value::Unit);
    };
    let Ok(body) = cm.get("body").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(mac_tag) = cm.get("tag").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    if t_bytes.len() != 32 || mac_tag.len() != 32 {
        return Ok(Value::Unit);
    }

    let path = ggm_path_bytes(t_val)?;
    let pad_key = pprf_eval_raw(&k, &path);
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&t_bytes[..12]);
    let Some(pt) = aead_open(&pad_key, &nonce, b"SW-PKE-v1", &t_bytes, &body, &mac_tag) else {
        return Ok(Value::Unit);
    };
    Ok(decode_typed_msg(&pt).unwrap_or(Value::Unit))
}

// ===========================================================================
// 6. VDF (Wesolowski 2019) & TLP (RSW 1996 Time-Lock Puzzle)
// ===========================================================================

const MAX_SEQUENTIAL_SQUARINGS: u64 = 5_000_000;

/// Zero-allocation stack Montgomery arithmetic for odd moduli `3 <= n < 2^128` (`VDF` & `TLP`).
#[derive(Clone, Copy)]
struct Mont128 {
    n: u128,
    n0: u64,
    n1: u64,
    n_prime: u64, // -n0^{-1} mod 2^64
    r2: [u64; 2], // 2^256 mod n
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
    fn mul(&self, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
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

/// Deterministic 128-bit prime challenge `l = H_prime(g, y, T)` for Wesolowski VDF.
fn vdf_challenge_prime(g: &BigInt, y: &BigInt, t: u64) -> BigInt {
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

fn vdf_eval(g_in: &BigInt, t: u64, n: &BigInt) -> Result<Value, String> {
    if *n < BigInt::from(3u32) {
        return Err("VDF.eval requires modulus N >= 3".to_string());
    }
    if t > MAX_SEQUENTIAL_SQUARINGS {
        return Err(format!("VDF.eval T={t} exceeds limit {MAX_SEQUENTIAL_SQUARINGS}"));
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
        let l = vdf_challenge_prime(&g, &y, t);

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

    // 2. Prime challenge l = H_prime(g, y, T)
    let l = vdf_challenge_prime(&g, &y, t);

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

fn vdf_verify(g_in: &BigInt, y_in: &BigInt, pi_in: &BigInt, t: u64, n: &BigInt) -> Result<Value, String> {
    if *n < BigInt::from(3u32) {
        return Err("VDF.verify requires modulus N >= 3".to_string());
    }
    if y_in.is_negative() || y_in >= n || pi_in.is_negative() || pi_in >= n {
        return Ok(Value::Bool(false));
    }
    let g = mod_norm(g_in, n);
    let l = vdf_challenge_prime(&g, y_in, t);

    // Fast O(log T) verification: pi^l * g^(2^T mod l) == y (mod N)
    let r = mod_pow_big(&BigInt::from(2u32), &BigInt::from(t), &l)?;
    let pi_l = mod_pow_big(pi_in, &l, n)?;
    let g_r = mod_pow_big(&g, &r, n)?;
    let lhs = (pi_l * g_r) % n;
    Ok(Value::Bool(lhs == *y_in))
}

fn tlp_setup(p: &BigInt, q: &BigInt) -> Result<Value, String> {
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

fn tlp_lock(
    msg: &Value,
    t: u64,
    n: &BigInt,
    phi_opt: Option<&BigInt>,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    if *n < BigInt::from(15u32) {
        return Err("TLP.lock requires composite modulus N >= 15".to_string());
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

fn tlp_unlock(a_in: &BigInt, c_enc: &[u8], t: u64, n: &BigInt) -> Result<Value, String> {
    if *n < BigInt::from(15u32) {
        return Err("TLP.unlock requires modulus N >= 15".to_string());
    }
    if t > MAX_SEQUENTIAL_SQUARINGS {
        return Err(format!("TLP.unlock T={t} exceeds limit {MAX_SEQUENTIAL_SQUARINGS}"));
    }
    let a = mod_norm(a_in, n);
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

fn tlp_trapdoor_unlock(
    a_in: &BigInt,
    c_enc: &[u8],
    t: u64,
    n: &BigInt,
    phi_n: &BigInt,
) -> Result<Value, String> {
    if *n < BigInt::from(15u32) || *phi_n < BigInt::from(2u32) {
        return Err("TLP.trapdoor_unlock requires valid N and phi_N".to_string());
    }
    let a = mod_norm(a_in, n);
    let e = mod_pow_big(&BigInt::from(2u32), &BigInt::from(t), phi_n)?;
    let k_int = mod_pow_big(&a, &e, n)?;
    Ok(tlp_open_with_k(&a, c_enc, t, n, &k_int))
}

// ===========================================================================
// 7. FROST (2-Round Commitment-Binding Threshold Schnorr) & AdaptorSig
// ===========================================================================

const FROST_GROUP_COMM_CACHE_CAP: usize = 64;

thread_local! {
    static FROST_GROUP_COMM_CACHE: RefCell<HashMap<[u8; 32], Value>> = RefCell::new(HashMap::with_capacity(16));
}

fn frost_keygen(t: usize, n: usize, rng: &mut impl RngCore) -> Result<Value, String> {
    if t == 0 || t > n || n > 64 {
        return Err("FROST.keygen(t, n) requires 1 <= t <= n <= 64".to_string());
    }
    let l = ristretto_order();

    let mut coeffs = Vec::with_capacity(t);
    coeffs.push(sample_ristretto_scalar_nonzero(rng)); // secret a_0
    for _ in 1..t {
        coeffs.push(sample_ristretto_scalar_nonzero(rng));
    }
    let mut s_list = Vec::with_capacity(n);
    let mut pts = Vec::with_capacity(n + 1);
    pts.push(EdPoint::mul_base(&coeffs[0]));
    for i in 1..=n {
        let x_i = BigInt::from(i as i128);
        let s_i = poly_eval_mod(&coeffs, &x_i, &l);
        pts.push(EdPoint::mul_base(&s_i));
        s_list.push(s_i);
    }
    let mut pk_vals = EdPoint::batch_to_values(&pts);
    let group_pk = pk_vals.remove(0);

    let mut shares = Vec::with_capacity(n);
    for (idx0, (s_i, pk_i)) in s_list.into_iter().zip(pk_vals.into_iter()).enumerate() {
        let mut sh = BTreeMap::new();
        sh.insert("__type".to_string(), Value::Str("FROSTShare".to_string()));
        sh.insert("id".to_string(), Value::Int((idx0 + 1) as i128));
        sh.insert("secret".to_string(), bigint_to_value(s_i));
        sh.insert("pk".to_string(), pk_i);
        sh.insert("group_pk".to_string(), group_pk.clone());
        sh.insert("t".to_string(), Value::Int(t as i128));
        sh.insert("n".to_string(), Value::Int(n as i128));
        shares.push(Value::Map(sh));
    }

    Ok(Value::Tuple(vec![group_pk, Value::List(shares)]))
}

fn frost_nonce_commit(share: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let Value::Map(sm) = share else {
        return Err("FROST.nonce_commit expects share map".to_string());
    };
    let id = sm.get("id").ok_or("FROST share missing id")?.as_i128()?;
    let d = sample_ristretto_scalar_nonzero(rng);
    let e = sample_ristretto_scalar_nonzero(rng);
    let mut pts = EdPoint::batch_to_values(&[EdPoint::mul_base(&d), EdPoint::mul_base(&e)]);
    let big_e = pts.pop().unwrap();
    let big_d = pts.pop().unwrap();

    let mut nonces = BTreeMap::new();
    nonces.insert("__type".to_string(), Value::Str("FROSTNonces".to_string()));
    nonces.insert("id".to_string(), Value::Int(id));
    nonces.insert("d".to_string(), bigint_to_value(d));
    nonces.insert("e".to_string(), bigint_to_value(e));

    let mut comm = BTreeMap::new();
    comm.insert("__type".to_string(), Value::Str("FROSTComm".to_string()));
    comm.insert("id".to_string(), Value::Int(id));
    comm.insert("D".to_string(), big_d);
    comm.insert("E".to_string(), big_e);

    Ok(Value::Tuple(vec![Value::Map(nonces), Value::Map(comm)]))
}

struct ParsedFrostComm {
    id: i128,
    big_d: Value,
    big_e: Value,
    d_bytes: Vec<u8>,
    e_bytes: Vec<u8>,
}

fn parse_frost_comms(all_comms: &Value) -> Result<Vec<ParsedFrostComm>, String> {
    let xs = match all_comms {
        Value::List(xs) | Value::Tuple(xs) => xs,
        _ => return Err("FROST all_comms must be a list of commitments".to_string()),
    };
    if xs.is_empty() {
        return Err("FROST all_comms must be non-empty".to_string());
    }
    let mut parsed = Vec::with_capacity(xs.len());
    for item in xs {
        let Value::Map(cm) = item else {
            return Err("each FROST commitment must be a map".to_string());
        };
        let id = cm.get("id").ok_or("comm missing id")?.as_i128()?;
        let big_d = cm.get("D").ok_or("comm missing D")?.clone();
        let big_e = cm.get("E").ok_or("comm missing E")?.clone();
        if !ec_is_on_curve(&big_d)? || !ec_is_on_curve(&big_e)? {
            return Err("FROST commitment point is not on Ristretto255".to_string());
        }
        let d_bytes = ec_point_to_bytes(&big_d)?;
        let e_bytes = ec_point_to_bytes(&big_e)?;
        parsed.push(ParsedFrostComm {
            id,
            big_d,
            big_e,
            d_bytes,
            e_bytes,
        });
    }
    parsed.sort_by_key(|c| c.id);
    for w in parsed.windows(2) {
        if w[0].id == w[1].id {
            return Err(format!("duplicate participant id {} in FROST commitments", w[0].id));
        }
    }
    Ok(parsed)
}

fn frost_encode_comms(comms: &[ParsedFrostComm]) -> Vec<u8> {
    let mut out = Vec::with_capacity(comms.len() * 72);
    for c in comms {
        out.extend_from_slice(&(c.id as u64).to_be_bytes());
        out.extend_from_slice(&c.d_bytes);
        out.extend_from_slice(&c.e_bytes);
    }
    out
}

fn frost_binding_factor(id: i128, msg: &[u8], encoded_comms: &[u8]) -> BigInt {
    let mut buf = Vec::with_capacity(12 + msg.len() + encoded_comms.len());
    buf.extend_from_slice(&(id as u64).to_be_bytes());
    buf.extend_from_slice(&(msg.len() as u32).to_be_bytes());
    buf.extend_from_slice(msg);
    buf.extend_from_slice(encoded_comms);
    hash_to_ristretto_scalar(b"ProofOven::FROST::rho", &buf)
}

fn frost_group_commitment(comms: &[ParsedFrostComm], msg: &[u8]) -> Result<Value, String> {
    let encoded_comms = frost_encode_comms(comms);
    let cache_key = sha256_chunks(&[
        b"ProofOven::FROST::Rcache::",
        &(msg.len() as u32).to_be_bytes(),
        msg,
        &encoded_comms,
    ]);
    if let Some(hit) = FROST_GROUP_COMM_CACHE.with(|c| c.borrow().get(&cache_key).cloned()) {
        return Ok(hit);
    }
    let mut r_acc = EdPoint::ID;
    for c in comms {
        let rho_j = frost_binding_factor(c.id, msg, &encoded_comms);
        let d_pt = EdPoint::from_value(&c.big_d)?;
        let e_pt = EdPoint::from_value(&c.big_e)?;
        r_acc = r_acc.add(d_pt).add(e_pt.mul_scalar(&rho_j));
    }
    let res = r_acc.to_value();
    FROST_GROUP_COMM_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= FROST_GROUP_COMM_CACHE_CAP {
            map.clear();
        }
        map.insert(cache_key, res.clone());
    });
    Ok(res)
}

fn frost_schnorr_challenge(r_pt: &Value, group_pk: &Value, msg: &[u8]) -> Result<BigInt, String> {
    let r_bytes = ec_point_to_bytes(r_pt)?;
    let pk_bytes = ec_point_to_bytes(group_pk)?;
    let mut buf = Vec::with_capacity(r_bytes.len() + pk_bytes.len() + msg.len() + 4);
    buf.extend_from_slice(&r_bytes);
    buf.extend_from_slice(&pk_bytes);
    buf.extend_from_slice(&(msg.len() as u32).to_be_bytes());
    buf.extend_from_slice(msg);
    Ok(hash_to_ristretto_scalar(b"ProofOven::FROST::chal", &buf))
}

fn frost_lagrange_coeff(id: i128, all_ids: &[i128], l: &BigInt) -> Result<BigInt, String> {
    let x_i = BigInt::from(id);
    let mut num = BigInt::one();
    let mut den = BigInt::one();
    for &j in all_ids {
        if j != id {
            let x_j = BigInt::from(j);
            num = mod_norm(&(num * &x_j), l);
            den = mod_norm(&(den * (&x_j - &x_i)), l);
        }
    }
    let den_inv = mod_inv_big(&den, l)?;
    Ok(mod_norm(&(num * den_inv), l))
}

fn frost_sign_share(
    share: &Value,
    nonces: &Value,
    all_comms: &Value,
    msg_val: &Value,
) -> Result<Value, String> {
    let Value::Map(sm) = share else {
        return Err("FROST.sign_share expects share map".to_string());
    };
    let Value::Map(nm) = nonces else {
        return Err("FROST.sign_share expects nonces map".to_string());
    };
    let id = sm.get("id").ok_or("share missing id")?.as_i128()?;
    let n_id = nm.get("id").ok_or("nonces missing id")?.as_i128()?;
    if id != n_id {
        return Err("FROST.sign_share: share id and nonces id mismatch".to_string());
    }
    let s_i = value_to_bigint(sm.get("secret").ok_or("share missing secret")?)?;
    let group_pk = sm.get("group_pk").ok_or("share missing group_pk")?;
    let d_i = value_to_bigint(nm.get("d").ok_or("nonces missing d")?)?;
    let e_i = value_to_bigint(nm.get("e").ok_or("nonces missing e")?)?;

    let comms = parse_frost_comms(all_comms)?;
    let all_ids: Vec<i128> = comms.iter().map(|c| c.id).collect();
    if !all_ids.contains(&id) {
        return Err(format!("FROST.sign_share: signer {id} not present in all_comms"));
    }

    let msg = value_to_bytes_compact(msg_val)?;
    let encoded_comms = frost_encode_comms(&comms);
    let l = ristretto_order();

    let rho_i = frost_binding_factor(id, &msg, &encoded_comms);
    let r_pt = frost_group_commitment(&comms, &msg)?;
    let c = frost_schnorr_challenge(&r_pt, group_pk, &msg)?;
    let lambda_i = frost_lagrange_coeff(id, &all_ids, &l)?;

    // z_i = d_i + rho_i * e_i + lambda_i * s_i * c (mod l)
    let z_i = mod_norm(&(d_i + rho_i * e_i + lambda_i * s_i * c), &l);

    let mut psig = BTreeMap::new();
    psig.insert("__type".to_string(), Value::Str("FROSTPartialSig".to_string()));
    psig.insert("id".to_string(), Value::Int(id));
    psig.insert("z_i".to_string(), bigint_to_value(z_i));
    Ok(Value::Map(psig))
}

fn frost_aggregate(all_comms: &Value, shares_z: &Value, msg_val: &Value) -> Result<Value, String> {
    let comms = parse_frost_comms(all_comms)?;
    let msg = value_to_bytes_compact(msg_val)?;
    let r_pt = frost_group_commitment(&comms, &msg)?;

    let zs = match shares_z {
        Value::List(xs) | Value::Tuple(xs) => xs,
        _ => return Err("FROST.aggregate expects a list of partial signatures".to_string()),
    };
    let l = ristretto_order();
    let mut z_acc = BigInt::zero();
    for item in zs {
        let z_i = match item {
            Value::Map(m) => value_to_bigint(m.get("z_i").ok_or("partial sig missing z_i")?)?,
            other => value_to_bigint(other)?,
        };
        z_acc = mod_norm(&(z_acc + z_i), &l);
    }

    Ok(Value::Tuple(vec![r_pt, bigint_to_value(z_acc)]))
}

fn unpack_schnorr_sig(sig: &Value) -> Result<(Value, BigInt), String> {
    match sig {
        Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
            Ok((t[0].clone(), value_to_bigint(&t[1])?))
        }
        Value::Map(m) => {
            let r = m.get("R").ok_or("signature missing R")?.clone();
            let z = value_to_bigint(
                m.get("z")
                    .or_else(|| m.get("s"))
                    .ok_or("signature missing z/s")?,
            )?;
            Ok((r, z))
        }
        _ => Err("signature must be (R, z) tuple".to_string()),
    }
}

fn frost_verify(group_pk: &Value, msg_val: &Value, sig: &Value) -> Result<Value, String> {
    if !ec_is_on_curve(group_pk).unwrap_or(false) {
        return Ok(Value::Bool(false));
    }
    let Ok((r_pt, z)) = unpack_schnorr_sig(sig) else {
        return Ok(Value::Bool(false));
    };
    if !ec_is_on_curve(&r_pt).unwrap_or(false) {
        return Ok(Value::Bool(false));
    }
    let msg = value_to_bytes_compact(msg_val)?;
    let c = frost_schnorr_challenge(&r_pt, group_pk, &msg)?;
    let g = curve_generator("Ristretto255");
    let lhs = ec_scalar_mul(&g, &z)?;
    let c_pk = ec_scalar_mul(group_pk, &c)?;
    let rhs = ec_add(&r_pt, &c_pk)?;
    Ok(Value::Bool(ec_points_equal(&lhs, &rhs)))
}

// --- Schnorr Adaptor Signatures over Ristretto255 ---

fn adaptor_challenge(r_adapted: &Value, pk: &Value, msg: &[u8]) -> Result<BigInt, String> {
    let r_bytes = ec_point_to_bytes(r_adapted)?;
    let pk_bytes = ec_point_to_bytes(pk)?;
    let mut buf = Vec::with_capacity(r_bytes.len() + pk_bytes.len() + msg.len() + 4);
    buf.extend_from_slice(&r_bytes);
    buf.extend_from_slice(&pk_bytes);
    buf.extend_from_slice(&(msg.len() as u32).to_be_bytes());
    buf.extend_from_slice(msg);
    Ok(hash_to_ristretto_scalar(b"ProofOven::AdaptorSig::chal", &buf))
}

fn adaptor_keygen(rng: &mut impl RngCore) -> Result<Value, String> {
    let g = curve_generator("Ristretto255");
    let sk = sample_ristretto_scalar_nonzero(rng);
    let pk = ec_scalar_mul(&g, &sk)?;
    Ok(Value::Tuple(vec![bigint_to_value(sk), pk]))
}

fn adaptor_pre_sign(
    sk_val: &Value,
    stmt_t: &Value,
    msg_val: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    if !ec_is_on_curve(stmt_t)? {
        return Err("AdaptorSig.pre_sign stmt_T must be a valid Ristretto255 point".to_string());
    }
    let sk = value_to_bigint(sk_val)?;
    let g = curve_generator("Ristretto255");
    let pk = ec_scalar_mul(&g, &sk)?;
    let k = sample_ristretto_scalar_nonzero(rng);
    let r_pt = ec_scalar_mul(&g, &k)?;
    let r_adapted = ec_add(&r_pt, stmt_t)?;

    let msg = value_to_bytes_compact(msg_val)?;
    let c = adaptor_challenge(&r_adapted, &pk, &msg)?;
    let l = ristretto_order();
    let s_hat = mod_norm(&(k + c * sk), &l);

    let mut psig = BTreeMap::new();
    psig.insert("__type".to_string(), Value::Str("AdaptorPreSig".to_string()));
    psig.insert("R".to_string(), r_pt);
    psig.insert("T".to_string(), stmt_t.clone());
    psig.insert("s_hat".to_string(), bigint_to_value(s_hat));
    Ok(Value::Map(psig))
}

fn unpack_adaptor_presig(pre_sig: &Value) -> Result<(Value, Value, BigInt), String> {
    match pre_sig {
        Value::Map(m) => {
            let r = m.get("R").ok_or("pre_sig missing R")?.clone();
            let t = m.get("T").ok_or("pre_sig missing T")?.clone();
            let s_hat = value_to_bigint(m.get("s_hat").ok_or("pre_sig missing s_hat")?)?;
            Ok((r, t, s_hat))
        }
        Value::Tuple(xs) | Value::List(xs) if xs.len() == 3 => {
            Ok((xs[0].clone(), xs[1].clone(), value_to_bigint(&xs[2])?))
        }
        _ => Err("pre_sig must be AdaptorPreSig map or (R, T, s_hat) tuple".to_string()),
    }
}

fn adaptor_pre_verify(
    pk: &Value,
    stmt_t: &Value,
    msg_val: &Value,
    pre_sig: &Value,
) -> Result<Value, String> {
    if !ec_is_on_curve(pk).unwrap_or(false) || !ec_is_on_curve(stmt_t).unwrap_or(false) {
        return Ok(Value::Bool(false));
    }
    let Ok((r_pt, t_pt, s_hat)) = unpack_adaptor_presig(pre_sig) else {
        return Ok(Value::Bool(false));
    };
    if !ec_is_on_curve(&r_pt).unwrap_or(false) || !ec_points_equal(&t_pt, stmt_t) {
        return Ok(Value::Bool(false));
    }
    let r_adapted = ec_add(&r_pt, stmt_t)?;
    let msg = value_to_bytes_compact(msg_val)?;
    let c = adaptor_challenge(&r_adapted, pk, &msg)?;

    let g = curve_generator("Ristretto255");
    let lhs = ec_scalar_mul(&g, &s_hat)?;
    let c_pk = ec_scalar_mul(pk, &c)?;
    let rhs = ec_add(&r_pt, &c_pk)?;
    Ok(Value::Bool(ec_points_equal(&lhs, &rhs)))
}

fn adaptor_adapt(pre_sig: &Value, witness_t_val: &Value) -> Result<Value, String> {
    let (r_pt, stmt_t, s_hat) = unpack_adaptor_presig(pre_sig)?;
    let t = value_to_bigint(witness_t_val)?;
    let l = ristretto_order();
    let r_adapted = ec_add(&r_pt, &stmt_t)?;
    let s = mod_norm(&(s_hat + t), &l);
    Ok(Value::Tuple(vec![r_adapted, bigint_to_value(s)]))
}

fn adaptor_verify(pk: &Value, msg_val: &Value, sig: &Value) -> Result<Value, String> {
    if !ec_is_on_curve(pk).unwrap_or(false) {
        return Ok(Value::Bool(false));
    }
    let Ok((r_adapted, s)) = unpack_schnorr_sig(sig) else {
        return Ok(Value::Bool(false));
    };
    if !ec_is_on_curve(&r_adapted).unwrap_or(false) {
        return Ok(Value::Bool(false));
    }
    let msg = value_to_bytes_compact(msg_val)?;
    let c = adaptor_challenge(&r_adapted, pk, &msg)?;
    let g = curve_generator("Ristretto255");
    let lhs = ec_scalar_mul(&g, &s)?;
    let c_pk = ec_scalar_mul(pk, &c)?;
    let rhs = ec_add(&r_adapted, &c_pk)?;
    Ok(Value::Bool(ec_points_equal(&lhs, &rhs)))
}

fn adaptor_extract(pre_sig: &Value, sig: &Value) -> Result<Value, String> {
    let (_, _, s_hat) = unpack_adaptor_presig(pre_sig)?;
    let (_, s) = unpack_schnorr_sig(sig)?;
    let l = ristretto_order();
    let t = mod_norm(&(s - s_hat), &l);
    Ok(bigint_to_value(t))
}

// ===========================================================================
// 8. PathORAM (Stefanov et al. 2013 Binary-Tree Path ORAM)
// ===========================================================================

fn sample_usize_below(bound: usize, rng: &mut impl RngCore) -> usize {
    if bound <= 1 {
        return 0;
    }
    let mut b = [0u8; 8];
    rng.fill_bytes(&mut b);
    (u64::from_le_bytes(b) as usize) % bound
}

/// 1-indexed binary heap node on the path to `leaf` (0-indexed in `0..num_leaves`) at `level`
/// (`0` = root, `height` = leaf).
#[inline]
fn oram_path_node(leaf: usize, level: usize, height: usize) -> usize {
    let leaf_node = (1usize << height) + leaf;
    leaf_node >> (height - level)
}

fn oram_init(num_blocks: usize, bucket_size: usize, rng: &mut impl RngCore) -> Result<Value, String> {
    if num_blocks == 0 || num_blocks > 4096 {
        return Err("PathORAM.init requires 1 <= num_blocks <= 4096".to_string());
    }
    if bucket_size == 0 || bucket_size > 64 {
        return Err("PathORAM.init requires 1 <= bucket_size <= 64".to_string());
    }
    let mut height = 1usize;
    while (1usize << height) < num_blocks {
        height += 1;
    }
    let num_leaves = 1usize << height;
    let total_nodes = (1usize << (height + 1)) - 1;

    let mut pos_map = Vec::with_capacity(num_blocks);
    for _ in 0..num_blocks {
        pos_map.push(Value::Int(sample_usize_below(num_leaves, rng) as i128));
    }
    let tree = vec![Value::List(Vec::new()); total_nodes];

    let mut state = BTreeMap::new();
    state.insert("__type".to_string(), Value::Str("PathORAMState".to_string()));
    state.insert("num_blocks".to_string(), Value::Int(num_blocks as i128));
    state.insert("bucket_size".to_string(), Value::Int(bucket_size as i128));
    state.insert("height".to_string(), Value::Int(height as i128));
    state.insert("num_leaves".to_string(), Value::Int(num_leaves as i128));
    state.insert("pos_map".to_string(), Value::List(pos_map));
    state.insert("tree".to_string(), Value::List(tree));
    state.insert("stash".to_string(), Value::List(Vec::new()));
    Ok(Value::Map(state))
}

fn oram_access(
    state: &Value,
    op_val: &Value,
    addr_i: i128,
    data: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(sm) = state else {
        return Err("PathORAM.access expects state map from PathORAM.init".to_string());
    };
    let op = op_val.as_str()?.to_ascii_lowercase();
    if op != "read" && op != "write" {
        return Err(format!("PathORAM.access op must be \"read\" or \"write\", got \"{op}\""));
    }
    let num_blocks = sm.get("num_blocks").ok_or("missing num_blocks")?.as_i128()? as usize;
    let bucket_size = sm.get("bucket_size").ok_or("missing bucket_size")?.as_i128()? as usize;
    let height = sm.get("height").ok_or("missing height")?.as_i128()? as usize;
    let num_leaves = sm.get("num_leaves").ok_or("missing num_leaves")?.as_i128()? as usize;

    if addr_i < 0 || (addr_i as usize) >= num_blocks {
        return Err(format!(
            "PathORAM.access addr {addr_i} out of bounds 0..{num_blocks}"
        ));
    }
    let addr = addr_i as usize;

    let Value::List(pm_vals) = sm.get("pos_map").ok_or("missing pos_map")? else {
        return Err("invalid pos_map".to_string());
    };
    let old_leaf = pm_vals
        .get(addr)
        .ok_or("pos_map missing addr")?
        .as_i128()? as usize;
    let new_leaf = sample_usize_below(num_leaves, rng);
    let mut new_pos_map = pm_vals.clone();
    new_pos_map[addr] = Value::Int(new_leaf as i128);

    let Value::List(tree_vals) = sm.get("tree").ok_or("missing tree")? else {
        return Err("invalid tree".to_string());
    };
    let mut new_tree = tree_vals.clone();

    let Value::List(stash_vals) = sm.get("stash").ok_or("missing stash")? else {
        return Err("invalid stash".to_string());
    };
    let mut stash: Vec<(usize, Value)> = Vec::with_capacity(stash_vals.len() + (height + 1) * bucket_size);
    for entry in stash_vals {
        match entry {
            Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                stash.push((t[0].as_i128()? as usize, t[1].clone()));
            }
            _ => return Err("invalid stash entry".to_string()),
        }
    }

    // Step 2: Read only the (height + 1) buckets along path P(old_leaf) into stash
    let mut leaf_path = Vec::with_capacity(height + 1);
    for level in 0..=height {
        let node = oram_path_node(old_leaf, level, height);
        leaf_path.push(Value::Int(node as i128));
        let bkt_val = std::mem::replace(&mut new_tree[node - 1], Value::List(Vec::new()));
        let Value::List(entries) = bkt_val else {
            return Err("invalid tree bucket".to_string());
        };
        for entry in entries {
            match entry {
                Value::Tuple(mut t) | Value::List(mut t) if t.len() == 2 => {
                    let b_val = t.pop().unwrap();
                    let b_addr = t.pop().unwrap().as_i128()? as usize;
                    stash.push((b_addr, b_val));
                }
                _ => return Err("invalid bucket block entry".to_string()),
            }
        }
    }

    // Step 3: Read (and optionally update) target block in stash
    let mut read_val = Value::Unit;
    let mut found_idx = None;
    for (i, (b_addr, b_val)) in stash.iter().enumerate() {
        if *b_addr == addr {
            read_val = b_val.clone();
            found_idx = Some(i);
            break;
        }
    }
    if op == "write" {
        if let Some(idx) = found_idx {
            stash[idx].1 = data.clone();
        } else {
            stash.push((addr, data.clone()));
        }
        read_val = data.clone();
    }

    // Step 4: Bottom-up greedy eviction along P(old_leaf), levels l = height down to 0
    for level in (0..=height).rev() {
        let node = oram_path_node(old_leaf, level, height);
        let mut kept = Vec::with_capacity(stash.len());
        let mut placed = Vec::with_capacity(bucket_size);
        for (b_addr, b_val) in stash {
            let b_leaf = new_pos_map[b_addr].as_i128()? as usize;
            if placed.len() < bucket_size && oram_path_node(b_leaf, level, height) == node {
                placed.push(Value::Tuple(vec![Value::Int(b_addr as i128), b_val]));
            } else {
                kept.push((b_addr, b_val));
            }
        }
        new_tree[node - 1] = Value::List(placed);
        stash = kept;
    }

    let stash_size = stash.len();
    let new_stash = stash
        .into_iter()
        .map(|(a, v)| Value::Tuple(vec![Value::Int(a as i128), v]))
        .collect();

    let mut new_state = BTreeMap::new();
    new_state.insert("__type".to_string(), Value::Str("PathORAMState".to_string()));
    new_state.insert("num_blocks".to_string(), Value::Int(num_blocks as i128));
    new_state.insert("bucket_size".to_string(), Value::Int(bucket_size as i128));
    new_state.insert("height".to_string(), Value::Int(height as i128));
    new_state.insert("num_leaves".to_string(), Value::Int(num_leaves as i128));
    new_state.insert("pos_map".to_string(), Value::List(new_pos_map));
    new_state.insert("tree".to_string(), Value::List(new_tree));
    new_state.insert("stash".to_string(), Value::List(new_stash));

    Ok(Value::Tuple(vec![
        Value::Map(new_state),
        read_val,
        Value::List(leaf_path),
        Value::Int(stash_size as i128),
    ]))
}

// ===========================================================================
// Builtin Dispatch Entry Point
// ===========================================================================

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        // --- TraitorTracing ---
        "TraitorTracing.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("TraitorTracing.setup(n) expects 1 argument".to_string());
            }
            let n = pos_args[0].as_i128()?;
            if n <= 0 {
                return Err("TraitorTracing.setup(n) requires n >= 1".to_string());
            }
            tt_setup(n as usize, &mut session.rng)
        })(),
        "TraitorTracing.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.keygen(msk, idx) expects 2 arguments".to_string());
            }
            let idx = pos_args[1].as_i128()?;
            if idx <= 0 {
                return Err("TraitorTracing.keygen idx must be >= 1".to_string());
            }
            tt_keygen(&pos_args[0], idx as usize)
        })(),
        "TraitorTracing.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.encrypt(pk, msg) expects 2 arguments".to_string());
            }
            tt_encrypt_index_inner(&pos_args[0], &pos_args[1], 1, &mut session.rng)
        })(),
        "TraitorTracing.encrypt_index" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.encrypt_index(pk, msg, cutoff_i) expects 3 arguments".to_string(),
                );
            }
            let cutoff = pos_args[2].as_i128()?;
            if cutoff <= 0 {
                return Err("TraitorTracing.encrypt_index cutoff_i must be >= 1".to_string());
            }
            tt_encrypt_index_inner(&pos_args[0], &pos_args[1], cutoff as usize, &mut session.rng)
        })(),
        "TraitorTracing.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            tt_decrypt_inner(&pos_args[0], &pos_args[1])
        })(),
        "TraitorTracing.trace_keys" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.trace_keys(pk, msk, traitor_sks) expects 3 arguments".to_string(),
                );
            }
            tt_trace_keys(&pos_args[0], &pos_args[1], &pos_args[2], &mut session.rng)
        })(),

        // --- BroadcastEnc ---
        "BroadcastEnc.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("BroadcastEnc.setup(n) expects 1 argument".to_string());
            }
            let n = pos_args[0].as_i128()?;
            if n <= 0 {
                return Err("BroadcastEnc.setup(n) requires n >= 1".to_string());
            }
            bc_setup(n as usize, &mut session.rng)
        })(),
        "BroadcastEnc.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("BroadcastEnc.keygen(msk, user_id) expects 2 arguments".to_string());
            }
            let uid = pos_args[1].as_i128()?;
            if uid <= 0 {
                return Err("BroadcastEnc.keygen user_id must be >= 1".to_string());
            }
            bc_keygen(&pos_args[0], uid as usize)
        })(),
        "BroadcastEnc.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.encrypt(pk, recipient_set, msg) expects 3 arguments".to_string(),
                );
            }
            bc_encrypt(&pos_args[0], &pos_args[1], &pos_args[2], &mut session.rng)
        })(),
        "BroadcastEnc.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.decrypt(sk_i, recipient_set, ct) expects 3 arguments".to_string(),
                );
            }
            bc_decrypt(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),

        // --- IPFE ---
        "IPFE.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("IPFE.setup(dim) expects 1 argument".to_string());
            }
            let dim = pos_args[0].as_i128()?;
            if dim <= 0 {
                return Err("IPFE.setup(dim) requires dim >= 1".to_string());
            }
            ipfe_setup(dim as usize, &mut session.rng)
        })(),
        "IPFE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.keygen(msk, y_vec) expects 2 arguments".to_string());
            }
            ipfe_keygen(&pos_args[0], &pos_args[1])
        })(),
        "IPFE.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.encrypt(pk, x_vec) expects 2 arguments".to_string());
            }
            ipfe_encrypt(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "IPFE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.decrypt(sk_y, ct) expects 2 arguments".to_string());
            }
            ipfe_decrypt(&pos_args[0], &pos_args[1])
        })(),

        // --- ABE ---
        "ABE.setup" => (|| {
            if !pos_args.is_empty() {
                return Err("ABE.setup() expects 0 arguments".to_string());
            }
            abe_setup(&mut session.rng)
        })(),
        "ABE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.keygen(msk, attrs) expects 2 arguments".to_string());
            }
            abe_keygen(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "ABE.encrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "ABE.encrypt(pk, required_attrs, threshold, msg) expects 4 arguments"
                        .to_string(),
                );
            }
            let thr = pos_args[2].as_i128()?;
            if thr <= 0 {
                return Err("ABE.encrypt threshold must be >= 1".to_string());
            }
            abe_encrypt(&pos_args[0], &pos_args[1], thr as usize, &pos_args[3], &mut session.rng)
        })(),
        "ABE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            abe_decrypt(&pos_args[0], &pos_args[1])
        })(),

        // --- PuncturedPRF ---
        "PuncturedPRF.keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("PuncturedPRF.keygen() expects 0 arguments".to_string());
            }
            Ok(pprf_keygen(&mut session.rng))
        })(),
        "PuncturedPRF.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.eval(k, x) expects 2 arguments".to_string());
            }
            pprf_eval(&pos_args[0], &pos_args[1])
        })(),
        "PuncturedPRF.puncture" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.puncture(k, x_star) expects 2 arguments".to_string());
            }
            pprf_puncture(&pos_args[0], &pos_args[1])
        })(),
        "PuncturedPRF.eval_punctured" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "PuncturedPRF.eval_punctured(k_punct, x) expects 2 arguments".to_string(),
                );
            }
            pprf_eval_punctured(&pos_args[0], &pos_args[1])
        })(),

        // --- iO ---
        "iO.obfuscate" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.obfuscate(tag, table_or_spec) expects 2 arguments".to_string());
            }
            io_obfuscate(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "iO.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.eval(obf, x) expects 2 arguments".to_string());
            }
            io_eval_any(&pos_args[0], &pos_args[1])
        })(),
        "iO.check_equiv" => (|| {
            if pos_args.len() != 3 {
                return Err("iO.check_equiv(c0, c1, domain) expects 3 arguments".to_string());
            }
            io_check_equiv(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),
        "iO.sw_pke_keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("iO.sw_pke_keygen() expects 0 arguments".to_string());
            }
            Ok(io_sw_pke_keygen(&mut session.rng))
        })(),
        "iO.sw_pke_encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_encrypt(pk, msg) expects 2 arguments".to_string());
            }
            io_sw_pke_encrypt(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "iO.sw_pke_decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_decrypt(sk, ct) expects 2 arguments".to_string());
            }
            io_sw_pke_decrypt(&pos_args[0], &pos_args[1])
        })(),

        // --- VDF ---
        "VDF.eval" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.eval(g, T, N) expects 3 arguments".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("VDF.eval T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[2])?;
            vdf_eval(&g, t, &n)
        })(),
        "VDF.verify" => (|| {
            if pos_args.len() != 5 {
                return Err("VDF.verify(g, y, pi, T, N) expects 5 arguments".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let y = value_to_bigint(&pos_args[1])?;
            let pi = value_to_bigint(&pos_args[2])?;
            let t = value_to_bigint(&pos_args[3])?
                .to_u64()
                .ok_or("VDF.verify T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[4])?;
            vdf_verify(&g, &y, &pi, t, &n)
        })(),
        "VDF.challenge_prime" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.challenge_prime(g, y, T) expects 3 arguments".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let y = value_to_bigint(&pos_args[1])?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("VDF.challenge_prime T must be a non-negative u64")?;
            Ok(bigint_to_value(vdf_challenge_prime(&g, &y, t)))
        })(),

        // --- TLP ---
        "TLP.setup" => (|| {
            if pos_args.len() != 2 {
                return Err("TLP.setup(p, q) expects 2 arguments".to_string());
            }
            let p = value_to_bigint(&pos_args[0])?;
            let q = value_to_bigint(&pos_args[1])?;
            tlp_setup(&p, &q)
        })(),
        "TLP.lock" => (|| {
            if pos_args.len() != 3 && pos_args.len() != 4 {
                return Err("TLP.lock(msg, T, N, phi_N?) expects 3 or 4 arguments".to_string());
            }
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("TLP.lock T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[2])?;
            let phi_opt = pos_args.get(3).map(value_to_bigint).transpose()?;
            tlp_lock(&pos_args[0], t, &n, phi_opt.as_ref(), &mut session.rng)
        })(),
        "TLP.unlock" => (|| {
            if pos_args.len() != 4 {
                return Err("TLP.unlock(a, c_enc, T, N) expects 4 arguments".to_string());
            }
            let a = value_to_bigint(&pos_args[0])?;
            let c_enc = pos_args[1].as_bytes()?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.unlock T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[3])?;
            tlp_unlock(&a, &c_enc, t, &n)
        })(),
        "TLP.trapdoor_unlock" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "TLP.trapdoor_unlock(a, c_enc, T, N, phi_N) expects 5 arguments".to_string(),
                );
            }
            let a = value_to_bigint(&pos_args[0])?;
            let c_enc = pos_args[1].as_bytes()?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.trapdoor_unlock T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[3])?;
            let phi_n = value_to_bigint(&pos_args[4])?;
            tlp_trapdoor_unlock(&a, &c_enc, t, &n, &phi_n)
        })(),

        // --- FROST ---
        "FROST.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("FROST.keygen(t, n) expects 2 arguments".to_string());
            }
            let t = pos_args[0].as_i128()?;
            let n = pos_args[1].as_i128()?;
            if t <= 0 || n <= 0 {
                return Err("FROST.keygen requires positive t and n".to_string());
            }
            frost_keygen(t as usize, n as usize, &mut session.rng)
        })(),
        "FROST.nonce_commit" => (|| {
            if pos_args.len() != 1 {
                return Err("FROST.nonce_commit(share) expects 1 argument".to_string());
            }
            frost_nonce_commit(&pos_args[0], &mut session.rng)
        })(),
        "FROST.sign_share" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "FROST.sign_share(share, nonces, all_comms, msg) expects 4 arguments"
                        .to_string(),
                );
            }
            frost_sign_share(&pos_args[0], &pos_args[1], &pos_args[2], &pos_args[3])
        })(),
        "FROST.aggregate" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "FROST.aggregate(all_comms, shares_z, msg) expects 3 arguments".to_string(),
                );
            }
            frost_aggregate(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),
        "FROST.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("FROST.verify(group_pk, msg, sig) expects 3 arguments".to_string());
            }
            frost_verify(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),

        // --- AdaptorSig ---
        "AdaptorSig.keygen" | "AdaptorSig.gen_statement" => (|| {
            if !pos_args.is_empty() {
                return Err(format!("{name}() expects 0 arguments"));
            }
            adaptor_keygen(&mut session.rng)
        })(),
        "AdaptorSig.pre_sign" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.pre_sign(sk, stmt_T, msg) expects 3 arguments".to_string());
            }
            adaptor_pre_sign(&pos_args[0], &pos_args[1], &pos_args[2], &mut session.rng)
        })(),
        "AdaptorSig.pre_verify" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "AdaptorSig.pre_verify(pk, stmt_T, msg, pre_sig) expects 4 arguments"
                        .to_string(),
                );
            }
            adaptor_pre_verify(&pos_args[0], &pos_args[1], &pos_args[2], &pos_args[3])
        })(),
        "AdaptorSig.adapt" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.adapt(pre_sig, witness_t) expects 2 arguments".to_string());
            }
            adaptor_adapt(&pos_args[0], &pos_args[1])
        })(),
        "AdaptorSig.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.verify(pk, msg, sig) expects 3 arguments".to_string());
            }
            adaptor_verify(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),
        "AdaptorSig.extract" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.extract(pre_sig, sig) expects 2 arguments".to_string());
            }
            adaptor_extract(&pos_args[0], &pos_args[1])
        })(),

        // --- PathORAM ---
        "PathORAM.init" => (|| {
            if pos_args.len() != 2 {
                return Err("PathORAM.init(num_blocks, bucket_size) expects 2 arguments".to_string());
            }
            let nb = pos_args[0].as_i128()?;
            let bz = pos_args[1].as_i128()?;
            if nb <= 0 || bz <= 0 {
                return Err("PathORAM.init requires positive num_blocks and bucket_size".to_string());
            }
            oram_init(nb as usize, bz as usize, &mut session.rng)
        })(),
        "PathORAM.access" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "PathORAM.access(state, op, addr, data?) expects 3 or 4 arguments".to_string(),
                );
            }
            let addr = pos_args[2].as_i128()?;
            let data = pos_args.get(3).cloned().unwrap_or(Value::Unit);
            oram_access(&pos_args[0], &pos_args[1], addr, &data, &mut session.rng)
        })(),

        _ => return None,
    };
    Some(res)
}

#[cfg(test)]
mod frontier_fast_tests {
    use super::*;

    #[test]
    fn test_mont128_matches_bigint_squaring_and_mul() {
        let moduli: [u128; 5] = [
            3,
            15,
            (1u128 << 64) - 1,
            10_000_000_000_000_000_051u128 * 10_000_000_000_000_000_099u128,
            u128::MAX,
        ];
        for &n in &moduli {
            let n_big = BigInt::from(n);
            let mont = Mont128::from_bigint(&n_big).expect("odd modulus >= 3");
            for &g_raw in &[0u128, 1, 2, 7, n - 1, n / 2] {
                let g = g_raw % n;
                let mut cur_m = mont.to_mont(g);
                let mut cur_b = BigInt::from(g);
                for _ in 0..32 {
                    cur_m = mont.sqr(cur_m);
                    cur_b = (&cur_b * &cur_b) % &n_big;
                    assert_eq!(BigInt::from(mont.from_mont(cur_m)), cur_b);
                }
                let g_m = mont.to_mont(g);
                let prod_m = mont.mul(cur_m, g_m);
                let prod_b = (&cur_b * BigInt::from(g)) % &n_big;
                assert_eq!(BigInt::from(mont.from_mont(prod_m)), prod_b);
            }
        }
        // Even moduli and >128-bit moduli must return None and fall back cleanly
        assert!(Mont128::from_bigint(&BigInt::from(4u32)).is_none());
        assert!(Mont128::from_bigint(&(BigInt::from(1u32) << 128 | BigInt::from(1u32))).is_none());
    }
}
