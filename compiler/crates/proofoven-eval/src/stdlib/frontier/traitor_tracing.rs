use crate::stdlib::crypto::{ec_curve_name, ec_is_identity, ec_is_on_curve, ec_point_to_bytes, hmac_sha256_bytes, EdPoint};
use crate::stdlib::{bigint_to_value, value_to_bigint, values_equal};
use crate::value::Value;
use rand::RngCore;
use std::collections::BTreeMap;

use super::utils::{aead_open, aead_seal, ct_eq_bytes, decode_typed_msg, encode_typed_msg, sample_ristretto_scalar_nonzero, sha256_chunks, xor32};

// ===========================================================================
// 1. TraitorTracing (PLBE / Boneh–Sahai–Waters Concrete Traitor Tracing)
// ===========================================================================

pub(super) fn tt_setup(n: usize, rng: &mut impl RngCore) -> Result<Value, String> {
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

pub(super) fn tt_keygen(msk: &Value, idx: usize) -> Result<Value, String> {
    let Value::Map(m) = msk else {
        return Err("TraitorTracing.keygen expects msk map".to_string());
    };
    let n = usize::try_from(m.get("n").ok_or("TraitorTracing msk missing n")?.as_i128()?)
        .map_err(|_| "TraitorTracing.keygen: invalid n".to_string())?;
    if n == 0 || n > 64 {
        return Err("TraitorTracing.keygen: n must be in 1..=64".to_string());
    }
    if idx < 1 || idx > n {
        return Err(format!("TraitorTracing.keygen idx must be in 1..={n}, got {idx}"));
    }
    let Value::List(sks) = m.get("user_sks").ok_or("TraitorTracing msk missing user_sks")? else {
        return Err("invalid user_sks in msk".to_string());
    };
    let Value::List(pks) = m.get("user_pks").ok_or("TraitorTracing msk missing user_pks")? else {
        return Err("invalid user_pks in msk".to_string());
    };
    let sk_val = sks
        .get(idx - 1)
        .ok_or("TraitorTracing.keygen: user_sks index out of bounds")?;
    let pk_val = pks
        .get(idx - 1)
        .ok_or("TraitorTracing.keygen: user_pks index out of bounds")?;
    let mut sk_map = BTreeMap::new();
    sk_map.insert("__type".to_string(), Value::Str("TraitorTracingSK".to_string()));
    sk_map.insert("idx".to_string(), Value::Int(idx as i128));
    sk_map.insert("n".to_string(), Value::Int(n as i128));
    sk_map.insert("sk".to_string(), sk_val.clone());
    sk_map.insert("pk".to_string(), pk_val.clone());
    Ok(Value::Map(sk_map))
}

pub(super) fn tt_encrypt_index_inner(
    pk: &Value,
    msg: &Value,
    cutoff_i: usize,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(m) = pk else {
        return Err("TraitorTracing.encrypt_index expects pk map".to_string());
    };
    let n = usize::try_from(m.get("n").ok_or("TraitorTracing pk missing n")?.as_i128()?)
        .map_err(|_| "TraitorTracing.encrypt_index: invalid n".to_string())?;
    if n == 0 || n > 64 {
        return Err("TraitorTracing.encrypt_index: n must be in 1..=64".to_string());
    }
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
        let pk_val = user_pks
            .get(j - 1)
            .ok_or("TraitorTracing.encrypt_index: user_pks index out of bounds")?;
        if ec_curve_name(pk_val) != Some("Ristretto255")
            || !ec_is_on_curve(pk_val)?
            || ec_is_identity(pk_val)
        {
            return Err("TraitorTracing.encrypt_index: user public key must be valid non-identity Ristretto255 point".to_string());
        }
        let pk_pt = EdPoint::from_value(pk_val)?;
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

pub(super) fn tt_decrypt_inner(sk: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("TraitorTracing.decrypt expects sk map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("TraitorTracing.decrypt expects ct map".to_string());
    };
    let Ok(idx) = usize::try_from(sm.get("idx").ok_or("sk missing idx")?.as_i128()?) else {
        return Ok(Value::Unit);
    };
    let x_idx = value_to_bigint(sm.get("sk").ok_or("sk missing scalar")?)?;
    let Ok(n) = usize::try_from(cm.get("n").ok_or("ct missing n")?.as_i128()?) else {
        return Ok(Value::Unit);
    };
    if n == 0 || n > 64 || idx < 1 || idx > n {
        return Ok(Value::Unit);
    }
    let Value::List(slots) = cm.get("slots").ok_or("ct missing slots")? else {
        return Ok(Value::Unit);
    };
    if slots.len() != n {
        return Ok(Value::Unit);
    }
    let Some(Value::Map(slot)) = slots.get(idx - 1) else {
        return Ok(Value::Unit);
    };
    let Some(c1_j) = slot.get("c1") else {
        return Ok(Value::Unit);
    };
    if ec_curve_name(c1_j) != Some("Ristretto255")
        || !ec_is_on_curve(c1_j).unwrap_or(false)
        || ec_is_identity(c1_j)
    {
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
pub(super) fn tt_trace_keys(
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
    let n = usize::try_from(pm.get("n").ok_or("pk missing n")?.as_i128()?)
        .map_err(|_| "TraitorTracing.trace_keys: invalid n".to_string())?;
    let msk_n = usize::try_from(mm.get("n").ok_or("msk missing n")?.as_i128()?)
        .map_err(|_| "TraitorTracing.trace_keys: invalid msk n".to_string())?;
    if n != msk_n || n == 0 || n > 64 {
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

