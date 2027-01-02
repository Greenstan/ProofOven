use crate::stdlib::crypto::{ec_curve_name, ec_is_identity, ec_is_on_curve, ec_point_to_bytes, hmac_sha256_bytes, EdPoint};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use rand::RngCore;
use std::collections::{BTreeMap, BTreeSet};

use super::utils::{aead_open, aead_seal, ct_eq_bytes, decode_typed_msg, encode_typed_msg, sample_ristretto_scalar_nonzero, sha256_chunks, xor32};

// ===========================================================================
// 2. BroadcastEnc (Public-Key Complete Subtree Subset-Cover Broadcast Encryption)
// ===========================================================================

pub(super) fn bc_setup(n: usize, rng: &mut impl RngCore) -> Result<Value, String> {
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

pub(super) fn bc_keygen(msk: &Value, user_id: usize) -> Result<Value, String> {
    let Value::Map(mm) = msk else {
        return Err("BroadcastEnc.keygen expects msk map".to_string());
    };
    let n = usize::try_from(mm.get("n").ok_or("msk missing n")?.as_i128()?)
        .map_err(|_| "BroadcastEnc.keygen: invalid n".to_string())?;
    if n == 0 || n > 256 {
        return Err("BroadcastEnc.keygen: n must be in 1..=256".to_string());
    }
    let m_leaves = usize::try_from(mm.get("tree_leaves").ok_or("msk missing tree_leaves")?.as_i128()?)
        .map_err(|_| "BroadcastEnc.keygen: invalid tree_leaves".to_string())?;
    if m_leaves != n.next_power_of_two().max(2) {
        return Err("BroadcastEnc.keygen: inconsistent tree_leaves".to_string());
    }
    if user_id < 1 || user_id > n {
        return Err(format!("BroadcastEnc.keygen user_id must be in 1..={n}, got {user_id}"));
    }
    let Value::List(node_sks) = mm.get("node_sks").ok_or("msk missing node_sks")? else {
        return Err("invalid node_sks".to_string());
    };
    if node_sks.len() != 2 * m_leaves - 1 {
        return Err("BroadcastEnc.keygen: node_sks length mismatch".to_string());
    }

    // Give user ONLY the O(log n) node secret keys along leaf(user_id) -> root(1).
    let mut path_keys = BTreeMap::new();
    let mut cur = m_leaves + user_id - 1;
    while cur >= 1 {
        let sk_val = node_sks
            .get(cur - 1)
            .ok_or("BroadcastEnc.keygen: node_sks index out of bounds")?;
        path_keys.insert(cur.to_string(), sk_val.clone());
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
        let uid = usize::try_from(id)
            .map_err(|_| format!("recipient user_id {id} out of range 1..={n}"))?;
        if uid < 1 || uid > n {
            return Err(format!("recipient user_id {id} out of range 1..={n}"));
        }
        ids.insert(uid);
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

pub(super) fn bc_encrypt(
    pk: &Value,
    recipient_set: &Value,
    msg: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("BroadcastEnc.encrypt expects pk map".to_string());
    };
    let n = usize::try_from(pm.get("n").ok_or("pk missing n")?.as_i128()?)
        .map_err(|_| "BroadcastEnc.encrypt: invalid n".to_string())?;
    if n == 0 || n > 256 {
        return Err("BroadcastEnc.encrypt: n must be in 1..=256".to_string());
    }
    let m_leaves = usize::try_from(pm.get("tree_leaves").ok_or("pk missing tree_leaves")?.as_i128()?)
        .map_err(|_| "BroadcastEnc.encrypt: invalid tree_leaves".to_string())?;
    if m_leaves != n.next_power_of_two().max(2) {
        return Err("BroadcastEnc.encrypt: inconsistent tree_leaves".to_string());
    }
    let Value::List(node_pks) = pm.get("node_pks").ok_or("pk missing node_pks")? else {
        return Err("invalid node_pks".to_string());
    };
    if node_pks.len() != 2 * m_leaves - 1 {
        return Err("BroadcastEnc.encrypt: node_pks length mismatch".to_string());
    }
    for node_pk in node_pks {
        if ec_curve_name(node_pk) != Some("Ristretto255")
            || !ec_is_on_curve(node_pk)?
            || ec_is_identity(node_pk)
        {
            return Err("BroadcastEnc.encrypt: node public key must be a valid non-identity Ristretto255 point".to_string());
        }
    }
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
        let pk_val = node_id
            .checked_sub(1)
            .and_then(|i| node_pks.get(i))
            .ok_or("BroadcastEnc.encrypt: node_pks index out of bounds")?;
        let pk_pt = EdPoint::from_value(pk_val)?;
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

pub(super) fn bc_decrypt(sk: &Value, recipient_set: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("BroadcastEnc.decrypt expects sk map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("BroadcastEnc.decrypt expects ct map".to_string());
    };
    let Ok(user_id) = usize::try_from(sm.get("user_id").ok_or("sk missing user_id")?.as_i128()?) else {
        return Ok(Value::Unit);
    };
    let Ok(m_leaves) = usize::try_from(sm.get("tree_leaves").ok_or("sk missing tree_leaves")?.as_i128()?) else {
        return Ok(Value::Unit);
    };
    let Ok(n) = usize::try_from(cm.get("n").ok_or("ct missing n")?.as_i128()?) else {
        return Ok(Value::Unit);
    };
    if n == 0 || n > 256 || m_leaves != n.next_power_of_two().max(2) || user_id < 1 || user_id > n {
        return Ok(Value::Unit);
    }
    let Value::Map(path_keys) = sm.get("path_keys").ok_or("sk missing path_keys")? else {
        return Ok(Value::Unit);
    };
    let Value::Map(hdr) = cm.get("header").ok_or("ct missing header")? else {
        return Ok(Value::Unit);
    };
    let Some(c0) = cm.get("c0") else {
        return Ok(Value::Unit);
    };
    if ec_curve_name(c0) != Some("Ristretto255")
        || !ec_is_on_curve(c0).unwrap_or(false)
        || ec_is_identity(c0)
    {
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

