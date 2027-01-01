use crate::stdlib::crypto::{curve_generator, ec_add, ec_is_on_curve, ec_point_to_bytes, ec_points_equal, ec_scalar_mul, ristretto_order, EdPoint};
use crate::stdlib::math::{mod_inv_big, mod_norm, poly_eval_mod};
use crate::stdlib::{bigint_to_value, value_to_bigint, value_to_bytes_compact};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use rand::RngCore;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

use super::utils::{hash_to_ristretto_scalar, sample_ristretto_scalar_nonzero, sha256_chunks};

// ===========================================================================
// 7. FROST (2-Round Commitment-Binding Threshold Schnorr) & AdaptorSig
// ===========================================================================

const FROST_GROUP_COMM_CACHE_CAP: usize = 64;

thread_local! {
    static FROST_GROUP_COMM_CACHE: RefCell<HashMap<[u8; 32], Value>> = RefCell::new(HashMap::with_capacity(16));
}

pub(super) fn frost_keygen(t: usize, n: usize, rng: &mut impl RngCore) -> Result<Value, String> {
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

pub(super) fn frost_nonce_commit(share: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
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

pub(super) fn frost_sign_share(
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

pub(super) fn frost_aggregate(all_comms: &Value, shares_z: &Value, msg_val: &Value) -> Result<Value, String> {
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

pub(super) fn frost_verify(group_pk: &Value, msg_val: &Value, sig: &Value) -> Result<Value, String> {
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

pub(super) fn adaptor_keygen(rng: &mut impl RngCore) -> Result<Value, String> {
    let g = curve_generator("Ristretto255");
    let sk = sample_ristretto_scalar_nonzero(rng);
    let pk = ec_scalar_mul(&g, &sk)?;
    Ok(Value::Tuple(vec![bigint_to_value(sk), pk]))
}

pub(super) fn adaptor_pre_sign(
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

pub(super) fn adaptor_pre_verify(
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

pub(super) fn adaptor_adapt(pre_sig: &Value, witness_t_val: &Value) -> Result<Value, String> {
    let (r_pt, stmt_t, s_hat) = unpack_adaptor_presig(pre_sig)?;
    let t = value_to_bigint(witness_t_val)?;
    let l = ristretto_order();
    let r_adapted = ec_add(&r_pt, &stmt_t)?;
    let s = mod_norm(&(s_hat + t), &l);
    Ok(Value::Tuple(vec![r_adapted, bigint_to_value(s)]))
}

pub(super) fn adaptor_verify(pk: &Value, msg_val: &Value, sig: &Value) -> Result<Value, String> {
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

pub(super) fn adaptor_extract(pre_sig: &Value, sig: &Value) -> Result<Value, String> {
    let (_, _, s_hat) = unpack_adaptor_presig(pre_sig)?;
    let (_, s) = unpack_schnorr_sig(sig)?;
    let l = ristretto_order();
    let t = mod_norm(&(s - s_hat), &l);
    Ok(bigint_to_value(t))
}

