use crate::stdlib::crypto::{bls_hash_to_g1, make_bls_g1_point, make_bls_g2_point, make_bls_gt_point, value_to_bls_g1_affine, value_to_bls_g2_affine, value_to_bls_gt};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use ark_bls12_381::{Bls12_381, Fq12, Fr as BlsFr, G1Projective, G2Projective};
use ark_ec::pairing::Pairing;
use ark_ec::{AffineRepr, PrimeGroup};
use ark_ff::{Field as ArkField, One as ArkOne, Zero as ArkZero};
use rand::RngCore;
use std::collections::{BTreeMap, BTreeSet};

use super::utils::{aead_open, aead_seal, bigint_to_bls_fr, bls_fr_to_bigint, decode_typed_msg, encode_typed_msg, sample_bls_fr_nonzero, serialize_bls_gt_bytes, sha256_chunks};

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

fn abe_hash_attr_g1(attr: &str) -> Result<G1Projective, String> {
    let mut buf = Vec::with_capacity(24 + attr.len());
    buf.extend_from_slice(b"ProofOven::ABE::attr::");
    buf.extend_from_slice(attr.as_bytes());
    bls_hash_to_g1(&buf)
}

pub(super) fn abe_setup(rng: &mut impl RngCore) -> Result<Value, String> {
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

pub(super) fn abe_keygen(msk: &Value, attrs_val: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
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
        let h_a = abe_hash_attr_g1(attr)?;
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

pub(super) fn abe_encrypt(
    pk: &Value,
    required_attrs_val: &Value,
    threshold: usize,
    msg: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("ABE.encrypt expects pk map".to_string());
    };
    let h2_aff = value_to_bls_g2_affine(pm.get("h2").ok_or("pk missing h2")?)?;
    if h2_aff.is_zero() {
        return Err("ABE.encrypt: identity h2 public key is rejected".to_string());
    }
    let h2: G2Projective = h2_aff.into();
    let egg_alpha = value_to_bls_gt(pm.get("egg_alpha").ok_or("pk missing egg_alpha")?)?;
    if egg_alpha.0 == Fq12::ONE {
        return Err("ABE.encrypt: identity egg_alpha public key is rejected".to_string());
    }
    let required_attrs = parse_attr_list(required_attrs_val, "ABE.encrypt required_attrs")?;
    let m = required_attrs.len();
    if threshold == 0 || threshold > m || threshold > 4096 {
        return Err(format!(
            "ABE.encrypt requires 1 <= threshold <= min(len(required_attrs), 4096) (got threshold={threshold}, len={m})"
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
        let cp_i = abe_hash_attr_g1(attr)? * q_i;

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

pub(super) fn abe_decrypt(sk: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("ABE.decrypt expects sk map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("ABE.decrypt expects ct map".to_string());
    };
    let Some(Ok(d_point)) = sm.get("D").map(value_to_bls_g1_affine) else {
        return Ok(Value::Unit);
    };
    if d_point.is_zero() {
        return Ok(Value::Unit);
    }
    let Value::Map(attr_keys) = sm.get("attr_keys").ok_or("sk missing attr_keys")? else {
        return Ok(Value::Unit);
    };
    let Ok(threshold) = usize::try_from(cm.get("threshold").ok_or("ct missing threshold")?.as_i128()?) else {
        return Ok(Value::Unit);
    };
    let Some(Ok(c_point)) = cm.get("C").map(value_to_bls_g2_affine) else {
        return Ok(Value::Unit);
    };
    if c_point.is_zero() {
        return Ok(Value::Unit);
    }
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
    if nonce_vec.len() != 12
        || tag.len() != 32
        || threshold == 0
        || threshold > policy_shares.len()
        || threshold > 4096
    {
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
                let Ok(idx_u64) = u64::try_from(idx) else {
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
                matched.push((BlsFr::from(idx_u64), d_a, dp_a, c_i, cp_i));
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
    if egg_alpha_s.0 == Fq12::ONE {
        return Ok(Value::Unit);
    }
    let kem_bytes = serialize_bls_gt_bytes(egg_alpha_s);
    let dek = sha256_chunks(&[b"ProofOven::ABE::kem::", &kem_bytes]);

    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&nonce_vec);
    let Some(pt) = aead_open(&dek, &nonce, b"ABE-BSW07-v1", &aad, &body, &tag) else {
        return Ok(Value::Unit);
    };
    Ok(decode_typed_msg(&pt).unwrap_or(Value::Unit))
}

