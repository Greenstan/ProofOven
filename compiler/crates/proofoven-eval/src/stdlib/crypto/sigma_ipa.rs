use crate::stdlib::bigint_to_le_bytes_fixed;
use crate::stdlib::bigint_to_value;
use crate::stdlib::math::mod_inv_big;
use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use std::collections::BTreeMap;
use super::curve_params::ristretto_order;
use super::ed25519::EdExt;
use super::sigma_ristretto::{ed_decode_point_subgroup, ed_encode_point, ed_mul_bigint, hash_to_ristretto_scalar, sigma_ipa_generators, sigma_ipa_u};

fn ed_msm(scalars: &[BigInt], points: &[EdExt]) -> EdExt {
    let mut acc = EdExt::ID;
    for (s, &p) in scalars.iter().zip(points.iter()) {
        acc = acc.add(ed_mul_bigint(p, s));
    }
    acc
}

fn inner_product_mod(a: &[BigInt], b: &[BigInt], l: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for (ai, bi) in a.iter().zip(b.iter()) {
        acc = mod_norm(&(acc + ai * bi), l);
    }
    acc
}

/// Concrete Bulletproofs-style logarithmic-round Inner-Product Argument (IPA) over Ristretto255.
///
/// Commits `P = <a, G_vec> + <b, H_vec> + <a, b> * U` with nothing-up-my-sleeve SHA-256
/// hash-to-curve generators, then folds `log2(n)` rounds producing `(L_i, R_i)` with
/// SHA-256 Fiat-Shamir challenges `u_i` down to `(a_final, b_final)`.
pub fn sigma_prove_ipa(a_in: &[BigInt], b_in: &[BigInt]) -> Result<Value, String> {
    let n = a_in.len();
    if n == 0 || n > 4096 || n != b_in.len() || !n.is_power_of_two() {
        return Err(format!(
            "SigmaBullets.prove_ipa requires equal non-empty power-of-two vectors of length <= 4096 (got {} and {})",
            a_in.len(),
            b_in.len()
        ));
    }
    let l = ristretto_order();
    let mut a: Vec<BigInt> = a_in.iter().map(|x| mod_norm(x, &l)).collect();
    let mut b: Vec<BigInt> = b_in.iter().map(|x| mod_norm(x, &l)).collect();
    let (mut g_vec, mut h_vec) = sigma_ipa_generators(n);
    let u_gen = sigma_ipa_u();

    let ip = inner_product_mod(&a, &b, &l);
    let ip_bytes = bigint_to_le_bytes_fixed(&ip, 32);
    let mut p_cur = ed_msm(&a, &g_vec)
        .add(ed_msm(&b, &h_vec))
        .add(ed_mul_bigint(u_gen, &ip));
    let commit_bytes = ed_encode_point(p_cur);

    let mut l_commits = Vec::new();
    let mut r_commits = Vec::new();
    let mut round = 0u32;

    while a.len() > 1 {
        let half = a.len() / 2;
        let (a_l, a_r) = a.split_at(half);
        let (b_l, b_r) = b.split_at(half);
        let (g_l, g_r) = g_vec.split_at(half);
        let (h_l, h_r) = h_vec.split_at(half);

        let c_l = inner_product_mod(a_l, b_r, &l);
        let c_r = inner_product_mod(a_r, b_l, &l);

        let l_pt = ed_msm(a_l, g_r)
            .add(ed_msm(b_r, h_l))
            .add(ed_mul_bigint(u_gen, &c_l));
        let r_pt = ed_msm(a_r, g_l)
            .add(ed_msm(b_l, h_r))
            .add(ed_mul_bigint(u_gen, &c_r));

        let p_bytes = ed_encode_point(p_cur);
        let l_bytes = ed_encode_point(l_pt);
        let r_bytes = ed_encode_point(r_pt);

        let mut u = hash_to_ristretto_scalar(
            b"ProofOven::SigmaBullets::IPA::round",
            &[&round.to_le_bytes(), &ip_bytes, &p_bytes, &l_bytes, &r_bytes],
        );
        if u.is_zero() {
            u = BigInt::one();
        }
        let u_inv = mod_inv_big(&u, &l)?;
        let u2 = mod_norm(&(&u * &u), &l);
        let u_inv2 = mod_norm(&(&u_inv * &u_inv), &l);

        let mut a_next = Vec::with_capacity(half);
        let mut b_next = Vec::with_capacity(half);
        let mut g_next = Vec::with_capacity(half);
        let mut h_next = Vec::with_capacity(half);
        for i in 0..half {
            a_next.push(mod_norm(&(&u * &a_l[i] + &u_inv * &a_r[i]), &l));
            b_next.push(mod_norm(&(&u_inv * &b_l[i] + &u * &b_r[i]), &l));
            g_next.push(ed_mul_bigint(g_l[i], &u_inv).add(ed_mul_bigint(g_r[i], &u)));
            h_next.push(ed_mul_bigint(h_l[i], &u).add(ed_mul_bigint(h_r[i], &u_inv)));
        }

        p_cur = ed_mul_bigint(l_pt, &u2)
            .add(p_cur)
            .add(ed_mul_bigint(r_pt, &u_inv2));

        l_commits.push(Value::Bytes(l_bytes.to_vec()));
        r_commits.push(Value::Bytes(r_bytes.to_vec()));

        a = a_next;
        b = b_next;
        g_vec = g_next;
        h_vec = h_next;
        round += 1;
    }

    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("IPAProof".to_string()));
    m.insert(
        "scheme".to_string(),
        Value::Str("SigmaBullets-Ristretto255-IPA".to_string()),
    );
    m.insert("n".to_string(), Value::Int(n as i128));
    m.insert("commitment".to_string(), Value::Bytes(commit_bytes.to_vec()));
    m.insert("inner_product".to_string(), bigint_to_value(ip));
    m.insert("L".to_string(), Value::List(l_commits));
    m.insert("R".to_string(), Value::List(r_commits));
    m.insert("a_final".to_string(), bigint_to_value(a[0].clone()));
    m.insert("b_final".to_string(), bigint_to_value(b[0].clone()));
    Ok(Value::Map(m))
}

/// Verify a concrete Ristretto255 Bulletproofs-style Inner-Product Argument (IPA).
pub fn sigma_verify_ipa(proof: &Value, expected_commit: Option<&[u8]>) -> Result<bool, String> {
    let Value::Map(m) = proof else {
        return Ok(false);
    };
    if !matches!(m.get("__type"), Some(Value::Str(t)) if t == "IPAProof") {
        return Ok(false);
    }
    let Ok(n_i128) = m.get("n").ok_or(()).and_then(|v| v.as_i128().map_err(|_| ())) else {
        return Ok(false);
    };
    if n_i128 <= 0 || n_i128 > 4096 {
        return Ok(false);
    }
    let n = n_i128 as usize;
    if !n.is_power_of_two() {
        return Ok(false);
    }
    let rounds = n.trailing_zeros() as usize;

    let Ok(commit_bytes) = m
        .get("commitment")
        .ok_or(())
        .and_then(|v| v.as_bytes().map_err(|_| ()))
    else {
        return Ok(false);
    };
    if let Some(exp) = expected_commit {
        if commit_bytes.as_slice() != exp {
            return Ok(false);
        }
    }
    let Ok(mut p_cur) = ed_decode_point_subgroup(&commit_bytes) else {
        return Ok(false);
    };

    let (Some(Value::List(l_list)), Some(Value::List(r_list))) = (m.get("L"), m.get("R")) else {
        return Ok(false);
    };
    if l_list.len() != rounds || r_list.len() != rounds {
        return Ok(false);
    }

    let Ok(a_final) = m.get("a_final").ok_or(()).and_then(|v| value_to_bigint(v).map_err(|_| ())) else {
        return Ok(false);
    };
    let Ok(b_final) = m.get("b_final").ok_or(()).and_then(|v| value_to_bigint(v).map_err(|_| ())) else {
        return Ok(false);
    };

    let l = ristretto_order();
    let Ok(ip_val) = m
        .get("inner_product")
        .ok_or(())
        .and_then(|v| value_to_bigint(v).map_err(|_| ()))
    else {
        return Ok(false);
    };
    if ip_val.sign() == Sign::Minus || ip_val >= l {
        return Ok(false);
    }
    if a_final.sign() == Sign::Minus
        || a_final >= l
        || b_final.sign() == Sign::Minus
        || b_final >= l
    {
        return Ok(false);
    }
    let ip_bytes = bigint_to_le_bytes_fixed(&ip_val, 32);

    let (mut g_vec, mut h_vec) = sigma_ipa_generators(n);
    let u_gen = sigma_ipa_u();

    for round in 0..rounds {
        let Ok(l_bytes) = l_list[round].as_bytes() else {
            return Ok(false);
        };
        let Ok(r_bytes) = r_list[round].as_bytes() else {
            return Ok(false);
        };
        let Ok(l_pt) = ed_decode_point_subgroup(&l_bytes) else {
            return Ok(false);
        };
        let Ok(r_pt) = ed_decode_point_subgroup(&r_bytes) else {
            return Ok(false);
        };

        let p_bytes = ed_encode_point(p_cur);
        let mut u = hash_to_ristretto_scalar(
            b"ProofOven::SigmaBullets::IPA::round",
            &[&(round as u32).to_le_bytes(), &ip_bytes, &p_bytes, &l_bytes, &r_bytes],
        );
        if u.is_zero() {
            u = BigInt::one();
        }
        let u_inv = mod_inv_big(&u, &l)?;
        let u2 = mod_norm(&(&u * &u), &l);
        let u_inv2 = mod_norm(&(&u_inv * &u_inv), &l);

        let half = g_vec.len() / 2;
        let (g_l, g_r) = g_vec.split_at(half);
        let (h_l, h_r) = h_vec.split_at(half);
        let mut g_next = Vec::with_capacity(half);
        let mut h_next = Vec::with_capacity(half);
        for i in 0..half {
            g_next.push(ed_mul_bigint(g_l[i], &u_inv).add(ed_mul_bigint(g_r[i], &u)));
            h_next.push(ed_mul_bigint(h_l[i], &u).add(ed_mul_bigint(h_r[i], &u_inv)));
        }
        g_vec = g_next;
        h_vec = h_next;

        p_cur = ed_mul_bigint(l_pt, &u2)
            .add(p_cur)
            .add(ed_mul_bigint(r_pt, &u_inv2));
    }

    let ab = mod_norm(&(&a_final * &b_final), &l);
    let rhs = ed_mul_bigint(g_vec[0], &a_final)
        .add(ed_mul_bigint(h_vec[0], &b_final))
        .add(ed_mul_bigint(u_gen, &ab));

    Ok(ed_encode_point(p_cur) == ed_encode_point(rhs))
}

