use crate::eval::EvalSession;
use crate::stdlib::bigint_to_value;
use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_traits::Zero;
use std::collections::BTreeMap;
use super::ec_ops::{curve_generator, curve_identity, ec_add, ec_curve_name, ec_is_on_curve, ec_neg, ec_order_for_curve, ec_scalar_mul};
use super::threshold_exp::{call_threshold_exp_setup, ec_bsgs_small, threshold_exp_dleq_challenge, threshold_exp_extract_ct, threshold_exp_sample_scalar, threshold_exp_value_to_scalar};
use super::zkp::verify_dleq_proof;

pub(super) fn call_threshold_exp(
    full_name: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Result<Value, String> {
    let (default_curve, op) = if let Some(rest) = full_name.strip_prefix("ThresholdExp::") {
        rest.split_once("::")
            .ok_or_else(|| format!("malformed ThresholdExp builtin `{full_name}`"))?
    } else if let Some(op) = full_name.strip_prefix("ThresholdExp.") {
        ("Ristretto255", op)
    } else {
        return Err(format!("unknown ThresholdExp builtin `{full_name}`"));
    };

    match op {
        op => {
            if let Some(r) = call_threshold_exp_setup(default_curve, op, pos_args, session) {
                return r;
            }
            match op {
                "hom_add" => {
                    if pos_args.len() != 2 {
                        return Err("ThresholdExp.hom_add(acc, delta) expects 2 arguments".to_string());
                    }
                    let (curve_a, c1_a, c2_a) = threshold_exp_extract_ct(&pos_args[0])?;
                    let (curve_b, c1_b, c2_b) = threshold_exp_extract_ct(&pos_args[1])?;
                    if curve_a != curve_b {
                        return Err(format!(
                            "ThresholdExp.hom_add curve mismatch: {curve_a} vs {curve_b}"
                        ));
                    }
                    let c1 = ec_add(&c1_a, &c1_b)?;
                    let c2 = ec_add(&c2_a, &c2_b)?;
                    let mut out = BTreeMap::new();
                    out.insert(
                        "__type".to_string(),
                        Value::Str("ThresholdExpCiphertext".to_string()),
                    );
                    out.insert("curve".to_string(), Value::Str(curve_a));
                    out.insert("c1".to_string(), c1);
                    out.insert("c2".to_string(), c2);
                    if let (Value::Map(ma), Value::Map(mb)) = (&pos_args[0], &pos_args[1]) {
                        if let (Some(Value::List(la)), Some(Value::List(lb))) =
                            (ma.get("ciphertexts"), mb.get("ciphertexts"))
                        {
                            if la.len() == lb.len() {
                                let mut merged = Vec::with_capacity(la.len());
                                for (ca, cb) in la.iter().zip(lb.iter()) {
                                    let (c_curve, a1, a2) = threshold_exp_extract_ct(ca)?;
                                    let (_, b1, b2) = threshold_exp_extract_ct(cb)?;
                                    let mut item = BTreeMap::new();
                                    item.insert(
                                        "__type".to_string(),
                                        Value::Str("ThresholdExpCiphertext".to_string()),
                                    );
                                    item.insert("curve".to_string(), Value::Str(c_curve));
                                    item.insert("c1".to_string(), ec_add(&a1, &b1)?);
                                    item.insert("c2".to_string(), ec_add(&a2, &b2)?);
                                    merged.push(Value::Map(item));
                                }
                                out.insert(
                                    "__type".to_string(),
                                    Value::Str("ThresholdExpBatchCiphertext".to_string()),
                                );
                                out.insert("size".to_string(), Value::Int(merged.len() as i128));
                                out.insert("ciphertexts".to_string(), Value::List(merged));
                            }
                        }
                    }
                    Ok(Value::Map(out))
                }
                "rerand_mul" => {
                    if pos_args.len() != 3 {
                        return Err("ThresholdExp.rerand_mul(pk, ct, w) expects 3 arguments".to_string());
                    }
                    let pk = &pos_args[0];
                    let pk_curve = ec_curve_name(pk)
                        .ok_or("ThresholdExp.rerand_mul: pk must be an EC point")?
                        .to_string();
                    if !ec_is_on_curve(pk)? {
                        return Err("ThresholdExp.rerand_mul: pk is not on curve".to_string());
                    }
                    let (ct_curve, c1_in, c2_in) = threshold_exp_extract_ct(&pos_args[1])?;
                    if ct_curve != pk_curve {
                        return Err(format!(
                            "ThresholdExp.rerand_mul curve mismatch: pk={pk_curve}, ct={ct_curve}"
                        ));
                    }
                    let order = ec_order_for_curve(&ct_curve);
                    let g = curve_generator(&ct_curve);

                    let (base_c1, base_c2, rho) = if let (Value::Map(cm), Value::List(weights)) =
                        (&pos_args[1], &pos_args[2])
                    {
                        let Some(Value::List(cts)) = cm.get("ciphertexts") else {
                            return Err(
                                "ThresholdExp.rerand_mul: list of weights requires a batch ciphertext"
                                    .to_string(),
                            );
                        };
                        if cts.len() != weights.len() {
                            return Err(format!(
                                "ThresholdExp.rerand_mul: weights length {} != batch size {}",
                                weights.len(),
                                cts.len()
                            ));
                        }
                        let mut acc_c1 = curve_identity(&ct_curve);
                        let mut acc_c2 = curve_identity(&ct_curve);
                        for (ct_i, w_val) in cts.iter().zip(weights.iter()) {
                            let (_, ci1, ci2) = threshold_exp_extract_ct(ct_i)?;
                            let w_i = threshold_exp_value_to_scalar(w_val, &order)?;
                            if !w_i.is_zero() {
                                acc_c1 = ec_add(&acc_c1, &ec_scalar_mul(&ci1, &w_i)?)?;
                                acc_c2 = ec_add(&acc_c2, &ec_scalar_mul(&ci2, &w_i)?)?;
                            }
                        }
                        (
                            acc_c1,
                            acc_c2,
                            threshold_exp_sample_scalar(&order, &mut session.rng),
                        )
                    } else if matches!(&pos_args[2], Value::Bytes(_)) {
                        // Hash/bytes coin (e.g. `w = H(r, C_r)`) serves as ElGamal rerandomization exponent
                        // `rho`, preserving the encrypted plaintext exponent `m` while re-blinding `(c1, c2)`.
                        let rho = threshold_exp_value_to_scalar(&pos_args[2], &order)?;
                        (c1_in, c2_in, rho)
                    } else {
                        let w = threshold_exp_value_to_scalar(&pos_args[2], &order)?;
                        (
                            ec_scalar_mul(&c1_in, &w)?,
                            ec_scalar_mul(&c2_in, &w)?,
                            threshold_exp_sample_scalar(&order, &mut session.rng),
                        )
                    };

                    let c1 = ec_add(&base_c1, &ec_scalar_mul(&g, &rho)?)?;
                    let c2 = ec_add(&base_c2, &ec_scalar_mul(pk, &rho)?)?;

                    let mut out = BTreeMap::new();
                    out.insert(
                        "__type".to_string(),
                        Value::Str("ThresholdExpCiphertext".to_string()),
                    );
                    out.insert("curve".to_string(), Value::Str(ct_curve));
                    out.insert("c1".to_string(), c1);
                    out.insert("c2".to_string(), c2);
                    Ok(Value::Map(out))
                }
                "partial_dec_with_proof" => {
                    if pos_args.len() < 2 || pos_args.len() > 3 {
                        return Err(
                            "ThresholdExp.partial_dec_with_proof(sk_s, ct, tag?) expects 2 or 3 arguments"
                                .to_string(),
                        );
                    }
                    let (curve, c1, c2) = threshold_exp_extract_ct(&pos_args[1])?;
                    let order = ec_order_for_curve(&curve);
                    let sk_s = mod_norm(&value_to_bigint(&pos_args[0])?, &order);
                    let tag = pos_args
                        .get(2)
                        .and_then(|v| v.as_str().ok())
                        .unwrap_or("threshold_exp/partial_dec");

                    let g = curve_generator(&curve);
                    let pk_share = ec_scalar_mul(&g, &sk_s)?;
                    let share = ec_scalar_mul(&c1, &sk_s)?;

                    // Chaum-Pedersen DLEQ proof of log_G(pk_share) == log_{c1}(share).
                    let k = threshold_exp_sample_scalar(&order, &mut session.rng);
                    let a1 = ec_scalar_mul(&g, &k)?;
                    let a2 = ec_scalar_mul(&c1, &k)?;
                    let c = threshold_exp_dleq_challenge(
                        tag, &curve, &g, &pk_share, &c1, &share, &a1, &a2,
                    )?;
                    let z = mod_norm(&(k + &c * &sk_s), &order);

                    let mut d_r = BTreeMap::new();
                    d_r.insert(
                        "__type".to_string(),
                        Value::Str("ThresholdPartialDec".to_string()),
                    );
                    d_r.insert("curve".to_string(), Value::Str(curve.clone()));
                    d_r.insert("c1".to_string(), c1);
                    d_r.insert("c2".to_string(), c2);
                    d_r.insert("share".to_string(), share);
                    d_r.insert("pk_share".to_string(), pk_share.clone());

                    let mut pi = BTreeMap::new();
                    pi.insert("__type".to_string(), Value::Str("DLEQProof".to_string()));
                    pi.insert("curve".to_string(), Value::Str(curve));
                    pi.insert("tag".to_string(), Value::Str(tag.to_string()));
                    pi.insert("pk_share".to_string(), pk_share);
                    pi.insert("a1".to_string(), a1);
                    pi.insert("a2".to_string(), a2);
                    pi.insert("challenge".to_string(), bigint_to_value(c));
                    pi.insert("response".to_string(), bigint_to_value(z));

                    Ok(Value::Tuple(vec![Value::Map(d_r), Value::Map(pi)]))
                }
                "verify_partial_dec" => {
                    if pos_args.len() < 2 || pos_args.len() > 3 {
                        return Err(
                            "ThresholdExp.verify_partial_dec(d_r, pi_s, tag?) expects 2 or 3 arguments"
                                .to_string(),
                        );
                    }
                    let explicit_tag = pos_args.get(2).and_then(|v| v.as_str().ok());
                    Ok(Value::Bool(verify_dleq_proof(
                        &pos_args[0],
                        &pos_args[1],
                        explicit_tag,
                    )?))
                }
                "combine_dlog_small" => {
                    if pos_args.len() < 2 || pos_args.len() > 3 {
                        return Err(
                            "ThresholdExp.combine_dlog_small(sk_l, d_r, m_max?) expects 2 or 3 arguments"
                                .to_string(),
                        );
                    }
                    let Value::Map(dm) = &pos_args[1] else {
                        return Err(
                            "ThresholdExp.combine_dlog_small: d_r must be a ThresholdPartialDec map"
                                .to_string(),
                        );
                    };
                    let c1 = dm.get("c1").ok_or("ThresholdPartialDec missing c1")?;
                    let c2 = dm.get("c2").ok_or("ThresholdPartialDec missing c2")?;
                    let share_s = dm.get("share").ok_or("ThresholdPartialDec missing share")?;
                    let curve = ec_curve_name(c1)
                        .ok_or("ThresholdPartialDec c1 must be an EC point")?
                        .to_string();
                    if ec_curve_name(c2) != Some(curve.as_str())
                        || ec_curve_name(share_s) != Some(curve.as_str())
                    {
                        return Err("ThresholdPartialDec point curve mismatch".to_string());
                    }
                    if !ec_is_on_curve(c1)? || !ec_is_on_curve(c2)? || !ec_is_on_curve(share_s)? {
                        return Err("ThresholdPartialDec point is not on curve".to_string());
                    }
                    let m_max = match pos_args.get(2) {
                        Some(v) => {
                            let raw = v.as_i128()?;
                            if !(0..=16_777_216).contains(&raw) {
                                return Err(format!(
                                    "ThresholdExp.combine_dlog_small: m_max must be in 0..=16777216 (got {raw})"
                                ));
                            }
                            raw as u64
                        }
                        None => 1024u64,
                    };

                    let order = ec_order_for_curve(&curve);
                    let sk_l = mod_norm(&value_to_bigint(&pos_args[0])?, &order);
                    let share_l = ec_scalar_mul(c1, &sk_l)?;
                    let combined_mask = ec_add(share_s, &share_l)?;
                    let gm = ec_add(c2, &ec_neg(&combined_mask)?)?;

                    match ec_bsgs_small(&curve, &gm, m_max)? {
                        Some(m) => Ok(Value::Int(m as i128)),
                        None => Err(format!(
                            "ThresholdExp.combine_dlog_small: discrete log not found in 0..={m_max}"
                        )),
                    }
                }
                other => Err(format!("unknown ThresholdExp operation `{other}`")),
            }
        }
    }
}
