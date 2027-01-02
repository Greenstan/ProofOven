use crate::eval::EvalSession;
use crate::stdlib::bigint_to_value;
use crate::stdlib::make_builtin_fn;
use crate::stdlib::make_namespace;
use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use num_traits::One;
use num_traits::Zero;
use rand::RngCore;
use sha2::Digest;
use sha2::Sha256;
use std::collections::BTreeMap;
use super::ec_ops::{curve_generator, curve_identity, ec_add, ec_curve_name, ec_is_identity, ec_is_on_curve, ec_neg, ec_order_for_curve, ec_point_to_bytes, ec_points_equal, ec_scalar_mul};

pub(super) fn parse_threshold_exp_threshold(args: &[Value]) -> Result<String, String> {
    match args {
        [] => Ok("2-of-2".to_string()),
        [Value::Str(raw)] => {
            let Some((t_raw, n_raw)) = raw.split_once("-of-") else {
                return Err(format!(
                    "ElGamal.ThresholdExp: invalid threshold '{raw}' (expected t-of-n)"
                ));
            };
            let t = t_raw.trim().parse::<u32>().map_err(|_| {
                format!("ElGamal.ThresholdExp: invalid threshold '{raw}' (expected t-of-n)")
            })?;
            let n = n_raw.trim().parse::<u32>().map_err(|_| {
                format!("ElGamal.ThresholdExp: invalid threshold '{raw}' (expected t-of-n)")
            })?;
            if t != 2 || n != 2 {
                return Err(format!(
                    "ElGamal.ThresholdExp: unsupported threshold '{raw}' (only 2-of-2 is implemented)"
                ));
            }
            Ok("2-of-2".to_string())
        }
        [t_val, n_val] => {
            let t = t_val.as_i128().map_err(|_| {
                "ElGamal.ThresholdExp: threshold t must be an integer".to_string()
            })?;
            let n = n_val.as_i128().map_err(|_| {
                "ElGamal.ThresholdExp: threshold n must be an integer".to_string()
            })?;
            if t != 2 || n != 2 {
                return Err(format!(
                    "ElGamal.ThresholdExp: unsupported threshold {t}-of-{n} (only 2-of-2 is implemented)"
                ));
            }
            Ok("2-of-2".to_string())
        }
        _ => Err(
            "ElGamal.ThresholdExp(curve?, threshold?) expects a curve and optional threshold"
                .to_string(),
        ),
    }
}

pub(super) fn make_threshold_exp_instance(curve: &str, threshold: &str) -> Value {
    let prefix = format!("ThresholdExp::{curve}");
    make_namespace(
        "ElGamal.ThresholdExp",
        vec![
            ("curve", Value::Str(curve.to_string())),
            ("threshold", Value::Str(threshold.to_string())),
            ("keygen", make_builtin_fn(&format!("{prefix}::keygen"))),
            ("zero", make_builtin_fn(&format!("{prefix}::zero"))),
            ("encrypt", make_builtin_fn(&format!("{prefix}::encrypt"))),
            (
                "encrypt_batch",
                make_builtin_fn(&format!("{prefix}::encrypt_batch")),
            ),
            ("hom_add", make_builtin_fn(&format!("{prefix}::hom_add"))),
            (
                "rerand_mul",
                make_builtin_fn(&format!("{prefix}::rerand_mul")),
            ),
            (
                "partial_dec_with_proof",
                make_builtin_fn(&format!("{prefix}::partial_dec_with_proof")),
            ),
            (
                "verify_partial_dec",
                make_builtin_fn(&format!("{prefix}::verify_partial_dec")),
            ),
            (
                "combine_dlog_small",
                make_builtin_fn(&format!("{prefix}::combine_dlog_small")),
            ),
        ],
    )
}

pub(super) fn threshold_exp_sample_scalar(order: &BigInt, rng: &mut impl RngCore) -> BigInt {
    let mut buf = [0u8; 64];
    rng.fill_bytes(&mut buf);
    let mut s = mod_norm(&BigInt::from_bytes_be(Sign::Plus, &buf), order);
    if s.is_zero() {
        s = BigInt::one();
    }
    s
}

pub(super) fn threshold_exp_value_to_scalar(v: &Value, order: &BigInt) -> Result<BigInt, String> {
    match v {
        Value::Bool(b) => Ok(if *b { BigInt::one() } else { BigInt::zero() }),
        Value::Int(_) | Value::BigInt(_) => Ok(mod_norm(&value_to_bigint(v)?, order)),
        Value::Bytes(bs) => Ok(mod_norm(&BigInt::from_bytes_be(Sign::Plus, bs), order)),
        Value::Str(s) => Ok(mod_norm(
            &BigInt::from_bytes_be(Sign::Plus, s.as_bytes()),
            order,
        )),
        other => Err(format!(
            "ThresholdExp expected scalar value, got {}",
            other.type_name()
        )),
    }
}

pub(super) fn threshold_exp_extract_ct(v: &Value) -> Result<(String, Value, Value), String> {
    let Value::Map(m) = v else {
        return Err("ThresholdExp expected ciphertext map".to_string());
    };
    let c1 = m
        .get("c1")
        .ok_or("ThresholdExp ciphertext missing c1")?
        .clone();
    let c2 = m
        .get("c2")
        .ok_or("ThresholdExp ciphertext missing c2")?
        .clone();
    let curve = ec_curve_name(&c1)
        .ok_or("ThresholdExp ciphertext c1 must be an EC point")?
        .to_string();
    if ec_curve_name(&c2) != Some(curve.as_str()) {
        return Err("ThresholdExp ciphertext c1/c2 curve mismatch".to_string());
    }
    if !ec_is_on_curve(&c1)? || !ec_is_on_curve(&c2)? {
        return Err("ThresholdExp ciphertext point is not on curve".to_string());
    }
    Ok((curve, c1, c2))
}

pub(super) fn threshold_exp_dleq_challenge(
    tag: &str,
    curve: &str,
    g: &Value,
    pk_share: &Value,
    c1: &Value,
    c2: &Value,
    share: &Value,
    a1: &Value,
    a2: &Value,
) -> Result<BigInt, String> {
    let mut h = Sha256::new();
    h.update(b"ProofOven::ThresholdExp::ChaumPedersen::DLEQ::v2::");
    h.update((tag.len() as u64).to_le_bytes());
    h.update(tag.as_bytes());
    h.update((curve.len() as u64).to_le_bytes());
    h.update(curve.as_bytes());
    for pt in [g, pk_share, c1, c2, share, a1, a2] {
        let bs = ec_point_to_bytes(pt)?;
        h.update((bs.len() as u64).to_le_bytes());
        h.update(&bs);
    }
    let digest = h.finalize();
    let order = ec_order_for_curve(curve);
    Ok(mod_norm(&BigInt::from_bytes_be(Sign::Plus, &digest), &order))
}

/// Baby-Step Giant-Step discrete-log solver for `gm == m * G` over `0 <= m <= m_max`.
pub(super) fn ec_bsgs_small(curve: &str, gm: &Value, m_max: u64) -> Result<Option<u64>, String> {
    let g = curve_generator(curve);
    let id = curve_identity(curve);
    if ec_points_equal(gm, &id) {
        return Ok(Some(0));
    }
    let step = ((m_max as f64 + 1.0).sqrt().ceil() as u64).max(1);
    let mut baby: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
    let mut cur = id;
    for j in 0..step {
        baby.insert(ec_point_to_bytes(&cur)?, j);
        cur = ec_add(&cur, &g)?;
    }
    let giant_stride = ec_neg(&ec_scalar_mul(&g, &BigInt::from(step))?)?;
    let mut gamma = gm.clone();
    let num_giant = m_max / step + 1;
    for i in 0..=num_giant {
        let key = ec_point_to_bytes(&gamma)?;
        if let Some(&j) = baby.get(&key) {
            let candidate = i * step + j;
            if candidate <= m_max {
                return Ok(Some(candidate));
            }
        }
        gamma = ec_add(&gamma, &giant_stride)?;
    }
    Ok(None)
}

pub(super) fn call_threshold_exp_setup(
    default_curve: &str,
    op: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    match op {
        "keygen" => Some((|| {
            let order = ec_order_for_curve(default_curve);
            let sk_s = threshold_exp_sample_scalar(&order, &mut session.rng);
            let sk_l = threshold_exp_sample_scalar(&order, &mut session.rng);
            let sk_sum = mod_norm(&(&sk_s + &sk_l), &order);
            let g = curve_generator(default_curve);
            let pk = ec_scalar_mul(&g, &sk_sum)?;
            Ok(Value::Tuple(vec![
                pk,
                bigint_to_value(sk_s),
                bigint_to_value(sk_l),
            ]))
        })()),
        "zero" => Some({
            let o = curve_identity(default_curve);
            let mut m = BTreeMap::new();
            m.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpCiphertext".to_string()),
            );
            m.insert("curve".to_string(), Value::Str(default_curve.to_string()));
            m.insert("c1".to_string(), o.clone());
            m.insert("c2".to_string(), o);
            Ok(Value::Map(m))
        }),
        "encrypt" => Some((|| {
            if pos_args.len() != 2 {
                return Err("ThresholdExp.encrypt(pk, m) expects 2 arguments".to_string());
            }
            let pk = &pos_args[0];
            let curve = ec_curve_name(pk)
                .ok_or("ThresholdExp.encrypt: pk must be an EC point")?
                .to_string();
            if !ec_is_on_curve(pk)? || ec_is_identity(pk) {
                return Err("ThresholdExp.encrypt: pk must be a non-identity point on curve".to_string());
            }
            let order = ec_order_for_curve(&curve);
            let msg = threshold_exp_value_to_scalar(&pos_args[1], &order)?;
            let r = threshold_exp_sample_scalar(&order, &mut session.rng);
            let g = curve_generator(&curve);
            let c1 = ec_scalar_mul(&g, &r)?;
            let c2 = ec_add(&ec_scalar_mul(&g, &msg)?, &ec_scalar_mul(pk, &r)?)?;

            let mut ct = BTreeMap::new();
            ct.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpCiphertext".to_string()),
            );
            ct.insert("curve".to_string(), Value::Str(curve));
            ct.insert("c1".to_string(), c1);
            ct.insert("c2".to_string(), c2);

            let mut wit = BTreeMap::new();
            wit.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpWitness".to_string()),
            );
            wit.insert("r".to_string(), bigint_to_value(r));
            wit.insert("m".to_string(), bigint_to_value(msg));
            Ok(Value::Tuple(vec![Value::Map(ct), Value::Map(wit)]))
        })()),
        "encrypt_batch" => Some((|| {
            if pos_args.len() != 2 {
                return Err("ThresholdExp.encrypt_batch(pk, X) expects 2 arguments".to_string());
            }
            let pk = &pos_args[0];
            let curve = ec_curve_name(pk)
                .ok_or("ThresholdExp.encrypt_batch: pk must be an EC point")?
                .to_string();
            if !ec_is_on_curve(pk)? || ec_is_identity(pk) {
                return Err("ThresholdExp.encrypt_batch: pk must be a non-identity point on curve".to_string());
            }
            let order = ec_order_for_curve(&curve);
            let g = curve_generator(&curve);
            let is_indicator_set = matches!(&pos_args[1], Value::Set(_));
            let items: Vec<Value> = match &pos_args[1] {
                Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs.clone(),
                other => vec![other.clone()],
            };

            let mut cts = Vec::with_capacity(items.len());
            let mut rs = Vec::with_capacity(items.len());
            let mut ms = Vec::with_capacity(items.len());
            let mut sum_c1 = curve_identity(&curve);
            let mut sum_c2 = curve_identity(&curve);

            for item in &items {
                // For a `Set` of opaque element IDs (e.g. PSI-CA `{ 0x02, 0x99 }` or `{ SHA256(...) }`),
                // each element encrypts a cardinality indicator `1`; for a `List`/`Tuple` of values,
                // each entry encrypts its scalar value directly.
                let m_i = if is_indicator_set {
                    BigInt::one()
                } else {
                    threshold_exp_value_to_scalar(item, &order)?
                };
                let r_i = threshold_exp_sample_scalar(&order, &mut session.rng);
                let c1_i = ec_scalar_mul(&g, &r_i)?;
                let c2_i = ec_add(&ec_scalar_mul(&g, &m_i)?, &ec_scalar_mul(pk, &r_i)?)?;
                sum_c1 = ec_add(&sum_c1, &c1_i)?;
                sum_c2 = ec_add(&sum_c2, &c2_i)?;

                let mut ct_i = BTreeMap::new();
                ct_i.insert(
                    "__type".to_string(),
                    Value::Str("ThresholdExpCiphertext".to_string()),
                );
                ct_i.insert("curve".to_string(), Value::Str(curve.clone()));
                ct_i.insert("c1".to_string(), c1_i);
                ct_i.insert("c2".to_string(), c2_i);
                cts.push(Value::Map(ct_i));
                rs.push(bigint_to_value(r_i));
                ms.push(bigint_to_value(m_i));
            }

            let mut ct = BTreeMap::new();
            ct.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpBatchCiphertext".to_string()),
            );
            ct.insert("curve".to_string(), Value::Str(curve));
            ct.insert("size".to_string(), Value::Int(items.len() as i128));
            ct.insert("c1".to_string(), sum_c1);
            ct.insert("c2".to_string(), sum_c2);
            ct.insert("ciphertexts".to_string(), Value::List(cts));

            let mut wit = BTreeMap::new();
            wit.insert(
                "__type".to_string(),
                Value::Str("ThresholdExpBatchWitness".to_string()),
            );
            wit.insert("randomness".to_string(), Value::List(rs));
            wit.insert("messages".to_string(), Value::List(ms));

            Ok(Value::Tuple(vec![Value::Map(ct), Value::Map(wit)]))
        })()),
        _ => None,
    }
}
