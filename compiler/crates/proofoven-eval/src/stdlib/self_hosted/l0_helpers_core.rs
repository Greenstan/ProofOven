use crate::eval::EvalSession;
use crate::stdlib::crypto::{self, EdPoint};
use crate::stdlib::{bigint_to_value, value_key_string, value_to_bigint, value_to_bytes_compact, values_equal};
use crate::value::Value;
use num_traits::ToPrimitive;
use rand::RngCore;
use std::collections::BTreeMap;

use super::l0_math::{
    decode_typed_msg_l0, encode_typed_msg_l0, parse_recipient_ids_l0, seq_square_mod,
    wesolowski_pi_mod,
};

pub fn call_l0_helper(
    name: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "__l0_fail" => (|| {
            let msg = pos_args
                .first()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .unwrap_or_else(|| "stdlib error".to_string());
            Err(msg)
        })(),
        "__l0_rand_bytes" => (|| {
            let n = pos_args
                .first()
                .ok_or("__l0_rand_bytes(n) expects 1 arg")?
                .as_i128()?;
            if n < 0 {
                return Err("__l0_rand_bytes length must be >= 0".to_string());
            }
            let mut buf = vec![0u8; n as usize];
            if !buf.is_empty() {
                session.rng.fill_bytes(&mut buf);
            }
            Ok(Value::Bytes(buf))
        })(),
        "__l0_rand_below" => (|| {
            let bound = value_to_bigint(
                pos_args
                    .first()
                    .ok_or("__l0_rand_below(bound) expects 1 arg")?,
            )?;
            let val = crypto::sample_uniform_below(&mut session.rng, &bound)?;
            Ok(bigint_to_value(val))
        })(),
        "__l0_zero_bytes" => (|| {
            let n = pos_args
                .first()
                .ok_or("__l0_zero_bytes(n) expects 1 arg")?
                .as_i128()?;
            if n < 0 {
                return Err("__l0_zero_bytes length must be >= 0".to_string());
            }
            Ok(Value::Bytes(vec![0u8; n as usize]))
        })(),
        "__l0_to_bytes" => (|| {
            let v = pos_args.first().ok_or("__l0_to_bytes(v) expects 1 arg")?;
            Ok(Value::Bytes(v.as_bytes()?))
        })(),
        "__l0_to_bytes_compact" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_to_bytes_compact(v) expects 1 arg")?;
            Ok(Value::Bytes(value_to_bytes_compact(v)?))
        })(),
        "__l0_bit_len" => (|| {
            let bi = value_to_bigint(pos_args.first().ok_or("__l0_bit_len(x) expects 1 arg")?)?;
            Ok(Value::Int(bi.bits() as i128))
        })(),
        "__l0_bigint_be" => (|| {
            let bi = value_to_bigint(pos_args.first().ok_or("__l0_bigint_be(x) expects 1 arg")?)?;
            let (_, be) = bi.to_bytes_be();
            Ok(Value::Bytes(be))
        })(),
        "__l0_set_byte" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_set_byte(bs, idx, val) expects 3 args".to_string());
            }
            let mut bs = pos_args[0].as_bytes()?;
            let idx = pos_args[1].as_i128()? as usize;
            let val = pos_args[2].as_u8()?;
            if idx >= bs.len() {
                return Err(format!(
                    "__l0_set_byte index {idx} out of range {}",
                    bs.len()
                ));
            }
            bs[idx] = val;
            Ok(Value::Bytes(bs))
        })(),
        "__l0_ct_eq_bytes" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_ct_eq_bytes(a, b) expects 2 args".to_string());
            }
            let a = pos_args[0].as_bytes()?;
            let b = pos_args[1].as_bytes()?;
            if a.len() != b.len() {
                return Ok(Value::Bool(false));
            }
            let mut diff = 0u8;
            for (&x, &y) in a.iter().zip(b.iter()) {
                diff |= x ^ y;
            }
            let eq = ((diff as u16).wrapping_sub(1) >> 8) as u8 == 0xFF;
            Ok(Value::Bool(eq))
        })(),
        "__l0_ec_is_point" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_ec_is_point(v) expects 1 arg")?;
            Ok(Value::Bool(crypto::is_ec_point(v)))
        })(),
        "__l0_ec_curve" => (|| {
            let v = pos_args.first().ok_or("__l0_ec_curve(v) expects 1 arg")?;
            if let Value::Map(m) = v {
                if let Some(Value::Str(c)) = m.get("curve") {
                    return Ok(Value::Str(c.clone()));
                }
            }
            Ok(Value::Str("Ristretto255".to_string()))
        })(),
        "__l0_ec_bytes" => (|| {
            let v = pos_args.first().ok_or("__l0_ec_bytes(pt) expects 1 arg")?;
            Ok(Value::Bytes(crypto::ec_point_to_bytes(v)?))
        })(),
        "__l0_ec_batch_mul_base" => (|| {
            let Value::List(xs) = pos_args
                .first()
                .ok_or("__l0_ec_batch_mul_base(scalars) expects 1 list arg")?
            else {
                return Err("__l0_ec_batch_mul_base expects a list of scalars".to_string());
            };
            let mut pts = Vec::with_capacity(xs.len());
            for item in xs {
                let s = value_to_bigint(item)?;
                pts.push(EdPoint::mul_base(&s));
            }
            Ok(Value::List(EdPoint::batch_to_values(&pts)))
        })(),
        "__l0_seq_square" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_seq_square(g, t, n) expects 3 args".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("__l0_seq_square t must be u64")?;
            let n = value_to_bigint(&pos_args[2])?;
            Ok(bigint_to_value(seq_square_mod(&g, t, &n)))
        })(),
        "__l0_wesolowski_pi" => (|| {
            if pos_args.len() != 4 {
                return Err("__l0_wesolowski_pi(g, l, t, n) expects 4 args".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let l = value_to_bigint(&pos_args[1])?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("__l0_wesolowski_pi t must be u64")?;
            let n = value_to_bigint(&pos_args[3])?;
            Ok(bigint_to_value(wesolowski_pi_mod(&g, &l, t, &n)))
        })(),
        "__l0_encode_typed_msg" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_encode_typed_msg(v) expects 1 arg")?;
            Ok(Value::Bytes(encode_typed_msg_l0(v)?))
        })(),
        "__l0_decode_typed_msg" => (|| {
            let bs = pos_args
                .first()
                .ok_or("__l0_decode_typed_msg(bs) expects 1 arg")?
                .as_bytes()?;
            Ok(decode_typed_msg_l0(&bs))
        })(),
        "__l0_is_unit" => (|| {
            let v = pos_args.first().ok_or("__l0_is_unit(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Unit)))
        })(),
        "__l0_is_bool" => (|| {
            let v = pos_args.first().ok_or("__l0_is_bool(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Bool(_))))
        })(),
        "__l0_is_map" => (|| {
            let v = pos_args.first().ok_or("__l0_is_map(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Map(_))))
        })(),
        "__l0_is_list" => (|| {
            let v = pos_args.first().ok_or("__l0_is_list(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::List(_))))
        })(),
        "__l0_has_key" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_has_key(map, key) expects 2 args".to_string());
            }
            let Value::Map(m) = &pos_args[0] else {
                return Ok(Value::Bool(false));
            };
            let k = pos_args[1].as_str()?;
            Ok(Value::Bool(m.contains_key(k)))
        })(),
        "__l0_empty_map" => Ok(Value::Map(BTreeMap::new())),
        "__l0_map_get" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_map_get(map, key) expects 2 args".to_string());
            }
            let Value::Map(m) = &pos_args[0] else {
                return Err("__l0_map_get expects map".to_string());
            };
            let k = pos_args[1].as_str()?;
            m.get(k)
                .cloned()
                .ok_or_else(|| format!("map missing key '{k}'"))
        })(),
        "__l0_map_set" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_map_set(map, key, val) expects 3 args".to_string());
            }
            let Value::Map(mut m) = pos_args[0].clone() else {
                return Err("__l0_map_set expects map".to_string());
            };
            let k = pos_args[1].as_str()?.to_string();
            m.insert(k, pos_args[2].clone());
            Ok(Value::Map(m))
        })(),
        "__l0_sort_unique_ints" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_sort_unique_ints(set, n) expects 2 args".to_string());
            }
            let n = pos_args[1].as_i128()? as usize;
            Ok(Value::List(parse_recipient_ids_l0(&pos_args[0], n)?))
        })(),
        "__l0_try_sort_unique_ints" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_try_sort_unique_ints(set, n) expects 2 args".to_string());
            }
            let n = pos_args[1].as_i128()? as usize;
            match parse_recipient_ids_l0(&pos_args[0], n) {
                Ok(ids) => Ok(Value::Tuple(vec![Value::Bool(true), Value::List(ids)])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::List(Vec::new()),
                ])),
            }
        })(),
        "__l0_unpack_adaptor_presig" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_unpack_adaptor_presig(v) expects 1 arg")?;
            let parsed = match v {
                Value::Map(m) => (|| -> Result<(Value, Value, Value), String> {
                    let r = m.get("R").ok_or("missing R")?.clone();
                    let t = m.get("T").ok_or("missing T")?.clone();
                    let s_hat =
                        bigint_to_value(value_to_bigint(m.get("s_hat").ok_or("missing s_hat")?)?);
                    Ok((r, t, s_hat))
                })(),
                Value::Tuple(xs) | Value::List(xs) if xs.len() == 3 => (|| {
                    Ok((
                        xs[0].clone(),
                        xs[1].clone(),
                        bigint_to_value(value_to_bigint(&xs[2])?),
                    ))
                })(),
                _ => Err("bad".to_string()),
            };
            match parsed {
                Ok((r, t, s)) => Ok(Value::Tuple(vec![Value::Bool(true), r, t, s])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::Unit,
                    Value::Unit,
                    Value::Int(0),
                ])),
            }
        })(),
        "__l0_unpack_schnorr_sig" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_unpack_schnorr_sig(v) expects 1 arg")?;
            let parsed = match v {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (|| -> Result<(Value, Value), String> {
                        Ok((t[0].clone(), bigint_to_value(value_to_bigint(&t[1])?)))
                    })()
                }
                Value::Map(m) => (|| -> Result<(Value, Value), String> {
                    let r = m.get("R").ok_or("missing R")?.clone();
                    let z = bigint_to_value(value_to_bigint(
                        m.get("z").or_else(|| m.get("s")).ok_or("missing z/s")?,
                    )?);
                    Ok((r, z))
                })(),
                _ => Err("bad".to_string()),
            };
            match parsed {
                Ok((r, z)) => Ok(Value::Tuple(vec![Value::Bool(true), r, z])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::Unit,
                    Value::Int(0),
                ])),
            }
        })(),
        "__l0_is_str" => (|| {
            let v = pos_args.first().ok_or("__l0_is_str(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Str(_))))
        })(),
        "__l0_is_bytes" => (|| {
            let v = pos_args.first().ok_or("__l0_is_bytes(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Bytes(_))))
        })(),
        "__l0_is_tuple" => (|| {
            let v = pos_args.first().ok_or("__l0_is_tuple(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Tuple(_))))
        })(),
        "__l0_str_to_bytes" => (|| {
            let s = pos_args
                .first()
                .ok_or("__l0_str_to_bytes(s) expects 1 arg")?
                .as_str()?;
            Ok(Value::Bytes(s.as_bytes().to_vec()))
        })(),
        "__l0_bytes_to_str" => (|| {
            let bs = pos_args
                .first()
                .ok_or("__l0_bytes_to_str(bs) expects 1 arg")?
                .as_bytes()?;
            String::from_utf8(bs)
                .map(Value::Str)
                .map_err(|e| format!("__l0_bytes_to_str: invalid UTF-8: {e}"))
        })(),
        "__l0_str_chars" => (|| {
            let s = pos_args
                .first()
                .ok_or("__l0_str_chars(s) expects 1 arg")?
                .as_str()?;
            Ok(Value::List(
                s.chars().map(|c| Value::Str(c.to_string())).collect(),
            ))
        })(),
        "__l0_join_str" => (|| {
            let Value::List(xs) = pos_args
                .first()
                .ok_or("__l0_join_str(list) expects 1 arg")?
            else {
                return Err("__l0_join_str expects a List".to_string());
            };
            let mut out = String::new();
            for x in xs {
                match x {
                    Value::Str(s) => out.push_str(s),
                    other => out.push_str(&other.to_display_string()),
                }
            }
            Ok(Value::Str(out))
        })(),
        "__l0_value_key_string" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_value_key_string(v) expects 1 arg")?;
            Ok(Value::Str(value_key_string(v)))
        })(),
        "__l0_values_equal" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_values_equal(a, b) expects 2 args".to_string());
            }
            Ok(Value::Bool(values_equal(&pos_args[0], &pos_args[1])))
        })(),
        "__l0_list_set" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_list_set(list, idx, val) expects 3 args".to_string());
            }
            let Value::List(mut xs) = pos_args[0].clone() else {
                return Err("__l0_list_set expects a List".to_string());
            };
            let idx = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "__l0_list_set index must be non-negative".to_string())?;
            if idx >= xs.len() {
                return Err(format!(
                    "__l0_list_set index {idx} out of range {}",
                    xs.len()
                ));
            }
            xs[idx] = pos_args[2].clone();
            Ok(Value::List(xs))
        })(),
        "__l0_map_entries" => (|| {
            let Value::Map(m) = pos_args
                .first()
                .ok_or("__l0_map_entries(map) expects 1 arg")?
            else {
                return Err("__l0_map_entries expects a Map".to_string());
            };
            Ok(Value::List(
                m.iter()
                    .map(|(k, v)| Value::Tuple(vec![Value::Str(k.clone()), v.clone()]))
                    .collect(),
            ))
        })(),
        "__l0_try_parse_int" => (|| {
            let s = pos_args
                .first()
                .ok_or("__l0_try_parse_int(s) expects 1 arg")?
                .as_str()?;
            match s.parse::<i128>() {
                Ok(n) => Ok(Value::Tuple(vec![Value::Bool(true), Value::Int(n)])),
                Err(_) => Ok(Value::Tuple(vec![Value::Bool(false), Value::Int(0)])),
            }
        })(),
        "__l0_to_bigint_le_bytes" => (|| {
            let bi = value_to_bigint(
                pos_args
                    .first()
                    .ok_or("__l0_to_bigint_le_bytes(x) expects 1 arg")?,
            )?;
            let (_, le) = bi.to_bytes_le();
            Ok(Value::Bytes(le))
        })(),
        "__l0_popcount_byte" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_popcount_byte(b) expects 1 arg")?
                .as_i128()?;
            let b = (v & 0xff) as u8;
            Ok(Value::Int(b.count_ones() as i128))
        })(),
        _ => return super::l0_helpers_crypto::call_crypto(name, pos_args, session),
    };
    Some(res)
}
