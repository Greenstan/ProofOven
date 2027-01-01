use crate::eval::EvalSession;
use crate::stdlib::crypto;
use crate::stdlib::{bigint_to_value, value_to_bigint, value_to_bytes_compact};
use crate::value::Value;

use super::registry::MOD_FRONTIER_ADV;
use super::runtime::invoke_self_hosted_fn;

pub(super) fn call(
    canonical_name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match canonical_name {
        // --- 9. Advanced Frontier Schemes (`frontier_advanced.oven`) ---
        "FROST.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("FROST.keygen(t, n) expects 2 arguments".to_string());
            }
            let t = pos_args[0].as_i128()?;
            let n = pos_args[1].as_i128()?;
            if t <= 0 || n <= 0 {
                return Err("FROST.keygen requires positive t and n".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_keygen",
                vec![Value::Int(t), Value::Int(n)],
                session,
            )
        })(),
        "FROST.nonce_commit" => (|| {
            if pos_args.len() != 1 {
                return Err("FROST.nonce_commit(share) expects 1 argument".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_nonce_commit",
                vec![pos_args[0].clone()],
                session,
            )
        })(),
        "FROST.sign_share" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "FROST.sign_share(share, nonces, all_comms, msg) expects 4 arguments"
                        .to_string(),
                );
            }
            let Value::Map(sm) = &pos_args[0] else {
                return Err("FROST.sign_share expects share map".to_string());
            };
            let Value::Map(nm) = &pos_args[1] else {
                return Err("FROST.sign_share expects nonces map".to_string());
            };
            let id = sm.get("id").ok_or("share missing id")?.as_i128()?;
            let n_id = nm.get("id").ok_or("nonces missing id")?.as_i128()?;
            if id != n_id {
                return Err("FROST.sign_share: share id and nonces id mismatch".to_string());
            }
            let s_i = bigint_to_value(value_to_bigint(
                sm.get("secret").ok_or("share missing secret")?,
            )?);
            let group_pk = sm.get("group_pk").ok_or("share missing group_pk")?.clone();
            let d_i = bigint_to_value(value_to_bigint(nm.get("d").ok_or("nonces missing d")?)?);
            let e_i = bigint_to_value(value_to_bigint(nm.get("e").ok_or("nonces missing e")?)?);
            let raw_comms = match &pos_args[2] {
                Value::List(xs) | Value::Tuple(xs) => {
                    if xs.is_empty() {
                        return Err("FROST all_comms must be non-empty".to_string());
                    }
                    xs
                }
                _ => return Err("FROST all_comms must be a list of commitments".to_string()),
            };
            let mut unpacked_comms = Vec::with_capacity(raw_comms.len());
            for item in raw_comms {
                let Value::Map(cm) = item else {
                    return Err("each FROST commitment must be a map".to_string());
                };
                let cid = cm.get("id").ok_or("comm missing id")?.as_i128()?;
                let big_d = cm.get("D").ok_or("comm missing D")?;
                let big_e = cm.get("E").ok_or("comm missing E")?;
                if !crypto::is_ec_point(big_d)
                    || !crypto::is_ec_point(big_e)
                    || !crypto::ec_is_on_curve(big_d).unwrap_or(false)
                    || !crypto::ec_is_on_curve(big_e).unwrap_or(false)
                {
                    return Err("FROST commitment point is not on Ristretto255".to_string());
                }
                let d_bytes = crypto::ec_point_to_bytes(big_d)?;
                let e_bytes = crypto::ec_point_to_bytes(big_e)?;
                unpacked_comms.push(Value::Tuple(vec![
                    Value::Int(cid),
                    big_d.clone(),
                    big_e.clone(),
                    Value::Bytes(d_bytes),
                    Value::Bytes(e_bytes),
                ]));
            }
            let msg = Value::Bytes(value_to_bytes_compact(&pos_args[3])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_sign_share_unpacked",
                vec![
                    Value::Int(id),
                    s_i,
                    group_pk,
                    d_i,
                    e_i,
                    Value::List(unpacked_comms),
                    msg,
                ],
                session,
            )
        })(),
        "FROST.aggregate" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "FROST.aggregate(all_comms, shares_z, msg) expects 3 arguments".to_string(),
                );
            }
            let raw_comms = match &pos_args[0] {
                Value::List(xs) | Value::Tuple(xs) => {
                    if xs.is_empty() {
                        return Err("FROST all_comms must be non-empty".to_string());
                    }
                    xs
                }
                _ => return Err("FROST all_comms must be a list of commitments".to_string()),
            };
            let mut unpacked_comms = Vec::with_capacity(raw_comms.len());
            for item in raw_comms {
                let Value::Map(cm) = item else {
                    return Err("each FROST commitment must be a map".to_string());
                };
                let cid = cm.get("id").ok_or("comm missing id")?.as_i128()?;
                let big_d = cm.get("D").ok_or("comm missing D")?;
                let big_e = cm.get("E").ok_or("comm missing E")?;
                if !crypto::is_ec_point(big_d)
                    || !crypto::is_ec_point(big_e)
                    || !crypto::ec_is_on_curve(big_d).unwrap_or(false)
                    || !crypto::ec_is_on_curve(big_e).unwrap_or(false)
                {
                    return Err("FROST commitment point is not on Ristretto255".to_string());
                }
                let d_bytes = crypto::ec_point_to_bytes(big_d)?;
                let e_bytes = crypto::ec_point_to_bytes(big_e)?;
                unpacked_comms.push(Value::Tuple(vec![
                    Value::Int(cid),
                    big_d.clone(),
                    big_e.clone(),
                    Value::Bytes(d_bytes),
                    Value::Bytes(e_bytes),
                ]));
            }
            let zs_list = match &pos_args[1] {
                Value::List(xs) | Value::Tuple(xs) => Value::List(xs.clone()),
                _ => {
                    return Err("FROST.aggregate expects a list of partial signatures".to_string());
                }
            };
            let msg = Value::Bytes(value_to_bytes_compact(&pos_args[2])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_aggregate_unpacked",
                vec![Value::List(unpacked_comms), zs_list, msg],
                session,
            )
        })(),
        "FROST.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("FROST.verify(group_pk, msg, sig) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "IPFE.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("IPFE.setup(dim) expects 1 argument".to_string());
            }
            let dim = pos_args[0].as_i128()?;
            if dim <= 0 {
                return Err("IPFE.setup(dim) requires dim >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_setup",
                vec![Value::Int(dim)],
                session,
            )
        })(),
        "IPFE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.keygen(msk, y_vec) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_keygen",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "IPFE.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.encrypt(pk, x_vec) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "IPFE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.decrypt(sk_y, ct) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "ABE.setup" => (|| {
            if !pos_args.is_empty() {
                return Err("ABE.setup() expects 0 arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_ADV, "abe_setup", vec![], session)
        })(),
        "ABE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.keygen(msk, attrs) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "abe_keygen",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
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
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "abe_encrypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    Value::Int(thr),
                    pos_args[3].clone(),
                ],
                session,
            )
        })(),
        "ABE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "abe_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "PuncturedPRF.keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("PuncturedPRF.keygen() expects 0 arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_ADV, "pprf_keygen", vec![], session)
        })(),
        "PuncturedPRF.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.eval(k, x) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "pprf_eval",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "PuncturedPRF.puncture" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.puncture(k, x_star) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "pprf_puncture",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "PuncturedPRF.eval_punctured" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "PuncturedPRF.eval_punctured(k_punct, x) expects 2 arguments".to_string(),
                );
            }
            let Value::Map(km) = &pos_args[0] else {
                return Err("PuncturedPRF.eval_punctured expects punctured key map".to_string());
            };
            let p_star = km
                .get("punctured_path")
                .ok_or("punctured key missing punctured_path")?
                .as_bytes()?;
            if p_star.len() != 16 {
                return Err("invalid punctured_path length".to_string());
            }
            let Value::List(copath) = km.get("copath").ok_or("punctured key missing copath")?
            else {
                return Err("punctured key missing copath list".to_string());
            };
            if copath.len() != 128 {
                return Err("invalid copath depth".to_string());
            }
            // Compute path & divergence check in `.oven` by passing only the needed copath node
            // Wait: pass p_star and copath via lightweight slice? No, find diverge index in `.oven`!
            // Actually, we can avoid cloning all 128 copath elements if we pass them OR wait:
            // let's check p_star vs path! No, keep GGM algorithm in `.oven` - just pass (p_star, copath, x)!
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "pprf_eval_punctured_unpacked",
                vec![
                    Value::Bytes(p_star),
                    Value::List(copath.clone()),
                    pos_args[1].clone(),
                ],
                session,
            )
        })(),
        "iO.obfuscate" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.obfuscate(tag, table_or_spec) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_obfuscate",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "iO.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.eval(obf, x) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_eval",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "iO.check_equiv" => (|| {
            if pos_args.len() != 3 {
                return Err("iO.check_equiv(c0, c1, domain) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_check_equiv",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "iO.sw_pke_keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("iO.sw_pke_keygen() expects 0 arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_ADV, "io_sw_pke_keygen", vec![], session)
        })(),
        "iO.sw_pke_encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_encrypt(pk, msg) expects 2 arguments".to_string());
            }
            let Value::Map(pkm) = &pos_args[0] else {
                return Err("iO.sw_pke_encrypt expects pk from iO.sw_pke_keygen".to_string());
            };
            let handle_vec = pkm
                .get("obf_handle")
                .ok_or("invalid SW_PKE_PK key")?
                .as_bytes()?;
            let handle = crate::stdlib::frontier::sw_pke_has_obf_program(&handle_vec)?;
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_sw_pke_encrypt_unpacked",
                vec![Value::Bytes(handle.to_vec()), pos_args[1].clone()],
                session,
            )
        })(),
        "iO.sw_pke_decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let Value::Map(skm) = &pos_args[0] else {
                return Err("iO.sw_pke_decrypt expects sk from iO.sw_pke_keygen".to_string());
            };
            let Value::Map(ctm) = &pos_args[1] else {
                return Err("iO.sw_pke_decrypt expects ct map".to_string());
            };
            let k = skm.get("prf_key").ok_or("sk missing prf_key")?.as_bytes()?;
            if k.len() != 32 {
                return Ok(Value::Unit);
            }
            let (Some(t_val), Some(body_val), Some(tag_val)) =
                (ctm.get("t"), ctm.get("body"), ctm.get("tag"))
            else {
                return Ok(Value::Unit);
            };
            if !matches!(t_val, Value::Bytes(_) | Value::Str(_))
                || !matches!(body_val, Value::Bytes(_) | Value::Str(_))
                || !matches!(tag_val, Value::Bytes(_) | Value::Str(_))
            {
                return Ok(Value::Unit);
            }
            let t_bytes = t_val.as_bytes()?;
            let body = body_val.as_bytes()?;
            let mac_tag = tag_val.as_bytes()?;
            if t_bytes.len() != 32 || mac_tag.len() != 32 {
                return Ok(Value::Unit);
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_sw_pke_decrypt_unpacked",
                vec![
                    Value::Bytes(k),
                    t_val.clone(),
                    Value::Bytes(t_bytes),
                    Value::Bytes(body),
                    Value::Bytes(mac_tag),
                ],
                session,
            )
        })(),

        _ => return None,
    };
    Some(res)
}
