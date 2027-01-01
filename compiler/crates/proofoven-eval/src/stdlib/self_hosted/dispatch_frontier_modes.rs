use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_traits::ToPrimitive;

use super::registry::MOD_FRONTIER_MODES;
use super::runtime::invoke_self_hosted_fn;

pub(super) fn call(
    canonical_name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match canonical_name {
        // --- 7. Frontier Modes (`frontier_modes.oven`) ---
        "VDF.eval" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.eval(g, T, N) expects 3 arguments".to_string());
            }
            let g = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("VDF.eval T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[2])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_eval",
                vec![g, Value::Int(t as i128), n],
                session,
            )
        })(),
        "VDF.verify" => (|| {
            if pos_args.len() != 5 {
                return Err("VDF.verify(g, y, pi, T, N) expects 5 arguments".to_string());
            }
            let g = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let y = bigint_to_value(value_to_bigint(&pos_args[1])?);
            let pi = bigint_to_value(value_to_bigint(&pos_args[2])?);
            let t = value_to_bigint(&pos_args[3])?
                .to_u64()
                .ok_or("VDF.verify T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[4])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_verify",
                vec![g, y, pi, Value::Int(t as i128), n],
                session,
            )
        })(),
        "VDF.challenge_prime" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.challenge_prime(g, y, T) expects 3 arguments".to_string());
            }
            let g = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let y = bigint_to_value(value_to_bigint(&pos_args[1])?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("VDF.challenge_prime T must be a non-negative u64")?;
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_challenge_prime",
                vec![g, y, Value::Int(t as i128)],
                session,
            )
        })(),
        "TLP.setup" => (|| {
            if pos_args.len() != 2 {
                return Err("TLP.setup(p, q) expects 2 arguments".to_string());
            }
            let p = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let q = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_FRONTIER_MODES, "tlp_setup", vec![p, q], session)
        })(),
        "TLP.lock" => (|| {
            if pos_args.len() != 3 && pos_args.len() != 4 {
                return Err("TLP.lock(msg, T, N, phi_N?) expects 3 or 4 arguments".to_string());
            }
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("TLP.lock T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[2])?);
            let (has_phi, phi_v) = match pos_args.get(3) {
                Some(v) => (true, bigint_to_value(value_to_bigint(v)?)),
                None => (false, Value::Int(0)),
            };
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tlp_lock",
                vec![
                    pos_args[0].clone(),
                    Value::Int(t as i128),
                    n,
                    Value::Bool(has_phi),
                    phi_v,
                ],
                session,
            )
        })(),
        "TLP.unlock" => (|| {
            if pos_args.len() != 4 {
                return Err("TLP.unlock(a, c_enc, T, N) expects 4 arguments".to_string());
            }
            let a = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let c_enc = Value::Bytes(pos_args[1].as_bytes()?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.unlock T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[3])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tlp_unlock",
                vec![a, c_enc, Value::Int(t as i128), n],
                session,
            )
        })(),
        "TLP.trapdoor_unlock" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "TLP.trapdoor_unlock(a, c_enc, T, N, phi_N) expects 5 arguments".to_string(),
                );
            }
            let a = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let c_enc = Value::Bytes(pos_args[1].as_bytes()?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.trapdoor_unlock T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[3])?);
            let phi_n = bigint_to_value(value_to_bigint(&pos_args[4])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tlp_trapdoor_unlock",
                vec![a, c_enc, Value::Int(t as i128), n, phi_n],
                session,
            )
        })(),
        "AdaptorSig.keygen" | "AdaptorSig.gen_statement" => (|| {
            if !pos_args.is_empty() {
                return Err(format!("{canonical_name}() expects 0 arguments"));
            }
            invoke_self_hosted_fn(MOD_FRONTIER_MODES, "adaptor_keygen", vec![], session)
        })(),
        "AdaptorSig.pre_sign" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.pre_sign(sk, stmt_T, msg) expects 3 arguments".to_string());
            }
            let sk = bigint_to_value(value_to_bigint(&pos_args[0])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_pre_sign",
                vec![sk, pos_args[1].clone(), pos_args[2].clone()],
                session,
            )
        })(),
        "AdaptorSig.pre_verify" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "AdaptorSig.pre_verify(pk, stmt_T, msg, pre_sig) expects 4 arguments"
                        .to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_pre_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                    pos_args[3].clone(),
                ],
                session,
            )
        })(),
        "AdaptorSig.adapt" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.adapt(pre_sig, witness_t) expects 2 arguments".to_string());
            }
            let wit = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_adapt",
                vec![pos_args[0].clone(), wit],
                session,
            )
        })(),
        "AdaptorSig.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.verify(pk, msg, sig) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "AdaptorSig.extract" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.extract(pre_sig, sig) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_extract",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "BroadcastEnc.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("BroadcastEnc.setup(n) expects 1 argument".to_string());
            }
            let n = pos_args[0].as_i128()?;
            if n <= 0 {
                return Err("BroadcastEnc.setup(n) requires n >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_setup",
                vec![Value::Int(n)],
                session,
            )
        })(),
        "BroadcastEnc.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("BroadcastEnc.keygen(msk, user_id) expects 2 arguments".to_string());
            }
            let uid = pos_args[1].as_i128()?;
            if uid <= 0 {
                return Err("BroadcastEnc.keygen user_id must be >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_keygen",
                vec![pos_args[0].clone(), Value::Int(uid)],
                session,
            )
        })(),
        "BroadcastEnc.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.encrypt(pk, recipient_set, msg) expects 3 arguments".to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_encrypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "BroadcastEnc.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.decrypt(sk_i, recipient_set, ct) expects 3 arguments".to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_decrypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "TraitorTracing.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("TraitorTracing.setup(n) expects 1 argument".to_string());
            }
            let n = pos_args[0].as_i128()?;
            if n <= 0 {
                return Err("TraitorTracing.setup(n) requires n >= 1".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_MODES, "tt_setup", vec![Value::Int(n)], session)
        })(),
        "TraitorTracing.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.keygen(msk, idx) expects 2 arguments".to_string());
            }
            let idx = pos_args[1].as_i128()?;
            if idx <= 0 {
                return Err("TraitorTracing.keygen idx must be >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_keygen",
                vec![pos_args[0].clone(), Value::Int(idx)],
                session,
            )
        })(),
        "TraitorTracing.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.encrypt(pk, msg) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_encrypt_index",
                vec![pos_args[0].clone(), pos_args[1].clone(), Value::Int(1)],
                session,
            )
        })(),
        "TraitorTracing.encrypt_index" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.encrypt_index(pk, msg, cutoff_i) expects 3 arguments"
                        .to_string(),
                );
            }
            let cutoff = pos_args[2].as_i128()?;
            if cutoff <= 0 {
                return Err("TraitorTracing.encrypt_index cutoff_i must be >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_encrypt_index",
                vec![pos_args[0].clone(), pos_args[1].clone(), Value::Int(cutoff)],
                session,
            )
        })(),
        "TraitorTracing.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "TraitorTracing.trace_keys" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.trace_keys(pk, msk, traitor_sks) expects 3 arguments"
                        .to_string(),
                );
            }
            let keys: Vec<Value> = match &pos_args[2] {
                Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs.clone(),
                Value::Map(_) => vec![pos_args[2].clone()],
                _ => {
                    return Err(
                        "TraitorTracing.trace_keys expects a list of traitor secret keys"
                            .to_string(),
                    );
                }
            };
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_trace_keys",
                vec![pos_args[0].clone(), pos_args[1].clone(), Value::List(keys)],
                session,
            )
        })(),


        _ => return None,
    };
    Some(res)
}
