use crate::eval::EvalSession;
use crate::stdlib::crypto;
use crate::stdlib::math::{is_prime_big, mod_norm};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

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
            let g_big = value_to_bigint(&pos_args[0])?;
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("VDF.eval T must be a non-negative u64")?;
            let n_big = value_to_bigint(&pos_args[2])?;
            if n_big < BigInt::from(15u32) || n_big.is_even() || is_prime_big(&n_big) {
                return Err("VDF.eval requires odd composite modulus N >= 15".to_string());
            }
            if t == 0 || t > 5_000_000 {
                return Err("VDF.eval requires 1 <= T <= 5000000".to_string());
            }
            let one = BigInt::one();
            if g_big <= one || g_big >= n_big || !g_big.gcd(&n_big).is_one() {
                return Err("VDF.eval requires 1 < g < N with gcd(g, N) == 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_eval",
                vec![bigint_to_value(g_big), Value::Int(t as i128), bigint_to_value(n_big)],
                session,
            )
        })(),
        "VDF.verify" => (|| {
            if pos_args.len() != 5 {
                return Err("VDF.verify(g, y, pi, T, N) expects 5 arguments".to_string());
            }
            let g_big = value_to_bigint(&pos_args[0])?;
            let y_big = value_to_bigint(&pos_args[1])?;
            let pi_big = value_to_bigint(&pos_args[2])?;
            let t = value_to_bigint(&pos_args[3])?
                .to_u64()
                .ok_or("VDF.verify T must be a non-negative u64")?;
            let n_big = value_to_bigint(&pos_args[4])?;
            if n_big < BigInt::from(3u32) {
                return Err("VDF.verify requires modulus N >= 3".to_string());
            }
            let one = BigInt::one();
            if n_big.is_even()
                || is_prime_big(&n_big)
                || t == 0
                || g_big <= one
                || g_big >= n_big
                || !g_big.gcd(&n_big).is_one()
                || y_big <= one
                || y_big >= n_big
                || !y_big.gcd(&n_big).is_one()
                || pi_big < one
                || pi_big >= n_big
                || !pi_big.gcd(&n_big).is_one()
            {
                return Ok(Value::Bool(false));
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_verify",
                vec![
                    bigint_to_value(g_big),
                    bigint_to_value(y_big),
                    bigint_to_value(pi_big),
                    Value::Int(t as i128),
                    bigint_to_value(n_big),
                ],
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
            let n_big = value_to_bigint(&pos_args[2])?;
            if n_big < BigInt::from(15u32) || n_big.is_even() || is_prime_big(&n_big) {
                return Err("TLP.lock requires odd composite modulus N >= 15".to_string());
            }
            let n = bigint_to_value(n_big);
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
            let n_big = value_to_bigint(&pos_args[3])?;
            if n_big < BigInt::from(15u32) || n_big.is_even() || is_prime_big(&n_big) {
                return Err("TLP.unlock requires odd composite modulus N >= 15".to_string());
            }
            let a_big = value_to_bigint(&pos_args[0])?;
            if a_big <= BigInt::one() || a_big >= n_big || !a_big.gcd(&n_big).is_one() {
                return Ok(Value::Unit);
            }
            let a = bigint_to_value(a_big);
            let c_enc = Value::Bytes(pos_args[1].as_bytes()?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.unlock T must be a non-negative u64")?;
            let n = bigint_to_value(n_big);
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
            let n_big = value_to_bigint(&pos_args[3])?;
            let phi_big = value_to_bigint(&pos_args[4])?;
            if n_big < BigInt::from(15u32)
                || n_big.is_even()
                || is_prime_big(&n_big)
                || phi_big < BigInt::from(2u32)
            {
                return Err("TLP.trapdoor_unlock requires valid odd composite N and phi_N".to_string());
            }
            let a_big = value_to_bigint(&pos_args[0])?;
            if a_big <= BigInt::one() || a_big >= n_big || !a_big.gcd(&n_big).is_one() {
                return Ok(Value::Unit);
            }
            let a = bigint_to_value(a_big);
            let c_enc = Value::Bytes(pos_args[1].as_bytes()?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.trapdoor_unlock T must be a non-negative u64")?;
            let n = bigint_to_value(n_big);
            let phi_n = bigint_to_value(phi_big);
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
            let l = crypto::ristretto_order();
            let sk_big = mod_norm(&value_to_bigint(&pos_args[0])?, &l);
            if sk_big.is_zero() {
                return Err("AdaptorSig.pre_sign: zero secret key rejected".to_string());
            }
            if crypto::ec_curve_name(&pos_args[1]) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(&pos_args[1])?
                || crypto::ec_is_identity(&pos_args[1])
            {
                return Err("AdaptorSig.pre_sign stmt_T must be a valid non-identity Ristretto255 point".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_pre_sign",
                vec![bigint_to_value(sk_big), pos_args[1].clone(), pos_args[2].clone()],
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
            let (pk, stmt_t, pre_sig) = (&pos_args[0], &pos_args[1], &pos_args[3]);
            if crypto::ec_curve_name(pk) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(pk).unwrap_or(false)
                || crypto::ec_is_identity(pk)
                || crypto::ec_curve_name(stmt_t) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(stmt_t).unwrap_or(false)
                || crypto::ec_is_identity(stmt_t)
            {
                return Ok(Value::Bool(false));
            }
            let unpacked = match pre_sig {
                Value::Map(m) => (|| -> Result<(Value, Value, BigInt), ()> {
                    let r = m.get("R").ok_or(())?.clone();
                    let t = m.get("T").ok_or(())?.clone();
                    let s = value_to_bigint(m.get("s_hat").ok_or(())?).map_err(|_| ())?;
                    Ok((r, t, s))
                })(),
                Value::Tuple(xs) | Value::List(xs) if xs.len() == 3 => (|| {
                    let s = value_to_bigint(&xs[2]).map_err(|_| ())?;
                    Ok((xs[0].clone(), xs[1].clone(), s))
                })(),
                _ => Err(()),
            };
            let Ok((r_pt, t_pt, s_hat)) = unpacked else {
                return Ok(Value::Bool(false));
            };
            let l = crypto::ristretto_order();
            if crypto::ec_curve_name(&r_pt) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(&r_pt).unwrap_or(false)
                || crypto::ec_is_identity(&r_pt)
                || !crypto::ec_points_equal(&t_pt, stmt_t)
                || s_hat.sign() == Sign::Minus
                || s_hat >= l
                || !crypto::ec_add(&r_pt, stmt_t)
                    .map(|ra| !crypto::ec_is_identity(&ra))
                    .unwrap_or(false)
            {
                return Ok(Value::Bool(false));
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_pre_verify",
                vec![
                    pk.clone(),
                    stmt_t.clone(),
                    pos_args[2].clone(),
                    pre_sig.clone(),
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
            let (pk, sig) = (&pos_args[0], &pos_args[2]);
            if crypto::ec_curve_name(pk) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(pk).unwrap_or(false)
                || crypto::ec_is_identity(pk)
            {
                return Ok(Value::Bool(false));
            }
            let unpacked = match sig {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    value_to_bigint(&t[1]).ok().map(|s| (t[0].clone(), s))
                }
                Value::Map(m) => {
                    let r = m.get("R").cloned();
                    let s = m
                        .get("z")
                        .or_else(|| m.get("s"))
                        .and_then(|v| value_to_bigint(v).ok());
                    r.zip(s)
                }
                _ => None,
            };
            let Some((r_pt, s)) = unpacked else {
                return Ok(Value::Bool(false));
            };
            let l = crypto::ristretto_order();
            if crypto::ec_curve_name(&r_pt) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(&r_pt).unwrap_or(false)
                || crypto::ec_is_identity(&r_pt)
                || s.sign() == Sign::Minus
                || s >= l
            {
                return Ok(Value::Bool(false));
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_verify",
                vec![pk.clone(), pos_args[1].clone(), sig.clone()],
                session,
            )
        })(),
        "AdaptorSig.extract" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.extract(pre_sig, sig) expects 2 arguments".to_string());
            }
            let (r_pt, stmt_t, s_hat) = match &pos_args[0] {
                Value::Map(m) => (
                    m.get("R").ok_or("pre_sig missing R")?.clone(),
                    m.get("T").ok_or("pre_sig missing T")?.clone(),
                    value_to_bigint(m.get("s_hat").ok_or("pre_sig missing s_hat")?)?,
                ),
                Value::Tuple(xs) | Value::List(xs) if xs.len() == 3 => {
                    (xs[0].clone(), xs[1].clone(), value_to_bigint(&xs[2])?)
                }
                _ => return Err("pre_sig must be AdaptorPreSig map or (R, T, s_hat) tuple".to_string()),
            };
            let (r_sig, s) = match &pos_args[1] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (t[0].clone(), value_to_bigint(&t[1])?)
                }
                Value::Map(m) => (
                    m.get("R").ok_or("signature missing R")?.clone(),
                    value_to_bigint(m.get("z").or_else(|| m.get("s")).ok_or("signature missing z/s")?)?,
                ),
                _ => return Err("signature must be (R, z) tuple".to_string()),
            };
            let l = crypto::ristretto_order();
            if crypto::ec_curve_name(&r_pt) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(&r_pt)?
                || crypto::ec_is_identity(&r_pt)
                || crypto::ec_curve_name(&stmt_t) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(&stmt_t)?
                || crypto::ec_is_identity(&stmt_t)
                || crypto::ec_curve_name(&r_sig) != Some("Ristretto255")
                || !crypto::ec_is_on_curve(&r_sig)?
                || crypto::ec_is_identity(&r_sig)
            {
                return Err("AdaptorSig.extract: invalid or identity point in pre-signature/signature".to_string());
            }
            if s_hat.sign() == Sign::Minus || s_hat >= l || s.sign() == Sign::Minus || s >= l {
                return Err("AdaptorSig.extract: non-canonical scalar in pre-signature/signature".to_string());
            }
            let expected_r_sig = crypto::ec_add(&r_pt, &stmt_t)?;
            if !crypto::ec_points_equal(&r_sig, &expected_r_sig) {
                return Err("AdaptorSig.extract: signature commitment does not match R + T".to_string());
            }
            let t = mod_norm(&(s - s_hat), &l);
            if t.is_zero() {
                return Err("AdaptorSig.extract: extracted witness is zero".to_string());
            }
            let g = crypto::curve_generator("Ristretto255");
            if !crypto::ec_points_equal(&crypto::ec_scalar_mul(&g, &t)?, &stmt_t) {
                return Err("AdaptorSig.extract: extracted witness does not satisfy t * G == T".to_string());
            }
            Ok(bigint_to_value(t))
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
