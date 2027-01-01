use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, default_field_prime, value_to_bigint};
use crate::value::Value;

use super::dispatch::{curve_name_from_arg, extract_rsa_pk_fields, extract_rsa_sk_fields, find_named};
use super::registry::{MOD_AES_MODES, MOD_ELGAMAL, MOD_HMAC, MOD_RABIN_GM_PAILLIER, MOD_RSA_PADDING, MOD_SHAMIR};
use super::runtime::invoke_self_hosted_fn;

pub(super) fn call(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match canonical_name {
        // --- 1. HMAC-SHA256 (`hmac_sha256.oven`) ---
        "HMAC_SHA256" => (|| {
            if pos_args.len() != 2 {
                return Err("HMAC_SHA256(key, msg) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_HMAC,
                "hmac_sha256",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),

        // --- 2. AES Modes & CMAC (`aes_modes.oven`) ---
        "AES_CTR.encrypt" | "AES_CTR.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!(
                    "{canonical_name}(key_16, iv_16, data) expects 3 arguments"
                ));
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_ctr_crypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "AES_OFB.encrypt" | "AES_OFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!(
                    "{canonical_name}(key_16, iv_16, data) expects 3 arguments"
                ));
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_ofb_crypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "AES_CFB.encrypt" | "AES_CFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!(
                    "{canonical_name}(key_16, iv_16, data) expects 3 arguments"
                ));
            }
            let is_dec = canonical_name.ends_with(".decrypt");
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_cfb_crypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                    Value::Bool(is_dec),
                ],
                session,
            )
        })(),
        "AES_CMAC.mac" => (|| {
            if pos_args.len() != 2 {
                return Err("AES_CMAC.mac(key_16, msg) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_cmac_mac",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "AES_CMAC.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AES_CMAC.verify(key_16, msg, tag_16) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_cmac_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),

        // --- 3. Shamir Secret Sharing (`shamir.oven`) ---
        "Shamir.split" => (|| {
            if pos_args.len() < 3 {
                return Err("Shamir.split(secret, t, n, p?) expects 3 or 4 args".to_string());
            }
            let secret = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let t = pos_args[1].as_i128()?;
            let n = pos_args[2].as_i128()?;
            if t <= 0 || t > n {
                return Err("Shamir.split requires 1 <= t <= n".to_string());
            }
            let p = match pos_args.get(3) {
                Some(v) => bigint_to_value(value_to_bigint(v)?),
                None => bigint_to_value(default_field_prime()),
            };
            invoke_self_hosted_fn(
                MOD_SHAMIR,
                "shamir_split",
                vec![secret, Value::Int(t), Value::Int(n), p],
                session,
            )
        })(),
        "Shamir.reconstruct" => (|| {
            if pos_args.is_empty() {
                return Err("Shamir.reconstruct(shares, p?) expects 1 or 2 args".to_string());
            }
            if !matches!(&pos_args[0], Value::List(_)) {
                return Err("Shamir.reconstruct shares must be a list".to_string());
            }
            let p = match pos_args.get(1) {
                Some(v) => bigint_to_value(value_to_bigint(v)?),
                None => bigint_to_value(default_field_prime()),
            };
            invoke_self_hosted_fn(
                MOD_SHAMIR,
                "shamir_reconstruct",
                vec![pos_args[0].clone(), p],
                session,
            )
        })(),

        // --- 4. Exponential ElGamal (`elgamal.oven`) ---
        "ElGamal.keygen" => (|| {
            let curve = curve_name_from_arg(pos_args.first())?;
            invoke_self_hosted_fn(
                MOD_ELGAMAL,
                "elgamal_keygen",
                vec![Value::Str(curve.to_string())],
                session,
            )
        })(),
        "ElGamal.encrypt" => (|| {
            if pos_args.len() < 2 {
                return Err("ElGamal.encrypt(pk, m) expects 2 args".to_string());
            }
            let m = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_ELGAMAL,
                "elgamal_encrypt",
                vec![pos_args[0].clone(), m],
                session,
            )
        })(),
        "ElGamal.decrypt" => (|| {
            if pos_args.len() < 2 {
                return Err("ElGamal.decrypt(sk, ct) expects 2 args".to_string());
            }
            let sk = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let (c1, c2) = match &pos_args[1] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (t[0].clone(), t[1].clone()),
                _ => return Err("ElGamal.decrypt ct must be (c1, c2)".to_string()),
            };
            let max_m = pos_args
                .get(2)
                .and_then(|v| v.as_i128().ok())
                .unwrap_or(256);
            invoke_self_hosted_fn(
                MOD_ELGAMAL,
                "elgamal_decrypt",
                vec![sk, c1, c2, Value::Int(max_m)],
                session,
            )
        })(),

        // --- 5. Rabin, Goldwasser-Micali, Paillier (`rabin_gm_paillier.oven`) ---
        "Rabin.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "Rabin.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "rabin_keygen",
                vec![Value::Int(bits as i128)],
                session,
            )
        })(),
        "Rabin.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("Rabin.eval(n, x) expects 2 arguments".to_string());
            }
            let n = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let x = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_RABIN_GM_PAILLIER, "rabin_eval", vec![n, x], session)
        })(),
        "Rabin.invert" => (|| {
            let (p, q, y) = if pos_args.len() == 3 {
                (
                    bigint_to_value(value_to_bigint(&pos_args[0])?),
                    bigint_to_value(value_to_bigint(&pos_args[1])?),
                    bigint_to_value(value_to_bigint(&pos_args[2])?),
                )
            } else if pos_args.len() == 2 {
                match &pos_args[0] {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                        bigint_to_value(value_to_bigint(&t[0])?),
                        bigint_to_value(value_to_bigint(&t[1])?),
                        bigint_to_value(value_to_bigint(&pos_args[1])?),
                    ),
                    _ => {
                        return Err(
                            "Rabin.invert(p, q, y) or Rabin.invert((p, q), y) expects primes p, q and y"
                                .to_string(),
                        );
                    }
                }
            } else {
                return Err(
                    "Rabin.invert(p, q, y) expects 3 arguments (or ((p, q), y))".to_string()
                );
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "rabin_invert",
                vec![p, q, y],
                session,
            )
        })(),
        "GoldwasserMicali.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?).map_err(|_| {
                    "GoldwasserMicali.keygen(bits?) expects positive bit length".to_string()
                })?,
                None => 64,
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "gm_keygen",
                vec![Value::Int(bits as i128)],
                session,
            )
        })(),
        "GoldwasserMicali.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.encrypt(pk, bit) expects 2 arguments".to_string());
            }
            let (n, x) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                    bigint_to_value(value_to_bigint(&t[0])?),
                    bigint_to_value(value_to_bigint(&t[1])?),
                ),
                _ => return Err("GoldwasserMicali.encrypt pk must be (n, x)".to_string()),
            };
            let bit = match &pos_args[1] {
                Value::Bool(b) => Value::Int(if *b { 1 } else { 0 }),
                other => {
                    let v = other.as_i128()?;
                    if v != 0 && v != 1 {
                        return Err(
                            "GoldwasserMicali.encrypt bit must be 0, 1, or Bool".to_string()
                        );
                    }
                    Value::Int(v)
                }
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "gm_encrypt",
                vec![n, x, bit],
                session,
            )
        })(),
        "GoldwasserMicali.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let p = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    bigint_to_value(value_to_bigint(&t[0])?)
                }
                _ => return Err("GoldwasserMicali.decrypt sk must be (p, q)".to_string()),
            };
            let ct = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_RABIN_GM_PAILLIER, "gm_decrypt", vec![p, ct], session)
        })(),
        "Paillier.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?).map_err(|_| {
                    "Paillier.keygen(bits?) expects positive bit length".to_string()
                })?,
                None => 64,
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_keygen",
                vec![Value::Int(bits as i128)],
                session,
            )
        })(),
        "Paillier.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.encrypt(pk, m) expects 2 arguments".to_string());
            }
            let (n, g) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                    bigint_to_value(value_to_bigint(&t[0])?),
                    bigint_to_value(value_to_bigint(&t[1])?),
                ),
                _ => return Err("Paillier.encrypt pk must be (n, g)".to_string()),
            };
            let m = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_encrypt",
                vec![n, g, m],
                session,
            )
        })(),
        "Paillier.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let (n, lam, mu) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 3 => (
                    bigint_to_value(value_to_bigint(&t[0])?),
                    bigint_to_value(value_to_bigint(&t[1])?),
                    bigint_to_value(value_to_bigint(&t[2])?),
                ),
                _ => return Err("Paillier.decrypt sk must be (n, lambda, mu)".to_string()),
            };
            let ct = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_decrypt",
                vec![n, lam, mu, ct],
                session,
            )
        })(),

        // --- 6. RSA-OAEP & RSA-PSS (`rsa_padding.oven`) ---
        "RSA_OAEP.encrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err(
                    "RSA_OAEP.encrypt(pk, msg, label?) expects 2 or 3 arguments".to_string()
                );
            }
            let (n, e, bits) = extract_rsa_pk_fields(&pos_args[0], "RSA_OAEP.encrypt")?;
            let msg = Value::Bytes(pos_args[1].as_bytes()?);
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Value::Bytes(Vec::new()),
                Some(v) => Value::Bytes(v.as_bytes()?),
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_oaep_encrypt",
                vec![n, e, bits, msg, label],
                session,
            )
        })(),
        "RSA_OAEP.decrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_OAEP.decrypt(sk, ct, label?) expects 2 or 3 arguments".to_string());
            }
            let (n, d, bits, has_crt, p, q) =
                extract_rsa_sk_fields(&pos_args[0], "RSA_OAEP.decrypt")?;
            let ct = Value::Bytes(pos_args[1].as_bytes()?);
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Value::Bytes(Vec::new()),
                Some(v) => Value::Bytes(v.as_bytes()?),
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_oaep_decrypt",
                vec![n, d, bits, has_crt, p, q, ct, label],
                session,
            )
        })(),
        "RSA_PSS.sign" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_PSS.sign(sk, msg, salt_len?) expects 2 or 3 arguments".to_string());
            }
            let (n, d, bits, has_crt, p, q) = extract_rsa_sk_fields(&pos_args[0], "RSA_PSS.sign")?;
            let msg = Value::Bytes(pos_args[1].as_bytes()?);
            let salt_len = match pos_args
                .get(2)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => 32i128,
                Some(v) => {
                    let s = v.as_i128()?;
                    if s < 0 {
                        return Err(format!("RSA_PSS.sign: salt_len must be >= 0, got {s}"));
                    }
                    s
                }
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_pss_sign",
                vec![n, d, bits, has_crt, p, q, msg, Value::Int(salt_len)],
                session,
            )
        })(),
        "RSA_PSS.verify" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "RSA_PSS.verify(pk, msg, sig, salt_len?) expects 3 or 4 arguments".to_string(),
                );
            }
            let (n, e, bits) = extract_rsa_pk_fields(&pos_args[0], "RSA_PSS.verify")?;
            let msg = Value::Bytes(pos_args[1].as_bytes()?);
            let sig = Value::Bytes(pos_args[2].as_bytes()?);
            let salt_len = match pos_args
                .get(3)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => 32i128,
                Some(v) => v.as_i128()?,
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_pss_verify",
                vec![n, e, bits, msg, sig, Value::Int(salt_len)],
                session,
            )
        })(),


        _ => return None,
    };
    Some(res)
}
