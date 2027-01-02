use crate::eval::EvalSession;
use crate::stdlib::crypto;
use crate::stdlib::math::{is_prime_big, mod_norm, mod_pow_big};
use crate::stdlib::{bigint_to_value, default_field_prime, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;

use super::dispatch::{curve_name_from_arg, extract_rsa_pk_fields, extract_rsa_sk_fields, find_named};
use super::registry::{MOD_AES_MODES, MOD_ELGAMAL, MOD_HMAC, MOD_RABIN_GM_PAILLIER, MOD_RSA_PADDING, MOD_SHAMIR};
use super::runtime::invoke_self_hosted_fn;

fn coerce_str_to_bytes(v: &Value) -> Value {
    match v {
        Value::Str(s) => Value::Bytes(s.as_bytes().to_vec()),
        other => other.clone(),
    }
}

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
                vec![
                    coerce_str_to_bytes(&pos_args[0]),
                    coerce_str_to_bytes(&pos_args[1]),
                ],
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
                vec![
                    coerce_str_to_bytes(&pos_args[0]),
                    coerce_str_to_bytes(&pos_args[1]),
                ],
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
                    coerce_str_to_bytes(&pos_args[0]),
                    coerce_str_to_bytes(&pos_args[1]),
                    coerce_str_to_bytes(&pos_args[2]),
                ],
                session,
            )
        })(),

        // --- 3. Shamir Secret Sharing (`shamir.oven`) ---
        "Shamir.split" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err("Shamir.split(secret, t, n, p?) expects 3 or 4 args".to_string());
            }
            let secret = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let t = pos_args[1].as_i128()?;
            let n = pos_args[2].as_i128()?;
            if t <= 0 || t > n {
                return Err("Shamir.split requires 1 <= t <= n".to_string());
            }
            if n > 10_000 {
                return Err("Shamir.split requires n <= 10000".to_string());
            }
            let p_big = match pos_args.get(3) {
                Some(v) => value_to_bigint(v)?,
                None => default_field_prime(),
            };
            if p_big <= BigInt::from(2u32) || !is_prime_big(&p_big) {
                return Err("Shamir.split requires prime modulus p > 2".to_string());
            }
            if BigInt::from(n) >= p_big {
                return Err(format!(
                    "Shamir.split requires n < p (got n={n}, p={p_big})"
                ));
            }
            invoke_self_hosted_fn(
                MOD_SHAMIR,
                "shamir_split",
                vec![secret, Value::Int(t), Value::Int(n), bigint_to_value(p_big)],
                session,
            )
        })(),
        "Shamir.reconstruct" => (|| {
            if pos_args.is_empty() || pos_args.len() > 2 {
                return Err("Shamir.reconstruct(shares, p?) expects 1 or 2 args".to_string());
            }
            let Value::List(xs) = &pos_args[0] else {
                return Err("Shamir.reconstruct shares must be a list".to_string());
            };
            if xs.is_empty() {
                return Err("Shamir.reconstruct requires at least one share".to_string());
            }
            let p_big = match pos_args.get(1) {
                Some(v) => value_to_bigint(v)?,
                None => default_field_prime(),
            };
            if p_big <= BigInt::from(2u32) || !is_prime_big(&p_big) {
                return Err("Shamir.reconstruct requires prime modulus p > 2".to_string());
            }
            let mut seen_x = BTreeSet::new();
            for item in xs {
                match item {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                        let x = mod_norm(&value_to_bigint(&t[0])?, &p_big);
                        if x.is_zero() {
                            return Err("Shamir.reconstruct: share x-coordinate cannot be 0 mod p".to_string());
                        }
                        if !seen_x.insert(x) {
                            return Err("Shamir.reconstruct: duplicate share x-coordinate".to_string());
                        }
                    }
                    other => return Err(format!("invalid share: {other}")),
                }
            }
            invoke_self_hosted_fn(
                MOD_SHAMIR,
                "shamir_reconstruct",
                vec![pos_args[0].clone(), bigint_to_value(p_big)],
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
            if pos_args.len() != 2 {
                return Err("ElGamal.encrypt(pk, m) expects 2 args".to_string());
            }
            let pk = &pos_args[0];
            let curve = crypto::ec_curve_name(pk)
                .ok_or("ElGamal.encrypt pk must be an EC point")?;
            if curve != "Ristretto255" && curve != "P256" {
                return Err(format!("ElGamal.encrypt: unsupported curve '{curve}'"));
            }
            if !crypto::ec_is_on_curve(pk)? {
                return Err("ElGamal.encrypt pk must lie on its curve".to_string());
            }
            if crypto::ec_is_identity(pk) {
                return Err("ElGamal.encrypt: identity public key is rejected".to_string());
            }
            let m = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_ELGAMAL,
                "elgamal_encrypt",
                vec![pk.clone(), m],
                session,
            )
        })(),
        "ElGamal.decrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("ElGamal.decrypt(sk, ct, max_m?) expects 2 or 3 args".to_string());
            }
            let sk_big = value_to_bigint(&pos_args[0])?;
            let (c1, c2) = match &pos_args[1] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (t[0].clone(), t[1].clone()),
                _ => return Err("ElGamal.decrypt ct must be (c1, c2)".to_string()),
            };
            let curve = crypto::ec_curve_name(&c1)
                .ok_or("ElGamal.decrypt c1 must be an EC point")?;
            if crypto::ec_curve_name(&c2) != Some(curve)
                || !crypto::ec_is_on_curve(&c1)?
                || !crypto::ec_is_on_curve(&c2)?
            {
                return Err("ElGamal.decrypt ciphertext points must be valid on the same curve".to_string());
            }
            let order = crypto::ec_order_for_curve(curve);
            if mod_norm(&sk_big, &order).is_zero() {
                return Err("ElGamal.decrypt: zero secret key is rejected".to_string());
            }
            let sk = bigint_to_value(sk_big);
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
            let (p_big, q_big, y_big) = if pos_args.len() == 3 {
                (
                    value_to_bigint(&pos_args[0])?,
                    value_to_bigint(&pos_args[1])?,
                    value_to_bigint(&pos_args[2])?,
                )
            } else if pos_args.len() == 2 {
                match &pos_args[0] {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                        value_to_bigint(&t[0])?,
                        value_to_bigint(&t[1])?,
                        value_to_bigint(&pos_args[1])?,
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
            let four = BigInt::from(4u32);
            let three = BigInt::from(3u32);
            if p_big <= BigInt::from(2u32) || q_big <= BigInt::from(2u32) || p_big == q_big {
                return Err("Rabin.invert requires distinct Blum primes p, q > 2".to_string());
            }
            if !is_prime_big(&p_big) || !is_prime_big(&q_big) {
                return Err("Rabin.invert requires prime p and q".to_string());
            }
            if mod_norm(&p_big, &four) != three || mod_norm(&q_big, &four) != three {
                return Err("Rabin.invert requires Blum primes p == q == 3 (mod 4)".to_string());
            }
            let n_big = &p_big * &q_big;
            if y_big.is_negative() || y_big >= n_big {
                return Err("Rabin.invert: y must satisfy 0 <= y < p * q".to_string());
            }
            let exp_p = (&p_big + BigInt::one()) >> 2;
            let exp_q = (&q_big + BigInt::one()) >> 2;
            let rp = mod_pow_big(&y_big, &exp_p, &p_big)?;
            let rq = mod_pow_big(&y_big, &exp_q, &q_big)?;
            if mod_norm(&(&rp * &rp), &p_big) != mod_norm(&y_big, &p_big)
                || mod_norm(&(&rq * &rq), &q_big) != mod_norm(&y_big, &q_big)
            {
                return Err("Rabin.invert: input y is not a quadratic residue modulo p * q".to_string());
            }
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "rabin_invert",
                vec![
                    bigint_to_value(p_big),
                    bigint_to_value(q_big),
                    bigint_to_value(y_big),
                ],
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
            let (n_big, x_big) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (value_to_bigint(&t[0])?, value_to_bigint(&t[1])?)
                }
                _ => return Err("GoldwasserMicali.encrypt pk must be (n, x)".to_string()),
            };
            if n_big < BigInt::from(15u32) || n_big.is_even() {
                return Err("GoldwasserMicali.encrypt requires odd composite modulus n >= 15".to_string());
            }
            if x_big <= BigInt::one() || x_big >= n_big || !x_big.gcd(&n_big).is_one() {
                return Err("GoldwasserMicali.encrypt requires 1 < x < n with gcd(x, n) == 1".to_string());
            }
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
                vec![bigint_to_value(n_big), bigint_to_value(x_big), bit],
                session,
            )
        })(),
        "GoldwasserMicali.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let p_big = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => value_to_bigint(&t[0])?,
                _ => return Err("GoldwasserMicali.decrypt sk must be (p, q)".to_string()),
            };
            let ct_big = value_to_bigint(&pos_args[1])?;
            if p_big <= BigInt::from(2u32) || !is_prime_big(&p_big) {
                return Err("GoldwasserMicali.decrypt requires prime p > 2".to_string());
            }
            if ct_big <= BigInt::zero() || !ct_big.gcd(&p_big).is_one() {
                return Err("GoldwasserMicali.decrypt requires ciphertext coprime to p".to_string());
            }
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "gm_decrypt",
                vec![bigint_to_value(p_big), bigint_to_value(ct_big)],
                session,
            )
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
            let (n_big, g_big) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (value_to_bigint(&t[0])?, value_to_bigint(&t[1])?)
                }
                _ => return Err("Paillier.encrypt pk must be (n, g)".to_string()),
            };
            if n_big < BigInt::from(15u32) || n_big.is_even() {
                return Err("Paillier.encrypt requires odd composite modulus n >= 15".to_string());
            }
            let n2 = &n_big * &n_big;
            if g_big <= BigInt::one() || g_big >= n2 || !g_big.gcd(&n2).is_one() {
                return Err("Paillier.encrypt requires 1 < g < n^2 with gcd(g, n^2) == 1".to_string());
            }
            let m = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_encrypt",
                vec![bigint_to_value(n_big), bigint_to_value(g_big), m],
                session,
            )
        })(),
        "Paillier.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let (n_big, lam_big, mu_big) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 3 => (
                    value_to_bigint(&t[0])?,
                    value_to_bigint(&t[1])?,
                    value_to_bigint(&t[2])?,
                ),
                _ => return Err("Paillier.decrypt sk must be (n, lambda, mu)".to_string()),
            };
            let ct_big = value_to_bigint(&pos_args[1])?;
            if n_big < BigInt::from(15u32)
                || n_big.is_even()
                || lam_big <= BigInt::zero()
                || mu_big <= BigInt::zero()
                || !mu_big.gcd(&n_big).is_one()
            {
                return Err("Paillier.decrypt requires valid (n, lambda, mu)".to_string());
            }
            let n2 = &n_big * &n_big;
            if ct_big <= BigInt::zero() || ct_big >= n2 || !ct_big.gcd(&n2).is_one() {
                return Err("Paillier.decrypt requires ciphertext in (0, n^2) coprime to n^2".to_string());
            }
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_decrypt",
                vec![
                    bigint_to_value(n_big),
                    bigint_to_value(lam_big),
                    bigint_to_value(mu_big),
                    bigint_to_value(ct_big),
                ],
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
                Some(v) => {
                    let s = v.as_i128()?;
                    if s < 0 {
                        return Ok(Value::Bool(false));
                    }
                    s
                }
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
