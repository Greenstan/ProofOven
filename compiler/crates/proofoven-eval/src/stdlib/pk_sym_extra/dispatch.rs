use super::ascon::{ascon_aead128_decrypt, ascon_aead128_encrypt, ascon_hash256};
use super::find_named;
use super::rsa_keys::{
    extract_rsa_pk, extract_rsa_sk, rsa_keygen_checked, RSA_DEFAULT_BITS, SHA256_LEN,
};
use super::rsa_schemes::{
    rsa_oaep_decrypt_core, rsa_oaep_encrypt_with_seed, rsa_pss_sign_with_salt,
    rsa_pss_verify_core,
};
use super::speck::{
    speck_128_128_decrypt, speck_128_128_encrypt, speck_32_64_decrypt, speck_32_64_encrypt,
    speck_64_128_decrypt, speck_64_128_encrypt, speck32_round,
};
use crate::eval::EvalSession;
use crate::value::Value;
use rand::RngCore;

// ===========================================================================
// Builtin Dispatcher
// ===========================================================================

pub fn call(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        // --- RSA_OAEP & RSA_PSS keygen ---
        "RSA_OAEP.keygen" | "RSA_PSS.keygen" => (|| {
            if pos_args.len() > 2 {
                return Err(format!(
                    "{name}(bits?, allow_insecure_bits?) expects 0, 1, or 2 arguments"
                ));
            }
            let bits = if let Some(v) = pos_args.first().or_else(|| find_named(named_args, "bits"))
            {
                let b = v.as_i128()?;
                if b < 0 {
                    return Err(format!("{name}: bits must be positive, got {b}"));
                }
                b as usize
            } else {
                RSA_DEFAULT_BITS
            };
            let allow_insecure_bits = match pos_args
                .get(1)
                .or_else(|| find_named(named_args, "allow_insecure_bits"))
            {
                Some(v) => v.as_bool()?,
                None => false,
            };
            rsa_keygen_checked(bits, allow_insecure_bits, &mut session.rng)
        })(),

        // --- RSA_OAEP ---
        "RSA_OAEP.encrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_OAEP.encrypt(pk, msg, label?) expects 2 or 3 arguments".to_string());
            }
            let pk = extract_rsa_pk(&pos_args[0], "RSA_OAEP.encrypt")?;
            let msg = pos_args[1].as_bytes()?;
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Vec::new(),
                Some(v) => v.as_bytes()?,
            };
            let mut seed = [0u8; SHA256_LEN];
            session.rng.fill_bytes(&mut seed);
            let k = (pk.bits + 7) / 8;
            let ct = rsa_oaep_encrypt_with_seed(&pk.n, &pk.e, k, &msg, &label, &seed)?;
            Ok(Value::Bytes(ct))
        })(),
        "RSA_OAEP.decrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_OAEP.decrypt(sk, ct, label?) expects 2 or 3 arguments".to_string());
            }
            let sk = extract_rsa_sk(&pos_args[0], "RSA_OAEP.decrypt")?;
            let ct = pos_args[1].as_bytes()?;
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Vec::new(),
                Some(v) => v.as_bytes()?,
            };
            match rsa_oaep_decrypt_core(&sk, &ct, &label) {
                Some(pt) => Ok(Value::Bytes(pt)),
                None => Ok(Value::Unit),
            }
        })(),

        // --- RSA_PSS ---
        "RSA_PSS.sign" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err(
                    "RSA_PSS.sign(sk, msg, salt_len?) expects 2 or 3 arguments".to_string()
                );
            }
            let sk = extract_rsa_sk(&pos_args[0], "RSA_PSS.sign")?;
            let msg = pos_args[1].as_bytes()?;
            let salt_len = match pos_args
                .get(2)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => SHA256_LEN,
                Some(v) => {
                    let s = v.as_i128()?;
                    if s < 0 {
                        return Err(format!("RSA_PSS.sign: salt_len must be >= 0, got {s}"));
                    }
                    s as usize
                }
            };
            let mut salt = vec![0u8; salt_len];
            session.rng.fill_bytes(&mut salt);
            let sig = rsa_pss_sign_with_salt(&sk, &msg, &salt)?;
            Ok(Value::Bytes(sig))
        })(),
        "RSA_PSS.verify" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "RSA_PSS.verify(pk, msg, sig, salt_len?) expects 3 or 4 arguments".to_string(),
                );
            }
            let pk = extract_rsa_pk(&pos_args[0], "RSA_PSS.verify")?;
            let msg = pos_args[1].as_bytes()?;
            let sig = pos_args[2].as_bytes()?;
            let salt_len = match pos_args
                .get(3)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => SHA256_LEN,
                Some(v) => {
                    let s = v.as_i128()?;
                    if s < 0 {
                        return Ok(Value::Bool(false));
                    }
                    s as usize
                }
            };
            Ok(Value::Bool(rsa_pss_verify_core(&pk, &msg, &sig, salt_len)))
        })(),

        // --- SPECK ---
        "SPECK.encrypt_32_64" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt_32_64(key8, pt4) expects 2 arguments".to_string());
            }
            let key: [u8; 8] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_32_64 requires an 8-byte key".to_string())?;
            let pt: [u8; 4] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_32_64 requires a 4-byte block".to_string())?;
            Ok(Value::Bytes(speck_32_64_encrypt(&key, &pt).to_vec()))
        })(),
        "SPECK.decrypt_32_64" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt_32_64(key8, ct4) expects 2 arguments".to_string());
            }
            let key: [u8; 8] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_32_64 requires an 8-byte key".to_string())?;
            let ct: [u8; 4] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_32_64 requires a 4-byte block".to_string())?;
            Ok(Value::Bytes(speck_32_64_decrypt(&key, &ct).to_vec()))
        })(),
        "SPECK.encrypt_64_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt_64_128(key16, pt8) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_64_128 requires a 16-byte key".to_string())?;
            let pt: [u8; 8] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_64_128 requires an 8-byte block".to_string())?;
            Ok(Value::Bytes(speck_64_128_encrypt(&key, &pt).to_vec()))
        })(),
        "SPECK.decrypt_64_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt_64_128(key16, ct8) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_64_128 requires a 16-byte key".to_string())?;
            let ct: [u8; 8] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_64_128 requires an 8-byte block".to_string())?;
            Ok(Value::Bytes(speck_64_128_decrypt(&key, &ct).to_vec()))
        })(),
        "SPECK.encrypt_128_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt_128_128(key16, pt16) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_128_128 requires a 16-byte key".to_string())?;
            let pt: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.encrypt_128_128 requires a 16-byte block".to_string())?;
            Ok(Value::Bytes(speck_128_128_encrypt(&key, &pt).to_vec()))
        })(),
        "SPECK.decrypt_128_128" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt_128_128(key16, ct16) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_128_128 requires a 16-byte key".to_string())?;
            let ct: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "SPECK.decrypt_128_128 requires a 16-byte block".to_string())?;
            Ok(Value::Bytes(speck_128_128_decrypt(&key, &ct).to_vec()))
        })(),
        "SPECK.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.encrypt(key, pt) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let pt = pos_args[1].as_bytes()?;
            match (key.len(), pt.len()) {
                (8, 4) => {
                    let mut k = [0u8; 8];
                    k.copy_from_slice(&key);
                    let mut p = [0u8; 4];
                    p.copy_from_slice(&pt);
                    Ok(Value::Bytes(speck_32_64_encrypt(&k, &p).to_vec()))
                }
                (16, 8) => {
                    let mut k = [0u8; 16];
                    k.copy_from_slice(&key);
                    let mut p = [0u8; 8];
                    p.copy_from_slice(&pt);
                    Ok(Value::Bytes(speck_64_128_encrypt(&k, &p).to_vec()))
                }
                (16, 16) => {
                    let mut k = [0u8; 16];
                    k.copy_from_slice(&key);
                    let mut p = [0u8; 16];
                    p.copy_from_slice(&pt);
                    Ok(Value::Bytes(speck_128_128_encrypt(&k, &p).to_vec()))
                }
                (kl, bl) => Err(format!(
                    "SPECK.encrypt unsupported (key_len={kl}, block_len={bl}); expected (8,4), (16,8), or (16,16)"
                )),
            }
        })(),
        "SPECK.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("SPECK.decrypt(key, ct) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            match (key.len(), ct.len()) {
                (8, 4) => {
                    let mut k = [0u8; 8];
                    k.copy_from_slice(&key);
                    let mut c = [0u8; 4];
                    c.copy_from_slice(&ct);
                    Ok(Value::Bytes(speck_32_64_decrypt(&k, &c).to_vec()))
                }
                (16, 8) => {
                    let mut k = [0u8; 16];
                    k.copy_from_slice(&key);
                    let mut c = [0u8; 8];
                    c.copy_from_slice(&ct);
                    Ok(Value::Bytes(speck_64_128_decrypt(&k, &c).to_vec()))
                }
                (16, 16) => {
                    let mut k = [0u8; 16];
                    k.copy_from_slice(&key);
                    let mut c = [0u8; 16];
                    c.copy_from_slice(&ct);
                    Ok(Value::Bytes(speck_128_128_decrypt(&k, &c).to_vec()))
                }
                (kl, bl) => Err(format!(
                    "SPECK.decrypt unsupported (key_len={kl}, block_len={bl}); expected (8,4), (16,8), or (16,16)"
                )),
            }
        })(),
        "SPECK.encrypt_round" => (|| {
            if pos_args.len() != 3 {
                return Err("SPECK.encrypt_round(x, y, k) expects 3 arguments".to_string());
            }
            let x = pos_args[0].as_i128()? as u32;
            let y = pos_args[1].as_i128()? as u32;
            let k = pos_args[2].as_i128()? as u32;
            let (nx, ny) = speck32_round(x, y, k);
            Ok(Value::Tuple(vec![
                Value::Int(nx as i128),
                Value::Int(ny as i128),
            ]))
        })(),

        // --- Ascon ---
        "Ascon.encrypt" | "Ascon.seal" => (|| {
            if pos_args.len() != 4 {
                return Err(format!("{name}(key16, nonce16, aad, pt) expects 4 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let nonce: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte nonce"))?;
            let aad = pos_args[2].as_bytes()?;
            let pt = pos_args[3].as_bytes()?;
            let (ct, tag) = ascon_aead128_encrypt(&key, &nonce, &aad, &pt);
            Ok(Value::Tuple(vec![
                Value::Bytes(ct),
                Value::Bytes(tag.to_vec()),
            ]))
        })(),
        "Ascon.decrypt" | "Ascon.open" => (|| {
            if pos_args.len() != 5 {
                return Err(format!(
                    "{name}(key16, nonce16, aad, ct, tag16) expects 5 arguments"
                ));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let nonce: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte nonce"))?;
            let aad = pos_args[2].as_bytes()?;
            let ct = pos_args[3].as_bytes()?;
            let tag_bytes = pos_args[4].as_bytes()?;
            if tag_bytes.len() != 16 {
                return Ok(Value::Unit);
            }
            let mut tag = [0u8; 16];
            tag.copy_from_slice(&tag_bytes);
            match ascon_aead128_decrypt(&key, &nonce, &aad, &ct, &tag) {
                Some(pt) => Ok(Value::Bytes(pt)),
                None => Ok(Value::Unit),
            }
        })(),
        "Ascon.hash" => (|| {
            if pos_args.len() != 1 {
                return Err("Ascon.hash(msg) expects 1 argument".to_string());
            }
            let msg = pos_args[0].as_bytes()?;
            Ok(Value::Bytes(ascon_hash256(&msg).to_vec()))
        })(),

        _ => return None,
    };
    Some(res)
}
