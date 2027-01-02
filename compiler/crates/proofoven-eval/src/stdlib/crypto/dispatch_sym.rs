use aes::Aes128;
use aes::Aes256;
use aes::cipher::BlockDecrypt;
use aes::cipher::BlockEncrypt;
use aes::cipher::KeyInit;
use aes::cipher::generic_array::GenericArray;
use crate::eval::EvalSession;
use crate::value::Value;
use std::borrow::Cow;
use super::ct_limbs::{ct_eq_bytes, value_bytes_cow};
use super::hashes::{chacha20_xor, encode_hash_inputs, hmac_sha256_bytes, sha256_bytes, sha3_256_bytes};
use super::mlkem::{mlkem_decaps, mlkem_encaps, mlkem_keygen};
use super::poseidon2::{poseidon2_parse_inputs, poseidon2_parse_state, poseidon2_permute, poseidon2_permute_inv, poseidon2_sponge_hash};
use super::symmetric::{aes128_cfb128, aes128_cmac, aes128_ctr128, aes128_gcm_decrypt, aes128_gcm_encrypt, aes128_ofb128, chacha20_poly1305_decrypt, chacha20_poly1305_encrypt};

pub(super) fn call_sym(
    name: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "SHA256" => (|| {
            let data: Cow<'_, [u8]> = if pos_args.len() == 1 {
                match &pos_args[0] {
                    Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
                    Value::Str(s) => Cow::Borrowed(s.as_bytes()),
                    _ => Cow::Owned(encode_hash_inputs(pos_args)?),
                }
            } else {
                Cow::Owned(encode_hash_inputs(pos_args)?)
            };
            if session.opts.trace_into_primitives {
                return Ok(Value::Bytes(
                    crate::stdlib::trace_primitives::trace_sha256_to_session(&data, session),
                ));
            }
            Ok(Value::Bytes(sha256_bytes(&data)))
        })(),
        "SHA3_256" => (|| {
            let data: Cow<'_, [u8]> = if pos_args.len() == 1 {
                match &pos_args[0] {
                    Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
                    Value::Str(s) => Cow::Borrowed(s.as_bytes()),
                    _ => Cow::Owned(encode_hash_inputs(pos_args)?),
                }
            } else {
                Cow::Owned(encode_hash_inputs(pos_args)?)
            };
            Ok(Value::Bytes(sha3_256_bytes(&data).to_vec()))
        })(),
        "HMAC_SHA256" => (|| {
            if pos_args.len() != 2 {
                return Err("HMAC_SHA256(key, msg) expects 2 arguments".to_string());
            }
            let key = value_bytes_cow(&pos_args[0])?;
            let msg = value_bytes_cow(&pos_args[1])?;
            Ok(Value::Bytes(hmac_sha256_bytes(&key, &msg).to_vec()))
        })(),
        "BLAKE3" => (|| {
            let data: Cow<'_, [u8]> = if pos_args.len() == 1 {
                match &pos_args[0] {
                    Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
                    Value::Str(s) => Cow::Borrowed(s.as_bytes()),
                    _ => Cow::Owned(encode_hash_inputs(pos_args)?),
                }
            } else {
                Cow::Owned(encode_hash_inputs(pos_args)?)
            };
            Ok(Value::Bytes(blake3::hash(&data).as_bytes().to_vec()))
        })(),
        "ChaCha20.encrypt" | "ChaCha20.decrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(format!(
                    "{name}(key_32, nonce_12, counter_u32, data) expects 4 arguments"
                ));
            }
            let key_vec = pos_args[0].as_bytes()?;
            let nonce_vec = pos_args[1].as_bytes()?;
            let counter_i = pos_args[2].as_i128()?;
            let data = pos_args[3].as_bytes()?;
            let key: [u8; 32] = key_vec
                .try_into()
                .map_err(|_| format!("{name} requires a 32-byte key"))?;
            let nonce: [u8; 12] = nonce_vec
                .try_into()
                .map_err(|_| format!("{name} requires a 12-byte nonce"))?;
            let counter = u32::try_from(counter_i)
                .map_err(|_| format!("{name} counter must fit in u32"))?;
            Ok(Value::Bytes(chacha20_xor(&key, &nonce, counter, &data)))
        })(),
        "MLKEM.keygen" => (|| {
            let level = match pos_args.first() {
                Some(v) => v.as_i128()?,
                None => 768,
            };
            let (pk, sk) = mlkem_keygen(level, &mut session.rng)?;
            Ok(Value::Tuple(vec![Value::Bytes(pk), Value::Bytes(sk)]))
        })(),
        "MLKEM.encaps" => (|| {
            if pos_args.len() != 1 {
                return Err("MLKEM.encaps(pk) expects 1 argument".to_string());
            }
            let pk = pos_args[0].as_bytes()?;
            let (ct, ss) = mlkem_encaps(&pk, &mut session.rng)?;
            Ok(Value::Tuple(vec![Value::Bytes(ct), Value::Bytes(ss)]))
        })(),
        "MLKEM.decaps" => (|| {
            if pos_args.len() != 2 {
                return Err("MLKEM.decaps(sk, ct) expects 2 arguments".to_string());
            }
            let sk = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            let ss = mlkem_decaps(&sk, &ct)?;
            Ok(Value::Bytes(ss))
        })(),
        "Poseidon2" | "Poseidon2.hash" => (|| {
            let elems = poseidon2_parse_inputs(pos_args)?;
            Ok(Value::Int(poseidon2_sponge_hash(&elems) as i128))
        })(),
        "Poseidon2.permute" => (|| {
            let mut st = poseidon2_parse_state(pos_args)?;
            poseidon2_permute(&mut st);
            Ok(Value::List(
                st.into_iter().map(|x| Value::Int(x as i128)).collect(),
            ))
        })(),
        "Poseidon2.permute_inv" => (|| {
            let mut st = poseidon2_parse_state(pos_args)?;
            poseidon2_permute_inv(&mut st);
            Ok(Value::List(
                st.into_iter().map(|x| Value::Int(x as i128)).collect(),
            ))
        })(),
        "RandomOracle" => {
            let tag = pos_args
                .first()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .unwrap_or_else(|| "RO".to_string());
            Ok(Value::BuiltinFn(format!("RO:{tag}")))
        }
        "AES128.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES128.encrypt(key, pt) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let pt = pos_args[1].as_bytes()?;
            if pt.len() != 16 || key.len() != 16 {
                return Err("AES128.encrypt requires 16-byte key and 16-byte pt".to_string());
            }
            if session.opts.trace_into_primitives {
                let mut pt_arr = [0u8; 16];
                pt_arr.copy_from_slice(&pt);
                let mut key_arr = [0u8; 16];
                key_arr.copy_from_slice(&key);
                let ct = crate::stdlib::trace_primitives::trace_aes128_to_session(
                    &pt_arr, &key_arr, session,
                );
                return Ok(Value::Bytes(ct.to_vec()));
            }
            let cipher = Aes128::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&pt);
            cipher.encrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES128.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES128.decrypt(key, ct) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            if ct.len() != 16 || key.len() != 16 {
                return Err("AES128.decrypt requires 16-byte key and 16-byte ct".to_string());
            }
            let cipher = Aes128::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&ct);
            cipher.decrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES256.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES256.encrypt(key, pt) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let pt = pos_args[1].as_bytes()?;
            if pt.len() != 16 || key.len() != 32 {
                return Err("AES256.encrypt requires 32-byte key and 16-byte pt".to_string());
            }
            let cipher = Aes256::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&pt);
            cipher.encrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES256.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("AES256.decrypt(key, ct) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let ct = pos_args[1].as_bytes()?;
            if ct.len() != 16 || key.len() != 32 {
                return Err("AES256.decrypt requires 32-byte key and 16-byte ct".to_string());
            }
            let cipher = Aes256::new(GenericArray::from_slice(&key));
            let mut block = GenericArray::clone_from_slice(&ct);
            cipher.decrypt_block(&mut block);
            Ok(Value::Bytes(block.to_vec()))
        })(),
        "AES_GCM.encrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "AES_GCM.encrypt(key_16, nonce, aad, pt) expects 4 arguments".to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 16] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "AES_GCM.encrypt requires a 16-byte AES-128 key".to_string())?;
            let nonce = value_bytes_cow(&pos_args[1])?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let pt = value_bytes_cow(&pos_args[3])?;
            let (ct, tag) = aes128_gcm_encrypt(&key, &nonce, &aad, &pt)?;
            Ok(Value::Tuple(vec![
                Value::Bytes(ct),
                Value::Bytes(tag.to_vec()),
            ]))
        })(),
        "AES_GCM.decrypt" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "AES_GCM.decrypt(key_16, nonce, aad, ct, tag_16) expects 5 arguments"
                        .to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 16] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "AES_GCM.decrypt requires a 16-byte AES-128 key".to_string())?;
            let nonce = value_bytes_cow(&pos_args[1])?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let ct = value_bytes_cow(&pos_args[3])?;
            let tag_b = value_bytes_cow(&pos_args[4])?;
            let tag: [u8; 16] = tag_b
                .as_ref()
                .try_into()
                .map_err(|_| "AES_GCM.decrypt requires a 16-byte authentication tag".to_string())?;
            let pt = aes128_gcm_decrypt(&key, &nonce, &aad, &ct, &tag)?;
            Ok(Value::Bytes(pt))
        })(),
        "ChaCha20_Poly1305.encrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "ChaCha20_Poly1305.encrypt(key_32, nonce_12, aad, pt) expects 4 arguments"
                        .to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 32] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.encrypt requires a 32-byte key".to_string())?;
            let nonce_b = value_bytes_cow(&pos_args[1])?;
            let nonce: [u8; 12] = nonce_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.encrypt requires a 12-byte nonce".to_string())?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let pt = value_bytes_cow(&pos_args[3])?;
            let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);
            Ok(Value::Tuple(vec![
                Value::Bytes(ct),
                Value::Bytes(tag.to_vec()),
            ]))
        })(),
        "ChaCha20_Poly1305.decrypt" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "ChaCha20_Poly1305.decrypt(key_32, nonce_12, aad, ct, tag_16) expects 5 arguments"
                        .to_string(),
                );
            }
            let key_b = value_bytes_cow(&pos_args[0])?;
            let key: [u8; 32] = key_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.decrypt requires a 32-byte key".to_string())?;
            let nonce_b = value_bytes_cow(&pos_args[1])?;
            let nonce: [u8; 12] = nonce_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.decrypt requires a 12-byte nonce".to_string())?;
            let aad = value_bytes_cow(&pos_args[2])?;
            let ct = value_bytes_cow(&pos_args[3])?;
            let tag_b = value_bytes_cow(&pos_args[4])?;
            let tag: [u8; 16] = tag_b
                .as_ref()
                .try_into()
                .map_err(|_| "ChaCha20_Poly1305.decrypt requires a 16-byte tag".to_string())?;
            let pt = chacha20_poly1305_decrypt(&key, &nonce, &aad, &ct, &tag)?;
            Ok(Value::Bytes(pt))
        })(),
        "AES_CMAC.mac" => (|| {
            if pos_args.len() != 2 {
                return Err("AES_CMAC.mac(key_16, msg) expects 2 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "AES_CMAC.mac requires a 16-byte AES-128 key".to_string())?;
            let msg = pos_args[1].as_bytes()?;
            Ok(Value::Bytes(aes128_cmac(&key, &msg).to_vec()))
        })(),
        "AES_CMAC.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AES_CMAC.verify(key_16, msg, tag_16) expects 3 arguments".to_string());
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "AES_CMAC.verify requires a 16-byte AES-128 key".to_string())?;
            let msg = pos_args[1].as_bytes()?;
            let tag = pos_args[2].as_bytes()?;
            let expected = aes128_cmac(&key, &msg);
            Ok(Value::Bool(ct_eq_bytes(&expected, &tag) == 0xFF))
        })(),
        "AES_CFB.encrypt" | "AES_CFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{name}(key_16, iv_16, data) expects 3 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let iv: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte IV"))?;
            let data = pos_args[2].as_bytes()?;
            let decrypt = name.ends_with(".decrypt");
            Ok(Value::Bytes(aes128_cfb128(&data, &key, &iv, decrypt)))
        })(),
        "AES_OFB.encrypt" | "AES_OFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{name}(key_16, iv_16, data) expects 3 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let iv: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte IV"))?;
            let data = pos_args[2].as_bytes()?;
            Ok(Value::Bytes(aes128_ofb128(&data, &key, &iv)))
        })(),
        "AES_CTR.encrypt" | "AES_CTR.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{name}(key_16, iv_16, data) expects 3 arguments"));
            }
            let key: [u8; 16] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte key"))?;
            let iv: [u8; 16] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires a 16-byte IV/counter block"))?;
            let data = pos_args[2].as_bytes()?;
            Ok(Value::Bytes(aes128_ctr128(&data, &key, &iv)))
        })(),
        _ => return None,
    };
    Some(res)
}
