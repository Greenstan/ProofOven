use super::aes_modes::{
    aes128_cbc_nomac_decrypt, aes128_cbc_nomac_encrypt, aes128_ecb_apply, cbc_mac_aes128,
};
use super::classical::{
    affine_transform, caesar_transform, hill_transform, otp_xor, rail_fence_transform,
    substitution_transform, vigenere_transform,
};
use super::des_rc4::{des_block, rc4_apply, triple_des_block};
use super::hash_crc::{crc32_ieee, encode_legacy_hash_inputs, md5_bytes, sha1_bytes};
use crate::eval::EvalSession;
use crate::stdlib::math::{mod_inv_big, mod_pow_big};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};

// ============================================================================
// Builtin Dispatch
// ============================================================================

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    _session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        // ---- std.classical.* ----
        "std.classical.Caesar.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Caesar.encrypt(text_or_nums, shift) expects 2 arguments".to_string());
            }
            let shift = pos_args[1].as_i128()?;
            caesar_transform(&pos_args[0], shift)
        })(),
        "std.classical.Caesar.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Caesar.decrypt(ct, shift) expects 2 arguments".to_string());
            }
            let shift = pos_args[1].as_i128()?;
            caesar_transform(&pos_args[0], -shift)
        })(),
        "std.classical.Vigenere.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Vigenere.encrypt(text, key) expects 2 arguments".to_string());
            }
            vigenere_transform(&pos_args[0], &pos_args[1], false)
        })(),
        "std.classical.Vigenere.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Vigenere.decrypt(ct, key) expects 2 arguments".to_string());
            }
            vigenere_transform(&pos_args[0], &pos_args[1], true)
        })(),
        "std.classical.Affine.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("Affine.encrypt(text, a, b) expects 3 arguments".to_string());
            }
            let a = pos_args[1].as_i128()?;
            let b = pos_args[2].as_i128()?;
            affine_transform(&pos_args[0], a, b, false)
        })(),
        "std.classical.Affine.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("Affine.decrypt(ct, a, b) expects 3 arguments".to_string());
            }
            let a = pos_args[1].as_i128()?;
            let b = pos_args[2].as_i128()?;
            affine_transform(&pos_args[0], a, b, true)
        })(),
        "std.classical.Substitution.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Substitution.encrypt(text, perm26) expects 2 arguments".to_string());
            }
            substitution_transform(&pos_args[0], &pos_args[1], false)
        })(),
        "std.classical.Substitution.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Substitution.decrypt(ct, perm26) expects 2 arguments".to_string());
            }
            substitution_transform(&pos_args[0], &pos_args[1], true)
        })(),
        "std.classical.Hill.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Hill.encrypt(text, key_2x2) expects 2 arguments".to_string());
            }
            hill_transform(&pos_args[0], &pos_args[1], false)
        })(),
        "std.classical.Hill.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Hill.decrypt(ct, key_2x2) expects 2 arguments".to_string());
            }
            hill_transform(&pos_args[0], &pos_args[1], true)
        })(),
        "std.classical.OTP.encrypt" | "std.classical.OTP.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(data_bytes, key_bytes) expects 2 arguments"));
            }
            let data = pos_args[0].as_bytes()?;
            let key = pos_args[1].as_bytes()?;
            Ok(Value::Bytes(otp_xor(&data, &key)?))
        })(),
        "std.classical.RailFence.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("RailFence.encrypt(pt, rails) expects 2 arguments".to_string());
            }
            let rails = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "RailFence rails must be a positive integer".to_string())?;
            rail_fence_transform(&pos_args[0], rails, false)
        })(),
        "std.classical.RailFence.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("RailFence.decrypt(ct, rails) expects 2 arguments".to_string());
            }
            let rails = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "RailFence rails must be a positive integer".to_string())?;
            rail_fence_transform(&pos_args[0], rails, true)
        })(),

        // ---- std.legacy.* ----
        "std.legacy.DES.encrypt" | "std.legacy.DES.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(block_8, key_8) expects 2 arguments"));
            }
            let blk_v = pos_args[0].as_bytes()?;
            let key_v = pos_args[1].as_bytes()?;
            let blk: [u8; 8] = blk_v
                .try_into()
                .map_err(|_| format!("{name} requires an 8-byte block"))?;
            let key: [u8; 8] = key_v
                .try_into()
                .map_err(|_| format!("{name} requires an 8-byte key"))?;
            let decrypt = name.ends_with(".decrypt");
            Ok(Value::Bytes(des_block(blk, key, decrypt).to_vec()))
        })(),
        "std.legacy.TripleDES.encrypt" | "std.legacy.TripleDES.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(format!(
                    "{name}(block_8, key_24_or_16) expects 2 arguments"
                ));
            }
            let blk_v = pos_args[0].as_bytes()?;
            let key_v = pos_args[1].as_bytes()?;
            let blk: [u8; 8] = blk_v
                .try_into()
                .map_err(|_| format!("{name} requires an 8-byte block"))?;
            let decrypt = name.ends_with(".decrypt");
            Ok(Value::Bytes(
                triple_des_block(blk, &key_v, decrypt)?.to_vec(),
            ))
        })(),
        "std.legacy.DoubleDES.encrypt" | "std.legacy.DoubleDES.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!(
                    "{name}(block_8, k1_8, k2_8) expects 3 arguments"
                ));
            }
            let blk: [u8; 8] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires an 8-byte block"))?;
            let k1: [u8; 8] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires an 8-byte key k1"))?;
            let k2: [u8; 8] = pos_args[2]
                .as_bytes()?
                .try_into()
                .map_err(|_| format!("{name} requires an 8-byte key k2"))?;
            let out = if name.ends_with(".decrypt") {
                des_block(des_block(blk, k2, true), k1, true)
            } else {
                des_block(des_block(blk, k1, false), k2, false)
            };
            Ok(Value::Bytes(out.to_vec()))
        })(),
        "std.legacy.CBC_MAC.mac" => (|| {
            if pos_args.len() != 2 {
                return Err("CBC_MAC.mac(key_16, msg) expects 2 arguments".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let msg = pos_args[1].as_bytes()?;
            Ok(Value::Bytes(cbc_mac_aes128(&key, &msg)?.to_vec()))
        })(),
        "std.legacy.RC4.encrypt" | "std.legacy.RC4.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(key, data) expects 2 arguments"));
            }
            let key = pos_args[0].as_bytes()?;
            let data = pos_args[1].as_bytes()?;
            Ok(Value::Bytes(rc4_apply(&key, &data)?))
        })(),
        "std.legacy.MD5" => (|| {
            let data = encode_legacy_hash_inputs(pos_args)?;
            Ok(Value::Bytes(md5_bytes(&data).to_vec()))
        })(),
        "std.legacy.SHA1" => (|| {
            let data = encode_legacy_hash_inputs(pos_args)?;
            Ok(Value::Bytes(sha1_bytes(&data).to_vec()))
        })(),
        "std.legacy.CRC32" => (|| {
            let data = encode_legacy_hash_inputs(pos_args)?;
            Ok(Value::Int(crc32_ieee(&data) as i128))
        })(),
        "std.legacy.AES_ECB.encrypt" | "std.legacy.AES_ECB.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(data, key_16) expects 2 arguments"));
            }
            let data = pos_args[0].as_bytes()?;
            let key = pos_args[1].as_bytes()?;
            let decrypt = name.ends_with(".decrypt");
            Ok(Value::Bytes(aes128_ecb_apply(&data, &key, decrypt)?))
        })(),
        "std.legacy.AES_CBC_NoMAC.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("AES_CBC_NoMAC.encrypt(pt, key_16, iv_16) expects 3 arguments".to_string());
            }
            let pt = pos_args[0].as_bytes()?;
            let key = pos_args[1].as_bytes()?;
            let iv = pos_args[2].as_bytes()?;
            Ok(Value::Bytes(aes128_cbc_nomac_encrypt(&pt, &key, &iv)?))
        })(),
        "std.legacy.AES_CBC_NoMAC.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("AES_CBC_NoMAC.decrypt(ct, key_16, iv_16) expects 3 arguments".to_string());
            }
            let ct = pos_args[0].as_bytes()?;
            let key = pos_args[1].as_bytes()?;
            let iv = pos_args[2].as_bytes()?;
            Ok(Value::Bytes(aes128_cbc_nomac_decrypt(&ct, &key, &iv)?))
        })(),
        "std.legacy.TextbookRSA.encrypt" | "std.legacy.TextbookRSA.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{name}(x, exp, n) expects 3 arguments"));
            }
            let x = value_to_bigint(&pos_args[0])?;
            let exp = value_to_bigint(&pos_args[1])?;
            let n = value_to_bigint(&pos_args[2])?;
            if n <= BigInt::one() {
                return Err("TextbookRSA modulus n must be > 1".to_string());
            }
            if exp < BigInt::zero() {
                // Allow negative exponent only if invertible, via mod_pow_big
                let _ = mod_inv_big(&x, &n)?;
            }
            Ok(bigint_to_value(mod_pow_big(&x, &exp, &n)?))
        })(),
        _ => return None,
    };
    Some(res)
}
