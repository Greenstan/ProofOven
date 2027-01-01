use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_traits::ToPrimitive;

use super::dispatch::find_named;
use super::registry::{MOD_CLASSICAL, MOD_LEGACY_MODES, MOD_PQ_TLP};
use super::runtime::invoke_self_hosted_fn;

pub(super) fn call(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match canonical_name {
        // --- 11. Classical Ciphers (`classical.oven`) ---
        "std.classical.Caesar.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Caesar.encrypt(text_or_nums, shift) expects 2 arguments".to_string());
            }
            let shift = pos_args[1].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "shift_cipher_encrypt",
                vec![pos_args[0].clone(), Value::Int(shift)],
                session,
            )
        })(),
        "std.classical.Caesar.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Caesar.decrypt(ct, shift) expects 2 arguments".to_string());
            }
            let shift = pos_args[1].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "shift_cipher_decrypt",
                vec![pos_args[0].clone(), Value::Int(shift)],
                session,
            )
        })(),
        "std.classical.Vigenere.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Vigenere.encrypt(text, key) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "poly_shift_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Vigenere.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Vigenere.decrypt(ct, key) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "poly_shift_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Affine.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("Affine.encrypt(text, a, b) expects 3 arguments".to_string());
            }
            let a = pos_args[1].as_i128()?;
            let b = pos_args[2].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "affine_encrypt",
                vec![pos_args[0].clone(), Value::Int(a), Value::Int(b)],
                session,
            )
        })(),
        "std.classical.Affine.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("Affine.decrypt(ct, a, b) expects 3 arguments".to_string());
            }
            let a = pos_args[1].as_i128()?;
            let b = pos_args[2].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "affine_decrypt",
                vec![pos_args[0].clone(), Value::Int(a), Value::Int(b)],
                session,
            )
        })(),
        "std.classical.Substitution.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Substitution.encrypt(text, perm26) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "substitution_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Substitution.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Substitution.decrypt(ct, perm26) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "substitution_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Hill.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Hill.encrypt(text, key_2x2) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "hill_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Hill.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Hill.decrypt(ct, key_2x2) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "hill_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.OTP.keygen" => (|| {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("OTP.keygen() expects no arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_CLASSICAL, "otp_keygen", vec![], session)
        })(),
        "std.classical.OTP.encrypt" | "std.classical.OTP.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(format!(
                    "{canonical_name}(data_bytes, key_bytes) expects 2 arguments"
                ));
            }
            let data = Value::Bytes(pos_args[0].as_bytes()?);
            let key = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_CLASSICAL, "otp_crypt", vec![data, key], session)
        })(),
        "std.classical.RailFence.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("RailFence.encrypt(pt, rails) expects 2 arguments".to_string());
            }
            let rails = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "RailFence rails must be a positive integer".to_string())?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "rail_fence_encrypt",
                vec![pos_args[0].clone(), Value::Int(rails as i128)],
                session,
            )
        })(),
        "std.classical.RailFence.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("RailFence.decrypt(ct, rails) expects 2 arguments".to_string());
            }
            let rails = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "RailFence rails must be a positive integer".to_string())?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "rail_fence_decrypt",
                vec![pos_args[0].clone(), Value::Int(rails as i128)],
                session,
            )
        })(),

        // --- 12. Legacy Cipher & Mode Wrappers (`legacy_modes.oven`) ---
        "std.legacy.DoubleDES.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "std.legacy.DoubleDES.encrypt(block_8, k1_8, k2_8) expects 3 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k1 = Value::Bytes(pos_args[1].as_bytes()?);
            let k2 = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "double_des_encrypt",
                vec![b, k1, k2],
                session,
            )
        })(),
        "std.legacy.DoubleDES.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "std.legacy.DoubleDES.decrypt(block_8, k1_8, k2_8) expects 3 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k1 = Value::Bytes(pos_args[1].as_bytes()?);
            let k2 = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "double_des_decrypt",
                vec![b, k1, k2],
                session,
            )
        })(),
        "std.legacy.TripleDES.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.TripleDES.encrypt(block_8, key_24_or_16) expects 2 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "triple_des_encrypt", vec![b, k], session)
        })(),
        "std.legacy.TripleDES.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.TripleDES.decrypt(block_8, key_24_or_16) expects 2 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "triple_des_decrypt", vec![b, k], session)
        })(),
        "std.legacy.AES_ECB.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.AES_ECB.encrypt(data, key_16) expects 2 arguments".to_string(),
                );
            }
            let d = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "aes_block_encrypt", vec![d, k], session)
        })(),
        "std.legacy.AES_ECB.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.AES_ECB.decrypt(data, key_16) expects 2 arguments".to_string(),
                );
            }
            let d = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "aes_block_decrypt", vec![d, k], session)
        })(),
        "std.legacy.AES_CBC_NoMAC.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "AES_CBC_NoMAC.encrypt(pt, key_16, iv_16) expects 3 arguments".to_string(),
                );
            }
            let pt = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            let iv = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "aes_cbc_nomac_encrypt",
                vec![pt, k, iv],
                session,
            )
        })(),
        "std.legacy.AES_CBC_NoMAC.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "AES_CBC_NoMAC.decrypt(ct, key_16, iv_16) expects 3 arguments".to_string(),
                );
            }
            let ct = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            let iv = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "aes_cbc_nomac_decrypt",
                vec![ct, k, iv],
                session,
            )
        })(),
        "std.legacy.CBC_MAC.mac" => (|| {
            if pos_args.len() != 2 {
                return Err("CBC_MAC.mac(key_16, msg) expects 2 arguments".to_string());
            }
            let k = Value::Bytes(pos_args[0].as_bytes()?);
            let m = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "cbc_mac_mac", vec![k, m], session)
        })(),
        "std.legacy.TextbookRSA.encrypt" | "std.legacy.TextbookRSA.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{canonical_name}(x, exp, n) expects 3 arguments"));
            }
            let x = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let exp = bigint_to_value(value_to_bigint(&pos_args[1])?);
            let n = bigint_to_value(value_to_bigint(&pos_args[2])?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "textbook_rsa_crypt",
                vec![x, exp, n],
                session,
            )
        })(),

        // --- 13. Post-Quantum Lattice Time-Lock Puzzle (`pq_tlp.oven`) ---
        "LatticeTLP.setup" => (|| {
            if pos_args.len() > 2 {
                return Err("LatticeTLP.setup(n?, q?) expects 0, 1, or 2 arguments".to_string());
            }
            let n = match pos_args.first().or_else(|| find_named(named_args, "n")) {
                Some(Value::Unit) | None => 32i128,
                Some(v) => v.as_i128()?,
            };
            let q = match pos_args.get(1).or_else(|| find_named(named_args, "q")) {
                Some(Value::Unit) | None => 3329i128,
                Some(v) => v.as_i128()?,
            };
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_setup",
                vec![Value::Int(n), Value::Int(q)],
                session,
            )
        })(),
        "LatticeTLP.lock" => (|| {
            if pos_args.len() != 3 && pos_args.len() != 4 {
                return Err("LatticeTLP.lock(pp, msg, T, td?) expects 3 or 4 arguments".to_string());
            }
            let t = value_to_bigint(&pos_args[2])?
                .to_i128()
                .ok_or("LatticeTLP.lock T must be an integer")?;
            let (has_td, td_val) = match pos_args.get(3).or_else(|| find_named(named_args, "td")) {
                Some(Value::Unit) | None => (false, Value::Unit),
                Some(v) => (true, v.clone()),
            };
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_lock",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    Value::Int(t),
                    Value::Bool(has_td),
                    td_val,
                ],
                session,
            )
        })(),
        "LatticeTLP.unlock" => (|| {
            if pos_args.len() != 2 {
                return Err("LatticeTLP.unlock(pp, puzzle) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_unlock",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "LatticeTLP.trapdoor_unlock" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "LatticeTLP.trapdoor_unlock(pp, td, puzzle) expects 3 arguments".to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_trapdoor_unlock",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),


        _ => return None,
    };
    Some(res)
}
