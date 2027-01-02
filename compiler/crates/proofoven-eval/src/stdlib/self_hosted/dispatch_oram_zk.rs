use crate::eval::EvalSession;
use crate::stdlib::crypto;
use crate::stdlib::{bigint_to_value, value_to_bigint, value_to_bytes_compact_tagged};
use crate::value::Value;
use num_bigint::BigInt;
use std::collections::BTreeMap;

use super::dispatch::find_named;
use super::registry::{MOD_FRONTIER_ADV, MOD_ZK_HELPERS};
use super::runtime::invoke_self_hosted_fn;

pub(super) fn call(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match canonical_name {
        "PathORAM.init" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "PathORAM.init(num_blocks, bucket_size) expects 2 arguments".to_string()
                );
            }
            let nb = pos_args[0].as_i128()?;
            let bz = pos_args[1].as_i128()?;
            if nb <= 0 || bz <= 0 {
                return Err(
                    "PathORAM.init requires positive num_blocks and bucket_size".to_string()
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "oram_init",
                vec![Value::Int(nb), Value::Int(bz)],
                session,
            )
        })(),
        "PathORAM.access" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "PathORAM.access(state, op, addr, data?) expects 3 or 4 arguments".to_string(),
                );
            }
            let Value::Map(sm) = &pos_args[0] else {
                return Err("PathORAM.access expects state map from PathORAM.init".to_string());
            };
            let op_str = pos_args[1].as_str()?;
            let op_lower = if op_str == "read" || op_str == "write" {
                op_str.to_string()
            } else {
                op_str.to_ascii_lowercase()
            };
            if op_lower != "read" && op_lower != "write" {
                return Err(format!(
                    "PathORAM.access op must be \"read\" or \"write\", got \"{op_lower}\""
                ));
            }
            let num_blocks = sm
                .get("num_blocks")
                .ok_or("missing num_blocks")?
                .as_i128()?;
            let bucket_size = sm
                .get("bucket_size")
                .ok_or("missing bucket_size")?
                .as_i128()?;
            let height_i = sm.get("height").ok_or("missing height")?.as_i128()?;
            let num_leaves = sm
                .get("num_leaves")
                .ok_or("missing num_leaves")?
                .as_i128()?;
            if !(1..=4096).contains(&num_blocks)
                || !(1..=64).contains(&bucket_size)
                || !(1..=12).contains(&height_i)
            {
                return Err("PathORAM.access: invalid ORAM state dimensions".to_string());
            }
            let height = height_i as usize;
            let expected_leaves = 1usize << height;
            if num_leaves != expected_leaves as i128 {
                return Err("PathORAM.access: inconsistent num_leaves in ORAM state".to_string());
            }
            let expected_tree_len = (1usize << (height + 1)) - 1;
            let addr = pos_args[2].as_i128()?;
            if addr < 0 || addr >= num_blocks {
                return Err("PathORAM.access addr out of bounds".to_string());
            }
            let Value::List(pm_vec) = sm.get("pos_map").ok_or("missing pos_map")? else {
                return Err("invalid pos_map".to_string());
            };
            if pm_vec.len() != num_blocks as usize {
                return Err("PathORAM.access: pos_map length mismatch".to_string());
            }
            let old_leaf = pm_vec
                .get(addr as usize)
                .ok_or("invalid pos_map")?
                .as_i128()?;
            if old_leaf < 0 || old_leaf >= num_leaves {
                return Err("PathORAM.access: leaf index out of range".to_string());
            }
            let Value::List(tree_vec) = sm.get("tree").ok_or("missing tree")? else {
                return Err("invalid tree".to_string());
            };
            if tree_vec.len() != expected_tree_len {
                return Err("PathORAM.access: tree size mismatch".to_string());
            }
            let Value::List(stash_vec) = sm.get("stash").ok_or("missing stash")? else {
                return Err("invalid stash".to_string());
            };
            let base_leaf = expected_leaves;
            let old_leaf_node = base_leaf + (old_leaf as usize);
            // Validate & collect only the (height + 1) buckets along P(old_leaf)
            let mut path_buckets = Vec::with_capacity(height + 1);
            for level in 0..=height {
                let node = old_leaf_node >> (height - level);
                let bkt = tree_vec
                    .get(node.saturating_sub(1))
                    .ok_or("invalid tree bucket")?;
                let Value::List(entries) = bkt else {
                    return Err("invalid tree bucket".to_string());
                };
                let mut norm_entries = Vec::with_capacity(entries.len());
                for e in entries {
                    match e {
                        Value::Tuple(t) if t.len() == 2 && matches!(t[0], Value::Int(_)) => {
                            norm_entries.push(e.clone());
                        }
                        Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                            let b_addr = t[0].as_i128()?;
                            norm_entries.push(Value::Tuple(vec![Value::Int(b_addr), t[1].clone()]));
                        }
                        _ => return Err("invalid bucket block entry".to_string()),
                    }
                }
                path_buckets.push(Value::List(norm_entries));
            }
            let mut norm_stash = Vec::with_capacity(stash_vec.len());
            for e in stash_vec {
                match e {
                    Value::Tuple(t) if t.len() == 2 && matches!(t[0], Value::Int(_)) => {
                        norm_stash.push(e.clone());
                    }
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                        let b_addr = t[0].as_i128()?;
                        norm_stash.push(Value::Tuple(vec![Value::Int(b_addr), t[1].clone()]));
                    }
                    _ => return Err("invalid stash entry".to_string()),
                }
            }
            let data = pos_args.get(3).cloned().unwrap_or(Value::Unit);
            let res = invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "oram_access_path",
                vec![
                    Value::Int(bucket_size),
                    Value::Int(height_i),
                    Value::Int(num_leaves),
                    Value::Int(old_leaf),
                    Value::List(pm_vec.clone()),
                    Value::List(path_buckets),
                    Value::List(norm_stash),
                    Value::Bool(op_lower == "write"),
                    Value::Int(addr),
                    data,
                ],
                session,
            )?;
            let Value::Tuple(mut parts) = res else {
                return Err("oram_access_path internal error".to_string());
            };
            let stash_len = parts.pop().ok_or("oram_access_path missing stash_len")?;
            let leaf_path = parts.pop().ok_or("oram_access_path missing leaf_path")?;
            let read_val = parts.pop().ok_or("oram_access_path missing read_val")?;
            let new_stash = parts.pop().ok_or("oram_access_path missing new_stash")?;
            let Value::List(tree_updates) = parts.pop().ok_or("oram_access_path missing tree_updates")? else {
                return Err("oram_access_path invalid tree_updates".to_string());
            };
            let new_pos_map = parts.pop().ok_or("oram_access_path missing new_pos_map")?;
            let mut new_tree = tree_vec.clone();
            for u in tree_updates {
                if let Value::Tuple(mut pair) = u {
                    let placed = pair.pop().ok_or("oram_access_path invalid tree update")?;
                    let idx_i = pair.pop().ok_or("oram_access_path invalid tree update")?.as_i128()?;
                    let idx = usize::try_from(idx_i)
                        .map_err(|_| "oram_access_path tree update index out of bounds".to_string())?;
                    if idx >= new_tree.len() {
                        return Err("oram_access_path tree update index out of bounds".to_string());
                    }
                    new_tree[idx] = placed;
                }
            }
            let mut new_state = BTreeMap::new();
            new_state.insert(
                "__type".to_string(),
                Value::Str("PathORAMState".to_string()),
            );
            new_state.insert("num_blocks".to_string(), Value::Int(num_blocks));
            new_state.insert("bucket_size".to_string(), Value::Int(bucket_size));
            new_state.insert("height".to_string(), Value::Int(height_i));
            new_state.insert("num_leaves".to_string(), Value::Int(num_leaves));
            new_state.insert("pos_map".to_string(), new_pos_map);
            new_state.insert("tree".to_string(), Value::List(new_tree));
            new_state.insert("stash".to_string(), new_stash);
            Ok(Value::Tuple(vec![
                Value::Map(new_state),
                read_val,
                leaf_path,
                stash_len,
            ]))
        })(),

        // --- 10. SigmaBullets, ZKP, Merkle & Goldreich-Levin (`zk_and_helpers.oven`) ---
        "ZKP.sim_prove" => crypto::sim_prove_zkp_call(pos_args, &mut session.rng),
        "ZKP.prove" | "SigmaBullets.prove" => (|| {
            let (tag, stmt, wit) = if pos_args.len() == 2 {
                (
                    Value::Str("sigma".to_string()),
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                )
            } else if pos_args.len() == 3 {
                let tag = match &pos_args[0] {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                };
                (Value::Str(tag), pos_args[1].clone(), pos_args[2].clone())
            } else {
                return Err(format!("{canonical_name} expects 2 or 3 arguments"));
            };
            let tag_str = tag.as_str().unwrap_or("");
            if crypto::is_ec_point(&stmt)
                || crypto::check_false_string_stmt(&stmt)
                || (tag_str == "dlog" && matches!(&wit, Value::Str(s) if s.is_empty()))
            {
                return crypto::call("ZKP.prove", pos_args, named_args, session)
                    .unwrap_or_else(|| Err("ZKP.prove unavailable".to_string()));
            }
            invoke_self_hosted_fn(MOD_ZK_HELPERS, "sigma_prove", vec![tag, stmt, wit], session)
        })(),
        "ZKP.verify" | "SigmaBullets.verify" => (|| {
            let (tag, stmt, proof) = if pos_args.len() == 2 {
                (
                    Value::Str("sigma".to_string()),
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                )
            } else if pos_args.len() == 3 {
                let tag = match &pos_args[0] {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                };
                (Value::Str(tag), pos_args[1].clone(), pos_args[2].clone())
            } else {
                return Err(format!("{canonical_name} expects 2 or 3 arguments"));
            };
            if crypto::check_false_string_stmt(&stmt) {
                return Ok(Value::Bool(false));
            }
            // Route DLEQ proofs and EC-point DLOG statements through hardened Layer-0 verifier.
            if crypto::is_ec_point(&stmt)
                || matches!(
                    &proof,
                    Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "DLEQProof")
                )
            {
                return crypto::call("ZKP.verify", pos_args, named_args, session)
                    .unwrap_or(Ok(Value::Bool(false)));
            }
            // Reject identity Ristretto255 public_key (RFC 8032 LE encoding of (0, 1) is 0x01 || 0*31).
            if let Value::Map(m) = &proof {
                if let Some(pk_val) = m.get("public_key") {
                    if let Ok(pk_bs) = pk_val.as_bytes() {
                        let mut id_le = [0u8; 32];
                        id_le[0] = 1;
                        if pk_bs.as_slice() == id_le.as_slice() {
                            return Ok(Value::Bool(false));
                        }
                    }
                }
            }
            invoke_self_hosted_fn(
                MOD_ZK_HELPERS,
                "sigma_verify",
                vec![tag, stmt, proof],
                session,
            )
        })(),
        "SigmaBullets.pedersen_commit" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.pedersen_commit(v, r) expects 2 scalars".to_string());
            }
            let v = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let r = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_ZK_HELPERS, "sigma_pedersen_commit", vec![v, r], session)
        })(),
        "SigmaBullets.prove_ipa" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.prove_ipa(a_vec, b_vec) expects 2 lists".to_string());
            }
            let (Value::List(a_vals), Value::List(b_vals)) = (&pos_args[0], &pos_args[1]) else {
                return Err("SigmaBullets.prove_ipa expects list arguments".to_string());
            };
            let a_vec: Result<Vec<BigInt>, String> = a_vals.iter().map(value_to_bigint).collect();
            let b_vec: Result<Vec<BigInt>, String> = b_vals.iter().map(value_to_bigint).collect();
            crypto::sigma_prove_ipa(&a_vec?, &b_vec?)
        })(),
        "SigmaBullets.verify_ipa" => (|| {
            if pos_args.len() == 1 {
                Ok(Value::Bool(crypto::sigma_verify_ipa(&pos_args[0], None)?))
            } else if pos_args.len() == 2 {
                let commit_bytes = pos_args[0].as_bytes()?;
                Ok(Value::Bool(crypto::sigma_verify_ipa(
                    &pos_args[1],
                    Some(&commit_bytes),
                )?))
            } else {
                Err("SigmaBullets.verify_ipa(proof) expects 1 or 2 args".to_string())
            }
        })(),
        "merkle_root" => (|| {
            let leaves_val = pos_args
                .first()
                .ok_or("merkle_root(leaves) expects a list of leaves")?;
            let items = match leaves_val {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "merkle_root expects a list of leaves, got {}",
                        other.type_name()
                    ));
                }
            };
            let device = find_named(named_args, "device")
                .and_then(|v| v.as_str().ok())
                .unwrap_or(session.opts.device.as_str())
                .to_string();
            if let Some(w) = crate::gpu_kernels::device_fallback_warning(&device) {
                if !session.warnings.contains(&w) {
                    session.warnings.push(w.clone());
                }
                session.logs.push(w);
            }
            if items.is_empty() {
                return Ok(Value::Bytes(blake3::hash(b"").as_bytes().to_vec()));
            }
            // Domain-separated BLAKE3 Merkle tree promoting odd trailing node (prevents CVE-2012-2459).
            let mut level: Vec<[u8; 32]> = Vec::with_capacity(items.len());
            for item in items {
                let enc = value_to_bytes_compact_tagged(item)?;
                let mut h = blake3::Hasher::new();
                h.update(&[0x00]);
                h.update(&(enc.len() as u64).to_be_bytes());
                h.update(&enc);
                level.push(*h.finalize().as_bytes());
            }
            while level.len() > 1 {
                let mut next_level = Vec::with_capacity(level.len().div_ceil(2));
                let mut i = 0usize;
                while i < level.len() {
                    if i + 1 < level.len() {
                        let mut h = blake3::Hasher::new();
                        h.update(&[0x01]);
                        h.update(&level[i]);
                        h.update(&level[i + 1]);
                        next_level.push(*h.finalize().as_bytes());
                    } else {
                        // Promote odd trailing node without duplicating it.
                        next_level.push(level[i]);
                    }
                    i += 2;
                }
                level = next_level;
            }
            Ok(Value::Bytes(level[0].to_vec()))
        })(),
        "goldreich_levin_bit" => (|| {
            if pos_args.len() != 2 {
                return Err("goldreich_levin_bit(x, r) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_ZK_HELPERS,
                "goldreich_levin_bit_eval",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),


        _ => return None,
    };
    Some(res)
}
