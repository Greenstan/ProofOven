use crate::value::Value;
use rand::RngCore;
use std::collections::BTreeMap;

// ===========================================================================
// 8. PathORAM (Stefanov et al. 2013 Binary-Tree Path ORAM)
// ===========================================================================

fn sample_usize_below(bound: usize, rng: &mut impl RngCore) -> usize {
    if bound <= 1 {
        return 0;
    }
    let bound_u64 = bound as u64;
    let limit = u64::MAX - (u64::MAX % bound_u64);
    let mut b = [0u8; 8];
    loop {
        rng.fill_bytes(&mut b);
        let x = u64::from_le_bytes(b);
        if x < limit {
            return (x % bound_u64) as usize;
        }
    }
}

/// 1-indexed binary heap node on the path to `leaf` (0-indexed in `0..num_leaves`) at `level`
/// (`0` = root, `height` = leaf).
#[inline]
fn oram_path_node(leaf: usize, level: usize, height: usize) -> usize {
    let leaf_node = (1usize << height) + leaf;
    leaf_node >> (height - level)
}

pub(super) fn oram_init(num_blocks: usize, bucket_size: usize, rng: &mut impl RngCore) -> Result<Value, String> {
    if num_blocks == 0 || num_blocks > 4096 {
        return Err("PathORAM.init requires 1 <= num_blocks <= 4096".to_string());
    }
    if bucket_size == 0 || bucket_size > 64 {
        return Err("PathORAM.init requires 1 <= bucket_size <= 64".to_string());
    }
    let mut height = 1usize;
    while (1usize << height) < num_blocks {
        height += 1;
    }
    let num_leaves = 1usize << height;
    let total_nodes = (1usize << (height + 1)) - 1;

    let mut pos_map = Vec::with_capacity(num_blocks);
    for _ in 0..num_blocks {
        pos_map.push(Value::Int(sample_usize_below(num_leaves, rng) as i128));
    }
    let tree = vec![Value::List(Vec::new()); total_nodes];

    let mut state = BTreeMap::new();
    state.insert("__type".to_string(), Value::Str("PathORAMState".to_string()));
    state.insert("num_blocks".to_string(), Value::Int(num_blocks as i128));
    state.insert("bucket_size".to_string(), Value::Int(bucket_size as i128));
    state.insert("height".to_string(), Value::Int(height as i128));
    state.insert("num_leaves".to_string(), Value::Int(num_leaves as i128));
    state.insert("pos_map".to_string(), Value::List(pos_map));
    state.insert("tree".to_string(), Value::List(tree));
    state.insert("stash".to_string(), Value::List(Vec::new()));
    Ok(Value::Map(state))
}

pub(super) fn oram_access(
    state: &Value,
    op_val: &Value,
    addr_i: i128,
    data: &Value,
    rng: &mut impl RngCore,
) -> Result<Value, String> {
    let Value::Map(sm) = state else {
        return Err("PathORAM.access expects state map from PathORAM.init".to_string());
    };
    let op = op_val.as_str()?.to_ascii_lowercase();
    if op != "read" && op != "write" {
        return Err(format!("PathORAM.access op must be \"read\" or \"write\", got \"{op}\""));
    }
    let num_blocks_i = sm.get("num_blocks").ok_or("missing num_blocks")?.as_i128()?;
    let bucket_size_i = sm.get("bucket_size").ok_or("missing bucket_size")?.as_i128()?;
    let height_i = sm.get("height").ok_or("missing height")?.as_i128()?;
    let num_leaves_i = sm.get("num_leaves").ok_or("missing num_leaves")?.as_i128()?;
    if !(1..=4096).contains(&num_blocks_i)
        || !(1..=64).contains(&bucket_size_i)
        || !(1..=12).contains(&height_i)
    {
        return Err("PathORAM.access: invalid ORAM state dimensions".to_string());
    }
    let num_blocks = num_blocks_i as usize;
    let bucket_size = bucket_size_i as usize;
    let height = height_i as usize;
    let expected_leaves = 1usize << height;
    if num_leaves_i != expected_leaves as i128 {
        return Err("PathORAM.access: inconsistent num_leaves in ORAM state".to_string());
    }
    let num_leaves = expected_leaves;
    let expected_tree_len = (1usize << (height + 1)) - 1;

    if addr_i < 0 || (addr_i as usize) >= num_blocks {
        return Err(format!(
            "PathORAM.access addr {addr_i} out of bounds 0..{num_blocks}"
        ));
    }
    let addr = addr_i as usize;

    let Value::List(pm_vals) = sm.get("pos_map").ok_or("missing pos_map")? else {
        return Err("invalid pos_map".to_string());
    };
    if pm_vals.len() != num_blocks {
        return Err("PathORAM.access: pos_map length mismatch".to_string());
    }
    let old_leaf_i = pm_vals
        .get(addr)
        .ok_or("pos_map missing addr")?
        .as_i128()?;
    if old_leaf_i < 0 || old_leaf_i >= num_leaves as i128 {
        return Err("PathORAM.access: leaf index out of range".to_string());
    }
    let old_leaf = old_leaf_i as usize;
    let new_leaf = sample_usize_below(num_leaves, rng);
    let mut new_pos_map = pm_vals.clone();
    new_pos_map[addr] = Value::Int(new_leaf as i128);

    let Value::List(tree_vals) = sm.get("tree").ok_or("missing tree")? else {
        return Err("invalid tree".to_string());
    };
    if tree_vals.len() != expected_tree_len {
        return Err("PathORAM.access: tree size mismatch".to_string());
    }
    let mut new_tree = tree_vals.clone();

    let Value::List(stash_vals) = sm.get("stash").ok_or("missing stash")? else {
        return Err("invalid stash".to_string());
    };
    let mut stash: Vec<(usize, Value)> = Vec::with_capacity(stash_vals.len() + (height + 1) * bucket_size);
    for entry in stash_vals {
        match entry {
            Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                let b_addr_i = t[0].as_i128()?;
                if b_addr_i < 0 || b_addr_i >= num_blocks as i128 {
                    return Err("PathORAM.access: stash block address out of range".to_string());
                }
                stash.push((b_addr_i as usize, t[1].clone()));
            }
            _ => return Err("invalid stash entry".to_string()),
        }
    }

    // Step 2: Read only the (height + 1) buckets along path P(old_leaf) into stash
    let mut leaf_path = Vec::with_capacity(height + 1);
    for level in 0..=height {
        let node = oram_path_node(old_leaf, level, height);
        leaf_path.push(Value::Int(node as i128));
        let bkt_val = std::mem::replace(&mut new_tree[node - 1], Value::List(Vec::new()));
        let Value::List(entries) = bkt_val else {
            return Err("invalid tree bucket".to_string());
        };
        for entry in entries {
            match entry {
                Value::Tuple(mut t) | Value::List(mut t) if t.len() == 2 => {
                    let b_val = t.pop().ok_or("invalid bucket block entry")?;
                    let b_addr_i = t.pop().ok_or("invalid bucket block entry")?.as_i128()?;
                    if b_addr_i < 0 || b_addr_i >= num_blocks as i128 {
                        return Err("PathORAM.access: bucket block address out of range".to_string());
                    }
                    stash.push((b_addr_i as usize, b_val));
                }
                _ => return Err("invalid bucket block entry".to_string()),
            }
        }
    }

    // Step 3: Read (and optionally update) target block in stash
    let mut read_val = Value::Unit;
    let mut found_idx = None;
    for (i, (b_addr, b_val)) in stash.iter().enumerate() {
        if *b_addr == addr {
            read_val = b_val.clone();
            found_idx = Some(i);
            break;
        }
    }
    if op == "write" {
        if let Some(idx) = found_idx {
            stash[idx].1 = data.clone();
        } else {
            stash.push((addr, data.clone()));
        }
        read_val = data.clone();
    }

    // Step 4: Bottom-up greedy eviction along P(old_leaf), levels l = height down to 0
    for level in (0..=height).rev() {
        let node = oram_path_node(old_leaf, level, height);
        let mut kept = Vec::with_capacity(stash.len());
        let mut placed = Vec::with_capacity(bucket_size);
        for (b_addr, b_val) in stash {
            let b_leaf = new_pos_map[b_addr].as_i128()? as usize;
            if placed.len() < bucket_size && oram_path_node(b_leaf, level, height) == node {
                placed.push(Value::Tuple(vec![Value::Int(b_addr as i128), b_val]));
            } else {
                kept.push((b_addr, b_val));
            }
        }
        new_tree[node - 1] = Value::List(placed);
        stash = kept;
    }

    let stash_size = stash.len();
    let new_stash = stash
        .into_iter()
        .map(|(a, v)| Value::Tuple(vec![Value::Int(a as i128), v]))
        .collect();

    let mut new_state = BTreeMap::new();
    new_state.insert("__type".to_string(), Value::Str("PathORAMState".to_string()));
    new_state.insert("num_blocks".to_string(), Value::Int(num_blocks as i128));
    new_state.insert("bucket_size".to_string(), Value::Int(bucket_size as i128));
    new_state.insert("height".to_string(), Value::Int(height as i128));
    new_state.insert("num_leaves".to_string(), Value::Int(num_leaves as i128));
    new_state.insert("pos_map".to_string(), Value::List(new_pos_map));
    new_state.insert("tree".to_string(), Value::List(new_tree));
    new_state.insert("stash".to_string(), Value::List(new_stash));

    Ok(Value::Tuple(vec![
        Value::Map(new_state),
        read_val,
        Value::List(leaf_path),
        Value::Int(stash_size as i128),
    ]))
}

