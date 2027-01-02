use super::types::{BytecodeChunk, Op};
use crate::eval::{ProtocolDef, SBoxDef};
use crate::stdlib::{self, math};
use crate::value::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

fn is_pure_stdlib_call(name: &str) -> bool {
    matches!(
        name,
        "Byte"
            | "declassify"
            | "rotl"
            | "rotr"
            | "gf_mul"
            | "abs"
            | "min"
            | "max"
            | "gcd"
            | "lcm"
            | "mod_inv"
            | "mod_pow"
            | "is_prime"
            | "int"
            | "bits"
            | "len"
            | "sum"
            | "prod"
            | "reverse"
            | "sort"
            | "to_bytes_be"
            | "to_bytes_le"
            | "from_bytes_be"
            | "from_bytes_le"
            | "to_bits"
            | "from_bits"
            | "xor_bytes"
            | "set"
            | "diff"
            | "set_diff"
            | "is_subset"
            | "is_superset"
            | "sym_diff"
    )
}

fn is_pure_global_callee(
    name: &str,
    root_scope: &BTreeMap<String, Value>,
    sboxes: &BTreeMap<String, SBoxDef>,
    stubs: &BTreeMap<String, String>,
    protocols: &BTreeMap<String, ProtocolDef>,
) -> bool {
    if name == "io" || stubs.contains_key(name) || protocols.contains_key(name) {
        return false;
    }
    if let Some(v) = root_scope.get(name) {
        // Pure if it is a GF / Z field descriptor (e.g. `field F = GF(2^8, ...)`)
        if math::extract_gf_desc(v).is_some() || math::extract_mod_ring_desc(v).is_some() {
            return true;
        }
        // Pure if it is a table-backed sbox
        if let Some(sb) = sboxes.get(name) {
            return sb.table.is_some();
        }
        return false;
    }
    if let Some(sb) = sboxes.get(name) {
        return sb.table.is_some();
    }
    is_pure_stdlib_call(name)
}

fn is_pure_global_load(
    name: &str,
    root_scope: &BTreeMap<String, Value>,
    stubs: &BTreeMap<String, String>,
    protocols: &BTreeMap<String, ProtocolDef>,
) -> bool {
    if name == "io" || stubs.contains_key(name) || protocols.contains_key(name) {
        return false;
    }
    if let Some(v) = root_scope.get(name) {
        return !matches!(
            v,
            Value::ProtocolRef(_)
                | Value::PartyViewVal(_)
                | Value::Inverse { .. }
        );
    }
    if let Some(v) = stdlib::lookup_stdlib(name) {
        return !matches!(v, Value::BuiltinFn(n) if n == "RandomOracle" || n.starts_with("io."));
    }
    false
}

/// Analyze compiled chunks for transitive purity and `fn(Byte) -> Byte` LUT eligibility.
/// Returns the set of root-scope global names referenced by LUT-eligible functions so any
/// subsequent mutation of those globals invalidates the per-session LUT cache cleanly.
pub fn analyze_purity_and_luts(
    chunks: &mut [Option<Arc<BytecodeChunk>>],
    root_scope: &BTreeMap<String, Value>,
    sboxes: &BTreeMap<String, SBoxDef>,
    stubs: &BTreeMap<String, String>,
    protocols: &BTreeMap<String, ProtocolDef>,
) -> BTreeSet<String> {
    let n = chunks.len();
    let mut pure = vec![false; n];
    let mut direct_deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut global_deps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];

    for (id, slot) in chunks.iter().enumerate() {
        let Some(chunk) = slot else {
            continue;
        };
        let mut ok = true;
        let mut ddeps = Vec::new();
        let mut gdeps = BTreeSet::new();
        for op in &chunk.code {
            match op {
                Op::Print(_)
                | Op::Log(_)
                | Op::Assert { .. }
                | Op::CoerceType(_)
                | Op::CallValue { .. }
                | Op::CallMethod1 { .. }
                | Op::CallGlobalField { .. } => {
                    ok = false;
                    break;
                }
                Op::StoreLocalPush { site_idx, .. } => {
                    let site = &chunk.builtin_sites[*site_idx as usize];
                    if !is_pure_global_callee(&site.root, root_scope, sboxes, stubs, protocols) {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(&site.root) {
                        gdeps.insert(site.root.clone());
                    }
                }
                Op::CallBuiltinDirect { site_idx, .. } => {
                    let site = &chunk.builtin_sites[*site_idx as usize];
                    if site.fields.is_empty() {
                        if !is_pure_global_callee(&site.root, root_scope, sboxes, stubs, protocols)
                        {
                            ok = false;
                            break;
                        }
                        if root_scope.contains_key(&site.root) {
                            gdeps.insert(site.root.clone());
                        }
                    } else {
                        if !is_pure_stdlib_call(site.builtin)
                            || site.root == "io"
                            || stubs.contains_key(&site.root)
                            || protocols.contains_key(&site.root)
                            || root_scope
                                .get(&site.root)
                                .is_some_and(|v| !site.matches_root_value(v))
                        {
                            ok = false;
                            break;
                        }
                        if root_scope.contains_key(&site.root) {
                            gdeps.insert(site.root.clone());
                        }
                    }
                }
                Op::CallDirect { fn_id, .. } => {
                    ddeps.push(*fn_id as usize);
                }
                Op::CallGlobal { name_idx, .. } => {
                    let name = &chunk.names[*name_idx as usize];
                    if !is_pure_global_callee(name, root_scope, sboxes, stubs, protocols) {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(name) {
                        gdeps.insert(name.clone());
                    }
                }
                Op::LoadGlobal(name_idx) | Op::LoadGlobalOrIdentStr(name_idx) => {
                    let name = &chunk.names[*name_idx as usize];
                    if !is_pure_global_load(name, root_scope, stubs, protocols) {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(name) {
                        gdeps.insert(name.clone());
                    }
                    if let Some(suffix) = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
                        if !suffix.is_empty() && !suffix.bytes().all(|b| b.is_ascii_digit()) {
                            gdeps.insert(suffix.to_string());
                        }
                    }
                }
                Op::LoadLocalOrGlobal { name_idx, .. } => {
                    let name = &chunk.names[*name_idx as usize];
                    if name == "io"
                        || stubs.contains_key(name)
                        || protocols.contains_key(name)
                    {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(name) {
                        if !is_pure_global_load(name, root_scope, stubs, protocols) {
                            ok = false;
                            break;
                        }
                        gdeps.insert(name.clone());
                    } else if stdlib::lookup_stdlib(name).is_some()
                        && !is_pure_global_load(name, root_scope, stubs, protocols)
                    {
                        ok = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        pure[id] = ok;
        direct_deps[id] = ddeps;
        global_deps[id] = gdeps;
    }

    // Fixed-point propagation: a function is pure iff all direct callees are compiled & pure
    let mut changed = true;
    while changed {
        changed = false;
        for id in 0..n {
            if !pure[id] {
                continue;
            }
            for &callee_id in &direct_deps[id] {
                if callee_id >= n || chunks[callee_id].is_none() || !pure[callee_id] {
                    pure[id] = false;
                    changed = true;
                    break;
                }
            }
        }
    }

    // Propagate watched global dependencies transitively for pure functions
    let mut gchanged = true;
    while gchanged {
        gchanged = false;
        for id in 0..n {
            if !pure[id] {
                continue;
            }
            let callees = direct_deps[id].clone();
            for callee_id in callees {
                let extra: Vec<String> = global_deps[callee_id].iter().cloned().collect();
                for g in extra {
                    if global_deps[id].insert(g) {
                        gchanged = true;
                    }
                }
            }
        }
    }

    let mut watched_globals = BTreeSet::new();
    for (id, slot) in chunks.iter_mut().enumerate() {
        let Some(arc_chunk) = slot else {
            continue;
        };
        let is_pure = pure[id];
        let eligible = is_pure
            && arc_chunk.params == 1
            && arc_chunk.param_is_byte.first().copied().unwrap_or(false)
            && arc_chunk.ret_is_byte
            && !arc_chunk.has_non_byte_param_coercion
            && !arc_chunk.has_non_byte_ret_coercion
            && !arc_chunk.is_constant_time;
        if arc_chunk.is_pure != is_pure || arc_chunk.pure_byte_lut_eligible != eligible {
            let chunk = Arc::make_mut(arc_chunk);
            chunk.is_pure = is_pure;
            chunk.pure_byte_lut_eligible = eligible;
        }
        if eligible {
            for g in &global_deps[id] {
                watched_globals.insert(g.clone());
            }
        }
    }

    watched_globals
}
