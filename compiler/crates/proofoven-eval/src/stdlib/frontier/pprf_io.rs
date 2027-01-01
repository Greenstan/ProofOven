use crate::stdlib::{value_key_string, values_equal};
use crate::value::Value;
use rand::RngCore;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Mutex, OnceLock};

use super::utils::{aead_open, aead_seal, decode_typed_msg, encode_typed_msg, sha256_chunks};

// ===========================================================================
// 5. PuncturedPRF (GGM Binary-Tree Punctured PRF) & iO (Circuit Model + SW-PKE)
// ===========================================================================

const GGM_DEPTH: usize = 128; // 128-bit input digest path

#[inline]
fn ggm_prg(seed: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let left = sha256_chunks(&[b"ProofOven::GGM::L::", seed]);
    let right = sha256_chunks(&[b"ProofOven::GGM::R::", seed]);
    (left, right)
}

fn ggm_path_bytes(x: &Value) -> Result<[u8; 16], String> {
    let canonical = value_key_string(x);
    let digest = sha256_chunks(&[b"ProofOven::GGM::path::", canonical.as_bytes()]);
    let mut path = [0u8; 16];
    path.copy_from_slice(&digest[..16]);
    Ok(path)
}

#[inline]
fn path_bit(path: &[u8; 16], depth: usize) -> u8 {
    let byte = path[depth / 8];
    let shift = 7 - (depth % 8);
    (byte >> shift) & 1
}

fn extract_pprf_seed(k: &Value) -> Result<[u8; 32], String> {
    let bytes = match k {
        Value::Bytes(bs) => bs.clone(),
        Value::Map(m) => m
            .get("seed")
            .ok_or("PuncturedPRF key map missing seed")?
            .as_bytes()?,
        _ => return Err("PuncturedPRF expects 32-byte key".to_string()),
    };
    if bytes.len() != 32 {
        return Err(format!("PuncturedPRF key must be 32 bytes, got {}", bytes.len()));
    }
    let mut seed = [0u8; 32];
    seed.copy_from_slice(&bytes);
    Ok(seed)
}

fn pprf_eval_raw(seed: &[u8; 32], path: &[u8; 16]) -> [u8; 32] {
    let mut cur = *seed;
    for d in 0..GGM_DEPTH {
        let (l, r) = ggm_prg(&cur);
        cur = if path_bit(path, d) == 0 { l } else { r };
    }
    cur
}

pub(super) fn pprf_keygen(rng: &mut impl RngCore) -> Value {
    let mut seed = [0u8; 32];
    rng.fill_bytes(&mut seed);
    Value::Bytes(seed.to_vec())
}

pub(super) fn pprf_eval(k: &Value, x: &Value) -> Result<Value, String> {
    let seed = extract_pprf_seed(k)?;
    let path = ggm_path_bytes(x)?;
    Ok(Value::Bytes(pprf_eval_raw(&seed, &path).to_vec()))
}

pub(super) fn pprf_puncture(k: &Value, x_star: &Value) -> Result<Value, String> {
    let seed = extract_pprf_seed(k)?;
    let p_star = ggm_path_bytes(x_star)?;

    let mut copath = Vec::with_capacity(GGM_DEPTH);
    let mut cur = seed;
    for d in 0..GGM_DEPTH {
        let (l, r) = ggm_prg(&cur);
        if path_bit(&p_star, d) == 0 {
            copath.push(Value::Bytes(r.to_vec()));
            cur = l;
        } else {
            copath.push(Value::Bytes(l.to_vec()));
            cur = r;
        }
    }

    let mut kp = BTreeMap::new();
    kp.insert("__type".to_string(), Value::Str("PuncturedPRFKey".to_string()));
    kp.insert("depth".to_string(), Value::Int(GGM_DEPTH as i128));
    kp.insert("punctured_path".to_string(), Value::Bytes(p_star.to_vec()));
    kp.insert("copath".to_string(), Value::List(copath));
    Ok(Value::Map(kp))
}

pub(super) fn pprf_eval_punctured(k_punct: &Value, x: &Value) -> Result<Value, String> {
    let Value::Map(km) = k_punct else {
        return Err("PuncturedPRF.eval_punctured expects punctured key map".to_string());
    };
    let p_star_vec = km
        .get("punctured_path")
        .ok_or("punctured key missing punctured_path")?
        .as_bytes()?;
    if p_star_vec.len() != 16 {
        return Err("invalid punctured_path length".to_string());
    }
    let mut p_star = [0u8; 16];
    p_star.copy_from_slice(&p_star_vec);
    let Value::List(copath) = km.get("copath").ok_or("punctured key missing copath")? else {
        return Err("punctured key missing copath list".to_string());
    };
    if copath.len() != GGM_DEPTH {
        return Err("invalid copath depth".to_string());
    }

    let path = ggm_path_bytes(x)?;
    // Find the first bit depth where `path` diverges from `p_star`.
    let mut diverge: Option<usize> = None;
    for d in 0..GGM_DEPTH {
        if path_bit(&path, d) != path_bit(&p_star, d) {
            diverge = Some(d);
            break;
        }
    }
    let Some(d0) = diverge else {
        // Punctured point: mathematically uncomputable from copath -> return None (Unit)
        return Ok(Value::Unit);
    };

    let sub_seed_vec = copath[d0].as_bytes()?;
    if sub_seed_vec.len() != 32 {
        return Err("invalid copath node length".to_string());
    }
    let mut cur = [0u8; 32];
    cur.copy_from_slice(&sub_seed_vec);

    for d in (d0 + 1)..GGM_DEPTH {
        let (l, r) = ggm_prg(&cur);
        cur = if path_bit(&path, d) == 0 { l } else { r };
    }
    Ok(Value::Bytes(cur.to_vec()))
}

// --- iO Circuit Obfuscation Model & Sahai–Waters PKE Helper ---

fn io_key_digest(salt: &[u8], x: &Value) -> String {
    let k = value_key_string(x);
    let d = sha256_chunks(&[b"ProofOven::iO::key::", salt, k.as_bytes()]);
    crate::stdlib::text_bytes::hex_encode(&d[..16])
}

fn io_extract_raw_table(spec: &Value) -> Result<Vec<(Value, Value)>, String> {
    match spec {
        Value::Map(m) => {
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ObfuscatedCircuit") {
                return Err("already an obfuscated circuit".to_string());
            }
            if let Some(tbl) = m.get("table") {
                return io_extract_raw_table(tbl);
            }
            let mut pairs = Vec::with_capacity(m.len());
            for (k, v) in m {
                if k.starts_with("__") {
                    continue;
                }
                // Support numeric string keys cleanly as both Int and Str if parsed
                if let Ok(n) = k.parse::<i128>() {
                    pairs.push((Value::Int(n), v.clone()));
                }
                pairs.push((Value::Str(k.clone()), v.clone()));
            }
            Ok(pairs)
        }
        Value::List(xs) => {
            // Check if list of (input, output) 2-tuples/2-lists or indexed output table
            let all_pairs = !xs.is_empty()
                && xs.iter().all(|item| {
                    matches!(item, Value::Tuple(t) if t.len() == 2)
                });
            let mut pairs = Vec::with_capacity(xs.len());
            if all_pairs {
                for item in xs {
                    if let Value::Tuple(t) = item {
                        pairs.push((t[0].clone(), t[1].clone()));
                    }
                }
            } else {
                for (i, item) in xs.iter().enumerate() {
                    pairs.push((Value::Int(i as i128), item.clone()));
                }
            }
            Ok(pairs)
        }
        _ => Err("iO.obfuscate expects a Map or List circuit truth table/spec".to_string()),
    }
}

pub(super) fn io_obfuscate(tag: &Value, spec: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let tag_str = match tag {
        Value::Str(s) => s.clone(),
        other => other.to_display_string(),
    };
    let pairs = io_extract_raw_table(spec)?;
    let mut salt = [0u8; 32];
    rng.fill_bytes(&mut salt);

    // Canonicalize into salted-key lookup table so two equivalent circuits with different
    // syntactic structures produce indistinguishable obfuscated representations.
    let mut entries = BTreeMap::new();
    for (k, v) in &pairs {
        let dk = io_key_digest(&salt, k);
        entries.insert(dk, v.clone());
    }

    let mut obf = BTreeMap::new();
    obf.insert("__type".to_string(), Value::Str("ObfuscatedCircuit".to_string()));
    obf.insert("tag".to_string(), Value::Str(tag_str));
    obf.insert("salt".to_string(), Value::Bytes(salt.to_vec()));
    obf.insert("size".to_string(), Value::Int(entries.len() as i128));
    obf.insert("entries".to_string(), Value::Map(entries));
    Ok(Value::Map(obf))
}

pub(super) fn io_eval_any(circuit: &Value, x: &Value) -> Result<Value, String> {
    match circuit {
        Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ObfuscatedCircuit") => {
            let salt = m.get("salt").ok_or("obf missing salt")?.as_bytes()?;
            let Value::Map(entries) = m.get("entries").ok_or("obf missing entries")? else {
                return Err("obf missing entries map".to_string());
            };
            let dk = io_key_digest(&salt, x);
            Ok(entries.get(&dk).cloned().unwrap_or(Value::Unit))
        }
        Value::Map(m) => {
            if let Some(tbl) = m.get("table") {
                return io_eval_any(tbl, x);
            }
            let k_str = match x {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            Ok(m.get(&k_str).cloned().unwrap_or(Value::Unit))
        }
        Value::List(xs) => {
            let all_pairs = !xs.is_empty()
                && xs.iter().all(|item| matches!(item, Value::Tuple(t) if t.len() == 2));
            if all_pairs {
                for item in xs {
                    if let Value::Tuple(t) = item {
                        if values_equal(&t[0], x) {
                            return Ok(t[1].clone());
                        }
                    }
                }
                Ok(Value::Unit)
            } else {
                let idx = x.as_i128()?;
                if idx >= 0 && (idx as usize) < xs.len() {
                    Ok(xs[idx as usize].clone())
                } else {
                    Ok(Value::Unit)
                }
            }
        }
        _ => Err("iO.eval expects an ObfuscatedCircuit or circuit table".to_string()),
    }
}

pub(super) fn io_check_equiv(c0: &Value, c1: &Value, domain: &Value) -> Result<Value, String> {
    let inputs: Vec<Value> = match domain {
        Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs.clone(),
        Value::Int(n) if *n >= 0 => (0..*n).map(Value::Int).collect(),
        _ => return Err("iO.check_equiv domain must be a list/set of inputs or non-negative int".to_string()),
    };
    for x in &inputs {
        let y0 = io_eval_any(c0, x)?;
        let y1 = io_eval_any(c1, x)?;
        if !values_equal(&y0, &y1) {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}

/// Process-wide opaque evaluator table for Sahai–Waters iO PKE obfuscated programs.
///
/// Maps a one-way SHA-256 handle (`obf_handle`) stored in `SW_PKE_PK` to the private PRF key
/// held strictly inside the opaque obfuscated evaluator. Public keys therefore never contain
/// `sk.prf_key`, and the evaluator only exposes the Sahai–Waters program `r -> (PRG(r), F(k, PRG(r)))`
/// (never raw `k` or arbitrary-tag PRF evaluation).
fn sw_pke_obf_table() -> &'static Mutex<HashMap<[u8; 32], [u8; 32]>> {
    static TABLE: OnceLock<Mutex<HashMap<[u8; 32], [u8; 32]>>> = OnceLock::new();
    TABLE.get_or_init(|| Mutex::new(HashMap::new()))
}

pub(crate) fn sw_pke_register_obf_program(k: &[u8; 32]) -> [u8; 32] {
    let handle = sha256_chunks(&[b"ProofOven::SW-PKE::obf_handle::", k]);
    let mut guard = sw_pke_obf_table().lock().unwrap_or_else(|e| e.into_inner());
    guard.insert(handle, *k);
    handle
}

pub(crate) fn sw_pke_has_obf_program(handle: &[u8]) -> Result<[u8; 32], String> {
    if handle.len() != 32 {
        return Err("invalid SW_PKE_PK key".to_string());
    }
    let mut h = [0u8; 32];
    h.copy_from_slice(handle);
    let guard = sw_pke_obf_table().lock().unwrap_or_else(|e| e.into_inner());
    if !guard.contains_key(&h) {
        return Err("invalid SW_PKE_PK key".to_string());
    }
    Ok(h)
}

pub(crate) fn sw_pke_eval_obf_program(handle: &[u8; 32], r: &[u8]) -> Result<([u8; 32], [u8; 32]), String> {
    if r.len() != 16 {
        return Err("SW-PKE obfuscated program expects 16-byte PRG seed".to_string());
    }
    let k = {
        let guard = sw_pke_obf_table().lock().unwrap_or_else(|e| e.into_inner());
        guard
            .get(handle)
            .copied()
            .ok_or_else(|| "invalid SW_PKE_PK key".to_string())?
    };
    // Expanding PRG: 128-bit seed r -> 256-bit tag t = PRG(r), then pad_key = PPRF(k, path(t)).
    let t = sha256_chunks(&[b"ProofOven::SW-PKE::PRG::", r]);
    let t_val = Value::Bytes(t.to_vec());
    let path = ggm_path_bytes(&t_val)?;
    let pad_key = pprf_eval_raw(&k, &path);
    Ok((t, pad_key))
}

/// Sahai–Waters (2014) PKE helper built from Punctured PRF + PRG + opaque iO program handle.
pub(super) fn io_sw_pke_keygen(rng: &mut impl RngCore) -> Value {
    let mut k = [0u8; 32];
    rng.fill_bytes(&mut k);
    let pk_commit = sha256_chunks(&[b"ProofOven::SW-PKE::pk::", &k]);
    let obf_handle = sw_pke_register_obf_program(&k);

    let mut pk = BTreeMap::new();
    pk.insert("__type".to_string(), Value::Str("SW_PKE_PK".to_string()));
    pk.insert("pk_commit".to_string(), Value::Bytes(pk_commit.to_vec()));
    pk.insert("obf_handle".to_string(), Value::Bytes(obf_handle.to_vec()));

    let mut sk = BTreeMap::new();
    sk.insert("__type".to_string(), Value::Str("SW_PKE_SK".to_string()));
    sk.insert("prf_key".to_string(), Value::Bytes(k.to_vec()));

    Value::Tuple(vec![Value::Map(pk), Value::Map(sk)])
}

pub(super) fn io_sw_pke_encrypt(pk: &Value, msg: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("iO.sw_pke_encrypt expects pk from iO.sw_pke_keygen".to_string());
    };
    let handle_vec = pm
        .get("obf_handle")
        .ok_or("SW_PKE_PK missing obfuscated PRF program handle")?
        .as_bytes()?;
    let handle = sw_pke_has_obf_program(&handle_vec)?;

    let mut r = [0u8; 16];
    rng.fill_bytes(&mut r);
    let (t, pad_key) = sw_pke_eval_obf_program(&handle, &r)?;
    let t_val = Value::Bytes(t.to_vec());

    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&t[..12]);
    let encoded_msg = encode_typed_msg(msg)?;
    let (body, mac_tag) = aead_seal(&pad_key, &nonce, b"SW-PKE-v1", &t, &encoded_msg);

    let mut ct = BTreeMap::new();
    ct.insert("__type".to_string(), Value::Str("SW_PKE_CT".to_string()));
    ct.insert("t".to_string(), t_val);
    ct.insert("body".to_string(), Value::Bytes(body));
    ct.insert("tag".to_string(), Value::Bytes(mac_tag.to_vec()));
    Ok(Value::Map(ct))
}

pub(super) fn io_sw_pke_decrypt(sk: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk else {
        return Err("iO.sw_pke_decrypt expects sk from iO.sw_pke_keygen".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("iO.sw_pke_decrypt expects ct map".to_string());
    };
    let k_vec = sm.get("prf_key").ok_or("SW_PKE_SK missing prf_key")?.as_bytes()?;
    if k_vec.len() != 32 {
        return Ok(Value::Unit);
    }
    let mut k = [0u8; 32];
    k.copy_from_slice(&k_vec);

    let Some(t_val) = cm.get("t") else {
        return Ok(Value::Unit);
    };
    let Ok(t_bytes) = t_val.as_bytes() else {
        return Ok(Value::Unit);
    };
    let Ok(body) = cm.get("body").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    let Ok(mac_tag) = cm.get("tag").ok_or("").and_then(|v| v.as_bytes().map_err(|_| "")) else {
        return Ok(Value::Unit);
    };
    if t_bytes.len() != 32 || mac_tag.len() != 32 {
        return Ok(Value::Unit);
    }

    let path = ggm_path_bytes(t_val)?;
    let pad_key = pprf_eval_raw(&k, &path);
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&t_bytes[..12]);
    let Some(pt) = aead_open(&pad_key, &nonce, b"SW-PKE-v1", &t_bytes, &body, &mac_tag) else {
        return Ok(Value::Unit);
    };
    Ok(decode_typed_msg(&pt).unwrap_or(Value::Unit))
}

