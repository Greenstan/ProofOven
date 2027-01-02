use crate::eval::EvalSession;
use crate::stdlib::{
    bigint_to_be_bytes_fixed, bigint_to_le_bytes_fixed, bigint_to_value, make_builtin_fn,
    make_namespace, value_to_bigint, value_to_bytes_compact_tagged,
};
use crate::value::{EvalOptions, Value};
use num_bigint::{BigInt, Sign};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp.as_os_str());
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn resolve_path_for_sandbox(path: &Path) -> PathBuf {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    };
    if let Ok(canon) = fs::canonicalize(&abs) {
        return canon;
    }
    let norm = normalize_lexical(&abs);
    let mut existing = norm.as_path();
    let mut tail = Vec::new();
    while !existing.exists() {
        if let Some(name) = existing.file_name() {
            tail.push(name.to_os_string());
        } else {
            break;
        }
        match existing.parent() {
            Some(parent) if !parent.as_os_str().is_empty() => existing = parent,
            _ => break,
        }
    }
    let mut base = if existing.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        fs::canonicalize(existing).unwrap_or_else(|_| existing.to_path_buf())
    };
    for part in tail.into_iter().rev() {
        base.push(part);
    }
    normalize_lexical(&base)
}

const MAX_BYTES_LEN: usize = 1_048_576;
const MAX_BIT_SLICE_WIDTH: usize = 65_536;
const MAX_BITS_LIST: usize = 1_048_576;
const MAX_PAD_BLOCK_SIZE: usize = 65_535;

fn checked_byte_len(v: &Value, op: &str) -> Result<usize, String> {
    let len_raw = v.as_i128()?;
    if len_raw <= 0 {
        return Err(format!(
            "{op}: byte length must be a positive integer, got {len_raw}"
        ));
    }
    let len = usize::try_from(len_raw)
        .map_err(|_| format!("{op}: byte length {len_raw} is too large"))?;
    if len > MAX_BYTES_LEN {
        return Err(format!(
            "{op}: byte length {len} exceeds maximum ({MAX_BYTES_LEN})"
        ));
    }
    Ok(len)
}

fn checked_pad_block_size(v: &Value) -> Result<usize, String> {
    let blk_raw = v.as_i128()?;
    if blk_raw <= 0 {
        return Err("pad_10star block size must be > 0".to_string());
    }
    if blk_raw > MAX_PAD_BLOCK_SIZE as i128 {
        return Err(format!(
            "pad_10star block size must be in 1..={MAX_PAD_BLOCK_SIZE}, got {blk_raw}"
        ));
    }
    usize::try_from(blk_raw).map_err(|_| format!("pad_10star block size out of range: {blk_raw}"))
}

fn resolve_and_check_io_path(
    op_name: &str,
    raw_path: &str,
    opts: &EvalOptions,
) -> Result<PathBuf, String> {
    if !opts.allow_io {
        return Err(format!("{op_name} denied: allow_io is false"));
    }
    let p = Path::new(raw_path);
    let candidate = if p.is_absolute() {
        p.to_path_buf()
    } else if let Some(base) = &opts.base_dir {
        Path::new(base).join(p)
    } else {
        p.to_path_buf()
    };
    let resolved_candidate = resolve_path_for_sandbox(&candidate);
    if opts.allow_io_dirs.is_empty() {
        let default_root = opts
            .base_dir
            .as_deref()
            .map(Path::new)
            .unwrap_or_else(|| Path::new("."));
        let resolved_root = resolve_path_for_sandbox(default_root);
        if !resolved_candidate.starts_with(&resolved_root) {
            return Err(format!(
                "sandbox error: path '{raw_path}' is outside default sandbox root (configure allow_io_dirs to permit external paths)"
            ));
        }
        return Ok(resolved_candidate);
    }
    let allowed = opts.allow_io_dirs.iter().any(|dir_str| {
        let d = Path::new(dir_str);
        let dir_path = if d.is_absolute() {
            d.to_path_buf()
        } else if let Some(base) = opts.manifest_dir.as_deref().or(opts.base_dir.as_deref()) {
            Path::new(base).join(d)
        } else {
            d.to_path_buf()
        };
        let resolved_dir = resolve_path_for_sandbox(&dir_path);
        resolved_candidate.starts_with(&resolved_dir)
    });
    if !allowed {
        return Err(format!(
            "sandbox error: path '{raw_path}' is outside allow_io_dirs"
        ));
    }
    Ok(resolved_candidate)
}

pub fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

pub fn hex_decode(input: &str) -> Result<Vec<u8>, String> {
    let trimmed = input
        .trim()
        .strip_prefix("0x")
        .or_else(|| input.trim().strip_prefix("0X"))
        .unwrap_or(input.trim());
    let cleaned: String = trimmed
        .chars()
        .filter(|c| !c.is_whitespace() && *c != '_')
        .collect();
    if cleaned.len() % 2 == 1 {
        return Err(format!(
            "Hex.decode: odd-length hex string (got {} hex digits)",
            cleaned.len()
        ));
    }
    let mut out = Vec::with_capacity(cleaned.len() / 2);
    let bs = cleaned.as_bytes();
    for i in (0..bs.len()).step_by(2) {
        let hi = hex_nibble(bs[i])?;
        let lo = hex_nibble(bs[i + 1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex digit '{}'", b as char)),
    }
}

pub fn alpha26_encode(s: &str, lossy: bool) -> Result<Value, String> {
    let mut out = Vec::new();
    for ch in s.chars() {
        if ch.is_ascii_alphabetic() {
            let idx = (ch.to_ascii_uppercase() as u8) - b'A';
            out.push(Value::Int(idx as i128));
        } else if lossy {
            continue;
        } else {
            return Err(format!("Alpha26: non-ASCII-letter character '{ch}' (use Alpha26.lossy)"));
        }
    }
    Ok(Value::List(out))
}

pub fn alpha26_decode(v: &Value) -> Result<Value, String> {
    let xs = match v {
        Value::List(xs) => xs,
        other => return Err(format!("Alpha26.decode expects List of Z_26, got {}", other.type_name())),
    };
    let mut s = String::with_capacity(xs.len());
    for x in xs {
        let raw = x.as_i128()?;
        if !(0..=25).contains(&raw) {
            return Err(format!(
                "Alpha26.decode: index {raw} out of range (expected 0..=25)"
            ));
        }
        s.push((b'A' + raw as u8) as char);
    }
    Ok(Value::Str(s))
}

pub fn alpha26_namespace() -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("CallableNamespace".to_string()));
    m.insert("__call".to_string(), Value::Str("Alpha26.encode".to_string()));
    m.insert("encode".to_string(), make_builtin_fn("Alpha26.encode"));
    m.insert("lossy".to_string(), make_builtin_fn("Alpha26.lossy"));
    m.insert("decode".to_string(), make_builtin_fn("Alpha26.decode"));
    Value::Map(m)
}

pub fn hex_namespace() -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("CallableNamespace".to_string()));
    m.insert("__call".to_string(), Value::Str("Hex.decode".to_string()));
    m.insert("encode".to_string(), make_builtin_fn("Hex.encode"));
    m.insert("decode".to_string(), make_builtin_fn("Hex.decode"));
    Value::Map(m)
}

pub fn utf8_namespace() -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("CallableNamespace".to_string()));
    m.insert("__call".to_string(), Value::Str("Utf8.encode".to_string()));
    m.insert("encode".to_string(), make_builtin_fn("Utf8.encode"));
    m.insert("decode".to_string(), make_builtin_fn("Utf8.decode"));
    Value::Map(m)
}

pub fn io_namespace() -> Value {
    make_namespace(
        "io",
        vec![
            ("read_json", make_builtin_fn("io.read_json")),
            ("read_csv", make_builtin_fn("io.read_csv")),
            ("read_hex_lines", make_builtin_fn("io.read_hex_lines")),
        ],
    )
}

fn json_to_value(j: serde_json::Value) -> Value {
    match j {
        serde_json::Value::Null => Value::Unit,
        serde_json::Value::Bool(b) => Value::Bool(b),
        serde_json::Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Value::Int(i as i128)
            } else if let Some(u) = n.as_u64() {
                Value::Int(u as i128)
            } else {
                Value::Float(n.as_f64().unwrap_or(0.0))
            }
        }
        serde_json::Value::String(s) => Value::Str(s),
        serde_json::Value::Array(xs) => Value::List(xs.into_iter().map(json_to_value).collect()),
        serde_json::Value::Object(map) => Value::Map(
            map.into_iter()
                .map(|(k, v)| (k, json_to_value(v)))
                .collect(),
        ),
    }
}

pub fn xor_bytes_slice(a: &[u8], b: &[u8]) -> Result<Vec<u8>, String> {
    if a.len() != b.len() {
        return Err(format!(
            "xor_bytes requires equal-length byte strings, got {} and {}",
            a.len(),
            b.len()
        ));
    }
    Ok(a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect())
}

fn checked_size(v: &Value, what: &str) -> Result<usize, String> {
    let n = v.as_i128()?;
    if n < 0 {
        return Err(format!("{what} must be non-negative, got {n}"));
    }
    let n = usize::try_from(n).map_err(|_| format!("{what} out of range: {n}"))?;
    if n > 1_000_000 {
        return Err(format!("{what} {n} exceeds limit 1000000"));
    }
    Ok(n)
}

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "Alpha26.encode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("Alpha26.encode expects 1 argument, got {}", pos_args.len()));
            }
            let s = pos_args[0].as_str()?;
            alpha26_encode(s, false)
        })(),
        "Alpha26.lossy" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("Alpha26.lossy expects 1 argument, got {}", pos_args.len()));
            }
            let s = pos_args[0].as_str()?;
            alpha26_encode(s, true)
        })(),
        "Alpha26.decode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("Alpha26.decode expects 1 argument, got {}", pos_args.len()));
            }
            alpha26_decode(&pos_args[0])
        })(),
        "Hex.decode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("Hex.decode expects 1 argument, got {}", pos_args.len()));
            }
            let s = pos_args[0].as_str()?;
            Ok(Value::Bytes(hex_decode(s)?))
        })(),
        "Hex.encode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("Hex.encode expects 1 argument, got {}", pos_args.len()));
            }
            Ok(Value::Str(hex_encode(&pos_args[0].as_bytes()?)))
        })(),
        "Utf8.encode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("Utf8.encode expects 1 argument, got {}", pos_args.len()));
            }
            let s = pos_args[0].as_str()?;
            Ok(Value::Bytes(s.as_bytes().to_vec()))
        })(),
        "Utf8.decode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("Utf8.decode expects 1 argument, got {}", pos_args.len()));
            }
            let bs = pos_args[0].as_bytes()?;
            let s = String::from_utf8(bs).map_err(|e| format!("Utf8.decode error: {e}"))?;
            Ok(Value::Str(s))
        })(),
        "__bit_slice" => (|| {
            if pos_args.len() != 3 {
                return Err("__bit_slice(base, start, width) expects 3 arguments".to_string());
            }
            let start = pos_args[1].as_i128()?;
            let width = pos_args[2].as_i128()?;
            if start < 0 {
                return Err(format!("bit slice start must be non-negative, got {start}"));
            }
            if width < 0 {
                return Err(format!("bit slice width must be non-negative, got {width}"));
            }
            let width_u = usize::try_from(width).map_err(|_| "bit slice width out of range".to_string())?;
            let start_u = usize::try_from(start).map_err(|_| "bit slice start out of range".to_string())?;
            match &pos_args[0] {
                Value::Bytes(bs) => {
                    let total_bits = bs.len().checked_mul(8).ok_or("bit slice base too large")?;
                    let end = start_u.checked_add(width_u).ok_or("bit slice range overflow")?;
                    if end > total_bits {
                        return Err(format!(
                            "bit slice [{start} : {width}] out of bounds for {total_bits}-bit value"
                        ));
                    }
                    if width_u == 0 {
                        return Ok(Value::Bytes(Vec::new()));
                    }
                    if start_u % 8 == 0 && width_u % 8 == 0 {
                        let sb = start_u / 8;
                        let eb = sb + width_u / 8;
                        return Ok(Value::Bytes(bs[sb..eb].to_vec()));
                    }
                    if width_u > MAX_BIT_SLICE_WIDTH {
                        return Err(format!(
                            "bit slice width {width_u} exceeds maximum ({MAX_BIT_SLICE_WIDTH})"
                        ));
                    }
                    let sb = start_u / 8;
                    let eb = end.div_ceil(8);
                    let window = BigInt::from_bytes_be(Sign::Plus, &bs[sb..eb]);
                    let shift = eb * 8 - end;
                    let mask = (BigInt::from(1u8) << width_u) - 1u8;
                    let seg = (window >> shift) & mask;
                    Ok(bigint_to_value(seg))
                }
                Value::Byte(b) => {
                    let total = 8usize;
                    let end = start_u.checked_add(width_u).ok_or("bit slice range overflow")?;
                    if end > total {
                        return Err(format!(
                            "bit slice [{start} : {width}] out of bounds for 8-bit value"
                        ));
                    }
                    if width_u == 0 {
                        return Ok(Value::Int(0));
                    }
                    let mask = (1u16 << width_u) - 1;
                    let seg = ((*b as u16) >> (total - end)) & mask;
                    Ok(Value::Int(seg as i128))
                }
                Value::Int(_) | Value::BigInt(_) => {
                    let val = value_to_bigint(&pos_args[0])?;
                    if width_u == 0 {
                        return Ok(Value::Int(0));
                    }
                    if width_u > MAX_BIT_SLICE_WIDTH {
                        return Err(format!(
                            "bit slice width {width_u} exceeds maximum ({MAX_BIT_SLICE_WIDTH})"
                        ));
                    }
                    if val.sign() != Sign::Minus && (start_u as u64) >= val.bits() {
                        return Ok(Value::Int(0));
                    }
                    if start_u > MAX_BIT_SLICE_WIDTH {
                        return Err(format!(
                            "bit slice start {start_u} exceeds maximum ({MAX_BIT_SLICE_WIDTH})"
                        ));
                    }
                    let mask = (BigInt::from(1u8) << width_u) - 1u8;
                    let seg = (val >> start_u) & mask;
                    Ok(bigint_to_value(seg))
                }
                other => Err(format!(
                    "bit slice expects Bytes/Int/Byte base, got {}",
                    other.type_name()
                )),
            }
        })(),
        "to_bytes_be" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("to_bytes_be(x, len) expects 2 arguments, got {}", pos_args.len()));
            }
            let x = value_to_bigint(&pos_args[0])?;
            let len = checked_byte_len(&pos_args[1], "to_bytes_be")?;
            if x.sign() == Sign::Minus {
                return Err(format!(
                    "to_bytes_be: value must be non-negative, got {x}"
                ));
            }
            if x.bits().div_ceil(8) > len as u64 {
                return Err(format!(
                    "to_bytes_be: value {x} does not fit in {len} byte(s)"
                ));
            }
            Ok(Value::Bytes(bigint_to_be_bytes_fixed(&x, len)))
        })(),
        "to_bytes_le" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("to_bytes_le(x, len) expects 2 arguments, got {}", pos_args.len()));
            }
            let x = value_to_bigint(&pos_args[0])?;
            let len = checked_byte_len(&pos_args[1], "to_bytes_le")?;
            if x.sign() == Sign::Minus {
                return Err(format!(
                    "to_bytes_le: value must be non-negative, got {x}"
                ));
            }
            if x.bits().div_ceil(8) > len as u64 {
                return Err(format!(
                    "to_bytes_le: value {x} does not fit in {len} byte(s)"
                ));
            }
            Ok(Value::Bytes(bigint_to_le_bytes_fixed(&x, len)))
        })(),
        "from_bytes_be" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("from_bytes_be expects 1 argument, got {}", pos_args.len()));
            }
            let bs = pos_args[0].as_bytes()?;
            Ok(bigint_to_value(BigInt::from_bytes_be(Sign::Plus, &bs)))
        })(),
        "from_bytes_le" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("from_bytes_le expects 1 argument, got {}", pos_args.len()));
            }
            let bs = pos_args[0].as_bytes()?;
            Ok(bigint_to_value(BigInt::from_bytes_le(Sign::Plus, &bs)))
        })(),
        "to_bits" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("to_bits expects 1 argument, got {}", pos_args.len()));
            }
            let bs = pos_args[0].as_bytes()?;
            let total_bits = bs
                .len()
                .checked_mul(8)
                .ok_or("to_bits: input too large")?;
            if total_bits > MAX_BITS_LIST {
                return Err(format!(
                    "to_bits: bit length {total_bits} exceeds maximum ({MAX_BITS_LIST})"
                ));
            }
            let mut bits = Vec::with_capacity(total_bits);
            for b in bs {
                for i in (0..8).rev() {
                    bits.push(Value::Int(((b >> i) & 1) as i128));
                }
            }
            Ok(Value::List(bits))
        })(),
        "from_bits" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("from_bits expects 1 argument, got {}", pos_args.len()));
            }
            let xs = match &pos_args[0] {
                Value::List(xs) => xs,
                _ => return Err("from_bits expects list of bits".to_string()),
            };
            let mut out = Vec::new();
            for chunk in xs.chunks(8) {
                let mut byte = 0u8;
                for b in chunk {
                    let bit = b.as_i128()?;
                    if bit != 0 && bit != 1 {
                        return Err(format!("from_bits expects bits 0 or 1, got {bit}"));
                    }
                    byte = (byte << 1) | (bit as u8);
                }
                if chunk.len() < 8 {
                    byte <<= 8 - chunk.len();
                }
                out.push(byte);
            }
            Ok(Value::Bytes(out))
        })(),
        "chunks" => (|| {
            if pos_args.len() != 2 {
                return Err("chunks(xs, n) expects 2 arguments".to_string());
            }
            let n = checked_size(&pos_args[1], "chunks size")?;
            if n == 0 {
                return Err("chunks size must be > 0".to_string());
            }
            match &pos_args[0] {
                Value::List(xs) => Ok(Value::List(
                    xs.chunks(n).map(|c| Value::List(c.to_vec())).collect(),
                )),
                Value::Bytes(bs) => Ok(Value::List(
                    bs.chunks(n)
                        .map(|c| Value::List(c.iter().map(|b| Value::Byte(*b)).collect()))
                        .collect(),
                )),
                _ => Err("chunks expects list or bytes".to_string()),
            }
        })(),
        "pad_pkcs7" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("pad_pkcs7(bs, blk) expects 2 arguments, got {}", pos_args.len()));
            }
            let mut bs = pos_args[0].as_bytes()?;
            let blk = checked_size(&pos_args[1], "pad_pkcs7 block size")?;
            if blk == 0 || blk > 255 {
                return Err("pad_pkcs7 block size must be 1..=255".to_string());
            }
            let pad = blk - (bs.len() % blk);
            bs.extend(std::iter::repeat_n(pad as u8, pad));
            Ok(Value::Bytes(bs))
        })(),
        "unpad_pkcs7" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("unpad_pkcs7 expects 1 argument, got {}", pos_args.len()));
            }
            let bs = pos_args[0].as_bytes()?;
            let Some(&last_byte) = bs.last() else {
                return Err("unpad_pkcs7: empty input".to_string());
            };
            let pad = last_byte as usize;
            if pad == 0 || pad > bs.len() {
                return Err("unpad_pkcs7: invalid padding length".to_string());
            }
            if !bs[bs.len() - pad..].iter().all(|b| *b as usize == pad) {
                return Err("unpad_pkcs7: invalid padding bytes".to_string());
            }
            Ok(Value::Bytes(bs[..bs.len() - pad].to_vec()))
        })(),
        "pad_10star" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("pad_10star(bs, blk) expects 2 arguments, got {}", pos_args.len()));
            }
            let mut bs = pos_args[0].as_bytes()?;
            let blk = checked_pad_block_size(&pos_args[1])?;
            let with_marker = bs
                .len()
                .checked_add(1)
                .ok_or("pad_10star: input too large")?;
            let rem = with_marker % blk;
            let zeros = if rem == 0 { 0 } else { blk - rem };
            let _ = with_marker
                .checked_add(zeros)
                .ok_or("pad_10star: padded output too large")?;
            bs.reserve(1 + zeros);
            bs.push(0x80);
            bs.extend(std::iter::repeat_n(0x00, zeros));
            Ok(Value::Bytes(bs))
        })(),
        "transcript_encode" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("transcript_encode expects 1 argument, got {}", pos_args.len()));
            }
            let items = match &pos_args[0] {
                Value::List(xs) | Value::Tuple(xs) => xs,
                _ => return Err("transcript_encode expects a list/tuple of items".to_string()),
            };
            let mut out = Vec::new();
            out.extend_from_slice(&(items.len() as u64).to_be_bytes());
            for item in items {
                let encoded = value_to_bytes_compact_tagged(item)?;
                out.extend_from_slice(&(encoded.len() as u64).to_be_bytes());
                out.extend_from_slice(&encoded);
            }
            Ok(Value::Bytes(out))
        })(),
        "xor_bytes" => (|| {
            if pos_args.len() != 2 {
                return Err("xor_bytes(a, b) expects 2 arguments".to_string());
            }
            let a = pos_args[0].as_bytes()?;
            let b = pos_args[1].as_bytes()?;
            Ok(Value::Bytes(xor_bytes_slice(&a, &b)?))
        })(),
        "io.read_json" => (|| {
            let path = pos_args.first().ok_or("io.read_json expects path")?.as_str()?;
            let resolved = resolve_and_check_io_path("io.read_json", path, &session.opts)?;
            let text =
                fs::read_to_string(&resolved).map_err(|e| format!("io.read_json({path}): {e}"))?;
            let j: serde_json::Value =
                serde_json::from_str(&text).map_err(|e| format!("io.read_json parse error: {e}"))?;
            Ok(json_to_value(j))
        })(),
        "io.read_csv" => (|| {
            let path = pos_args.first().ok_or("io.read_csv expects path")?.as_str()?;
            let resolved = resolve_and_check_io_path("io.read_csv", path, &session.opts)?;
            let text =
                fs::read_to_string(&resolved).map_err(|e| format!("io.read_csv({path}): {e}"))?;
            let rows = text
                .lines()
                .filter(|l| !l.trim().is_empty())
                .map(|line| {
                    Value::List(
                        line.split(',')
                            .map(|cell| Value::Str(cell.trim().to_string()))
                            .collect(),
                    )
                })
                .collect();
            Ok(Value::List(rows))
        })(),
        "io.read_hex_lines" => (|| {
            let path = pos_args.first().ok_or("io.read_hex_lines expects path")?.as_str()?;
            let resolved = resolve_and_check_io_path("io.read_hex_lines", path, &session.opts)?;
            let text = fs::read_to_string(&resolved)
                .map_err(|e| format!("io.read_hex_lines({path}): {e}"))?;
            let mut rows = Vec::new();
            for line in text.lines() {
                let t = line.trim();
                if t.is_empty() || t.starts_with('#') {
                    continue;
                }
                rows.push(Value::Bytes(hex_decode(t)?));
            }
            Ok(Value::List(rows))
        })(),
        _ => return None,
    };
    Some(res)
}
