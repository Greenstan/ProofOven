use super::session::EvalSession;
use crate::stdlib::{self, bigint_to_value, dist, value_to_bigint};
use crate::value::{EvalOptions, MAX_BITS_WIDTH, MAX_RANGE_MATERIALIZE, Value};
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use std::path::{Component, Path, PathBuf};

/// Maximum bit width accepted by the `bits(x, n)` constructor (matches CHK-07 contract).
const MAX_BITS_CTOR_WIDTH: i128 = 65_536;

/// Maximum width accepted by `__bit_slice` for non-byte-aligned output.
const MAX_BIT_SLICE_WIDTH: usize = MAX_BITS_WIDTH;

/// Returns `true` when `name` has an AST/VM-shared override implemented in this module.
#[allow(dead_code)]
pub(crate) fn is_builtin_override_name(name: &str) -> bool {
    matches!(
        name,
        "declassify"
            | "bits"
            | "int"
            | "bytes"
            | "str"
            | "len"
            | "reversed"
            | "list"
            | "keys"
            | "values"
            | "rotl"
            | "rotr"
            | "__bit_slice"
            | "io.read_json"
            | "io.read_csv"
            | "io.read_hex_lines"
    )
}

/// Checked sequence indexing shared by AST eval and VM (rejects `i128` overflow).
pub(crate) fn checked_seq_index(len: usize, idx: i128) -> Result<usize, String> {
    let rel = if idx < 0 {
        (len as i128).checked_add(idx)
    } else {
        Some(idx)
    };
    match rel {
        Some(n) if n >= 0 => {
            usize::try_from(n).map_err(|_| format!("index {idx} out of bounds (len {len})"))
        }
        _ => Err(format!("index {idx} out of bounds (len {len})")),
    }
}

/// Checked cardinality for `Value::Range`, `Value::Bits`, `Value::Struct`, and standard values.
pub(crate) fn value_len_extended(v: &Value) -> Result<usize, String> {
    match v {
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => {
            let count = Value::range_len(*start, *end, *inclusive, *step);
            usize::try_from(count)
                .map_err(|_| format!("range length {count} exceeds platform usize::MAX"))
        }
        Value::Bits { width, .. } => Ok(*width),
        Value::Struct { name, .. } => Err(format!("len() unsupported for Struct '{name}'")),
        other => stdlib::math::value_len(other),
    }
}

/// Sample uniformly from a first-class `Value::Range` (including `uniform(a..b)`),
/// or fall back to `dist::sample_from_value`.
pub(crate) fn sample_range_or_value(spec: &Value, session: &mut EvalSession) -> Result<Value, String> {
    if let Value::Map(m) = spec {
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Dist")
            && matches!(m.get("kind"), Some(Value::Str(k)) if k == "uniform")
        {
            if let Some(inner) = m.get("spec") {
                return sample_range_or_value(inner, session);
            }
        }
    }
    if let Value::Range {
        start,
        end,
        inclusive,
        step,
    } = spec
    {
        if *step == 0 {
            return Err("range step cannot be 0".to_string());
        }
        let count = Value::range_len(*start, *end, *inclusive, *step);
        if count == 0 {
            return Err(format!("cannot sample from empty range {spec}"));
        }
        let idx = dist::sample_bigint_below(&BigInt::from(count), session)
            .to_u128()
            .unwrap_or(0);
        if *step > 0 {
            let mag = *step as u128;
            let offset = idx
                .checked_mul(mag)
                .ok_or_else(|| format!("range sample offset overflow in {spec}"))?;
            return Ok(Value::Int((*start as u128).wrapping_add(offset) as i128));
        }
        let mag = step.unsigned_abs();
        let top = if *inclusive {
            *end
        } else {
            end.checked_sub(1)
                .ok_or_else(|| format!("range sample underflow in {spec}"))?
        };
        let offset = idx
            .checked_mul(mag)
            .ok_or_else(|| format!("range sample offset overflow in {spec}"))?;
        return Ok(Value::Int((top as u128).wrapping_sub(offset) as i128));
    }
    dist::sample_from_value(spec, session)
}

/// Try executing an override builtin. Returns `None` when the call should delegate
/// directly to `stdlib::call_builtin` / `dispatch_stdlib_builtin`.
pub(crate) fn try_call_builtin_override(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    match name {
        "declassify" => Some(call_declassify(pos_args, named_args)),
        "bits" => Some(call_bits(pos_args)),
        "int" => match pos_args.first() {
            Some(Value::Bits { bytes, .. }) if pos_args.len() == 1 => {
                Some(Ok(bigint_to_value(Value::bits_to_bigint(bytes))))
            }
            Some(Value::Range { .. }) | Some(Value::Struct { .. }) => {
                let tn = pos_args[0].type_name();
                Some(Err(format!("cannot convert {tn} to Int")))
            }
            _ => None,
        },
        "bytes" => match pos_args.first() {
            Some(Value::Bits { bytes, .. }) if pos_args.len() == 1 => {
                Some(Ok(Value::Bytes(bytes.clone())))
            }
            Some(Value::Range { .. }) | Some(Value::Struct { .. }) => {
                let tn = pos_args[0].type_name();
                Some(Err(format!("cannot convert {tn} to Bytes")))
            }
            _ => None,
        },
        "str" => match pos_args.first() {
            Some(v @ (Value::Range { .. } | Value::Struct { .. } | Value::Bits { .. }))
                if pos_args.len() == 1 =>
            {
                Some(Ok(Value::Str(v.to_display_string())))
            }
            _ => None,
        },
        "len" => match pos_args.first() {
            Some(v @ (Value::Range { .. } | Value::Bits { .. } | Value::Struct { .. }))
                if pos_args.len() == 1 =>
            {
                Some(value_len_extended(v).map(|n| Value::Int(n as i128)))
            }
            _ => None,
        },
        "reversed" => match pos_args.first() {
            Some(Value::Range {
                start,
                end,
                inclusive,
                step,
            }) if pos_args.len() == 1 => {
                let neg_step = step
                    .checked_neg()
                    .ok_or_else(|| format!("cannot negate range step {step}"));
                Some(neg_step.and_then(|s| Value::new_range(*start, *end, *inclusive, s)))
            }
            _ => None,
        },
        "list" => match pos_args.first() {
            Some(v @ Value::Range { .. }) if pos_args.len() == 1 => {
                Some(v.range_to_vec().map(Value::List))
            }
            _ => None,
        },
        "keys" | "values" => match pos_args.first() {
            Some(Value::Struct { name: sname, .. }) => {
                Some(Err(format!("{name}() unsupported for Struct '{sname}'")))
            }
            Some(Value::Range { .. }) => Some(Err(format!("{name}() unsupported for Range"))),
            _ => None,
        },
        "rotl" | "rotr" => match pos_args.first() {
            Some(Value::Bits { width, bytes }) if pos_args.len() == 2 => {
                let is_left = name == "rotl";
                Some(call_rot_bits(*width, bytes, &pos_args[1], is_left))
            }
            _ => None,
        },
        "__bit_slice" => match pos_args.first() {
            Some(Value::Bits { width, bytes }) => Some(call_bit_slice_bits(*width, bytes, pos_args)),
            _ => None,
        },
        "io.read_json" | "io.read_csv" | "io.read_hex_lines" => {
            Some(call_io_with_manifest_sandbox(name, pos_args, named_args, session))
        }
        _ => None,
    }
}

fn call_declassify(
    pos_args: &[Value],
    named_args: &[(String, Value)],
) -> Result<Value, String> {
    if !named_args.is_empty() {
        return Err("declassify(x) does not accept named arguments".to_string());
    }
    if pos_args.len() != 1 {
        return Err(format!(
            "declassify(x) expects 1 argument, got {}",
            pos_args.len()
        ));
    }
    Ok(pos_args[0].clone())
}

fn call_bits(pos_args: &[Value]) -> Result<Value, String> {
    if pos_args.len() != 2 {
        return Err(format!(
            "bits(x, n) expects 2 arguments, got {}",
            pos_args.len()
        ));
    }
    let n_i = pos_args[1].as_i128()?;
    if n_i <= 0 || n_i > MAX_BITS_CTOR_WIDTH {
        return Err(format!(
            "bits(x, n) width must be in 1..={MAX_BITS_CTOR_WIDTH}, got {n_i}"
        ));
    }
    let n = n_i as usize;
    let b = match &pos_args[0] {
        Value::Bits { bytes, .. } => Value::bits_to_bigint(bytes),
        other => value_to_bigint(other)?,
    };
    if b.is_negative() {
        return Err("bits(x, n) expects a non-negative integer".to_string());
    }
    if b.bits() > n as u64 {
        return Err(format!(
            "bits(x, n): {b} does not fit in {n} bits (no silent truncation; reduce x modulo 2^{n} first if truncation is intended)"
        ));
    }
    Value::new_bits_from_bigint(n, &b)
}

fn call_rot_bits(width: usize, bytes: &[u8], shift_val: &Value, left: bool) -> Result<Value, String> {
    if width == 0 {
        return Ok(Value::Bits {
            width: 0,
            bytes: Vec::new(),
        });
    }
    let op = if left { "rotl" } else { "rotr" };
    let cb = value_to_bigint(shift_val)?;
    if cb.is_negative() {
        return Err(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count must be non-negative, got {cb}"
        ));
    }
    if cb > BigInt::from(width) {
        return Err(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count {cb} must be in 0..={width} (width-bounded)"
        ));
    }
    let s = cb.to_usize().unwrap_or(width) % width;
    if s == 0 {
        return Value::new_bits(width, bytes.to_vec());
    }
    let v = Value::bits_to_bigint(bytes);
    let mask = (BigInt::from(1u8) << width) - BigInt::from(1u8);
    let rotated = if left {
        ((&v << s) | (&v >> (width - s))) & mask
    } else {
        ((&v >> s) | (&v << (width - s))) & mask
    };
    Value::new_bits_from_bigint(width, &rotated)
}

fn call_bit_slice_bits(total_bits: usize, bytes: &[u8], pos_args: &[Value]) -> Result<Value, String> {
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
    let start_u = usize::try_from(start).map_err(|_| "bit slice start out of range".to_string())?;
    let width_u = usize::try_from(width).map_err(|_| "bit slice width out of range".to_string())?;
    let end = start_u
        .checked_add(width_u)
        .ok_or_else(|| "bit slice range overflow".to_string())?;
    if end > total_bits {
        return Err(format!(
            "bit slice [{start} : {width}] out of bounds for {total_bits}-bit value"
        ));
    }
    if width_u == 0 {
        return Ok(Value::Bits {
            width: 0,
            bytes: Vec::new(),
        });
    }
    if width_u > MAX_BIT_SLICE_WIDTH {
        return Err(format!(
            "bit slice width {width_u} exceeds maximum ({MAX_BIT_SLICE_WIDTH})"
        ));
    }
    let val = Value::bits_to_bigint(bytes);
    let shift = total_bits - end;
    let mask = (BigInt::from(1u8) << width_u) - BigInt::from(1u8);
    let seg = (val >> shift) & mask;
    Value::new_bits_from_bigint(width_u, &seg)
}

fn lexical_normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp);
                }
            }
            other => out.push(other),
        }
    }
    out
}

fn resolve_for_sandbox(path: &Path) -> PathBuf {
    if let Ok(c) = std::fs::canonicalize(path) {
        return c;
    }
    let mut cur = path;
    let mut suffix = Vec::new();
    while !cur.exists() {
        if let Some(name) = cur.file_name() {
            suffix.push(name.to_os_string());
        }
        match cur.parent() {
            Some(p) if p != cur => cur = p,
            _ => break,
        }
    }
    let mut base = std::fs::canonicalize(cur).unwrap_or_else(|_| lexical_normalize(cur));
    for name in suffix.into_iter().rev() {
        base.push(name);
    }
    lexical_normalize(&base)
}

fn discover_manifest_dir(opts: &EvalOptions) -> Option<PathBuf> {
    if let Some(ref md) = opts.manifest_dir {
        return Some(PathBuf::from(md));
    }
    let base = opts.base_dir.as_deref()?;
    let mut cur = PathBuf::from(base);
    if !cur.is_absolute() {
        if let Ok(cwd) = std::env::current_dir() {
            cur = cwd.join(cur);
        }
    }
    loop {
        if cur.join("ProofOven.kitchen").is_file() {
            return Some(cur);
        }
        if !cur.pop() {
            return None;
        }
    }
}

fn call_io_with_manifest_sandbox(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Result<Value, String> {
    if !session.opts.allow_io {
        return Err(format!("{name} denied: allow_io is false"));
    }
    let Some(raw_path) = pos_args.first().and_then(|v| v.as_str().ok()) else {
        return stdlib::text_bytes::call(name, pos_args, named_args, session)
            .unwrap_or_else(|| Err(format!("{name} expects path string")));
    };
    let manifest_dir = discover_manifest_dir(&session.opts);
    if session.opts.allow_io_dirs.is_empty() || manifest_dir.is_none() {
        return stdlib::text_bytes::call(name, pos_args, named_args, session)
            .unwrap_or_else(|| Err(format!("{name} builtin missing")));
    }
    let mdir = manifest_dir.unwrap_or_default();
    let base_dir = session
        .opts
        .base_dir
        .as_deref()
        .map(PathBuf::from);
    let mut resolved_dirs = Vec::new();
    for dir_str in &session.opts.allow_io_dirs {
        let d = Path::new(dir_str);
        if d.is_absolute() {
            resolved_dirs.push(resolve_for_sandbox(d));
        } else {
            // Resolve relative allow_io_dirs against manifest_dir first; also accept
            // relative to base_dir when base_dir is inside manifest_dir.
            resolved_dirs.push(resolve_for_sandbox(&mdir.join(d)));
            if let Some(ref b) = base_dir {
                let candidate_dir = resolve_for_sandbox(&b.join(d));
                let mdir_res = resolve_for_sandbox(&mdir);
                if candidate_dir.starts_with(&mdir_res) && !resolved_dirs.contains(&candidate_dir) {
                    resolved_dirs.push(candidate_dir);
                }
            }
        }
    }
    let p = Path::new(raw_path);
    let base_candidate = if p.is_absolute() {
        p.to_path_buf()
    } else if let Some(ref b) = base_dir {
        b.join(p)
    } else {
        mdir.join(p)
    };
    let resolved_base = resolve_for_sandbox(&base_candidate);
    let resolved_target = if resolved_base.exists() || p.is_absolute() {
        resolved_base
    } else {
        let manifest_candidate = resolve_for_sandbox(&mdir.join(p));
        if manifest_candidate.exists() {
            manifest_candidate
        } else {
            resolved_base
        }
    };
    let allowed = resolved_dirs
        .iter()
        .any(|dir| resolved_target.starts_with(dir));
    if !allowed {
        return Err(format!(
            "sandbox error: path '{raw_path}' is outside allow_io_dirs"
        ));
    }
    let saved_dirs = std::mem::take(&mut session.opts.allow_io_dirs);
    session.opts.allow_io_dirs = resolved_dirs
        .into_iter()
        .map(|d| d.display().to_string())
        .collect();
    let mut forwarded = pos_args.to_vec();
    forwarded[0] = Value::Str(resolved_target.display().to_string());
    let res = stdlib::text_bytes::call(name, &forwarded, named_args, session)
        .unwrap_or_else(|| Err(format!("{name} builtin missing")));
    session.opts.allow_io_dirs = saved_dirs;
    res
}

/// Helper re-export so tests and callers can inspect the active materialization cap.
#[allow(dead_code)]
pub(crate) fn max_range_cap() -> usize {
    MAX_RANGE_MATERIALIZE
}
