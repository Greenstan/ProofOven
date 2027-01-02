use num_traits::ToPrimitive;
use proofoven_eval::Value;

// ---------------------------------------------------------------------------
// 5a. Value Conversion Helpers
// ---------------------------------------------------------------------------

pub(super) fn value_to_z26_vec(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                let n = match x {
                    Value::Int(i) => *i,
                    Value::Byte(b) => *b as i128,
                    Value::ModInt { val, .. } => val.to_i128()?,
                    _ => return None,
                };
                if !(0..26).contains(&n) {
                    return None;
                }
                out.push(n as u8);
            }
            Some(out)
        }
        _ => None,
    }
}

pub(super) fn value_to_ascii_z26_vec(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::Str(s) => {
            if s.is_empty() || !s.bytes().all(|b| b.is_ascii_alphabetic()) {
                return None;
            }
            Some(
                s.bytes()
                    .map(|b| b.to_ascii_uppercase() - b'A')
                    .collect(),
            )
        }
        Value::Bytes(bs) => {
            if bs.is_empty() || !bs.iter().all(|b| b.is_ascii_alphabetic()) {
                return None;
            }
            Some(
                bs.iter()
                    .map(|b| b.to_ascii_uppercase() - b'A')
                    .collect(),
            )
        }
        _ => None,
    }
}

pub(super) fn z26_list_val(xs: &[u8]) -> Value {
    Value::List(xs.iter().map(|&b| Value::Int(b as i128)).collect())
}

pub(super) fn z26_to_upper_string(xs: &[u8]) -> String {
    xs.iter().map(|&b| (b'A' + (b % 26)) as char).collect()
}

pub(super) fn uniform_z26_shift(pt: &[u8], ct: &[u8]) -> Option<u8> {
    if pt.is_empty() || pt.len() != ct.len() {
        return None;
    }
    let s = (ct[0] + 26 - (pt[0] % 26)) % 26;
    if pt
        .iter()
        .zip(ct.iter())
        .all(|(&p, &c)| (p + s) % 26 == c)
    {
        Some(s)
    } else {
        None
    }
}

pub(super) fn value_to_byte_vec(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::Bytes(bs) | Value::Bits { bytes: bs, .. } => Some(bs.clone()),
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                match x {
                    Value::Byte(b) => out.push(*b),
                    Value::Int(n) if (0..=255).contains(n) => out.push(*n as u8),
                    _ => return None,
                }
            }
            Some(out)
        }
        _ => None,
    }
}

pub(super) fn value_to_u64(v: &Value) -> Option<u64> {
    match v {
        Value::Int(n) if *n >= 0 && *n <= u64::MAX as i128 => Some(*n as u64),
        Value::Byte(b) => Some(*b as u64),
        Value::GfElem { val, .. } => Some(*val),
        Value::BigInt(b) => b.to_u64(),
        Value::Bytes(bs) | Value::Bits { bytes: bs, .. } if !bs.is_empty() && bs.len() <= 8 => {
            let mut buf = [0u8; 8];
            let offset = 8 - bs.len();
            buf[offset..].copy_from_slice(bs);
            Some(u64::from_be_bytes(buf))
        }
        _ => None,
    }
}

