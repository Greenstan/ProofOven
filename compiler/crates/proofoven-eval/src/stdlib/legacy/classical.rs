use crate::stdlib::math::{egcd_big, mod_norm};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::One;

// ============================================================================
// Classical Ciphers (`std.classical.*`)
// ============================================================================

fn shift_ascii_char(ch: char, shift: i128) -> char {
    if ch.is_ascii_uppercase() {
        let x = (ch as u8 - b'A') as i128;
        let y = (x + shift).rem_euclid(26) as u8;
        (b'A' + y) as char
    } else if ch.is_ascii_lowercase() {
        let x = (ch as u8 - b'a') as i128;
        let y = (x + shift).rem_euclid(26) as u8;
        (b'a' + y) as char
    } else {
        ch
    }
}

pub(super) fn caesar_transform(input: &Value, shift: i128) -> Result<Value, String> {
    match input {
        Value::Str(s) => Ok(Value::Str(
            s.chars().map(|c| shift_ascii_char(c, shift)).collect(),
        )),
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                let v = x.as_i128()?;
                out.push(Value::Int((v + shift).rem_euclid(26)));
            }
            Ok(Value::List(out))
        }
        other => Err(format!(
            "Caesar expects Str or List of Z_26 integers, got {}",
            other.type_name()
        )),
    }
}

fn parse_vigenere_key(key: &Value) -> Result<Vec<i128>, String> {
    match key {
        Value::Str(s) => {
            let ks: Vec<i128> = s
                .chars()
                .filter(|c| c.is_ascii_alphabetic())
                .map(|c| (c.to_ascii_uppercase() as u8 - b'A') as i128)
                .collect();
            if ks.is_empty() {
                return Err("Vigenere key must contain at least one ASCII letter".to_string());
            }
            Ok(ks)
        }
        Value::List(xs) => {
            if xs.is_empty() {
                return Err("Vigenere key list must be non-empty".to_string());
            }
            let mut ks = Vec::with_capacity(xs.len());
            for x in xs {
                ks.push(x.as_i128()?.rem_euclid(26));
            }
            Ok(ks)
        }
        other => Err(format!(
            "Vigenere key must be Str or List of Z_26 integers, got {}",
            other.type_name()
        )),
    }
}

pub(super) fn vigenere_transform(input: &Value, key: &Value, decrypt: bool) -> Result<Value, String> {
    let ks = parse_vigenere_key(key)?;
    let sign = if decrypt { -1i128 } else { 1i128 };
    match input {
        Value::Str(s) => {
            let mut out = String::with_capacity(s.len());
            let mut ki = 0usize;
            for ch in s.chars() {
                if ch.is_ascii_alphabetic() {
                    let shift = sign * ks[ki % ks.len()];
                    out.push(shift_ascii_char(ch, shift));
                    ki += 1;
                } else {
                    out.push(ch);
                }
            }
            Ok(Value::Str(out))
        }
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for (i, x) in xs.iter().enumerate() {
                let v = x.as_i128()?;
                let shift = sign * ks[i % ks.len()];
                out.push(Value::Int((v + shift).rem_euclid(26)));
            }
            Ok(Value::List(out))
        }
        other => Err(format!(
            "Vigenere expects Str or List of Z_26 integers, got {}",
            other.type_name()
        )),
    }
}

fn mod_inv_26(a: i128) -> Result<i128, String> {
    let a_mod = a.rem_euclid(26);
    let (g, x, _) = egcd_big(&BigInt::from(a_mod), &BigInt::from(26));
    if !g.is_one() {
        return Err(format!("gcd({a}, 26) = {g} != 1; not invertible mod 26"));
    }
    let inv = mod_norm(&x, &BigInt::from(26));
    inv.try_into()
        .map_err(|_| "internal error converting Z_26 inverse".to_string())
}

pub(super) fn affine_transform(input: &Value, a: i128, b: i128, decrypt: bool) -> Result<Value, String> {
    let a_inv = mod_inv_26(a)
        .map_err(|_| format!("Affine cipher requires gcd(a, 26) == 1 (got a = {a})"))?;
    let a_mod = a.rem_euclid(26);
    let b_mod = b.rem_euclid(26);
    let map_val = |x: i128| -> i128 {
        if decrypt {
            (a_inv * (x - b_mod)).rem_euclid(26)
        } else {
            (a_mod * x + b_mod).rem_euclid(26)
        }
    };
    match input {
        Value::Str(s) => {
            let mut out = String::with_capacity(s.len());
            for ch in s.chars() {
                if ch.is_ascii_uppercase() {
                    let y = map_val((ch as u8 - b'A') as i128) as u8;
                    out.push((b'A' + y) as char);
                } else if ch.is_ascii_lowercase() {
                    let y = map_val((ch as u8 - b'a') as i128) as u8;
                    out.push((b'a' + y) as char);
                } else {
                    out.push(ch);
                }
            }
            Ok(Value::Str(out))
        }
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(Value::Int(map_val(x.as_i128()?)));
            }
            Ok(Value::List(out))
        }
        other => Err(format!(
            "Affine expects Str or List of Z_26 integers, got {}",
            other.type_name()
        )),
    }
}

fn parse_perm26(perm: &Value) -> Result<[u8; 26], String> {
    let mut table = [0u8; 26];
    let mut seen = [false; 26];
    match perm {
        Value::Str(s) => {
            let chars: Vec<char> = s.chars().collect();
            if chars.len() != 26 {
                return Err(format!(
                    "Substitution permutation must have length 26, got {}",
                    chars.len()
                ));
            }
            for (i, ch) in chars.into_iter().enumerate() {
                if !ch.is_ascii_alphabetic() {
                    return Err(format!(
                        "Substitution permutation contains non-ASCII-letter '{ch}'"
                    ));
                }
                let idx = (ch.to_ascii_uppercase() as u8) - b'A';
                if seen[idx as usize] {
                    return Err(format!(
                        "Substitution permutation has duplicate letter '{}'",
                        (b'A' + idx) as char
                    ));
                }
                seen[idx as usize] = true;
                table[i] = idx;
            }
        }
        Value::List(xs) => {
            if xs.len() != 26 {
                return Err(format!(
                    "Substitution permutation list must have length 26, got {}",
                    xs.len()
                ));
            }
            for (i, x) in xs.iter().enumerate() {
                let v = x.as_i128()?;
                if !(0..26).contains(&v) {
                    return Err(format!(
                        "Substitution permutation entry {v} out of range 0..26"
                    ));
                }
                let idx = v as u8;
                if seen[idx as usize] {
                    return Err(format!("Substitution permutation has duplicate value {idx}"));
                }
                seen[idx as usize] = true;
                table[i] = idx;
            }
        }
        other => {
            return Err(format!(
                "Substitution permutation must be 26-char Str or 26-elem List, got {}",
                other.type_name()
            ));
        }
    }
    Ok(table)
}

pub(super) fn substitution_transform(input: &Value, perm: &Value, decrypt: bool) -> Result<Value, String> {
    let fwd = parse_perm26(perm)?;
    let map = if decrypt {
        let mut inv = [0u8; 26];
        for (i, &p) in fwd.iter().enumerate() {
            inv[p as usize] = i as u8;
        }
        inv
    } else {
        fwd
    };
    match input {
        Value::Str(s) => {
            let mut out = String::with_capacity(s.len());
            for ch in s.chars() {
                if ch.is_ascii_uppercase() {
                    out.push((b'A' + map[(ch as u8 - b'A') as usize]) as char);
                } else if ch.is_ascii_lowercase() {
                    out.push((b'a' + map[(ch as u8 - b'a') as usize]) as char);
                } else {
                    out.push(ch);
                }
            }
            Ok(Value::Str(out))
        }
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                let idx = x.as_i128()?.rem_euclid(26) as usize;
                out.push(Value::Int(map[idx] as i128));
            }
            Ok(Value::List(out))
        }
        other => Err(format!(
            "Substitution expects Str or List of Z_26 integers, got {}",
            other.type_name()
        )),
    }
}

fn parse_hill_2x2(key: &Value) -> Result<[i128; 4], String> {
    match key {
        Value::Matrix {
            rows: 2,
            cols: 2,
            data,
            ..
        } if data.len() == 4 => Ok([
            data[0].as_i128()?.rem_euclid(26),
            data[1].as_i128()?.rem_euclid(26),
            data[2].as_i128()?.rem_euclid(26),
            data[3].as_i128()?.rem_euclid(26),
        ]),
        Value::List(rows) if rows.len() == 2 => {
            let (Value::List(r0), Value::List(r1)) = (&rows[0], &rows[1]) else {
                return Err("Hill key must be a 2x2 matrix [[a, b], [c, d]]".to_string());
            };
            if r0.len() != 2 || r1.len() != 2 {
                return Err("Hill key must be a 2x2 matrix [[a, b], [c, d]]".to_string());
            }
            Ok([
                r0[0].as_i128()?.rem_euclid(26),
                r0[1].as_i128()?.rem_euclid(26),
                r1[0].as_i128()?.rem_euclid(26),
                r1[1].as_i128()?.rem_euclid(26),
            ])
        }
        Value::List(flat) if flat.len() == 4 => Ok([
            flat[0].as_i128()?.rem_euclid(26),
            flat[1].as_i128()?.rem_euclid(26),
            flat[2].as_i128()?.rem_euclid(26),
            flat[3].as_i128()?.rem_euclid(26),
        ]),
        _ => Err("Hill cipher expects a 2x2 key matrix [[a, b], [c, d]]".to_string()),
    }
}

pub(super) fn hill_transform(input: &Value, key: &Value, decrypt: bool) -> Result<Value, String> {
    let [a, b, c, d] = parse_hill_2x2(key)?;
    let det = (a * d - b * c).rem_euclid(26);
    let det_inv = mod_inv_26(det).map_err(|_| {
        format!("Hill key matrix is not invertible mod 26 (det = {det}, gcd(det, 26) != 1)")
    })?;
    let m = if decrypt {
        [
            (det_inv * d).rem_euclid(26),
            (det_inv * (-b)).rem_euclid(26),
            (det_inv * (-c)).rem_euclid(26),
            (det_inv * a).rem_euclid(26),
        ]
    } else {
        [a, b, c, d]
    };

    match input {
        Value::Str(s) => {
            let mut nums: Vec<i128> = s
                .chars()
                .filter(|ch| ch.is_ascii_alphabetic())
                .map(|ch| (ch.to_ascii_uppercase() as u8 - b'A') as i128)
                .collect();
            if nums.len() % 2 != 0 {
                if decrypt {
                    return Err(
                        "Hill.decrypt requires an even number of alphabetic characters".to_string(),
                    );
                }
                // Pad odd-length plaintext with 'X' (23)
                nums.push(23);
            }
            let mut out = String::with_capacity(nums.len());
            for pair in nums.chunks_exact(2) {
                let y0 = (m[0] * pair[0] + m[1] * pair[1]).rem_euclid(26) as u8;
                let y1 = (m[2] * pair[0] + m[3] * pair[1]).rem_euclid(26) as u8;
                out.push((b'A' + y0) as char);
                out.push((b'A' + y1) as char);
            }
            Ok(Value::Str(out))
        }
        Value::List(xs) => {
            let mut nums = Vec::with_capacity(xs.len() + 1);
            for x in xs {
                nums.push(x.as_i128()?.rem_euclid(26));
            }
            if nums.len() % 2 != 0 {
                if decrypt {
                    return Err("Hill.decrypt requires an even-length list".to_string());
                }
                nums.push(23);
            }
            let mut out = Vec::with_capacity(nums.len());
            for pair in nums.chunks_exact(2) {
                let y0 = (m[0] * pair[0] + m[1] * pair[1]).rem_euclid(26);
                let y1 = (m[2] * pair[0] + m[3] * pair[1]).rem_euclid(26);
                out.push(Value::Int(y0));
                out.push(Value::Int(y1));
            }
            Ok(Value::List(out))
        }
        other => Err(format!(
            "Hill expects Str or List of Z_26 integers, got {}",
            other.type_name()
        )),
    }
}

pub(super) fn otp_xor(data: &[u8], key: &[u8]) -> Result<Vec<u8>, String> {
    if key.len() < data.len() {
        return Err(format!(
            "OTP requires key length >= data length (key={} bytes, data={} bytes)",
            key.len(),
            data.len()
        ));
    }
    Ok(data
        .iter()
        .zip(key.iter())
        .map(|(&d, &k)| d ^ k)
        .collect())
}

fn rail_fence_indices(len: usize, rails: usize) -> Vec<usize> {
    if rails <= 1 || len == 0 {
        return vec![0; len];
    }
    let mut pattern = Vec::with_capacity(len);
    let mut rail: usize = 0;
    let mut down = true;
    for _ in 0..len {
        pattern.push(rail);
        if rail == 0 {
            down = true;
        } else if rail == rails - 1 {
            down = false;
        }
        if down {
            rail += 1;
        } else {
            rail -= 1;
        }
    }
    pattern
}

pub(super) fn rail_fence_transform(input: &Value, rails: usize, decrypt: bool) -> Result<Value, String> {
    if rails == 0 {
        return Err("RailFence requires rails >= 1".to_string());
    }
    match input {
        Value::Str(s) => {
            let chars: Vec<char> = s.chars().collect();
            let n = chars.len();
            if rails == 1 || n <= 1 {
                return Ok(Value::Str(s.clone()));
            }
            let pat = rail_fence_indices(n, rails);
            if !decrypt {
                let mut rows: Vec<Vec<char>> = vec![Vec::new(); rails];
                for (&ch, &r) in chars.iter().zip(pat.iter()) {
                    rows[r].push(ch);
                }
                let out: String = rows.into_iter().flatten().collect();
                Ok(Value::Str(out))
            } else {
                let mut counts = vec![0usize; rails];
                for &r in &pat {
                    counts[r] += 1;
                }
                let mut rows: Vec<&[char]> = Vec::with_capacity(rails);
                let mut off = 0usize;
                for &c in &counts {
                    rows.push(&chars[off..off + c]);
                    off += c;
                }
                let mut cursors = vec![0usize; rails];
                let mut out = String::with_capacity(s.len());
                for &r in &pat {
                    out.push(rows[r][cursors[r]]);
                    cursors[r] += 1;
                }
                Ok(Value::Str(out))
            }
        }
        Value::Bytes(bs) => {
            let n = bs.len();
            if rails == 1 || n <= 1 {
                return Ok(Value::Bytes(bs.clone()));
            }
            let pat = rail_fence_indices(n, rails);
            if !decrypt {
                let mut rows: Vec<Vec<u8>> = vec![Vec::new(); rails];
                for (&b, &r) in bs.iter().zip(pat.iter()) {
                    rows[r].push(b);
                }
                let out: Vec<u8> = rows.into_iter().flatten().collect();
                Ok(Value::Bytes(out))
            } else {
                let mut counts = vec![0usize; rails];
                for &r in &pat {
                    counts[r] += 1;
                }
                let mut rows: Vec<&[u8]> = Vec::with_capacity(rails);
                let mut off = 0usize;
                for &c in &counts {
                    rows.push(&bs[off..off + c]);
                    off += c;
                }
                let mut cursors = vec![0usize; rails];
                let mut out = Vec::with_capacity(n);
                for &r in &pat {
                    out.push(rows[r][cursors[r]]);
                    cursors[r] += 1;
                }
                Ok(Value::Bytes(out))
            }
        }
        other => Err(format!(
            "RailFence expects Str or Bytes, got {}",
            other.type_name()
        )),
    }
}
