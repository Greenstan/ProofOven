use crate::eval::EvalSession;
use crate::stdlib::math::{egcd_big, mod_inv_big, mod_norm, mod_pow_big};
use crate::stdlib::{
    bigint_to_value, make_builtin_fn, make_namespace, value_to_bigint, value_to_bytes_compact,
};
use crate::value::Value;
use aes::cipher::{generic_array::GenericArray, BlockDecrypt, BlockEncrypt, KeyInit};
use aes::Aes128;
use num_bigint::BigInt;
use num_traits::{One, Zero};

// ============================================================================
// Namespaces: `std.classical` & `std.legacy`
// ============================================================================

pub fn classical_namespace() -> Value {
    make_namespace(
        "std.classical",
        vec![
            (
                "Caesar",
                make_namespace(
                    "std.classical.Caesar",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Caesar.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Caesar.decrypt")),
                    ],
                ),
            ),
            (
                "Vigenere",
                make_namespace(
                    "std.classical.Vigenere",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Vigenere.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Vigenere.decrypt")),
                    ],
                ),
            ),
            (
                "Affine",
                make_namespace(
                    "std.classical.Affine",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Affine.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Affine.decrypt")),
                    ],
                ),
            ),
            (
                "Substitution",
                make_namespace(
                    "std.classical.Substitution",
                    vec![
                        (
                            "encrypt",
                            make_builtin_fn("std.classical.Substitution.encrypt"),
                        ),
                        (
                            "decrypt",
                            make_builtin_fn("std.classical.Substitution.decrypt"),
                        ),
                    ],
                ),
            ),
            (
                "Hill",
                make_namespace(
                    "std.classical.Hill",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.Hill.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.Hill.decrypt")),
                    ],
                ),
            ),
            (
                "OTP",
                make_namespace(
                    "std.classical.OTP",
                    vec![
                        ("encrypt", make_builtin_fn("std.classical.OTP.encrypt")),
                        ("decrypt", make_builtin_fn("std.classical.OTP.decrypt")),
                    ],
                ),
            ),
            (
                "RailFence",
                make_namespace(
                    "std.classical.RailFence",
                    vec![
                        (
                            "encrypt",
                            make_builtin_fn("std.classical.RailFence.encrypt"),
                        ),
                        (
                            "decrypt",
                            make_builtin_fn("std.classical.RailFence.decrypt"),
                        ),
                    ],
                ),
            ),
        ],
    )
}

pub fn legacy_namespace() -> Value {
    make_namespace(
        "std.legacy",
        vec![
            (
                "DES",
                make_namespace(
                    "std.legacy.DES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.DES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.DES.decrypt")),
                    ],
                ),
            ),
            (
                "TripleDES",
                make_namespace(
                    "std.legacy.TripleDES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.TripleDES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.TripleDES.decrypt")),
                    ],
                ),
            ),
            (
                "DoubleDES",
                make_namespace(
                    "std.legacy.DoubleDES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.DoubleDES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.DoubleDES.decrypt")),
                    ],
                ),
            ),
            (
                "RC4",
                make_namespace(
                    "std.legacy.RC4",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.RC4.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.RC4.decrypt")),
                    ],
                ),
            ),
            ("MD5", make_builtin_fn("std.legacy.MD5")),
            ("SHA1", make_builtin_fn("std.legacy.SHA1")),
            ("CRC32", make_builtin_fn("std.legacy.CRC32")),
            (
                "AES_ECB",
                make_namespace(
                    "std.legacy.AES_ECB",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.AES_ECB.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.AES_ECB.decrypt")),
                    ],
                ),
            ),
            (
                "AES_CBC_NoMAC",
                make_namespace(
                    "std.legacy.AES_CBC_NoMAC",
                    vec![
                        (
                            "encrypt",
                            make_builtin_fn("std.legacy.AES_CBC_NoMAC.encrypt"),
                        ),
                        (
                            "decrypt",
                            make_builtin_fn("std.legacy.AES_CBC_NoMAC.decrypt"),
                        ),
                    ],
                ),
            ),
            (
                "TextbookRSA",
                make_namespace(
                    "std.legacy.TextbookRSA",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.TextbookRSA.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.TextbookRSA.decrypt")),
                    ],
                ),
            ),
            (
                "CBC_MAC",
                make_namespace(
                    "std.legacy.CBC_MAC",
                    vec![("mac", make_builtin_fn("std.legacy.CBC_MAC.mac"))],
                ),
            ),
        ],
    )
}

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

fn caesar_transform(input: &Value, shift: i128) -> Result<Value, String> {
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

fn vigenere_transform(input: &Value, key: &Value, decrypt: bool) -> Result<Value, String> {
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

fn affine_transform(input: &Value, a: i128, b: i128, decrypt: bool) -> Result<Value, String> {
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

fn substitution_transform(input: &Value, perm: &Value, decrypt: bool) -> Result<Value, String> {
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

fn hill_transform(input: &Value, key: &Value, decrypt: bool) -> Result<Value, String> {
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

fn otp_xor(data: &[u8], key: &[u8]) -> Result<Vec<u8>, String> {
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

// ============================================================================
// Genuine FIPS 46-3 DES & NIST SP 800-67 Triple-DES (EDE)
// ============================================================================

const DES_IP: [u8; 64] = [
    58, 50, 42, 34, 26, 18, 10, 2, 60, 52, 44, 36, 28, 20, 12, 4, 62, 54, 46, 38, 30, 22, 14, 6,
    64, 56, 48, 40, 32, 24, 16, 8, 57, 49, 41, 33, 25, 17, 9, 1, 59, 51, 43, 35, 27, 19, 11, 3,
    61, 53, 45, 37, 29, 21, 13, 5, 63, 55, 47, 39, 31, 23, 15, 7,
];

const DES_FP: [u8; 64] = [
    40, 8, 48, 16, 56, 24, 64, 32, 39, 7, 47, 15, 55, 23, 63, 31, 38, 6, 46, 14, 54, 22, 62, 30,
    37, 5, 45, 13, 53, 21, 61, 29, 36, 4, 44, 12, 52, 20, 60, 28, 35, 3, 43, 11, 51, 19, 59, 27,
    34, 2, 42, 10, 50, 18, 58, 26, 33, 1, 41, 9, 49, 17, 57, 25,
];

const DES_E: [u8; 48] = [
    32, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 12, 13, 12, 13, 14, 15, 16, 17, 16, 17, 18,
    19, 20, 21, 20, 21, 22, 23, 24, 25, 24, 25, 26, 27, 28, 29, 28, 29, 30, 31, 32, 1,
];

const DES_P: [u8; 32] = [
    16, 7, 20, 21, 29, 12, 28, 17, 1, 15, 23, 26, 5, 18, 31, 10, 2, 8, 24, 14, 32, 27, 3, 9, 19,
    13, 30, 6, 22, 11, 4, 25,
];

const DES_PC1: [u8; 56] = [
    57, 49, 41, 33, 25, 17, 9, 1, 58, 50, 42, 34, 26, 18, 10, 2, 59, 51, 43, 35, 27, 19, 11, 3,
    60, 52, 44, 36, 63, 55, 47, 39, 31, 23, 15, 7, 62, 54, 46, 38, 30, 22, 14, 6, 61, 53, 45, 37,
    29, 21, 13, 5, 28, 20, 12, 4,
];

const DES_PC2: [u8; 48] = [
    14, 17, 11, 24, 1, 5, 3, 28, 15, 6, 21, 10, 23, 19, 12, 4, 26, 8, 16, 7, 27, 20, 13, 2, 41,
    52, 31, 37, 47, 55, 30, 40, 51, 45, 33, 48, 44, 49, 39, 56, 34, 53, 46, 42, 50, 36, 29, 32,
];

const DES_SHIFTS: [u32; 16] = [1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1];

const DES_SBOX: [[u8; 64]; 8] = [
    // S1
    [
        14, 4, 13, 1, 2, 15, 11, 8, 3, 10, 6, 12, 5, 9, 0, 7, 0, 15, 7, 4, 14, 2, 13, 1, 10, 6,
        12, 11, 9, 5, 3, 8, 4, 1, 14, 8, 13, 6, 2, 11, 15, 12, 9, 7, 3, 10, 5, 0, 15, 12, 8, 2, 4,
        9, 1, 7, 5, 11, 3, 14, 10, 0, 6, 13,
    ],
    // S2
    [
        15, 1, 8, 14, 6, 11, 3, 4, 9, 7, 2, 13, 12, 0, 5, 10, 3, 13, 4, 7, 15, 2, 8, 14, 12, 0, 1,
        10, 6, 9, 11, 5, 0, 14, 7, 11, 10, 4, 13, 1, 5, 8, 12, 6, 9, 3, 2, 15, 13, 8, 10, 1, 3,
        15, 4, 2, 11, 6, 7, 12, 0, 5, 14, 9,
    ],
    // S3
    [
        10, 0, 9, 14, 6, 3, 15, 5, 1, 13, 12, 7, 11, 4, 2, 8, 13, 7, 0, 9, 3, 4, 6, 10, 2, 8, 5,
        14, 12, 11, 15, 1, 13, 6, 4, 9, 8, 15, 3, 0, 11, 1, 2, 12, 5, 10, 14, 7, 1, 10, 13, 0, 6,
        9, 8, 7, 4, 15, 14, 3, 11, 5, 2, 12,
    ],
    // S4
    [
        7, 13, 14, 3, 0, 6, 9, 10, 1, 2, 8, 5, 11, 12, 4, 15, 13, 8, 11, 5, 6, 15, 0, 3, 4, 7, 2,
        12, 1, 10, 14, 9, 10, 6, 9, 0, 12, 11, 7, 13, 15, 1, 3, 14, 5, 2, 8, 4, 3, 15, 0, 6, 10,
        1, 13, 8, 9, 4, 5, 11, 12, 7, 2, 14,
    ],
    // S5
    [
        2, 12, 4, 1, 7, 10, 11, 6, 8, 5, 3, 15, 13, 0, 14, 9, 14, 11, 2, 12, 4, 7, 13, 1, 5, 0,
        15, 10, 3, 9, 8, 6, 4, 2, 1, 11, 10, 13, 7, 8, 15, 9, 12, 5, 6, 3, 0, 14, 11, 8, 12, 7, 1,
        14, 2, 13, 6, 15, 0, 9, 10, 4, 5, 3,
    ],
    // S6
    [
        12, 1, 10, 15, 9, 2, 6, 8, 0, 13, 3, 4, 14, 7, 5, 11, 10, 15, 4, 2, 7, 12, 9, 5, 6, 1, 13,
        14, 0, 11, 3, 8, 9, 14, 15, 5, 2, 8, 12, 3, 7, 0, 4, 10, 1, 13, 11, 6, 4, 3, 2, 12, 9, 5,
        15, 10, 11, 14, 1, 7, 6, 0, 8, 13,
    ],
    // S7
    [
        4, 11, 2, 14, 15, 0, 8, 13, 3, 12, 9, 7, 5, 10, 6, 1, 13, 0, 11, 7, 4, 9, 1, 10, 14, 3, 5,
        12, 2, 15, 8, 6, 1, 4, 11, 13, 12, 3, 7, 14, 10, 15, 6, 8, 0, 5, 9, 2, 6, 11, 13, 8, 1, 4,
        10, 7, 9, 5, 0, 15, 14, 2, 3, 12,
    ],
    // S8
    [
        13, 2, 8, 4, 6, 15, 11, 1, 10, 9, 3, 14, 5, 0, 12, 7, 1, 15, 13, 8, 10, 3, 7, 4, 12, 5, 6,
        11, 0, 14, 9, 2, 7, 11, 4, 1, 9, 12, 14, 2, 0, 6, 10, 13, 15, 3, 5, 8, 2, 1, 14, 7, 4, 10,
        8, 13, 15, 12, 9, 0, 3, 5, 6, 11,
    ],
];

#[inline]
fn des_permute(val: u64, in_bits: usize, table: &[u8]) -> u64 {
    let mut out = 0u64;
    for &pos in table {
        out = (out << 1) | ((val >> (in_bits - pos as usize)) & 1);
    }
    out
}

#[inline]
fn rotl28(x: u32, s: u32) -> u32 {
    ((x << s) | (x >> (28 - s))) & 0x0fff_ffff
}

fn des_subkeys(key: [u8; 8]) -> [u64; 16] {
    let key64 = u64::from_be_bytes(key);
    let cd = des_permute(key64, 64, &DES_PC1);
    let mut c = ((cd >> 28) & 0x0fff_ffff) as u32;
    let mut d = (cd & 0x0fff_ffff) as u32;
    let mut subkeys = [0u64; 16];
    for i in 0..16 {
        c = rotl28(c, DES_SHIFTS[i]);
        d = rotl28(d, DES_SHIFTS[i]);
        let combined = ((c as u64) << 28) | (d as u64);
        subkeys[i] = des_permute(combined, 56, &DES_PC2);
    }
    subkeys
}

#[inline]
fn des_feistel(r: u32, subkey: u64) -> u32 {
    let expanded = des_permute(r as u64, 32, &DES_E) ^ subkey;
    let mut s_out = 0u32;
    for i in 0..8 {
        let shift = 42 - 6 * i;
        let six = ((expanded >> shift) & 0x3f) as usize;
        let row = ((six & 0x20) >> 4) | (six & 0x01);
        let col = (six >> 1) & 0x0f;
        let nibble = DES_SBOX[i][row * 16 + col] as u32;
        s_out = (s_out << 4) | nibble;
    }
    des_permute(s_out as u64, 32, &DES_P) as u32
}

pub fn des_block(block: [u8; 8], key: [u8; 8], decrypt: bool) -> [u8; 8] {
    let subkeys = des_subkeys(key);
    let x = des_permute(u64::from_be_bytes(block), 64, &DES_IP);
    let mut l = (x >> 32) as u32;
    let mut r = (x & 0xffff_ffff) as u32;
    for i in 0..16 {
        let k = if decrypt { subkeys[15 - i] } else { subkeys[i] };
        let next_l = r;
        let next_r = l ^ des_feistel(r, k);
        l = next_l;
        r = next_r;
    }
    let preoutput = ((r as u64) << 32) | (l as u64);
    des_permute(preoutput, 64, &DES_FP).to_be_bytes()
}

pub fn triple_des_block(block: [u8; 8], key: &[u8], decrypt: bool) -> Result<[u8; 8], String> {
    let (k1, k2, k3): ([u8; 8], [u8; 8], [u8; 8]) = match key.len() {
        24 => (
            key[0..8].try_into().unwrap(),
            key[8..16].try_into().unwrap(),
            key[16..24].try_into().unwrap(),
        ),
        16 => {
            let k1: [u8; 8] = key[0..8].try_into().unwrap();
            let k2: [u8; 8] = key[8..16].try_into().unwrap();
            (k1, k2, k1)
        }
        other => {
            return Err(format!(
                "TripleDES requires a 16-byte or 24-byte key, got {other} bytes"
            ));
        }
    };
    if decrypt {
        let b1 = des_block(block, k3, true);
        let b2 = des_block(b1, k2, false);
        Ok(des_block(b2, k1, true))
    } else {
        let b1 = des_block(block, k1, false);
        let b2 = des_block(b1, k2, true);
        Ok(des_block(b2, k3, false))
    }
}

// ============================================================================
// Genuine RFC 6229 RC4 (KSA + PRGA)
// ============================================================================

pub fn rc4_apply(key: &[u8], data: &[u8]) -> Result<Vec<u8>, String> {
    if key.is_empty() || key.len() > 256 {
        return Err(format!(
            "RC4 requires a key length of 1..=256 bytes, got {}",
            key.len()
        ));
    }
    let mut s = [0u8; 256];
    for (i, slot) in s.iter_mut().enumerate() {
        *slot = i as u8;
    }
    let mut j: u8 = 0;
    for i in 0..256 {
        j = j.wrapping_add(s[i]).wrapping_add(key[i % key.len()]);
        s.swap(i, j as usize);
    }
    let mut out = Vec::with_capacity(data.len());
    let mut i: u8 = 0;
    let mut j: u8 = 0;
    for &b in data {
        i = i.wrapping_add(1);
        j = j.wrapping_add(s[i as usize]);
        s.swap(i as usize, j as usize);
        let k = s[s[i as usize].wrapping_add(s[j as usize]) as usize];
        out.push(b ^ k);
    }
    Ok(out)
}

// ============================================================================
// Genuine RFC 1321 MD5
// ============================================================================

const MD5_SHIFTS: [u32; 64] = [
    7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9,
    14, 20, 5, 9, 14, 20, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 6, 10, 15,
    21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
];

const MD5_K: [u32; 64] = [
    0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
    0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
    0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
    0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
    0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
    0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
    0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
    0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391,
];

pub fn md5_bytes(data: &[u8]) -> [u8; 16] {
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0x00);
    }
    msg.extend_from_slice(&bit_len.to_le_bytes());

    let mut a0: u32 = 0x6745_2301;
    let mut b0: u32 = 0xefcd_ab89;
    let mut c0: u32 = 0x98ba_dcfe;
    let mut d0: u32 = 0x1032_5476;

    for chunk in msg.chunks_exact(64) {
        let mut m = [0u32; 16];
        for (i, w) in m.iter_mut().enumerate() {
            *w = u32::from_le_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        let (mut a, mut b, mut c, mut d) = (a0, b0, c0, d0);
        for i in 0..64 {
            let (f, g) = match i {
                0..=15 => ((b & c) | ((!b) & d), i),
                16..=31 => ((d & b) | ((!d) & c), (5 * i + 1) % 16),
                32..=47 => (b ^ c ^ d, (3 * i + 5) % 16),
                _ => (c ^ (b | (!d)), (7 * i) % 16),
            };
            let f = f
                .wrapping_add(a)
                .wrapping_add(MD5_K[i])
                .wrapping_add(m[g]);
            a = d;
            d = c;
            c = b;
            b = b.wrapping_add(f.rotate_left(MD5_SHIFTS[i]));
        }
        a0 = a0.wrapping_add(a);
        b0 = b0.wrapping_add(b);
        c0 = c0.wrapping_add(c);
        d0 = d0.wrapping_add(d);
    }

    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&a0.to_le_bytes());
    out[4..8].copy_from_slice(&b0.to_le_bytes());
    out[8..12].copy_from_slice(&c0.to_le_bytes());
    out[12..16].copy_from_slice(&d0.to_le_bytes());
    out
}

// ============================================================================
// Genuine FIPS 180-4 SHA-1
// ============================================================================

pub fn sha1_bytes(data: &[u8]) -> [u8; 20] {
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0x00);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    let mut h0: u32 = 0x6745_2301;
    let mut h1: u32 = 0xefcd_ab89;
    let mut h2: u32 = 0x98ba_dcfe;
    let mut h3: u32 = 0x1032_5476;
    let mut h4: u32 = 0xc3d2_e1f0;

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 80];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for t in 16..80 {
            w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
        }
        let (mut a, mut b, mut c, mut d, mut e) = (h0, h1, h2, h3, h4);
        for (t, &wt) in w.iter().enumerate() {
            let (f, k) = match t {
                0..=19 => ((b & c) | ((!b) & d), 0x5a82_7999u32),
                20..=39 => (b ^ c ^ d, 0x6ed9_eba1u32),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8f1b_bcdcu32),
                _ => (b ^ c ^ d, 0xca62_c1d6u32),
            };
            let temp = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(wt);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = temp;
        }
        h0 = h0.wrapping_add(a);
        h1 = h1.wrapping_add(b);
        h2 = h2.wrapping_add(c);
        h3 = h3.wrapping_add(d);
        h4 = h4.wrapping_add(e);
    }

    let mut out = [0u8; 20];
    out[0..4].copy_from_slice(&h0.to_be_bytes());
    out[4..8].copy_from_slice(&h1.to_be_bytes());
    out[8..12].copy_from_slice(&h2.to_be_bytes());
    out[12..16].copy_from_slice(&h3.to_be_bytes());
    out[16..20].copy_from_slice(&h4.to_be_bytes());
    out
}

// ============================================================================
// Standard IEEE 802.3 CRC-32
// ============================================================================

pub fn crc32_ieee(data: &[u8]) -> u32 {
    let mut crc: u32 = 0xffff_ffff;
    for &byte in data {
        crc ^= byte as u32;
        for _ in 0..8 {
            if (crc & 1) != 0 {
                crc = (crc >> 1) ^ 0xedb8_8320;
            } else {
                crc >>= 1;
            }
        }
    }
    !crc
}

// ============================================================================
// Legacy AES Modes: AES_ECB & AES_CBC_NoMAC (PKCS#7 padded, unauthenticated)
// ============================================================================

fn aes128_ecb_apply(data: &[u8], key: &[u8], decrypt: bool) -> Result<Vec<u8>, String> {
    let key_arr: [u8; 16] = key
        .try_into()
        .map_err(|_| format!("AES_ECB requires a 16-byte key, got {} bytes", key.len()))?;
    if data.len() % 16 != 0 {
        return Err(format!(
            "AES_ECB requires input length to be a multiple of 16 bytes, got {} bytes",
            data.len()
        ));
    }
    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut out = Vec::with_capacity(data.len());
    for chunk in data.chunks_exact(16) {
        let mut blk = *GenericArray::from_slice(chunk);
        if decrypt {
            cipher.decrypt_block(&mut blk);
        } else {
            cipher.encrypt_block(&mut blk);
        }
        out.extend_from_slice(&blk);
    }
    Ok(out)
}

fn aes128_cbc_nomac_encrypt(pt: &[u8], key: &[u8], iv: &[u8]) -> Result<Vec<u8>, String> {
    let key_arr: [u8; 16] = key.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte key, got {} bytes",
            key.len()
        )
    })?;
    let iv_arr: [u8; 16] = iv.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte IV, got {} bytes",
            iv.len()
        )
    })?;
    let pad = 16 - (pt.len() % 16);
    let mut padded = Vec::with_capacity(pt.len() + pad);
    padded.extend_from_slice(pt);
    padded.extend(std::iter::repeat_n(pad as u8, pad));

    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut prev = iv_arr;
    let mut out = Vec::with_capacity(padded.len());
    for chunk in padded.chunks_exact(16) {
        let mut xored = [0u8; 16];
        for i in 0..16 {
            xored[i] = chunk[i] ^ prev[i];
        }
        let mut blk = *GenericArray::from_slice(&xored);
        cipher.encrypt_block(&mut blk);
        prev.copy_from_slice(&blk);
        out.extend_from_slice(&blk);
    }
    Ok(out)
}

fn aes128_cbc_nomac_decrypt(ct: &[u8], key: &[u8], iv: &[u8]) -> Result<Vec<u8>, String> {
    let key_arr: [u8; 16] = key.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte key, got {} bytes",
            key.len()
        )
    })?;
    let iv_arr: [u8; 16] = iv.try_into().map_err(|_| {
        format!(
            "AES_CBC_NoMAC requires a 16-byte IV, got {} bytes",
            iv.len()
        )
    })?;
    if ct.is_empty() || ct.len() % 16 != 0 {
        return Err(format!(
            "AES_CBC_NoMAC.decrypt requires non-empty ciphertext with length a multiple of 16, got {} bytes",
            ct.len()
        ));
    }
    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut prev = iv_arr;
    let mut padded = Vec::with_capacity(ct.len());
    for chunk in ct.chunks_exact(16) {
        let mut blk = *GenericArray::from_slice(chunk);
        cipher.decrypt_block(&mut blk);
        for i in 0..16 {
            padded.push(blk[i] ^ prev[i]);
        }
        prev.copy_from_slice(chunk);
    }
    let pad = *padded.last().unwrap() as usize;
    if pad == 0 || pad > 16 || pad > padded.len() {
        return Err("AES_CBC_NoMAC.decrypt: invalid PKCS#7 padding".to_string());
    }
    if !padded[padded.len() - pad..].iter().all(|&b| b as usize == pad) {
        return Err("AES_CBC_NoMAC.decrypt: invalid PKCS#7 padding".to_string());
    }
    padded.truncate(padded.len() - pad);
    Ok(padded)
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

fn rail_fence_transform(input: &Value, rails: usize, decrypt: bool) -> Result<Value, String> {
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

fn cbc_mac_aes128(key: &[u8], msg: &[u8]) -> Result<[u8; 16], String> {
    let key_arr: [u8; 16] = key
        .try_into()
        .map_err(|_| "CBC_MAC.mac requires a 16-byte AES-128 key".to_string())?;
    if msg.is_empty() || msg.len() % 16 != 0 {
        return Err(format!(
            "CBC_MAC.mac requires non-empty message with length a multiple of 16 bytes, got {} bytes",
            msg.len()
        ));
    }
    let cipher = Aes128::new(GenericArray::from_slice(&key_arr));
    let mut state = [0u8; 16];
    for chunk in msg.chunks_exact(16) {
        let mut blk = GenericArray::from([0u8; 16]);
        for i in 0..16 {
            blk[i] = state[i] ^ chunk[i];
        }
        cipher.encrypt_block(&mut blk);
        state.copy_from_slice(&blk);
    }
    Ok(state)
}

fn encode_legacy_hash_inputs(args: &[Value]) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    for a in args {
        buf.extend_from_slice(&value_to_bytes_compact(a)?);
    }
    Ok(buf)
}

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
