use proofoven_ir::assumptions::{
    lookup_assumption_meta, normalize_ident_key as catalog_normalize_ident_key,
};
use proofoven_ir::primitives::{all_primitives, PrimitiveInfo};

/// Split an assumption expression into its base family name and top-level
/// comma-separated arguments, preserving the original argument spelling.
pub(crate) fn parse_assumption_parts(raw: &str) -> (String, Vec<String>) {
    let trimmed = raw.trim();
    let Some(open) = trimmed.find('(') else {
        return (trimmed.to_string(), Vec::new());
    };
    let Some(close) = trimmed.rfind(')') else {
        return (trimmed.to_string(), Vec::new());
    };
    if close <= open {
        return (trimmed.to_string(), Vec::new());
    }
    let base = trimmed[..open].trim().to_string();
    let inner = &trimmed[open + 1..close];
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    for ch in inner.chars() {
        match ch {
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                cur.push(ch);
            }
            ',' if depth == 0 => {
                let a = cur.trim();
                if !a.is_empty() {
                    args.push(a.to_string());
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    let last = cur.trim();
    if !last.is_empty() {
        args.push(last.to_string());
    }
    (base, args)
}

/// Normalize an identifier for exact alias matching (strip separators, lowercase).
/// The implementation lives in the shared catalog module so this file contains no
/// ad-hoc name-based family decisions.
pub(crate) fn normalize_ident_key(s: &str) -> String {
    catalog_normalize_ident_key(s)
}

/// Exact stdlib primitive lookup: registered canonical id, registered alias,
/// qualified `std.<ns>.<id>`, or separator/case-insensitive exact id match.
/// Never performs substring matching.
pub(crate) fn lookup_stdlib_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(p) = proofoven_ir::primitives::lookup_primitive_or_alias(trimmed) {
        return Some(p);
    }
    if let Some((_, short)) = trimmed.rsplit_once('.')
        && let Some(p) = proofoven_ir::primitives::lookup_primitive_or_alias(short)
    {
        return Some(p);
    }
    let key = normalize_ident_key(trimmed);
    let alias = match key.as_str() {
        "aes" | "aes128gcm" => "aes128",
        "aes256gcm" => "aes256",
        "aes192gcm" => "aes192",
        "3des" | "tdes" | "des3" | "tripledes" => "tripledes",
        "2des" | "des2" | "doubledes" => "doubledes",
        "salsa20" => "chacha20",
        _ => key.as_str(),
    };
    if let Some(p) = all_primitives()
        .iter()
        .find(|p| normalize_ident_key(p.name) == alias)
    {
        return Some(p);
    }
    if let Some(short) = trimmed.rsplit_once('.').map(|(_, s)| s) {
        let short_key = normalize_ident_key(short);
        return all_primitives()
            .iter()
            .find(|p| normalize_ident_key(p.name) == short_key);
    }
    None
}

/// Exact catalogue id for symmetric/PRF/PRP estimation, including legacy
/// aliases that are not separate `PrimitiveInfo` entries (e.g. `AES-192`).
pub(crate) fn lookup_symmetric_catalog_id(name: &str) -> Option<&'static str> {
    if let Some(p) = lookup_stdlib_primitive(name) {
        return Some(p.name);
    }
    let key = normalize_ident_key(name);
    match key.as_str() {
        "aes192" => Some("AES192"),
        "aes" => Some("AES128"),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct CurveInfo {
    pub canonical: &'static str,
    pub order_bits: f64,
    pub pairing_friendly: bool,
}

/// Exact curve/group lookup by canonical or common alias. Never substring-based.
pub(crate) fn lookup_curve_exact(name: &str) -> Option<CurveInfo> {
    let key = normalize_ident_key(name);
    if key.is_empty() {
        return None;
    }
    let stripped = key.strip_prefix("curve").unwrap_or(&key);
    let curve = |canonical: &'static str, order_bits: f64, pairing_friendly: bool| {
        Some(CurveInfo {
            canonical,
            order_bits,
            pairing_friendly,
        })
    };
    match stripped {
        "p192" | "secp192" | "secp192r1" => curve("Curve.P192", 192.0, false),
        "ristretto255" | "ristretto" => curve("Ristretto255", 252.8, false),
        "curve25519" | "25519" => curve("Curve25519", 252.8, false),
        "ed25519" => curve("Ed25519", 252.8, false),
        "x25519" => curve("X25519", 252.8, false),
        "p256" | "secp256" | "secp256r1" | "secp256k1" => curve("Curve.P256", 256.0, false),
        "p384" | "secp384" | "secp384r1" => curve("Curve.P384", 384.0, false),
        "p521" | "secp521" | "secp521r1" => curve("Curve.P521", 521.0, false),
        "448" | "curve448" => curve("Curve448", 446.0, false),
        "bls12381" => curve("BLS12-381", 255.0, true),
        "bn254" => curve("BN254", 254.0, true),
        _ => None,
    }
}

/// Strip matching outer balanced parentheses around `s` only when the leading `(`
/// matches the trailing `)`.
fn strip_outer_balanced_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        let bytes = t.as_bytes();
        if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
            return t;
        }
        let mut depth = 0i32;
        let mut wraps_whole = true;
        for (idx, ch) in t.char_indices() {
            match ch {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => {
                    depth -= 1;
                    if depth == 0 && idx + ch.len_utf8() < t.len() {
                        wraps_whole = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_whole && depth == 0 {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

/// Split a top-level assumption disjunction `A | B | C` (including nested parenthesized
/// disjunctions such as `(A | A) | A` or `A | (B | C)`) into flat disjunct slices.
pub(crate) fn split_top_level_disjunction(raw: &str) -> Vec<&str> {
    fn collect<'a>(s: &'a str, out: &mut Vec<&'a str>) {
        let stripped = strip_outer_balanced_parens(s);
        if stripped.is_empty() {
            return;
        }
        let mut depth = 0i32;
        let mut start = 0usize;
        let mut found_pipe = false;
        for (idx, ch) in stripped.char_indices() {
            match ch {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                '|' if depth == 0 => {
                    found_pipe = true;
                    collect(&stripped[start..idx], out);
                    start = idx + ch.len_utf8();
                }
                _ => {}
            }
        }
        if found_pipe {
            collect(&stripped[start..], out);
        } else {
            out.push(stripped);
        }
    }
    let mut out = Vec::new();
    collect(raw, &mut out);
    out
}

/// Returns `true` if the named cryptographic assumption is broken in polynomial
/// time by Shor's algorithm, according to the catalogued family metadata.
/// For a top-level disjunction `A | B`, returns `true` only when every disjunct
/// is Shor-broken or cryptanalytically broken.
pub fn is_shor_broken_assumption(name: &str) -> bool {
    let disjuncts = split_top_level_disjunction(name);
    if disjuncts.len() >= 2 {
        return disjuncts
            .iter()
            .all(|d| lookup_assumption_meta(d).is_some_and(|m| m.shor_broken || m.broken));
    }
    lookup_assumption_meta(name).is_some_and(|m| m.shor_broken)
}

pub(crate) fn is_decision_family(name: &str) -> bool {
    lookup_assumption_meta(name).is_some_and(|m| m.decision)
}


pub(super) fn assump_matches_forked(forked_entry: &str, name: &str) -> bool {
    let f_key = normalize_ident_key(forked_entry);
    let n_key = normalize_ident_key(name);
    if f_key == n_key {
        return true;
    }
    let (f_base, f_args) = parse_assumption_parts(forked_entry);
    if f_args.is_empty() {
        let (n_base, _) = parse_assumption_parts(name);
        return normalize_ident_key(&f_base) == normalize_ident_key(&n_base);
    }
    false
}

