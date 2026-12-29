//! Shared assumption-name and argument-resolution helpers used by static
//! header validation and the prover's assumption resolver (Spec 14 PRO-03,
//! PRF-06, Wave 5).

use crate::primitives::{all_primitives, lookup_primitive_or_alias};

/// Canonical registry of standard cryptographic assumptions (Spec 14 PRF-06).
pub fn is_known_std_assumption(base: &str) -> bool {
    let low = base.trim().to_ascii_lowercase();
    if low.starts_with("zkp.")
        || low.starts_with("std.assump.")
        || low.starts_with("pke.")
        || low.starts_with("kem.")
        || low.starts_with("sig.")
        || low.starts_with("aead.")
        || low.starts_with("mac.")
    {
        return true;
    }
    matches!(
        low.as_str(),
        // Discrete-log, group, pairing, RSA, factoring
        "ddh"
            | "cdh"
            | "dlog"
            | "dl"
            | "discretelog"
            | "ecdlp"
            | "onemoredl"
            | "omdl"
            | "gapdh"
            | "gapcdh"
            | "sdh"
            | "q_sdh"
            | "qsdh"
            | "bdh"
            | "dbdh"
            | "sxdh"
            | "xdh"
            | "ddh_g1"
            | "ddh_g2"
            | "lrsq"
            | "rsa"
            | "strongrsa"
            | "factoring"
            | "rsw"
            | "adaptiveroot"
            | "loworder"
            | "qr"
            | "dcr"
            | "paillier"
            | "rabin"
            | "subgrouphiding"
            | "ggh"
            | "x25519"
            | "ed25519"
            | "curve25519"
            // Post-quantum / lattice assumptions
            | "lwe"
            | "rlwe"
            | "mlwe"
            | "sis"
            | "msis"
            | "ntru"
            | "circsmallsecretlwe"
            | "ntcf_hardcorebit"
            | "ntcf"
            | "ml_kem"
            | "mlkem"
            | "ml_dsa"
            | "mldsa"
            | "slh_dsa"
            | "falcon"
            | "kyber"
            | "dilithium"
            | "latticetlp"
            | "pq_tlp"
            // Symmetric, hash, and generic primitives
            | "prf"
            | "weakprf"
            | "prp"
            | "sprp"
            | "pprf"
            | "puncture"
            | "puncturedprf"
            | "puncturedprf_sec"
            | "prg"
            | "prg_sec"
            | "owf"
            | "owp"
            | "tdp"
            | "crhf"
            | "collisionresistance"
            | "preimageresistance"
            | "secondpreimageresistance"
            | "indifferentiability"
            | "idealcipher"
            | "icm"
            // Standard security notions / properties
            | "ind_cpa"
            | "ind_cca"
            | "ind_cca1"
            | "ind_cca2"
            | "ot_ind"
            | "kem_ind_cpa"
            | "kem_ind_cca"
            | "dem_ot_ind"
            | "dem_ind_cpa"
            | "sym_ind_cpa"
            | "ow_cpa"
            | "cr"
            | "int_ctxt"
            | "int_ptxt"
            | "ae"
            | "aead"
            | "euf_cma"
            | "suf_cma"
            | "uf_cma"
            | "knowledgesoundness"
            | "hvzk"
            | "zeroknowledge"
            | "zk"
            | "soundness"
            | "specialsoundness"
            | "completeness"
            | "binding"
            | "hiding"
            | "extractability"
            | "unforgeability"
            | "correctness"
            | "privacy"
            | "anonymity"
            | "unlinkability"
            // Idealized models & IT primitives
            | "rom"
            | "qrom"
            | "agm"
            | "ggm"
            | "otp"
            | "shamir"
            | "it_uniform"
            | "perfect"
            | "uniform"
            // Exotic / frontier / quantum / timed assumptions
            | "io"
            | "io_ind"
            | "io_security"
            | "vdf"
            | "tlp"
            | "nocloning"
            | "cosetmonogamy"
            | "hiddensubspace"
            | "tsirelsonchsh"
            | "chsh"
            | "bell"
            | "monogamy"
    )
}

/// Standard notions in `std.notions` v1 (Spec 15 Sec. 3.3 Wave 4).
pub fn is_known_std_notion(base: &str) -> bool {
    let key = base
        .trim()
        .strip_prefix("std.notions.")
        .unwrap_or(base.trim())
        .split('(')
        .next()
        .unwrap_or("")
        .replace(['-', ' '], "_")
        .to_ascii_lowercase();
    matches!(
        key.as_str(),
        "ind_cpa"
            | "sym_ind_cpa"
            | "ind_cca2"
            | "ow_cpa"
            | "euf_cma"
            | "suf_cma"
            | "prf"
            | "prp"
            | "sprp"
            | "cr"
            | "kem_ind_cpa"
            | "kem_ind_cca"
            | "hiding"
            | "binding"
    )
}

pub fn canonical_assumption_name(raw: &str) -> String {
    raw.chars().filter(|c| !c.is_whitespace()).collect()
}

pub fn parse_assumption_parts(raw: &str) -> (String, Vec<String>) {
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

pub fn split_assumption_base(raw: &str) -> &str {
    raw.trim()
        .split_once('(')
        .map(|(base, _)| base.trim())
        .unwrap_or_else(|| raw.trim())
}

fn normalize_ident_key(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// Exact stdlib primitive lookup mirroring the prover resolver.
pub fn lookup_stdlib_primitive_name(name: &str) -> Option<&'static str> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(p) = lookup_primitive_or_alias(trimmed) {
        return Some(p.name);
    }
    if let Some((_, short)) = trimmed.rsplit_once('.')
        && let Some(p) = lookup_primitive_or_alias(short)
    {
        return Some(p.name);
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
        return Some(p.name);
    }
    if let Some(short) = trimmed.rsplit_once('.').map(|(_, s)| s) {
        let short_key = normalize_ident_key(short);
        return all_primitives()
            .iter()
            .find(|p| normalize_ident_key(p.name) == short_key)
            .map(|p| p.name);
    }
    None
}

pub fn lookup_curve_name(name: &str) -> Option<&'static str> {
    let key = normalize_ident_key(name);
    if key.is_empty() {
        return None;
    }
    let stripped = key.strip_prefix("curve").unwrap_or(&key);
    match stripped {
        "p192" | "secp192" | "secp192r1" => Some("Curve.P192"),
        "ristretto255" | "ristretto" => Some("Ristretto255"),
        "curve25519" | "25519" => Some("Curve25519"),
        "ed25519" => Some("Ed25519"),
        "x25519" => Some("X25519"),
        "p256" | "secp256" | "secp256r1" | "secp256k1" => Some("Curve.P256"),
        "p384" | "secp384" | "secp384r1" => Some("Curve.P384"),
        "p521" | "secp521" | "secp521r1" => Some("Curve.P521"),
        "448" | "curve448" => Some("Curve448"),
        "bls12381" => Some("BLS12-381"),
        "bn254" => Some("BN254"),
        _ => None,
    }
}

pub fn parse_rsa_modulus_bits(raw: &str) -> Option<f64> {
    let trimmed = raw.trim();
    let candidate = trimmed
        .split_once('=')
        .map(|(_, v)| v.trim())
        .unwrap_or(trimmed);
    let compact: String = candidate
        .chars()
        .filter(|c| !c.is_whitespace())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    for prefix in ["rsa", "rsw", "tlp", "factor", "paillier", "gnfs", "rabin", "vdf"] {
        if let Some(rest) = compact.strip_prefix(prefix) {
            let digits = rest.trim_matches(|c| c == '(' || c == ')' || c == '-' || c == '_');
            if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
                if let Ok(v) = digits.parse::<f64>() && v >= 16.0 {
                    return Some(v);
                }
            }
        }
    }
    None
}

pub fn is_generic_metavariable_name(arg: &str) -> bool {
    let t = arg.trim();
    if t.is_empty() {
        return false;
    }
    if matches!(
        t,
        "n" | "q" | "k" | "N" | "T" | "G" | "F" | "E" | "K" | "D" | "P" | "S" | "Q"
            | "delay_T" | "rank" | "lambda" | "eta" | "sigma" | "Enc" | "Dec" | "PKE" | "KEM"
            | "SymEnc" | "MAC" | "Sig" | "Hash" | "BlockCipher" | "Aead" | "AEAD"
            | "QReg" | "BellPair" | "GGM" | "ROM" | "QROM" | "AGM" | "ICM" | "RO" | "XOF"
            | "RandomOracle" | "CRS" | "PAIR" | "Pair"
    ) {
        return true;
    }
    if t.len() <= 2 && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return true;
    }
    if let Some(rest) = t.strip_prefix("G")
        && ((!rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()))
            || (rest.starts_with('_')
                && rest.len() <= 7
                && rest[1..].chars().all(|c| c.is_ascii_alphanumeric() || c == '_')))
    {
        return true;
    }
    false
}

pub fn is_numeric_assumption_arg(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() {
        return true;
    }
    if t.parse::<f64>().is_ok() {
        return true;
    }
    if let Some((b, e)) = t.split_once('^') {
        if b.trim().parse::<f64>().is_ok() && e.trim().parse::<f64>().is_ok() {
            return true;
        }
    }
    if let Some((n, d)) = t.split_once('/') {
        if n.trim().parse::<f64>().is_ok() && d.trim().parse::<f64>().is_ok() {
            return true;
        }
    }
    t.chars().all(|c| c.is_ascii_digit() || matches!(c, ' ' | '_' | '.' | '/' | '^' | '+'))
}

/// Resolve an assumption/capability base name in the given scope.
pub fn is_resolved_assumption_base(
    raw_base: &str,
    declared_assumptions: &std::collections::BTreeSet<String>,
    imported_assumptions: &std::collections::BTreeSet<String>,
    imported_notions: &std::collections::BTreeSet<String>,
    scope_prefixes: &std::collections::BTreeSet<String>,
) -> bool {
    let base = split_assumption_base(raw_base);
    if base.is_empty() {
        return false;
    }
    let low = base.to_ascii_lowercase();
    if declared_assumptions.contains(&low)
        || imported_assumptions.contains(&low)
        || imported_notions.contains(&low)
        || is_known_std_assumption(base)
        || is_known_std_notion(base)
    {
        return true;
    }
    if let Some((prefix, suffix)) = base.rsplit_once('.') {
        let prefix_in_scope = scope_prefixes.contains(prefix)
            || lookup_stdlib_primitive_name(prefix).is_some()
            || prefix.eq_ignore_ascii_case("ZKP")
            || prefix.eq_ignore_ascii_case("std");
        if prefix_in_scope {
            let suf_low = suffix.to_ascii_lowercase();
            if declared_assumptions.contains(&suf_low)
                || imported_assumptions.contains(&suf_low)
                || imported_notions.contains(&suf_low)
                || is_known_std_assumption(suffix)
                || is_known_std_notion(suffix)
            {
                return true;
            }
        }
    }
    false
}
