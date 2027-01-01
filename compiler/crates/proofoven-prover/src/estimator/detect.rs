use super::lookup::{lookup_curve_exact, lookup_symmetric_catalog_id, normalize_ident_key, parse_assumption_parts};
use super::numer_eval::{eval_log2_numeric_str, eval_numeric_str};
use super::types::key_norm;

pub(super) fn parse_bit_width_str(s: &str) -> Option<f64> {
    let t = s.trim();
    if t.is_empty() {
        return None;
    }
    if t.find('^').is_some() {
        return eval_log2_numeric_str(t);
    }
    eval_numeric_str(t).or_else(|| eval_log2_numeric_str(t))
}

pub(super) fn extract_zp_star_bits_from_text(text: &str) -> Option<f64> {
    let (_, args) = parse_assumption_parts(text);
    for a in args {
        if let Some((k, v)) = a.split_once('=') {
            let kn = key_norm(k.trim());
            if matches!(kn.as_str(), "p" | "pbits" | "bits" | "modulus") {
                if let Some(bits) = parse_bit_width_str(v.trim())
                    && bits >= 16.0
                {
                    return Some(bits);
                }
            }
        } else if let Some(bits) = parse_bit_width_str(a.trim())
            && bits >= 16.0
        {
            return Some(bits);
        }
    }
    None
}


pub(super) fn detect_curve_name(text: &str) -> Option<String> {
    if let Some(c) = lookup_curve_exact(text) {
        return Some(c.canonical.to_string());
    }
    let (base, args) = parse_assumption_parts(text);
    if let Some(c) = lookup_curve_exact(&base) {
        return Some(c.canonical.to_string());
    }
    for a in args {
        if let Some(c) = lookup_curve_exact(&a) {
            return Some(c.canonical.to_string());
        }
    }
    None
}

pub(crate) fn parse_rsa_modulus_bits(raw: &str) -> Option<f64> {
    let trimmed = raw.trim();
    let candidate = trimmed
        .split_once('=')
        .map(|(_, v)| v.trim())
        .unwrap_or(trimmed);
    let compact = normalize_ident_key(candidate);
    for prefix in ["rsa", "rsw", "tlp", "factor", "paillier", "gnfs", "rabin", "vdf"] {
        if let Some(rest) = compact.strip_prefix(prefix) {
            if !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()) {
                if let Ok(v) = rest.parse::<f64>()
                    && v >= 16.0
                {
                    return Some(v);
                }
            }
        }
    }
    None
}

pub(super) fn detect_rsa_bits(text: &str) -> Option<f64> {
    let trimmed = text.trim();
    if let Some(bits) = parse_rsa_modulus_bits(trimmed) {
        return Some(bits);
    }
    let (base, args) = parse_assumption_parts(trimmed);
    if let Some(bits) = parse_rsa_modulus_bits(&base) {
        return Some(bits);
    }
    for a in args {
        if let Some(bits) = parse_rsa_modulus_bits(&a) {
            return Some(bits);
        }
        if let Some(v) = eval_numeric_str(&a).or_else(|| a.trim().parse::<f64>().ok()) {
            if v >= 16.0 {
                return Some(v);
            }
        }
    }
    None
}

pub(super) fn detect_sym_name(text: &str) -> Option<String> {
    let trimmed = text.trim();
    let candidate = trimmed
        .split_once('=')
        .map(|(_, v)| v.trim())
        .unwrap_or(trimmed);
    lookup_symmetric_catalog_id(candidate).map(|s| s.to_string())
}

