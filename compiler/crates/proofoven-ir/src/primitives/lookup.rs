use super::catalog::{all_primitive_meta, all_primitives};
use super::types::{PrimitiveInfo, PrimitiveMeta, PrimitiveStatus};

/// Resolve a known primitive alias (such as `ChaCha20Poly1305` -> `ChaCha20_Poly1305`)
/// to its single canonical identifier in [`all_primitives`].
pub fn resolve_primitive_alias(name: &str) -> &str {
    match name {
        "ChaCha20Poly1305" | "ChaCha20-Poly1305" => "ChaCha20_Poly1305",
        "ML_KEM" | "MLKEM512" | "MLKEM768" | "MLKEM1024" | "ML_KEM_768" => "MLKEM",
        "ML_DSA" | "MLDSA44" | "MLDSA65" | "MLDSA87" | "ML_DSA_65" => "MLDSA",
        "3DES" | "TDES" | "DES3" => "TripleDES",
        "2DES" | "Double_DES" | "DES2" => "DoubleDES",
        "Rail_Fence" => "RailFence",
        "Goldwasser_Micali" => "GoldwasserMicali",
        "CBC-MAC" => "CBC_MAC",
        "AES-CMAC" => "AES_CMAC",
        "AES-GCM" => "AES_GCM",
        "AES-CTR" => "AES_CTR",
        "AES-CFB" => "AES_CFB",
        "AES-OFB" => "AES_OFB",
        "SHA_1" | "SHA-1" => "SHA1",
        "SHA_256" | "SHA-256" => "SHA256",
        "SHA_512" | "SHA-512" => "SHA512",
        "AES_128" | "AES-128" => "AES128",
        "AES_256" | "AES-256" => "AES256",
        "AES_CBC" => "AES_CBC_NoMAC",
        "Curve25519" => "X25519",
        other => other,
    }
}

/// Look up security metadata for any known stdlib primitive (modern, legacy, or broken),
/// resolving canonical aliases cleanly.
pub fn lookup_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let canonical = resolve_primitive_alias(name.trim());
    all_primitives().iter().find(|p| p.name == canonical)
}

/// Look up a stdlib primitive by canonical name, registered alias, or `std.<ns>.<name>`
/// qualified path.
pub fn lookup_primitive_or_alias(name: &str) -> Option<&'static PrimitiveInfo> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(info) = lookup_primitive(trimmed) {
        return Some(info);
    }
    if let Some((_, short)) = trimmed.rsplit_once('.') {
        return lookup_primitive(short);
    }
    None
}

/// Look up primitive display metadata by short id (e.g. `"DES"`, `"AES128"`), registered
/// alias (e.g. `"ChaCha20Poly1305"` -> `"ChaCha20_Poly1305"`), or qualified name
/// (e.g. `"std.legacy.DES"`, `"std.classical.Caesar"`).
pub fn lookup_primitive_meta(name: &str) -> Option<&'static PrimitiveMeta> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    let canonical = resolve_primitive_alias(trimmed);
    // 1. Exact id or alias match
    if let Some(m) = all_primitive_meta().iter().find(|m| m.id == canonical) {
        return Some(m);
    }
    // 2. Exact qualified `namespace.id` (including aliased short names)
    if let Some(m) = all_primitive_meta().iter().find(|m| {
        trimmed
            .strip_prefix(m.namespace)
            .and_then(|rest| rest.strip_prefix('.'))
            .map(resolve_primitive_alias)
            == Some(m.id)
    }) {
        return Some(m);
    }
    // 3. Case-insensitive match on id, alias, or qualified name
    let lower = trimmed.to_ascii_lowercase();
    all_primitive_meta().iter().find(|m| {
        m.id.eq_ignore_ascii_case(canonical)
            || m.id.eq_ignore_ascii_case(&lower)
            || format!("{}.{}", m.namespace, m.id).eq_ignore_ascii_case(&lower)
    })
}

/// Exact lookup for broken or legacy primitives targeted by compiler lints and `oven bake`.
/// Uses the single canonical alias resolver (`resolve_primitive_alias`) and accepts either
/// a short name or a dotted path ending in the primitive name.
pub fn lookup_weak_or_broken_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let trimmed = name.trim();
    let short = trimmed.rsplit('.').next().unwrap_or(trimmed);
    let canonical = resolve_primitive_alias(short);
    all_primitives()
        .iter()
        .find(|p| p.name == canonical && p.status != PrimitiveStatus::Recommended)
}
