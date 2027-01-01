//! Single typed primitive/scheme role registry and call-schema resolver.
//!
//! All classification is driven FIRST by declared `scheme` metadata (`SchemeKind`,
//! `SchemeInfo`, `@roles(...)`, inferred parameter roles) and SECOND by exact,
//! case-insensitive canonical stdlib primitive/module identifiers. No open-ended
//! substring, prefix, or suffix heuristics are permitted: undeclared user
//! identifiers always resolve to [`PrimitiveRole::Unknown`].

use std::collections::BTreeMap;

use crate::schemes::{canonical_method_role, SchemeInfo, SchemeKind, SchemeMethodInfo};

/// Canonical cryptographic role of a primitive or declared scheme.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PrimitiveRole {
    Aead,
    SymEnc,
    Mac,
    Signature,
    Pke,
    Kem,
    Hash,
    Kdf,
    Prf,
    Otp,
    Unknown,
}

/// Resolved argument-slot layout for a primitive or scheme call site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedCallSchema {
    pub role: PrimitiveRole,
    pub key_idx: Option<usize>,
    pub nonce_idx: Option<usize>,
    pub msg_idx: Option<usize>,
    pub aad_idx: Option<usize>,
    pub tag_idx: Option<usize>,
    pub is_nonce_taking: bool,
    pub is_reusable_key: bool,
}

impl ResolvedCallSchema {
    /// Construct an empty schema for an unrecognized callable.
    pub const fn unknown() -> Self {
        Self {
            role: PrimitiveRole::Unknown,
            key_idx: None,
            nonce_idx: None,
            msg_idx: None,
            aad_idx: None,
            tag_idx: None,
            is_nonce_taking: false,
            is_reusable_key: false,
        }
    }
}

/// Map a declared or inferred [`SchemeKind`] exhaustively to a [`PrimitiveRole`].
pub fn scheme_kind_to_role(kind: SchemeKind) -> PrimitiveRole {
    match kind {
        SchemeKind::SymEnc | SchemeKind::BlockCipher => PrimitiveRole::SymEnc,
        SchemeKind::PKE => PrimitiveRole::Pke,
        SchemeKind::KEM => PrimitiveRole::Kem,
        SchemeKind::Sig => PrimitiveRole::Signature,
        SchemeKind::MAC => PrimitiveRole::Mac,
        SchemeKind::Hash => PrimitiveRole::Hash,
        SchemeKind::Codec | SchemeKind::Commitment => PrimitiveRole::Unknown,
    }
}

/// Map a full [`SchemeInfo`] to a [`PrimitiveRole`], promoting AEAD-marked
/// `SymEnc` schemes to [`PrimitiveRole::Aead`].
pub fn scheme_info_to_role(info: &SchemeInfo) -> PrimitiveRole {
    if info.is_aead {
        return PrimitiveRole::Aead;
    }
    info.effective_kind
        .map(scheme_kind_to_role)
        .unwrap_or(PrimitiveRole::Unknown)
}

/// Allowed `std.<ns>.<name>` sub-namespaces for exact stdlib primitive lookup.
const ALLOWED_STD_NAMESPACES: &[&str] = &[
    "adv",
    "assump",
    "classical",
    "crypto",
    "dist",
    "ec",
    "hash",
    "io",
    "lattice",
    "legacy",
    "notions",
    "pk",
    "sym",
    "zk",
];

/// Extract the canonical stdlib identifier when `owner` is either a bare name
/// or a `std.<allowed_ns>.<name>` qualified path (case-insensitive exact match only).
fn canonical_stdlib_key(owner: &str) -> Option<String> {
    let trimmed = owner.trim();
    if trimmed.is_empty() {
        return None;
    }
    let lower = trimmed.to_ascii_lowercase();
    if let Some(rest) = lower.strip_prefix("std.") {
        let mut parts = rest.split('.');
        let ns = parts.next()?;
        if !ALLOWED_STD_NAMESPACES.contains(&ns) {
            return None;
        }
        let tail = parts.next_back()?;
        return (!tail.is_empty()).then(|| tail.to_string());
    }
    if lower.contains('.') {
        return None;
    }
    Some(lower)
}

/// Classify a stdlib primitive/module owner strictly by exact canonical name.
///
/// Unknown user identifiers (e.g. `Machine`, `Stage`, `Foo_tag`, `MyMacWrapper`,
/// `aes_custom`, `hmac_evil`) always return [`PrimitiveRole::Unknown`].
pub fn classify_stdlib_owner(owner: &str) -> PrimitiveRole {
    let Some(key) = canonical_stdlib_key(owner) else {
        return PrimitiveRole::Unknown;
    };
    match key.as_str() {
        "aead" | "aes_gcm" | "aes-gcm" | "aes_gcm_siv" | "aes-gcm-siv"
        | "chacha20_poly1305" | "chacha20poly1305" | "chacha20-poly1305"
        | "xchacha20_poly1305" | "xchacha20poly1305" | "xchacha20-poly1305" | "ascon"
        | "aes_ccm" | "aes-ccm" | "aes_ocb" | "aes-ocb" | "aes_eax" | "aes-eax"
        | "aes_siv" | "aes-siv" => PrimitiveRole::Aead,

        "symenc" | "sym_enc" | "aes128" | "aes_128" | "aes-128" | "aes256" | "aes_256"
        | "aes-256" | "aes_ctr" | "aes-ctr" | "aes_cbc" | "aes-cbc" | "aes_cbc_nomac"
        | "aes_cfb" | "aes-cfb" | "aes_ofb" | "aes-ofb" | "aes_ecb" | "aes-ecb"
        | "chacha20" | "salsa20" | "xsalsa20" | "speck" | "des" | "doubledes"
        | "tripledes" | "3des" | "2des" | "tdes" | "des2" | "des3" | "rc4"
        | "blockcipher" | "streamcipher" | "symencmode" => PrimitiveRole::SymEnc,

        "mac" | "hmac" | "hmac_sha256" | "hmac-sha256" | "hmac_sha512" | "hmac-sha512"
        | "hmac_sha3_256" | "aes_cmac" | "aes-cmac" | "cmac" | "gmac" | "kmac"
        | "poly1305" | "siphash" | "cbc_mac" | "cbc-mac" | "umac" | "vmac" | "pmac" => {
            PrimitiveRole::Mac
        }

        "ds" | "sig" | "signature" | "ed25519" | "ed448" | "ecdsa" | "p256" | "p384"
        | "rsa_pss" | "rsa-pss" | "schnorr" | "bls" | "bls12_381" | "ml_dsa" | "ml-dsa"
        | "mldsa" | "mldsa44" | "mldsa65" | "mldsa87" | "ml_dsa_65" | "dilithium" | "dsa"
        | "frost" | "adaptorsig" => PrimitiveRole::Signature,

        "pke" | "rsa_oaep" | "rsa-oaep" | "elgamal" | "paillier" | "rabin"
        | "goldwassermicali" | "goldwasser_micali" | "textbookrsa" | "broadcastenc"
        | "traitortracing" | "ipfe" | "abe" => PrimitiveRole::Pke,

        "kem" | "ml_kem" | "ml-kem" | "mlkem" | "mlkem512" | "mlkem768" | "mlkem1024"
        | "ml_kem_768" | "kyber" => PrimitiveRole::Kem,

        "hash" | "sha256" | "sha_256" | "sha-256" | "sha512" | "sha_512" | "sha-512"
        | "sha3_256" | "sha3-256" | "sha3_512" | "sha3-512" | "blake3" | "blake2b"
        | "blake2s" | "poseidon2" | "md5" | "sha1" | "sha_1" | "sha-1" | "crc32" => {
            PrimitiveRole::Hash
        }

        "kdf" | "hkdf" | "argon2id" | "argon2" | "scrypt" | "pbkdf2" => PrimitiveRole::Kdf,
        "prf" | "puncturedprf" | "pprf" => PrimitiveRole::Prf,
        "otp" | "one_time_pad" => PrimitiveRole::Otp,
        _ => PrimitiveRole::Unknown,
    }
}

/// Classify a bare (unqualified) stdlib function name strictly by exact canonical name.
pub fn classify_stdlib_bare_fn(name: &str) -> PrimitiveRole {
    match name.trim().to_ascii_lowercase().as_str() {
        "aead_enc" | "aead_encrypt" | "aead_dec" | "aead_decrypt" | "aes_gcm_enc"
        | "aes_gcm_dec" => PrimitiveRole::Aead,
        "senc" | "sdec" | "aes_encrypt" | "aes_decrypt" | "chacha_encrypt" | "chacha_decrypt"
        | "xchacha_encrypt" | "xchacha_decrypt" | "sym_enc" | "sym_dec" => PrimitiveRole::SymEnc,
        "hmac" | "hmac_sha256" | "hmac_sha512" | "mac" | "cmac" | "gmac" | "kmac"
        | "poly1305" | "mac_verify" => PrimitiveRole::Mac,
        "ds_sign" | "ds_verify" | "verify_sig" | "verifysig" | "open_sig" => {
            PrimitiveRole::Signature
        }
        "pke_enc" | "pke_dec" | "aenc" | "adec" => PrimitiveRole::Pke,
        "kem_keygen" | "kem_encaps" | "kem_decaps" | "encapsulate" | "decapsulate" => {
            PrimitiveRole::Kem
        }
        "sha256" | "sha512" | "sha3_256" | "sha3_512" | "blake3" | "poseidon2" | "md5"
        | "sha1" | "h" | "hash" => PrimitiveRole::Hash,
        "kdf" | "hkdf" | "pbkdf2" | "scrypt" | "argon2id" => PrimitiveRole::Kdf,
        "prf" => PrimitiveRole::Prf,
        "otp" | "otp_enc" | "otp_dec" => PrimitiveRole::Otp,
        _ => PrimitiveRole::Unknown,
    }
}

/// Resolve an owner name by checking declared `schemes` FIRST (exact match, then
/// qualified tail after `.`), then exact stdlib lookup, else [`PrimitiveRole::Unknown`].
pub fn resolve_owner_role(owner: &str, schemes: &BTreeMap<String, SchemeKind>) -> PrimitiveRole {
    if let Some(&kind) = schemes.get(owner) {
        return scheme_kind_to_role(kind);
    }
    if let Some((_, tail)) = owner.rsplit_once('.') {
        if let Some(&kind) = schemes.get(tail) {
            return scheme_kind_to_role(kind);
        }
    }
    classify_stdlib_owner(owner)
}

/// Look up a declared `SchemeInfo` by exact key, qualified name, or unambiguous bare tail.
pub fn find_scheme_in_map<'a>(
    owner: &str,
    schemes: &'a BTreeMap<String, SchemeInfo>,
) -> Option<&'a SchemeInfo> {
    schemes
        .get(owner)
        .or_else(|| schemes.values().find(|s| s.qualified_name == owner))
        .or_else(|| owner.rsplit_once('.').and_then(|(_, t)| schemes.get(t)))
}

/// Resolve an owner's [`PrimitiveRole`] using full declared [`SchemeInfo`] records first,
/// then falling back to exact stdlib primitive lookup.
pub fn resolve_owner_role_with_info(
    owner: &str,
    schemes: &BTreeMap<String, SchemeInfo>,
) -> PrimitiveRole {
    if let Some(info) = find_scheme_in_map(owner, schemes) {
        return scheme_info_to_role(info);
    }
    classify_stdlib_owner(owner)
}

/// Look up the declared parameter name for a given argument index of a declared scheme method.
pub fn declared_param_name(
    callee_path: &str,
    param_idx: usize,
    schemes: &BTreeMap<String, SchemeInfo>,
) -> Option<String> {
    let (owner, method_name) = callee_path.rsplit_once('.')?;
    let info = find_scheme_in_map(owner, schemes)?;
    let method = find_scheme_method(info, method_name)?;
    method.params.get(param_idx).map(|p| p.name.clone())
}

fn find_scheme<'a>(
    owner: &str,
    schemes: &'a BTreeMap<String, SchemeInfo>,
) -> Option<&'a SchemeInfo> {
    find_scheme_in_map(owner, schemes)
}

fn find_scheme_method<'a>(info: &'a SchemeInfo, method: &str) -> Option<&'a SchemeMethodInfo> {
    if let Some(m) = info.methods.iter().find(|m| m.name == method) {
        return Some(m);
    }
    let role = canonical_method_role(method)?;
    info.methods.iter().find(|m| m.role_key.as_deref() == Some(role))
}

fn param_idx(method: &SchemeMethodInfo, name: Option<&str>) -> Option<usize> {
    let target = name?;
    method.params.iter().position(|p| p.name == target)
}

fn bounded(idx: usize, arg_count: usize) -> Option<usize> {
    (idx < arg_count).then_some(idx)
}

fn resolve_declared_schema(
    info: &SchemeInfo,
    method_name: &str,
    arg_count: usize,
) -> ResolvedCallSchema {
    let role = scheme_info_to_role(info);
    let (mut key_idx, mut nonce_idx, mut msg_idx, mut aad_idx, mut tag_idx) =
        (None, None, None, None, None);

    if let (Some(method), Some(roles)) = (find_scheme_method(info, method_name), &info.roles) {
        key_idx = param_idx(method, roles.key.as_deref())
            .or_else(|| param_idx(method, roles.pk.as_deref()))
            .or_else(|| param_idx(method, roles.sk.as_deref()));
        nonce_idx = param_idx(method, roles.nonce.as_deref())
            .or_else(|| param_idx(method, roles.iv.as_deref()));
        msg_idx = param_idx(method, roles.msg.as_deref())
            .or_else(|| param_idx(method, roles.ct.first().map(String::as_str)));
        aad_idx = param_idx(method, roles.aad.as_deref());
        tag_idx = param_idx(method, roles.tag.as_deref())
            .or_else(|| param_idx(method, roles.sig.as_deref()));
    }

    let is_nonce_taking =
        nonce_idx.is_some() || (role == PrimitiveRole::Aead && info.roles.is_none() && arg_count >= 3);
    let is_reusable_key = match role {
        PrimitiveRole::Otp | PrimitiveRole::Hash | PrimitiveRole::Unknown => false,
        PrimitiveRole::SymEnc => is_nonce_taking,
        PrimitiveRole::Aead | PrimitiveRole::Mac | PrimitiveRole::Signature
        | PrimitiveRole::Pke | PrimitiveRole::Kem | PrimitiveRole::Kdf | PrimitiveRole::Prf => true,
    };

    ResolvedCallSchema {
        role,
        key_idx: key_idx.and_then(|i| bounded(i, arg_count)),
        nonce_idx: nonce_idx.and_then(|i| bounded(i, arg_count)),
        msg_idx: msg_idx.and_then(|i| bounded(i, arg_count)),
        aad_idx: aad_idx.and_then(|i| bounded(i, arg_count)),
        tag_idx: tag_idx.and_then(|i| bounded(i, arg_count)),
        is_nonce_taking,
        is_reusable_key,
    }
}

/// Resolve the full call schema for `callee_path` with `arg_count` arguments.
///
/// Declared `schemes` (including `@roles` and type-inferred parameter roles)
/// take precedence over the exact stdlib registry.
pub fn resolve_call_schema(
    callee_path: &str,
    arg_count: usize,
    schemes: &BTreeMap<String, SchemeInfo>,
) -> ResolvedCallSchema {
    let (owner_opt, method) = match callee_path.rsplit_once('.') {
        Some((owner, method)) => (Some(owner), method),
        None => (None, callee_path),
    };
    if let Some(owner) = owner_opt {
        if let Some(info) = find_scheme(owner, schemes) {
            return resolve_declared_schema(info, method, arg_count);
        }
    }

    let method_lc = method.trim().to_ascii_lowercase();
    let role = match owner_opt {
        Some(owner) => match classify_stdlib_owner(owner) {
            PrimitiveRole::Unknown => classify_stdlib_bare_fn(method),
            found => found,
        },
        None => classify_stdlib_bare_fn(callee_path),
    };

    let mut s = ResolvedCallSchema {
        role,
        ..ResolvedCallSchema::unknown()
    };
    match role {
        PrimitiveRole::Aead | PrimitiveRole::SymEnc => {
            let is_aead = role == PrimitiveRole::Aead;
            if !is_aead && matches!(method_lc.as_str(), "senc" | "sdec") && arg_count == 2 {
                (s.msg_idx, s.key_idx) = (Some(0), Some(1));
            } else if arg_count >= 4 {
                (s.key_idx, s.nonce_idx, s.aad_idx, s.msg_idx) =
                    (Some(0), Some(1), Some(2), Some(3));
                (s.is_nonce_taking, s.is_reusable_key) = (true, true);
            } else if arg_count == 3 {
                (s.key_idx, s.nonce_idx, s.msg_idx) = (Some(0), Some(1), Some(2));
                (s.is_nonce_taking, s.is_reusable_key) = (true, true);
            } else if arg_count == 2 {
                (s.key_idx, s.msg_idx, s.is_reusable_key) = (Some(0), Some(1), is_aead);
            }
        }
        PrimitiveRole::Mac => {
            (s.key_idx, s.msg_idx, s.is_reusable_key) =
                (bounded(0, arg_count), bounded(1, arg_count), true);
            if method_lc == "verify" {
                s.tag_idx = bounded(2, arg_count);
            }
        }
        PrimitiveRole::Signature => {
            s.is_reusable_key = true;
            if method_lc == "open_sig" {
                (s.tag_idx, s.key_idx) = (bounded(0, arg_count), bounded(1, arg_count));
            } else {
                (s.key_idx, s.msg_idx) = (bounded(0, arg_count), bounded(1, arg_count));
                if matches!(method_lc.as_str(), "verify" | "verify_sig" | "verifysig" | "ds_verify")
                {
                    s.tag_idx = bounded(2, arg_count);
                }
            }
        }
        PrimitiveRole::Pke | PrimitiveRole::Kem => {
            (s.key_idx, s.msg_idx, s.is_reusable_key) =
                (bounded(0, arg_count), bounded(1, arg_count), true);
        }
        PrimitiveRole::Hash => s.msg_idx = bounded(0, arg_count),
        PrimitiveRole::Kdf | PrimitiveRole::Prf => {
            s.is_reusable_key = true;
            if arg_count >= 2 {
                (s.key_idx, s.msg_idx) = (Some(0), Some(1));
            } else if arg_count == 1 {
                s.msg_idx = Some(0);
            }
        }
        PrimitiveRole::Otp => {
            (s.key_idx, s.msg_idx) = (bounded(0, arg_count), bounded(1, arg_count));
        }
        PrimitiveRole::Unknown => {}
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_stdlib_classification_rejects_substrings_and_user_names() {
        assert_eq!(classify_stdlib_owner("AES_GCM"), PrimitiveRole::Aead);
        assert_eq!(classify_stdlib_owner("std.crypto.AES_GCM"), PrimitiveRole::Aead);
        assert_eq!(classify_stdlib_owner("ChaCha20_Poly1305"), PrimitiveRole::Aead);
        assert_eq!(classify_stdlib_owner("HMAC_SHA256"), PrimitiveRole::Mac);
        assert_eq!(classify_stdlib_owner("Ed25519"), PrimitiveRole::Signature);
        assert_eq!(classify_stdlib_owner("ML_KEM"), PrimitiveRole::Kem);
        assert_eq!(classify_stdlib_owner("RSA_OAEP"), PrimitiveRole::Pke);
        assert_eq!(classify_stdlib_owner("HKDF"), PrimitiveRole::Kdf);
        assert_eq!(classify_stdlib_owner("PRF"), PrimitiveRole::Prf);
        assert_eq!(classify_stdlib_owner("OTP"), PrimitiveRole::Otp);

        for bogus in [
            "Machine", "Stage", "Storage", "Foo_tag", "My_MAC", "MyMacWrapper",
            "aes_custom", "hmac_evil", "MyApp.HMAC_SHA256", "std.evil.HMAC_SHA256",
        ] {
            assert_eq!(classify_stdlib_owner(bogus), PrimitiveRole::Unknown, "{bogus}");
        }
        assert_eq!(classify_stdlib_bare_fn("hmac_evil"), PrimitiveRole::Unknown);
        assert_eq!(classify_stdlib_bare_fn("verify_sig"), PrimitiveRole::Signature);
    }

    #[test]
    fn declared_scheme_overrides_owner_name() {
        let mut schemes = BTreeMap::new();
        schemes.insert("MyMacWrapper".to_string(), SchemeKind::MAC);
        schemes.insert("Opaque".to_string(), SchemeKind::Sig);
        assert_eq!(resolve_owner_role("MyMacWrapper", &schemes), PrimitiveRole::Mac);
        assert_eq!(resolve_owner_role("Mod.Opaque", &schemes), PrimitiveRole::Signature);
        assert_eq!(resolve_owner_role("Undeclared", &schemes), PrimitiveRole::Unknown);
    }
}
