//! Shared canonical primitive parameter schemas and argument-resolution helpers.
//!
//! Single source of truth across `ir_model.rs`, `infoflow.rs`, `trace_equiv.rs`,
//! and `symbolic_msr.rs` so named-argument reordering (`FAM-10`) cannot cause
//! divergent security verdicts across ProofOven's analyzers.

use proofoven_syntax::{CallArg, Expr};
use std::collections::{BTreeMap, BTreeSet};

use crate::scheme_roles::{classify_stdlib_owner, resolve_owner_role, PrimitiveRole};
use crate::schemes::SchemeKind;

struct ParamSlot {
    canonical: &'static str,
    aliases: &'static [&'static str],
}

const SLOT_MSG: ParamSlot = ParamSlot {
    canonical: "msg",
    aliases: &["msg", "plaintext", "pt", "m"],
};
const SLOT_CT: ParamSlot = ParamSlot {
    canonical: "ct",
    aliases: &["ct", "ciphertext", "c"],
};
const SLOT_KEY: ParamSlot = ParamSlot {
    canonical: "key",
    aliases: &["key", "k"],
};
const SLOT_NONCE: ParamSlot = ParamSlot {
    canonical: "nonce",
    aliases: &["nonce", "iv", "n"],
};
const SLOT_AD: ParamSlot = ParamSlot {
    canonical: "ad",
    aliases: &["ad", "aad"],
};
const SLOT_PK: ParamSlot = ParamSlot {
    canonical: "pk",
    aliases: &["pk", "pubkey", "key"],
};
const SLOT_SK: ParamSlot = ParamSlot {
    canonical: "sk",
    aliases: &["sk", "seckey", "key"],
};
const SLOT_HMAC_MSG: ParamSlot = ParamSlot {
    canonical: "msg",
    aliases: &["msg", "m", "data", "input"],
};
const SLOT_SIGN_SK: ParamSlot = ParamSlot {
    canonical: "sk",
    aliases: &["sk", "key"],
};
const SLOT_SIGN_MSG: ParamSlot = ParamSlot {
    canonical: "msg",
    aliases: &["msg", "m"],
};
const SLOT_VRFY_PK: ParamSlot = ParamSlot {
    canonical: "pk",
    aliases: &["pk", "vk"],
};
const SLOT_SIG: ParamSlot = ParamSlot {
    canonical: "sig",
    aliases: &["sig", "signature"],
};
const SLOT_TAG: ParamSlot = ParamSlot {
    canonical: "tag",
    aliases: &["tag", "mac", "t"],
};
const SLOT_LEFT: ParamSlot = ParamSlot {
    canonical: "left",
    aliases: &["left"],
};
const SLOT_RIGHT: ParamSlot = ParamSlot {
    canonical: "right",
    aliases: &["right"],
};
const SLOT_XOR_LHS: ParamSlot = ParamSlot {
    canonical: "lhs",
    aliases: &["lhs", "a", "x", "left"],
};
const SLOT_XOR_RHS: ParamSlot = ParamSlot {
    canonical: "rhs",
    aliases: &["rhs", "b", "y", "right"],
};
const SLOT_DECLASSIFY_VAL: ParamSlot = ParamSlot {
    canonical: "value",
    aliases: &["value", "x", "v", "expr"],
};

const SENC_2: &[&[ParamSlot]] = &[&[SLOT_MSG, SLOT_KEY]];
const SDEC_2: &[&[ParamSlot]] = &[&[SLOT_CT, SLOT_KEY]];
const SENC_FLEX: &[&[ParamSlot]] = &[
    &[SLOT_MSG, SLOT_KEY],
    &[SLOT_KEY, SLOT_NONCE, SLOT_MSG],
    &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_MSG],
];
const SDEC_FLEX: &[&[ParamSlot]] = &[
    &[SLOT_CT, SLOT_KEY],
    &[SLOT_KEY, SLOT_NONCE, SLOT_CT],
    &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_CT],
];
const AEAD_ENC_34: &[&[ParamSlot]] = &[
    &[SLOT_KEY, SLOT_NONCE, SLOT_MSG],
    &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_MSG],
];
const AEAD_DEC_34: &[&[ParamSlot]] = &[
    &[SLOT_KEY, SLOT_NONCE, SLOT_CT],
    &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_CT],
];
const ENCRYPT_234: &[&[ParamSlot]] = &[
    &[SLOT_KEY, SLOT_MSG],
    &[SLOT_KEY, SLOT_NONCE, SLOT_MSG],
    &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_MSG],
];
const DECRYPT_234: &[&[ParamSlot]] = &[
    &[SLOT_KEY, SLOT_CT],
    &[SLOT_KEY, SLOT_NONCE, SLOT_CT],
    &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_CT],
];
const PKE_ENC: &[&[ParamSlot]] = &[&[SLOT_PK, SLOT_MSG]];
const PKE_DEC: &[&[ParamSlot]] = &[&[SLOT_SK, SLOT_CT]];
const HMAC_2: &[&[ParamSlot]] = &[&[SLOT_KEY, SLOT_HMAC_MSG]];
const SIGN_2: &[&[ParamSlot]] = &[&[SLOT_SIGN_SK, SLOT_SIGN_MSG]];
const VERIFY_3: &[&[ParamSlot]] = &[&[SLOT_VRFY_PK, SLOT_SIGN_MSG, SLOT_SIG]];
const MAC_VERIFY_3: &[&[ParamSlot]] = &[&[SLOT_KEY, SLOT_HMAC_MSG, SLOT_TAG]];
const OPEN_SIG_2: &[&[ParamSlot]] = &[&[SLOT_SIG, SLOT_VRFY_PK]];
const DIFF_2: &[&[ParamSlot]] = &[&[SLOT_LEFT, SLOT_RIGHT]];
const XOR_2: &[&[ParamSlot]] = &[&[SLOT_XOR_LHS, SLOT_XOR_RHS]];
const DECLASSIFY_1: &[&[ParamSlot]] = &[&[SLOT_DECLASSIFY_VAL]];

fn primitive_tail_lower(fname: &str) -> String {
    fname.rsplit('.').next().unwrap_or(fname).to_ascii_lowercase()
}

fn is_hash_name(tail_lc: &str) -> bool {
    matches!(tail_lc, "sha256" | "h" | "hash" | "blake3")
}

/// Classification for `verify` / `verify_sig` / `MAC.verify` callables.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyKind {
    Signature,
    Mac,
    Unknown,
}

/// Disambiguate signature vs MAC `verify` calls by callee name and exact stdlib owner.
///
/// Undeclared user identifiers (e.g. `Machine.verify`, `Foo_tag.verify`,
/// `MyMacWrapper.verify`) return [`VerifyKind::Unknown`]. Prefer
/// [`classify_verify_owner_with_schemes`] when declared schemes are in scope.
pub fn classify_verify_owner(fname: &str) -> VerifyKind {
    let tail_lc = primitive_tail_lower(fname);
    if matches!(tail_lc.as_str(), "verifysig" | "verify_sig" | "ds_verify") {
        return VerifyKind::Signature;
    }
    if tail_lc != "verify" {
        return VerifyKind::Unknown;
    }
    let Some((owner, _)) = fname.rsplit_once('.') else {
        return VerifyKind::Unknown;
    };
    match classify_stdlib_owner(owner) {
        PrimitiveRole::Mac => VerifyKind::Mac,
        PrimitiveRole::Signature => VerifyKind::Signature,
        _ => VerifyKind::Unknown,
    }
}

/// Disambiguate signature vs MAC `verify` calls using declared `schemes` FIRST,
/// then exact stdlib owner lookup.
pub fn classify_verify_owner_with_schemes(
    fname: &str,
    schemes: &BTreeMap<String, SchemeKind>,
) -> VerifyKind {
    let tail_lc = primitive_tail_lower(fname);
    if matches!(tail_lc.as_str(), "verifysig" | "verify_sig" | "ds_verify") {
        return VerifyKind::Signature;
    }
    if tail_lc != "verify" {
        return VerifyKind::Unknown;
    }
    let Some((owner, _)) = fname.rsplit_once('.') else {
        return VerifyKind::Unknown;
    };
    match resolve_owner_role(owner, schemes) {
        PrimitiveRole::Mac => VerifyKind::Mac,
        PrimitiveRole::Signature => VerifyKind::Signature,
        _ => VerifyKind::Unknown,
    }
}

fn primitive_schemas_inner(
    fname: &str,
    aead_flex_senc: bool,
) -> Option<&'static [&'static [ParamSlot]]> {
    let tail_lc = primitive_tail_lower(fname);
    match tail_lc.as_str() {
        "senc" => Some(if aead_flex_senc { SENC_FLEX } else { SENC_2 }),
        "sdec" => Some(if aead_flex_senc { SDEC_FLEX } else { SDEC_2 }),
        "aead_enc" | "aead_encrypt" | "aes_gcm_enc" => Some(AEAD_ENC_34),
        "aead_dec" | "aead_decrypt" | "aes_gcm_dec" => Some(AEAD_DEC_34),
        "encrypt" | "aes_encrypt" | "chacha_encrypt" | "xchacha_encrypt" => Some(ENCRYPT_234),
        "decrypt" => Some(DECRYPT_234),
        "pke_enc" | "aenc" => Some(PKE_ENC),
        "pke_dec" | "adec" => Some(PKE_DEC),
        "hmac" | "hmac_sha256" | "kdf" | "hkdf" | "mac" | "cmac" | "gmac" | "prf" => Some(HMAC_2),
        "sign" | "ds_sign" => Some(SIGN_2),
        "verifysig" | "verify_sig" | "ds_verify" => Some(VERIFY_3),
        "verify" => match classify_verify_owner(fname) {
            VerifyKind::Signature => Some(VERIFY_3),
            VerifyKind::Mac => Some(MAC_VERIFY_3),
            VerifyKind::Unknown => None,
        },
        "open_sig" => Some(OPEN_SIG_2),
        "diff" => Some(DIFF_2),
        "xor_bytes" => Some(XOR_2),
        "declassify" => Some(DECLASSIFY_1),
        _ => None,
    }
}

fn resolve_call_args_inner<'a>(
    fname: &str,
    args: &'a [CallArg],
    aead_flex_senc: bool,
) -> Result<Vec<&'a Expr>, String> {
    let tail_lc = primitive_tail_lower(fname);
    if is_hash_name(&tail_lc) {
        if args.is_empty() {
            return Err(format!("{fname} expects at least 1 argument, got 0"));
        }
        let has_named = args.iter().any(|a| a.name.is_some());
        if !has_named {
            return Ok(args.iter().map(|a| &a.value.node).collect());
        }
        if args.len() != 1 {
            return Err(format!(
                "{fname} only supports a named argument in 1-arg form, got {} args",
                args.len()
            ));
        }
        let label = args[0].name.as_deref().unwrap_or("");
        if SLOT_HMAC_MSG.aliases.contains(&label) {
            return Ok(vec![&args[0].value.node]);
        }
        return Err(format!("unknown named argument `{label}` for `{fname}`"));
    }

    let Some(schemas) = primitive_schemas_inner(fname, aead_flex_senc) else {
        if let Some(bad) = args.iter().find_map(|a| a.name.as_deref()) {
            return Err(format!(
                "named argument `{bad}` is not supported for `{fname}`"
            ));
        }
        return Ok(args.iter().map(|a| &a.value.node).collect());
    };

    // Check positional-after-named regardless of arity.
    let mut saw_named = false;
    let mut seen_labels = BTreeSet::new();
    for a in args {
        if let Some(label) = &a.name {
            saw_named = true;
            if !seen_labels.insert(label.clone()) {
                return Err(format!(
                    "duplicate named argument `{label}` in call to `{fname}`"
                ));
            }
            let known_any = schemas
                .iter()
                .flat_map(|s| s.iter())
                .any(|slot| slot.aliases.contains(&label.as_str()));
            if !known_any {
                return Err(format!("unknown named argument `{label}` for `{fname}`"));
            }
        } else if saw_named {
            return Err(format!(
                "positional argument after named argument in call to `{fname}`"
            ));
        }
    }

    let arity_matches: Vec<&[ParamSlot]> = schemas
        .iter()
        .copied()
        .filter(|s| s.len() == args.len())
        .collect();
    if arity_matches.is_empty() {
        let valid: Vec<String> = schemas.iter().map(|s| s.len().to_string()).collect();
        return Err(format!(
            "{fname} expects {} argument(s), got {}",
            valid.join(" or "),
            args.len()
        ));
    }

    let has_named = saw_named;
    let has_pos = args.iter().any(|a| a.name.is_none());
    let mut valid_resolutions: Vec<Vec<&'a Expr>> = Vec::new();
    let mut last_err: Option<String> = None;

    for schema in arity_matches {
        let mut filled: Vec<Option<&'a Expr>> = vec![None; schema.len()];
        let mut err: Option<String> = None;
        for (i, a) in args.iter().enumerate() {
            if let Some(label) = &a.name {
                let Some(slot_idx) = schema
                    .iter()
                    .position(|slot| slot.aliases.contains(&label.as_str()))
                else {
                    err = Some(format!(
                        "named argument `{label}` is invalid for {}-arg `{fname}`",
                        schema.len()
                    ));
                    break;
                };
                if filled[slot_idx].is_some() {
                    err = Some(format!(
                        "duplicate argument for parameter `{}` (`{label}`) in call to `{fname}`",
                        schema[slot_idx].canonical
                    ));
                    break;
                }
                filled[slot_idx] = Some(&a.value.node);
            } else {
                filled[i] = Some(&a.value.node);
            }
        }
        if err.is_none() {
            if let Some(missing_idx) = filled.iter().position(|x| x.is_none()) {
                err = Some(format!(
                    "missing required argument `{}` in call to `{fname}`",
                    schema[missing_idx].canonical
                ));
            }
        }
        match err {
            None => valid_resolutions.push(filled.into_iter().map(Option::unwrap).collect()),
            Some(msg) => last_err = Some(msg),
        }
    }

    if valid_resolutions.len() == 1 {
        return Ok(valid_resolutions.remove(0));
    }
    if valid_resolutions.len() > 1 && has_named && has_pos {
        return Err(format!(
            "ambiguous mixed positional and named arguments in call to `{fname}`"
        ));
    }
    if let Some(res) = valid_resolutions.into_iter().next() {
        return Ok(res);
    }
    Err(last_err.unwrap_or_else(|| format!("invalid arguments in call to `{fname}`")))
}

/// Resolve positional and named call arguments for a supported symbolic
/// primitive into canonical parameter order (`senc`/`sdec` strictly 2-arg).
pub fn resolve_call_args<'a>(fname: &str, args: &'a [CallArg]) -> Result<Vec<&'a Expr>, String> {
    resolve_call_args_inner(fname, args, false)
}

/// Resolve positional and named call arguments into canonical parameter order,
/// also accepting 3-arg `(key, nonce, msg)` and 4-arg `(key, nonce, ad, msg)`
/// forms for `senc`/`sdec` as supported by `trace_equiv.rs`, `symbolic_msr.rs`,
/// and `infoflow.rs`.
pub fn resolve_call_args_aead_flex<'a>(
    fname: &str,
    args: &'a [CallArg],
) -> Result<Vec<&'a Expr>, String> {
    resolve_call_args_inner(fname, args, true)
}

/// Canonical key-argument index(es) for a hiding primitive AFTER
/// `resolve_call_args` / `resolve_call_args_aead_flex`.
///
/// Returns `None` for non-hiding primitives (including decryption/opening).
pub fn hiding_key_arg_indices(fname: &str, arity: usize) -> Option<&'static [usize]> {
    const IDX_0: &[usize] = &[0];
    const IDX_1: &[usize] = &[1];
    let tail_lc = primitive_tail_lower(fname);
    match tail_lc.as_str() {
        "senc" => match arity {
            2 => Some(IDX_1),
            3 | 4 => Some(IDX_0),
            _ => None,
        },
        "encrypt" | "aes_encrypt" | "chacha_encrypt" | "xchacha_encrypt" | "aead_enc"
        | "aead_encrypt" | "aes_gcm_enc" => {
            if (2..=4).contains(&arity) {
                Some(IDX_0)
            } else {
                None
            }
        }
        "hmac" | "hmac_sha256" | "kdf" | "hkdf" | "mac" | "cmac" | "gmac" | "prf" => {
            if arity >= 2 {
                Some(IDX_0)
            } else {
                None
            }
        }
        "pke_enc" | "aenc" => {
            if arity == 2 {
                Some(IDX_0)
            } else {
                None
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod classify_verify_owner_tests {
    use super::{classify_verify_owner, classify_verify_owner_with_schemes, VerifyKind};
    use crate::schemes::SchemeKind;
    use std::collections::BTreeMap;

    #[test]
    fn exact_verify_owner_avoids_substring_false_positives() {
        assert_eq!(classify_verify_owner("Machine.verify"), VerifyKind::Unknown);
        assert_eq!(classify_verify_owner("Stage.verify"), VerifyKind::Unknown);
        assert_eq!(classify_verify_owner("Storage.verify"), VerifyKind::Unknown);
        assert_eq!(classify_verify_owner("Foo_tag.verify"), VerifyKind::Unknown);
        assert_eq!(classify_verify_owner("MyMacWrapper.verify"), VerifyKind::Unknown);
        assert_eq!(classify_verify_owner("My_MAC.verify"), VerifyKind::Unknown);
        assert_eq!(classify_verify_owner("HMAC_SHA256.verify"), VerifyKind::Mac);
        assert_eq!(classify_verify_owner("Poly1305.verify"), VerifyKind::Mac);
        assert_eq!(classify_verify_owner("Ed25519.verify"), VerifyKind::Signature);

        let mut schemes = BTreeMap::new();
        schemes.insert("Foo".to_string(), SchemeKind::MAC);
        schemes.insert("MyMacWrapper".to_string(), SchemeKind::MAC);
        schemes.insert("CustomSigner".to_string(), SchemeKind::Sig);
        assert_eq!(classify_verify_owner_with_schemes("Foo.verify", &schemes), VerifyKind::Mac);
        assert_eq!(
            classify_verify_owner_with_schemes("MyMacWrapper.verify", &schemes),
            VerifyKind::Mac
        );
        assert_eq!(
            classify_verify_owner_with_schemes("CustomSigner.verify", &schemes),
            VerifyKind::Signature
        );
    }
}
