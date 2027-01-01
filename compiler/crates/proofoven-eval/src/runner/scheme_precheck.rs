use super::scheme_auto::SchemeAutoResult;
use super::scheme_helpers::{
    check_params_sampleable, collect_verify_aux_params, find_method_by_role, method_is_callable,
    require_callable_method,
};
use crate::eval::EvalSession;
use proofoven_ir::schemes::{InferredRoles, SchemeInfo, SchemeKind};

pub(super) fn precheck_scheme_testability(
    base: &EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    roles: &InferredRoles,
) -> Result<(), SchemeAutoResult> {
    let map_untestable = |e: String| SchemeAutoResult::SkipUntestable(e);
    match kind {
        SchemeKind::SymEnc | SchemeKind::BlockCipher => {
            let enc = require_callable_method(base, scheme, "encrypt")?;
            let dec = require_callable_method(base, scheme, "decrypt")?;
            if roles.msg.is_none() || (roles.ct.is_empty() && !dec.is_alias) {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` missing msg/ct roles",
                    scheme.qualified_name
                )));
            }
            let kg = find_method_by_role(scheme, "keygen")
                .filter(|m| !m.is_alias && method_is_callable(base, scheme, m));
            let mut skip: Vec<&str> = Vec::new();
            if let Some(kg_m) = kg {
                check_params_sampleable(scheme, kg_m, &[], base).map_err(map_untestable)?;
                if let Some(ref k_name) = roles.key {
                    skip.push(k_name.as_str());
                }
            }
            check_params_sampleable(scheme, enc, &skip, base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::PKE => {
            let kg = require_callable_method(base, scheme, "keygen")?;
            let enc = require_callable_method(base, scheme, "encrypt")?;
            let _dec = require_callable_method(base, scheme, "decrypt")?;
            let (Some(pk_name), Some(_sk_name), Some(_msg_name)) =
                (roles.pk.as_deref(), roles.sk.as_deref(), roles.msg.as_deref())
            else {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (PKE) missing pk/sk/msg roles",
                    scheme.qualified_name
                )));
            };
            if roles.ct.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (PKE) missing ct role",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, kg, &[], base).map_err(map_untestable)?;
            check_params_sampleable(scheme, enc, &[pk_name], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::KEM => {
            let kg = require_callable_method(base, scheme, "keygen")?;
            let encaps = require_callable_method(base, scheme, "encapsulate")?;
            let _decaps = require_callable_method(base, scheme, "decapsulate")?;
            let (Some(pk_name), Some(_sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (KEM) missing pk/sk roles",
                    scheme.qualified_name
                )));
            };
            if roles.ct.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (KEM) missing ct role",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, kg, &[], base).map_err(map_untestable)?;
            check_params_sampleable(scheme, encaps, &[pk_name], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Sig => {
            let kg = require_callable_method(base, scheme, "keygen")?;
            let sign = require_callable_method(base, scheme, "sign")?;
            let verify = require_callable_method(base, scheme, "verify")?;
            let (Some(pk_name), Some(sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Sig) missing pk/sk roles",
                    scheme.qualified_name
                )));
            };
            let mut excluded: Vec<&str> = vec![pk_name];
            for s in &roles.shared {
                excluded.push(s.as_str());
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let sig_params = collect_verify_aux_params(verify, &excluded, roles.sig.as_deref());
            if sig_params.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Sig) missing sig parameter in verify",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, kg, &[], base).map_err(map_untestable)?;
            check_params_sampleable(scheme, sign, &[sk_name], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::MAC => {
            let tag_fn = require_callable_method(base, scheme, "tag")?;
            let verify = require_callable_method(base, scheme, "verify")?;
            let kg = find_method_by_role(scheme, "keygen")
                .filter(|m| !m.is_alias && method_is_callable(base, scheme, m));
            let mut skip: Vec<&str> = Vec::new();
            if let Some(kg_m) = kg {
                check_params_sampleable(scheme, kg_m, &[], base).map_err(map_untestable)?;
                if let Some(ref k_name) = roles.key {
                    skip.push(k_name.as_str());
                }
            }
            let mut excluded: Vec<&str> = roles.shared.iter().map(String::as_str).collect();
            if let Some(k) = roles.key.as_deref() {
                excluded.push(k);
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let tag_params = collect_verify_aux_params(verify, &excluded, roles.tag.as_deref());
            if tag_params.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (MAC) missing tag parameter in verify",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, tag_fn, &skip, base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Hash => {
            let hash_fn = require_callable_method(base, scheme, "hash")?;
            check_params_sampleable(scheme, hash_fn, &[], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Codec => {
            let enc = require_callable_method(base, scheme, "encode")?;
            let dec = require_callable_method(base, scheme, "decode")?;
            if roles.msg.is_none() || (roles.ct.is_empty() && !dec.is_alias) {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Codec) missing input/encoded roles",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, enc, &[], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Commitment => {
            let commit = require_callable_method(base, scheme, "commit")?;
            let _opener = find_method_by_role(scheme, "open")
                .or_else(|| find_method_by_role(scheme, "verify"))
                .filter(|m| method_is_callable(base, scheme, m))
                .ok_or_else(|| {
                    SchemeAutoResult::SkipUntestable(format!(
                        "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Commitment) missing callable open/verify method",
                        scheme.qualified_name
                    ))
                })?;
            if roles.ct.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Commitment) missing commitment parameter in open/verify",
                    scheme.qualified_name
                )));
            }
            let setup = find_method_by_role(scheme, "setup")
                .or_else(|| find_method_by_role(scheme, "keygen"))
                .filter(|m| !m.is_alias && method_is_callable(base, scheme, m));
            let mut skip: Vec<&str> = Vec::new();
            if let Some(setup_m) = setup {
                check_params_sampleable(scheme, setup_m, &[], base).map_err(map_untestable)?;
                if let Some(ref k_name) = roles.key {
                    skip.push(k_name.as_str());
                }
            }
            check_params_sampleable(scheme, commit, &skip, base).map_err(map_untestable)?;
            Ok(())
        }
    }
}
