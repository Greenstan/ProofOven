use crate::eval::EvalSession;
use crate::stdlib::math::mod_inv_big;
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};

/// Returns `true` iff `canonical_name` is a migrated Layer-1 self-hosted primitive.
pub fn is_self_hosted_builtin(canonical_name: &str) -> bool {
    matches!(
        canonical_name,
        "HMAC_SHA256"
            | "AES_CTR.encrypt"
            | "AES_CTR.decrypt"
            | "AES_OFB.encrypt"
            | "AES_OFB.decrypt"
            | "AES_CFB.encrypt"
            | "AES_CFB.decrypt"
            | "AES_CMAC.mac"
            | "AES_CMAC.verify"
            | "Shamir.split"
            | "Shamir.reconstruct"
            | "ElGamal.keygen"
            | "ElGamal.encrypt"
            | "ElGamal.decrypt"
            | "Rabin.keygen"
            | "Rabin.eval"
            | "Rabin.invert"
            | "GoldwasserMicali.keygen"
            | "GoldwasserMicali.encrypt"
            | "GoldwasserMicali.decrypt"
            | "Paillier.keygen"
            | "Paillier.encrypt"
            | "Paillier.decrypt"
            | "RSA_OAEP.encrypt"
            | "RSA_OAEP.decrypt"
            | "RSA_PSS.sign"
            | "RSA_PSS.verify"
            | "VDF.eval"
            | "VDF.verify"
            | "VDF.challenge_prime"
            | "TLP.setup"
            | "TLP.lock"
            | "TLP.unlock"
            | "TLP.trapdoor_unlock"
            | "LatticeTLP.setup"
            | "LatticeTLP.lock"
            | "LatticeTLP.unlock"
            | "LatticeTLP.trapdoor_unlock"
            | "AdaptorSig.keygen"
            | "AdaptorSig.gen_statement"
            | "AdaptorSig.pre_sign"
            | "AdaptorSig.pre_verify"
            | "AdaptorSig.adapt"
            | "AdaptorSig.verify"
            | "AdaptorSig.extract"
            | "BroadcastEnc.setup"
            | "BroadcastEnc.keygen"
            | "BroadcastEnc.encrypt"
            | "BroadcastEnc.decrypt"
            | "TraitorTracing.setup"
            | "TraitorTracing.keygen"
            | "TraitorTracing.encrypt"
            | "TraitorTracing.encrypt_index"
            | "TraitorTracing.decrypt"
            | "TraitorTracing.trace_keys"
            | "FROST.keygen"
            | "FROST.nonce_commit"
            | "FROST.sign_share"
            | "FROST.aggregate"
            | "FROST.verify"
            | "IPFE.setup"
            | "IPFE.keygen"
            | "IPFE.encrypt"
            | "IPFE.decrypt"
            | "ABE.setup"
            | "ABE.keygen"
            | "ABE.encrypt"
            | "ABE.decrypt"
            | "PuncturedPRF.keygen"
            | "PuncturedPRF.eval"
            | "PuncturedPRF.puncture"
            | "PuncturedPRF.eval_punctured"
            | "iO.obfuscate"
            | "iO.eval"
            | "iO.check_equiv"
            | "iO.sw_pke_keygen"
            | "iO.sw_pke_encrypt"
            | "iO.sw_pke_decrypt"
            | "PathORAM.init"
            | "PathORAM.access"
            | "ZKP.prove"
            | "ZKP.sim_prove"
            | "ZKP.verify"
            | "SigmaBullets.prove"
            | "SigmaBullets.verify"
            | "SigmaBullets.pedersen_commit"
            | "SigmaBullets.prove_ipa"
            | "SigmaBullets.verify_ipa"
            | "merkle_root"
            | "goldreich_levin_bit"
            | "std.classical.Caesar.encrypt"
            | "std.classical.Caesar.decrypt"
            | "std.classical.Vigenere.encrypt"
            | "std.classical.Vigenere.decrypt"
            | "std.classical.Affine.encrypt"
            | "std.classical.Affine.decrypt"
            | "std.classical.Substitution.encrypt"
            | "std.classical.Substitution.decrypt"
            | "std.classical.Hill.encrypt"
            | "std.classical.Hill.decrypt"
            | "std.classical.OTP.keygen"
            | "std.classical.OTP.encrypt"
            | "std.classical.OTP.decrypt"
            | "std.classical.RailFence.encrypt"
            | "std.classical.RailFence.decrypt"
            | "std.legacy.DoubleDES.encrypt"
            | "std.legacy.DoubleDES.decrypt"
            | "std.legacy.TripleDES.encrypt"
            | "std.legacy.TripleDES.decrypt"
            | "std.legacy.AES_ECB.encrypt"
            | "std.legacy.AES_ECB.decrypt"
            | "std.legacy.AES_CBC_NoMAC.encrypt"
            | "std.legacy.AES_CBC_NoMAC.decrypt"
            | "std.legacy.CBC_MAC.mac"
            | "std.legacy.TextbookRSA.encrypt"
            | "std.legacy.TextbookRSA.decrypt"
    )
}

/// Direct dispatch to the exact prior Rust implementation (used under `SelfHostedMode::RustReference`).
pub fn call_rust_reference(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    // LatticeTLP is natively Layer-1 `.oven` from day 1 (no legacy Layer-0 Rust implementation);
    // delegate RustReference mode to the canonical Layer-1 module for parity callers.
    if canonical_name.starts_with("LatticeTLP.") {
        return call(canonical_name, pos_args, named_args, session);
    }
    if let Some(r) = crate::stdlib::crypto::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) =
        crate::stdlib::pk_sym_extra::call(canonical_name, pos_args, named_args, session)
    {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::frontier::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::math::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::legacy::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    None
}

// ===========================================================================
// Layer-1 Runtime Dispatch (Routes to Embedded Compiled `.oven` Modules)
// ===========================================================================

pub(super) fn find_named<'a>(named_args: &'a [(String, Value)], key: &str) -> Option<&'a Value> {
    named_args.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

pub(super) fn extract_rsa_pk_fields(val: &Value, fn_name: &str) -> Result<(Value, Value, Value), String> {
    let Value::Map(m) = val else {
        return Err(format!("{fn_name} expects pk Map {{ n, e, bits? }}"));
    };
    let n = value_to_bigint(
        m.get("n")
            .ok_or_else(|| format!("{fn_name}: pk missing field 'n'"))?,
    )?;
    let e = value_to_bigint(
        m.get("e")
            .ok_or_else(|| format!("{fn_name}: pk missing field 'e'"))?,
    )?;
    if n <= BigInt::one() || e <= BigInt::one() || e >= n {
        return Err(format!("{fn_name}: invalid RSA public key (n, e)"));
    }
    let n_bits = n.bits() as usize;
    let bits = match m.get("bits") {
        Some(v) => {
            let b = v.as_i128()?;
            if b <= 0 {
                return Err(format!("{fn_name}: invalid pk.bits"));
            }
            (b as usize).max(n_bits)
        }
        None => n_bits,
    };
    Ok((
        bigint_to_value(n),
        bigint_to_value(e),
        Value::Int(bits as i128),
    ))
}

pub(super) fn extract_rsa_sk_fields(
    val: &Value,
    fn_name: &str,
) -> Result<(Value, Value, Value, Value, Value, Value), String> {
    let Value::Map(m) = val else {
        return Err(format!("{fn_name} expects sk Map {{ n, d, ... }}"));
    };
    let n = value_to_bigint(
        m.get("n")
            .ok_or_else(|| format!("{fn_name}: sk missing field 'n'"))?,
    )?;
    let d = value_to_bigint(
        m.get("d")
            .ok_or_else(|| format!("{fn_name}: sk missing field 'd'"))?,
    )?;
    if n <= BigInt::one() || d <= BigInt::zero() {
        return Err(format!("{fn_name}: invalid RSA secret key (n, d)"));
    }
    let n_bits = n.bits() as usize;
    let bits = match m.get("bits") {
        Some(v) => {
            let b = v.as_i128()?;
            if b <= 0 {
                return Err(format!("{fn_name}: invalid sk.bits"));
            }
            (b as usize).max(n_bits)
        }
        None => n_bits,
    };
    let (has_crt, p_val, q_val) = match (m.get("p"), m.get("q")) {
        (Some(pv), Some(qv)) => {
            let p = value_to_bigint(pv)?;
            let q = value_to_bigint(qv)?;
            if p > BigInt::one()
                && q > BigInt::one()
                && (&p * &q) == n
                && mod_inv_big(&q, &p).is_ok()
            {
                (true, bigint_to_value(p), bigint_to_value(q))
            } else {
                (false, Value::Int(0), Value::Int(0))
            }
        }
        _ => (false, Value::Int(0), Value::Int(0)),
    };
    Ok((
        bigint_to_value(n),
        bigint_to_value(d),
        Value::Int(bits as i128),
        Value::Bool(has_crt),
        p_val,
        q_val,
    ))
}

pub(super) fn curve_name_from_arg(v: Option<&Value>) -> Result<&'static str, String> {
    let unsupported = |name: &str| {
        format!("ElGamal.keygen: unsupported curve '{name}' (supported: Ristretto255, P256)")
    };
    match v {
        None => Ok("Ristretto255"),
        Some(Value::Map(m)) => match m.get("__name") {
            Some(Value::Str(name)) if name == "P256" => Ok("P256"),
            Some(Value::Str(name)) if name == "Ristretto255" => Ok("Ristretto255"),
            Some(Value::Str(name)) => Err(unsupported(name)),
            _ => Err(
                "ElGamal.keygen: expected a curve namespace (Ristretto255 or P256)".to_string(),
            ),
        },
        Some(Value::Str(name)) => match name.as_str() {
            "P256" => Ok("P256"),
            "Ristretto255" => Ok("Ristretto255"),
            other => Err(unsupported(other)),
        },
        Some(other) => Err(format!(
            "ElGamal.keygen: expected a curve namespace (Ristretto255 or P256), got {}",
            other.type_name()
        )),
    }
}

pub fn call(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    if let Some(res) = super::dispatch_core::call(canonical_name, pos_args, named_args, session) {
        return Some(res);
    }
    if let Some(res) =
        super::dispatch_frontier_modes::call(canonical_name, pos_args, named_args, session)
    {
        return Some(res);
    }
    if let Some(res) =
        super::dispatch_frontier_adv::call(canonical_name, pos_args, named_args, session)
    {
        return Some(res);
    }
    if let Some(res) = super::dispatch_oram_zk::call(canonical_name, pos_args, named_args, session)
    {
        return Some(res);
    }
    super::dispatch_legacy_pq::call(canonical_name, pos_args, named_args, session)
}
