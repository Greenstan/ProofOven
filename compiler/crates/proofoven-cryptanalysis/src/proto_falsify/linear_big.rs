use crate::witness::AttackWitness;
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::type_canon::CanonType;

use super::bruteforce_helpers::{
    is_bare_scalar_zmod_helper,
    make_ordered_args,
    resolve_key_msg_indices,
};
use super::driver::CandidateFn;
use super::eval_session::{CA_EVAL_MAX_STEPS, CallFailure, ProbeRng, call_fn_with_budget};
use super::key_reuse_match::value_message_bytes;
use super::keyspace::sample_probe_value;
use super::linear_scalar::{probe_linear_scalar, scalar_spec};
use super::linear_vector::{build_linear_witness, probe_linear_vector_1arg};

fn value_to_big_bits(v: &Value, canon: &CanonType) -> Option<(num_bigint::BigUint, usize)> {
    use num_bigint::BigUint;
    let width_bits = match canon {
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w > 64 && *w <= 512 => *w as usize,
        CanonType::Array(elem, Some(len))
            if matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
                && *len >= 2
                && *len <= 64 =>
        {
            (*len as usize) * 8
        }
        CanonType::Bytes => match v {
            Value::Bytes(bs) | Value::Bits { bytes: bs, .. } if bs.len() >= 2 && bs.len() <= 64 => {
                bs.len() * 8
            }
            _ => return None,
        },
        _ => return None,
    };
    let n = match v {
        Value::Bytes(bs) | Value::Bits { bytes: bs, .. } => BigUint::from_bytes_be(bs),
        Value::BigInt(bi) => bi.to_biguint()?,
        Value::Int(i) if *i >= 0 => BigUint::from(*i as u128),
        Value::List(xs) => {
            let mut bs = Vec::with_capacity(xs.len());
            for x in xs {
                match x {
                    Value::Byte(b) => bs.push(*b),
                    Value::Int(i) if (0..=255).contains(i) => bs.push(*i as u8),
                    _ => return None,
                }
            }
            BigUint::from_bytes_be(&bs)
        }
        _ => return None,
    };
    Some((n, width_bits))
}

fn probe_big_xor_add_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: usize,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    use num_bigint::BigUint;
    use num_traits::Zero;

    let msg_canon = &cand.param_canons[msg_idx];
    let key_canon = &cand.param_canons[key_idx];
    let supported = |c: &CanonType| {
        matches!(c, CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w > 64 && *w <= 512)
            || matches!(c, CanonType::Bytes)
            || matches!(
                c,
                CanonType::Array(elem, Some(len))
                    if matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
                        && *len >= 2
                        && *len <= 64
            )
    };
    if !supported(msg_canon) || !supported(key_canon) {
        return Ok(None);
    }

    let mut oracle_key_val: Option<Value> = None;
    if let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        oracle_key_val = match call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
            Ok(v) => Some(v),
            Err(CallFailure::ShapeMismatch) => None,
            Err(e) => return Err(e),
        };
    }
    if oracle_key_val.is_none() {
        oracle_key_val = sample_probe_value(key_canon, rng.next(), None);
    }
    let Some(oracle_key_val) = oracle_key_val else {
        return Ok(None);
    };

    let mut pairs = Vec::with_capacity(4);
    let mut width_bits: Option<usize> = None;
    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    for _ in 0..4 {
        let Some(pt_val) = sample_probe_value(msg_canon, rng.next(), None) else {
            return Ok(None);
        };
        let Some((pt_num, wb)) = value_to_big_bits(&pt_val, msg_canon) else {
            return Ok(None);
        };
        if let Some(prev) = width_bits {
            if prev != wb {
                return Ok(None);
            }
        } else {
            width_bits = Some(wb);
        }
        let Some(args) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt_val.clone(),
            Some(oracle_key_val.clone()),
        ) else {
            return Ok(None);
        };
        queries += 1;
        data_bytes += value_message_bytes(&pt_val);
        let ct_val = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
        let Some((ct_num, _)) = value_to_big_bits(&ct_val, msg_canon) else {
            return Ok(None);
        };
        pairs.push((pt_num, ct_num));
    }
    let Some(w) = width_bits else {
        return Ok(None);
    };
    let modulus = BigUint::from(1u8) << w;

    // Model 1: wide fixed-key XOR `c = p xor k` (`DEEP-AUX-05`, e.g. `Bits(128)`).
    let k_xor = &pairs[0].0 ^ &pairs[0].1;
    if !k_xor.is_zero() && pairs.iter().all(|(p, c)| (p ^ &k_xor) == *c) {
        let trials = 4usize;
        let mut hits = 0usize;
        for _ in 0..trials {
            let Some(pt_val) = sample_probe_value(msg_canon, rng.next(), None) else {
                break;
            };
            let Some((pt_num, wb)) = value_to_big_bits(&pt_val, msg_canon) else {
                break;
            };
            if wb != w {
                break;
            }
            let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                Some(key_idx),
                pt_val.clone(),
                Some(oracle_key_val.clone()),
            ) else {
                break;
            };
            queries += 1;
            data_bytes += value_message_bytes(&pt_val);
            let ct_val = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
            let Some((ct_num, _)) = value_to_big_bits(&ct_val, msg_canon) else {
                break;
            };
            if ct_num != pt_num && (&pt_num ^ &k_xor) == ct_num {
                hits += 1;
            }
        }
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            let key_label = format!("0x{}", k_xor.to_str_radix(16));
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Linear XOR-key cipher `{}`{} broken by known-plaintext key recovery: solved k = ct xor pt = {key_label} ({w}-bit) from randomized pairs; re-verified on fresh random inputs ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name,
                    cand.scheme_note()
                ),
                format!("key={key_label}"),
                vec![
                    format!("Solve {w}-bit XOR key k = ct xor pt = {key_label} from random known-plaintext pair"),
                    format!("Re-executed {trials} fresh random plaintexts: XOR model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace fixed-key XOR with an AEAD cipher with unique nonces (e.g. AES-256-GCM or ChaCha20-Poly1305).",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }

    // Model 2: wide fixed-key modular addition `c = (p + k) mod 2^w`.
    let k_add = (&pairs[0].1 + &modulus - (&pairs[0].0 % &modulus)) % &modulus;
    if !k_add.is_zero() && pairs.iter().all(|(p, c)| (p + &k_add) % &modulus == *c) {
        let trials = 4usize;
        let mut hits = 0usize;
        for _ in 0..trials {
            let Some(pt_val) = sample_probe_value(msg_canon, rng.next(), None) else {
                break;
            };
            let Some((pt_num, wb)) = value_to_big_bits(&pt_val, msg_canon) else {
                break;
            };
            if wb != w {
                break;
            }
            let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                Some(key_idx),
                pt_val.clone(),
                Some(oracle_key_val.clone()),
            ) else {
                break;
            };
            queries += 1;
            data_bytes += value_message_bytes(&pt_val);
            let ct_val = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
            let Some((ct_num, _)) = value_to_big_bits(&ct_val, msg_canon) else {
                break;
            };
            if ct_num != pt_num && (&pt_num + &k_add) % &modulus == ct_num {
                hits += 1;
            }
        }
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            let key_label = format!("0x{}", k_add.to_str_radix(16));
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Linear additive-shift cipher `{}`{} broken by known-plaintext key recovery: solved k = ct - pt = {key_label} (mod 2^{w}); re-verified on fresh random inputs ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name,
                    cand.scheme_note()
                ),
                format!("key={key_label}"),
                vec![
                    format!("Solve {w}-bit additive key k = (ct - pt) mod 2^{w} = {key_label} from random known-plaintext pair"),
                    format!("Re-executed {trials} fresh random plaintexts: additive model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace linear additive key mixing with an AEAD cipher with unique nonces.",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }

    Ok(None)
}

pub(super) fn probe_structural_linear_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
    if cand.params.len() > 2 {
        return Ok(None);
    }
    if cand.params.len() == 1 {
        if let Some(w) = probe_linear_vector_1arg(session, cand, msg_idx, rng)? {
            return Ok(Some(w));
        }
    }
    let msg_canon = &cand.param_canons[msg_idx];
    if let Some(ki) = key_idx_opt {
        if cand.params.len() == 2 && !is_bare_scalar_zmod_helper(cand, msg_idx, Some(ki)) {
            let slots: Vec<(usize, usize)> = if cand.scheme.is_none() {
                vec![(msg_idx, ki), (ki, msg_idx)]
            } else {
                vec![(msg_idx, ki)]
            };
            for (mi, kk) in slots {
                if scalar_spec(&cand.param_canons[mi]).is_some()
                    && scalar_spec(&cand.param_canons[kk]).is_some()
                {
                    if let Some(w) = probe_linear_scalar(session, cand, mi, Some(kk), rng)? {
                        return Ok(Some(w));
                    }
                }
                if let Some(w) = probe_big_xor_add_eval(session, cand, mi, kk, rng)? {
                    return Ok(Some(w));
                }
            }
        }
    } else if cand.params.len() == 1 && scalar_spec(msg_canon).is_some() {
        if let Some(w) = probe_linear_scalar(session, cand, msg_idx, None, rng)? {
            return Ok(Some(w));
        }
    }
    Ok(None)
}

