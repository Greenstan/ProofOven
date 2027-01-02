use crate::witness::AttackWitness;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::type_canon::{CanonType, ModSpec};
use std::collections::BTreeSet;

use super::bruteforce_helpers::make_ordered_args;
use super::driver::CandidateFn;
use super::eval_session::{CA_EVAL_MAX_STEPS, CallFailure, ProbeRng, call_fn_with_budget};
use super::keyspace::key_value_from_index;
use super::linear_vector::build_linear_witness;

// ---- BRK-23: structural linear / affine / XOR-key known-plaintext recovery ----

#[derive(Clone, Copy, Debug)]
pub(super) struct ScalarSpec {
    pub(super) modulus: Option<u128>,
    xor_width: Option<u32>,
}

pub(super) fn scalar_spec(canon: &CanonType) -> Option<ScalarSpec> {
    match canon {
        CanonType::Byte => Some(ScalarSpec {
            modulus: Some(256),
            xor_width: Some(8),
        }),
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 0 || w > 64 {
                return None;
            }
            let modulus = Some(1u128 << w);
            Some(ScalarSpec {
                modulus,
                xor_width: Some(w as u32),
            })
        }
        CanonType::Word(Some(w)) => {
            let w = *w;
            if w == 0 || w > 64 {
                return None;
            }
            Some(ScalarSpec {
                modulus: Some(1u128 << w),
                xor_width: Some(w as u32),
            })
        }
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q < 2 || q > (1u128 << 64) {
                return None;
            }
            Some(ScalarSpec {
                modulus: Some(q),
                xor_width: if q.is_power_of_two() && q.trailing_zeros() <= 64 {
                    Some(q.trailing_zeros() as u32)
                } else {
                    None
                },
            })
        }
        CanonType::Int | CanonType::Nat => Some(ScalarSpec {
            modulus: Some(1u128 << 64),
            xor_width: Some(64),
        }),
        _ => None,
    }
}

fn masked_width(v: u128, w: u32) -> u128 {
    if w >= 128 {
        v
    } else {
        v & ((1u128 << w) - 1)
    }
}

fn scalar_value_for_canon(canon: &CanonType, value: u128) -> Option<Value> {
    match canon {
        CanonType::Byte => Some(Value::Byte((value & 0xff) as u8)),
        CanonType::Bits(Some(w)) => key_value_from_index(canon, masked_width(value, *w as u32)),
        CanonType::Word(Some(_)) => {
            if value <= i128::MAX as u128 {
                Some(Value::Int(value as i128))
            } else {
                Some(Value::BigInt(BigInt::from(value)))
            }
        }
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let v = value % *q;
            if v <= i128::MAX as u128 {
                Some(Value::Int(v as i128))
            } else {
                Some(Value::ModInt {
                    val: BigInt::from(v),
                    modulus: BigInt::from(*q),
                })
            }
        }
        CanonType::Int | CanonType::Nat => {
            if value <= i128::MAX as u128 {
                Some(Value::Int(value as i128))
            } else {
                Some(Value::BigInt(BigInt::from(value)))
            }
        }
        _ => None,
    }
}

pub(super) fn value_to_scalar_u128(v: &Value) -> Option<u128> {
    match v {
        Value::Int(n) if *n >= 0 => Some(*n as u128),
        Value::Byte(b) => Some(*b as u128),
        Value::BigInt(b) => b.to_u128(),
        Value::ModInt { val, .. } => val.to_u128(),
        Value::GfElem { val, .. } => Some(*val as u128),
        Value::Bytes(bs) | Value::Bits { bytes: bs, .. } if !bs.is_empty() && bs.len() <= 16 => {
            let mut acc = 0u128;
            for &b in bs {
                acc = (acc << 8) | (b as u128);
            }
            Some(acc)
        }
        _ => None,
    }
}

fn mod_mul_u128(a: u128, b: u128, m: u128) -> Option<u128> {
    if m == 0 {
        return None;
    }
    a.checked_mul(b).map(|p| p % m)
}

fn scalar_call(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
    key_val: Option<&Value>,
    msg_canon: &CanonType,
    raw_msg: u128,
) -> Result<Option<u128>, CallFailure> {
    let Some(msg_val) = scalar_value_for_canon(msg_canon, raw_msg) else {
        return Ok(None);
    };
    let Some(args) = make_ordered_args(
        cand.params.len(),
        msg_idx,
        key_idx,
        msg_val,
        key_val.cloned(),
    ) else {
        return Ok(None);
    };
    let out = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
    Ok(value_to_scalar_u128(&out))
}

fn fresh_scalar_model_rate<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
    key_val: Option<&Value>,
    msg_canon: &CanonType,
    rng: &mut ProbeRng,
    modulus: u128,
    model: F,
) -> Result<(usize, usize, u64, u64), CallFailure>
where
    F: Fn(u128, u128) -> bool,
{
    let trials = 4usize;
    let mut successes = 0usize;
    let mut queries = 0u64;
    let mut bytes = 0u64;
    for _ in 0..trials {
        let raw = (rng.next() as u128) % modulus;
        queries += 1;
        bytes += 8;
        let Some(c) = scalar_call(
            session,
            cand,
            msg_idx,
            key_idx,
            key_val,
            msg_canon,
            raw,
        )? else {
            break;
        };
        if c != raw % modulus && model(raw % modulus, c) {
            successes += 1;
        }
    }
    Ok((successes, trials, queries, bytes))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn probe_linear_scalar(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let msg_canon = &cand.param_canons[msg_idx];
    if cand
        .ret_canon
        .as_ref()
        .is_some_and(|r| !matches!(r, CanonType::Any) && scalar_spec(r).is_none())
    {
        return Ok(None);
    }
    let Some(spec) = scalar_spec(msg_canon) else {
        return Ok(None);
    };
    let Some(modulus) = spec.modulus else {
        return Ok(None);
    };
    if modulus < 8 {
        return Ok(None);
    }
    // Randomized probe plaintexts (width-aware so GF arithmetic cannot masquerade).
    let mask = |v: u128| match spec.xor_width {
        Some(w) => masked_width(v, w),
        None => v % modulus,
    };
    let p1 = mask(rng.next() as u128) % modulus;
    let p2 = (p1 + 1) % modulus;
    let mut p3 = (rng.next() as u128) % modulus;
    if p3 == p1 || p3 == p2 {
        p3 = (p2 + 1) % modulus;
    }
    let mut p4 = (rng.next() as u128) % modulus;
    if [p1, p2, p3].contains(&p4) {
        p4 = (p3 + 1) % modulus;
    }
    let pts = [p1, p2, p3, p4];
    if pts.iter().collect::<BTreeSet<_>>().len() < 4 {
        return Ok(None);
    }

    // Alpha-invariant: never gate standalone BRK-23 on `param_name_is_key` (`DEEP-AUX-09`).
    if cand.scheme.is_none()
        && key_idx.is_none()
        && matches!(msg_canon, CanonType::Int | CanonType::Nat)
    {
        return Ok(None);
    }
    let key_canon = key_idx.map(|k| &cand.param_canons[k]);
    let mut oracle_key_val: Option<Value> = None;
    if key_idx.is_some() {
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
            let Some(ks) = key_canon else {
                return Ok(None);
            };
            let Some(kspec) = scalar_spec(ks) else {
                return Ok(None);
            };
            let Some(km) = kspec.modulus else {
                return Ok(None);
            };
            let raw_k = (rng.next() as u128) % km;
            oracle_key_val = scalar_value_for_canon(ks, raw_k);
        }
    }

    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    let mut call_oracle = |pt: u128| -> Result<Option<u128>, CallFailure> {
        queries += 1;
        data_bytes += 8;
        scalar_call(
            session,
            cand,
            msg_idx,
            key_idx,
            oracle_key_val.as_ref(),
            msg_canon,
            pt,
        )
    };
    let Some(c1) = call_oracle(pts[0])? else {
        return Ok(None);
    };
    let Some(c2) = call_oracle(pts[1])? else {
        return Ok(None);
    };
    let Some(c3) = call_oracle(pts[2])? else {
        return Ok(None);
    };
    let Some(c4) = call_oracle(pts[3])? else {
        return Ok(None);
    };

    // Model 1: additive shift c = p + k (mod M).
    let k_add = (c1 + modulus - (pts[0] % modulus)) % modulus;
    if k_add != 0
        && (pts[1] + k_add) % modulus == c2
        && (pts[2] + k_add) % modulus == c3
        && (pts[3] + k_add) % modulus == c4
        && c4 != pts[3]
    {
        let recovered_val = key_canon.and_then(|kc| scalar_value_for_canon(kc, k_add));
        let (hits, trials, fq, fb) = fresh_scalar_model_rate(
            session,
            cand,
            msg_idx,
            key_idx,
            recovered_val.as_ref().or(oracle_key_val.as_ref()),
            msg_canon,
            rng,
            modulus,
            |p, c| (p + k_add) % modulus == c,
        )?;
        if hits == trials {
            let mut trace = vec![
                format!("Solve additive key model k = (ct - pt) mod {modulus} from randomized known-plaintext pair -> k={k_add}"),
                format!("Check model on randomized pairs (pt={},{} -> ct={},{}) -> exact match", pts[1], pts[2], c2, c3),
                format!("Re-executed {trials} fresh random plaintexts: additive model held {hits}/{trials} -> VERIFIED"),
            ];
            if recovered_val.is_some() {
                trace.push("Recovered key value also reproduces ciphertext via encrypt(pt, k_hat)".to_string());
            }
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Linear additive-shift cipher `{}`{} broken by known-plaintext key recovery: solved k = ct - pt = {} (mod {}) from randomized pairs; re-verified on fresh random inputs ({hits}/{trials}).",
                    cand.name, cand.scheme_note(), k_add, modulus
                ),
                format!("key={k_add}"),
                trace,
                "Replace linear key mixing (`ct = pt + k mod M`) with a PRP such as `AES128` or an AEAD.",
                Some(hits as f64 / trials as f64),
                Some(queries + fq),
                Some(data_bytes + fb),
            )));
        }
    }

    // Model 2: XOR key c = p xor k.
    if let Some(w) = spec.xor_width {
        let p = |x: u128| masked_width(x, w);
        let k_xor = p(c1) ^ p(pts[0]);
        if k_xor != 0
            && (p(pts[1]) ^ k_xor) == p(c2)
            && (p(pts[2]) ^ k_xor) == p(c3)
            && (p(pts[3]) ^ k_xor) == p(c4)
            && p(c4) != p(pts[3])
        {
            let recovered_val = key_canon.and_then(|kc| scalar_value_for_canon(kc, k_xor));
            let (hits, trials, fq, fb) = fresh_scalar_model_rate(
                session,
                cand,
                msg_idx,
                key_idx,
                recovered_val.as_ref().or(oracle_key_val.as_ref()),
                msg_canon,
                rng,
                modulus,
                |pt, c| (p(pt) ^ k_xor) == p(c),
            )?;
            if hits == trials {
                let key_label = format!("0x{k_xor:x}");
                let mut trace = vec![
                    format!("Solve XOR key model k = ct xor pt ({w}-bit) from randomized pair -> k={key_label}"),
                    format!("Check model on randomized pairs (pt={},{} -> ct={},{}) -> exact match", pts[1], pts[2], c2, c3),
                    format!("Re-executed {trials} fresh random plaintexts: XOR model held {hits}/{trials} -> VERIFIED"),
                ];
                if recovered_val.is_some() {
                    trace.push("Recovered key value reproduces ciphertext via encrypt(pt, k_hat)".to_string());
                }
                return Ok(Some(build_linear_witness(
                    cand,
                    "BRK-23",
                    format!(
                        "Linear XOR-key cipher `{}`{} broken by known-plaintext key recovery: solved k = ct xor pt = {} ({w}-bit) from randomized pairs; re-verified on fresh random inputs ({hits}/{trials}).",
                        cand.name, cand.scheme_note(), key_label
                    ),
                    format!("key={key_label}"),
                    trace,
                    "Replace fixed-key XOR with a PRP/stream cipher with unique nonces (e.g. `AES128` or `ChaCha20`).",
                    Some(hits as f64 / trials as f64),
                    Some(queries + fq),
                    Some(data_bytes + fb),
                )));
            }
        }
    }

    // Model 3: affine map c = a*p + b (mod M); p2 = p1 + 1, so a = c2 - c1 mod M.
    // A constant map (a == 0) is degenerate and not an invertible affine cipher
    // (e.g. modular reduction helpers like `mod_q(x, q)` return `x` whenever `q > x`).
    let a = (c2 + modulus - c1) % modulus;
    let b = (c1 + modulus - mod_mul_u128(a, pts[0], modulus).unwrap_or(0)) % modulus;
    if a != 0
        && a != 1
        && mod_mul_u128(a, pts[1], modulus).map(|v| (v + b) % modulus) == Some(c2)
        && mod_mul_u128(a, pts[2], modulus).map(|v| (v + b) % modulus) == Some(c3)
        && mod_mul_u128(a, pts[3], modulus).map(|v| (v + b) % modulus) == Some(c4)
        && c4 != pts[3]
    {
        let (hits, trials, fq, fb) = fresh_scalar_model_rate(
            session,
            cand,
            msg_idx,
            key_idx,
            oracle_key_val.as_ref(),
            msg_canon,
            rng,
            modulus,
            |p, c| mod_mul_u128(a, p, modulus).map(|v| (v + b) % modulus) == Some(c),
        )?;
        if hits == trials {
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Affine cipher `{}`{} broken by known-plaintext model recovery: solved ct = {a}*pt + {b} (mod {modulus}); re-verified on fresh random inputs ({hits}/{trials}).",
                    cand.name, cand.scheme_note()
                ),
                format!("a={a}, b={b}"),
                vec![
                    format!("Solve affine model a = (c2-c1)/(p2-p1), b = c1 - a*p1 (mod {modulus}) -> a={a}, b={b}"),
                    format!("Check model on third randomized pair pt={} -> ct={} == a*pt+b mod {modulus}", pts[2], c3),
                    format!("Re-executed {trials} fresh random plaintexts: affine model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace affine key mixing (`ct = a*pt + b`) with a PRP such as `AES128` or an AEAD.",
                Some(hits as f64 / trials as f64),
                Some(queries + fq),
                Some(data_bytes + fb),
            )));
        }
    }

    Ok(None)
}

