use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict};
use proofoven_ir::type_canon::{CanonType, ModSpec};

use super::bruteforce_helpers::{make_ordered_args, resolve_key_msg_indices};
use super::driver::CandidateFn;
use super::eval_session::{CA_EVAL_MAX_STEPS, CallFailure, ProbeRng, call_fn_with_budget};
use super::value_conv::{value_to_ascii_z26_vec, value_to_z26_vec};
use super::vigenere_eq::is_declared_scalar;

// ---- BRK-24: monoalphabetic substitution recovery ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SubstMode {
    Z26List,
    AsciiStr,
    AsciiBytes,
}

fn subst_message_value(mode: SubstMode, indices: &[u8]) -> Value {
    match mode {
        SubstMode::Z26List => {
            Value::List(indices.iter().map(|&x| Value::Int(x as i128)).collect())
        }
        SubstMode::AsciiStr => Value::Str(indices.iter().map(|&x| (b'A' + x) as char).collect()),
        SubstMode::AsciiBytes => Value::Bytes(indices.iter().map(|&x| b'A' + x).collect()),
    }
}

fn value_to_any_z26_vec(v: &Value) -> Option<Vec<u8>> {
    value_to_z26_vec(v).or_else(|| value_to_ascii_z26_vec(v))
}

fn subst_key_value(key_canon: &CanonType, mode: SubstMode, perm: &[u8]) -> Option<Value> {
    match key_canon {
        CanonType::Str => Some(Value::Str(
            perm.iter().map(|&x| (b'A' + x) as char).collect(),
        )),
        CanonType::Bytes => Some(Value::Bytes(perm.iter().map(|&x| b'A' + x).collect())),
        CanonType::Array(elem, _) => match elem.as_ref() {
            CanonType::ZMod(ModSpec::Const(26))
            | CanonType::Int
            | CanonType::Nat
            | CanonType::Byte
            | CanonType::Field(_) => {
                if matches!(elem.as_ref(), CanonType::Byte) {
                    Some(Value::Bytes(perm.to_vec()))
                } else {
                    Some(Value::List(
                        perm.iter().map(|&x| Value::Int(x as i128)).collect(),
                    ))
                }
            }
            _ => None,
        },
        CanonType::Any => match mode {
            SubstMode::Z26List => Some(Value::List(
                perm.iter().map(|&x| Value::Int(x as i128)).collect(),
            )),
            SubstMode::AsciiStr => Some(Value::Str(
                perm.iter().map(|&x| (b'A' + x) as char).collect(),
            )),
            SubstMode::AsciiBytes => Some(Value::Bytes(perm.iter().map(|&x| b'A' + x).collect())),
        },
        _ => None,
    }
}

fn is_affine_substitution_table(t: &[u8; 26]) -> bool {
    // Widen to u16 to prevent u8 overflow for affine multipliers a >= 11 (`R4-CA-09`).
    for a in 0u16..26 {
        for b in 0u16..26 {
            if (0..26).all(|i| ((a * (i as u16) + b) % 26) as u8 == t[i]) {
                return true;
            }
        }
    }
    false
}

pub(super) fn probe_substitution_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    if cand.params.len() == 0
        || cand.params.len() > 2
        || cand.ret_canon.as_ref().is_some_and(is_declared_scalar)
    {
        return Ok(None);
    }
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
    let msg_canon = &cand.param_canons[msg_idx];

    let modes: Vec<SubstMode> = match msg_canon {
        CanonType::Array(elem, _)
            if matches!(elem.as_ref(), CanonType::ZMod(ModSpec::Const(26))) =>
        {
            vec![SubstMode::Z26List]
        }
        CanonType::Str => vec![SubstMode::AsciiStr],
        CanonType::Bytes => vec![SubstMode::AsciiBytes, SubstMode::AsciiStr],
        CanonType::Array(elem, _)
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) =>
        {
            vec![SubstMode::AsciiBytes, SubstMode::AsciiStr]
        }
        CanonType::Any => vec![
            SubstMode::Z26List,
            SubstMode::AsciiStr,
            SubstMode::AsciiBytes,
        ],
        _ => return Ok(None),
    };

    // Obtain a secret key via scheme keygen() if available (random per run/seed).
    let mut keygen_val: Option<Value> = None;
    if key_idx_opt.is_some()
        && let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        keygen_val = match call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
            Ok(v) => Some(v),
            Err(CallFailure::ShapeMismatch) => None,
            Err(e) => return Err(e),
        };
    }
    let key_canon = key_idx_opt.map(|k| &cand.param_canons[k]);

    for mode in modes {
        let random_perm = rng.permutation26();
        let key_val: Option<Value> = if key_idx_opt.is_some() {
            if let Some(kv) = &keygen_val {
                Some(kv.clone())
            } else {
                let Some(kc) = key_canon else {
                    continue;
                };
                let Some(v) = subst_key_value(kc, mode, &random_perm) else {
                    continue;
                };
                Some(v)
            }
        } else {
            None
        };
        let call = |sess: &mut EvalSession, idxs: &[u8]| -> Result<Option<Vec<u8>>, CallFailure> {
            let msgv = subst_message_value(mode, idxs);
            let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                key_idx_opt,
                msgv,
                key_val.clone(),
            ) else {
                return Ok(None);
            };
            match call_fn_with_budget(sess, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS) {
                Ok(v) => Ok(value_to_any_z26_vec(&v)),
                Err(CallFailure::ShapeMismatch) => Ok(None),
                Err(e) => Err(e),
            }
        };

        // 1. Chosen-plaintext alphabet query recovers the candidate substitution table.
        let alphabet: Vec<u8> = (0..26).collect();
        let mut queries = 1u64;
        let mut data_bytes = 26u64;
        let Some(ct_alpha) = call(session, &alphabet)? else {
            continue;
        };
        if ct_alpha.len() != 26 {
            continue;
        }
        let mut table = [0u8; 26];
        table.copy_from_slice(&ct_alpha);
        let mut sorted = table;
        sorted.sort_unstable();
        if !(0..26).all(|i| sorted[i] == i as u8) {
            continue;
        }
        if (0..26).all(|i| table[i] == i as u8) {
            continue;
        }
        if is_affine_substitution_table(&table) {
            continue;
        }

        // 2. Position-independence checks with randomized rotated/repeated queries.
        let shift = (rng.range(25) + 1) as u8;
        let rotated: Vec<u8> = (0..26)
            .map(|i| ((i as u8 + shift) % 26) as u8)
            .collect();
        queries += 1;
        data_bytes += 26;
        let Some(ct_rot) = call(session, &rotated)? else {
            continue;
        };
        if ct_rot.len() != 26
            || !rotated
                .iter()
                .enumerate()
                .all(|(i, &p)| table[p as usize] == ct_rot[i])
        {
            continue;
        }
        let repeated_len = 26 + rng.range_usize(26);
        let repeated: Vec<u8> = (0..repeated_len).map(|i| (i % 26) as u8).collect();
        queries += 1;
        data_bytes += repeated_len as u64;
        let Some(ct_rep) = call(session, &repeated)? else {
            continue;
        };
        if ct_rep.len() != repeated_len
            || !repeated
                .iter()
                .enumerate()
                .all(|(i, &p)| table[p as usize] == ct_rep[i])
        {
            continue;
        }

        // 3. Fresh random-plaintext verification with recovered table and its inverse.
        let trials = 4usize;
        let mut successes = 0usize;
        let mut inv = [0u8; 26];
        for (i, &c) in table.iter().enumerate() {
            inv[c as usize] = i as u8;
        }
        for _ in 0..trials {
            let fresh_len = 8 + rng.range_usize(9);
            let fresh = rng.z26_vec(fresh_len);
            queries += 1;
            data_bytes += fresh_len as u64;
            let Some(ct_fresh) = call(session, &fresh)? else {
                break;
            };
            if ct_fresh.len() != fresh.len() || ct_fresh == fresh {
                continue;
            }
            let predicted: Vec<u8> = fresh.iter().map(|&p| table[p as usize]).collect();
            if predicted != ct_fresh {
                continue;
            }
            let decrypted: Vec<u8> = ct_fresh.iter().map(|&c| inv[c as usize]).collect();
            if decrypted == fresh {
                successes += 1;
            }
        }
        if successes != trials {
            continue;
        }

        let adv = successes as f64 / trials as f64;
        let table_str: String = table
            .iter()
            .map(|&x| (b'A' + x) as char)
            .collect();
        let summary = format!(
            "Monoalphabetic substitution cipher `{}`{} broken via chosen-plaintext table recovery: encrypting the alphabet recovered the 26-symbol permutation table `{table_str}` (26! ~= 2^88 keyspace); re-verified on {successes}/{trials} random fresh plaintexts (measured advantage {adv:.2}).",
            cand.name, cand.scheme_note()
        );
        let repairs = vec![
            "Do not use monoalphabetic substitution ciphers for confidentiality (keyspace 26! ~= 2^88 is below 128-bit security and broken by frequency/chosen-plaintext analysis).".to_string(),
            "Use `AES128`/`ChaCha20` (AEAD) with a 128-bit+ key instead.".to_string(),
        ];
        let diag = make_witness_diagnostic(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            cand.span,
            summary.clone(),
            BurnCause::AttackWitness,
            "BRK-24",
            &repairs,
        );
        let mode_label = match mode {
            SubstMode::Z26List => "Z_26 list",
            SubstMode::AsciiStr => "ASCII Str",
            SubstMode::AsciiBytes => "ASCII Bytes",
        };
        return Ok(Some(AttackWitness {
            attack_id: "BRK-24".to_string(),
            attack_class: "KeyRecovery".to_string(),
            target_name: cand.name.to_string(),
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!(
                    "Encrypt alphabet A..Z via proofoven-eval ({mode_label}) -> recovered permutation table `{table_str}`"
                ),
                "Confirm position-independence on randomized rotated and repeated alphabet queries"
                    .to_string(),
                format!(
                    "Re-executed {trials} random fresh plaintexts: table prediction and inverse table held {successes}/{trials} -> VERIFIED"
                ),
            ],
            recovered_secret: Some(format!("substitution_table={table_str}")),
            observed_advantage: Some(adv),
            claimed_bound: None,
            goal: Some(AttackGoal::KeyRecovery),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(queries),
            data_bytes: Some(data_bytes),
            repair_recipe: repairs,
            diagnostic: diag,
        }));
    }
    Ok(None)
}


