use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict};

use super::driver::CandidateFn;
use super::eval_session::{
    CA_DISCOVERY_MAX_STEPS,
    CallFailure,
    EcbMode,
    ProbeRng,
    call_fn_with_budget,
};
use super::value_conv::value_to_byte_vec;
use super::vigenere_eq::{is_budget_error, is_declared_scalar};

// ---------------------------------------------------------------------------
// 5e. ECB Mode (`BRK-ECB`, 1-query 32-byte CPA Distinguisher)
// ---------------------------------------------------------------------------

fn make_ecb_val(bytes: &[u8], use_bytes: bool) -> Value {
    if use_bytes {
        Value::Bytes(bytes.to_vec())
    } else {
        Value::List(bytes.iter().map(|&b| Value::Byte(b)).collect())
    }
}

fn call_ecb(
    session: &mut EvalSession,
    fn_name: &str,
    pt: &[u8],
    key: &[u8],
    mode: EcbMode,
) -> Result<Option<Vec<u8>>, CallFailure> {
    let pv = make_ecb_val(pt, mode.use_bytes);
    let kv = make_ecb_val(key, mode.use_bytes);
    let args = if mode.swapped {
        vec![kv, pv]
    } else {
        vec![pv, kv]
    };
    match call_fn_with_budget(session, fn_name, args, CA_DISCOVERY_MAX_STEPS) {
        Ok(val) => Ok(value_to_byte_vec(&val)),
        Err(CallFailure::ShapeMismatch) => Ok(None),
        Err(e) => Err(e),
    }
}

pub(super) fn probe_ecb_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    ecb_broken: &[(String, EcbMode)],
    rng: &mut ProbeRng,
) -> Result<Option<(AttackWitness, EcbMode)>, CallFailure> {
    if cand.params.len() != 2 || cand.ret_canon.as_ref().is_some_and(is_declared_scalar) {
        return Ok(None);
    }
    // Random per-run key and block values (never fixed probe constants).
    let key_vec = rng.bytes(16);
    let a_block = rng.bytes(16);
    let mut b_block = rng.bytes(16);
    if a_block == b_block {
        b_block[0] ^= 0x01;
    }
    let mut d_block = rng.bytes(16);
    if d_block == a_block || d_block == b_block {
        d_block[0] ^= 0x80;
    }
    let m0: Vec<u8> = a_block.iter().chain(a_block.iter()).copied().collect();
    let m1: Vec<u8> = a_block.iter().chain(b_block.iter()).copied().collect();
    let m2: Vec<u8> = d_block.iter().chain(d_block.iter()).copied().collect();

    for use_bytes in [true, false] {
        for swapped in [false, true] {
            let mode = EcbMode { use_bytes, swapped };
            let mut active_key = key_vec.clone();
            let ct0 = match call_ecb(session, &cand.dispatch_name, &m0, &active_key, mode) {
                Ok(Some(v)) => v,
                Ok(None) => continue,
                Err(CallFailure::Inconclusive(reason)) => {
                    if !is_budget_error(&reason) {
                        let mut eq_key = rng.bytes(m0.len());
                        if eq_key[..16] == eq_key[16..32] {
                            eq_key[16] ^= 0x01;
                        }
                        match call_ecb(session, &cand.dispatch_name, &m0, &eq_key, mode) {
                            Ok(Some(eq_ct))
                                if eq_ct.len() == 32
                                    && eq_ct != m0
                                    && eq_ct[..16] == eq_ct[16..32] =>
                            {
                                active_key = eq_key;
                                eq_ct
                            }
                            Ok(Some(eq_ct)) if eq_ct.len() == 32 => {
                                let mut eq_key_mut = eq_key.clone();
                                for b in &mut eq_key_mut[16..] {
                                    *b ^= 0xFF;
                                }
                                if let Ok(Some(eq_ct_mut)) = call_ecb(
                                    session,
                                    &cand.dispatch_name,
                                    &m0,
                                    &eq_key_mut,
                                    mode,
                                ) && eq_ct_mut != eq_ct
                                {
                                    return Ok(None);
                                }
                                return Err(CallFailure::Inconclusive(reason));
                            }
                            Ok(None) => return Ok(None),
                            _ => return Err(CallFailure::Inconclusive(reason)),
                        }
                    } else {
                        return Err(CallFailure::Inconclusive(reason));
                    }
                }
                Err(e) => return Err(e),
            };
            if ct0.len() != 32 || ct0 == m0 || ct0[..16] != ct0[16..32] {
                continue;
            }
            let Some(ct1) = call_ecb(session, &cand.dispatch_name, &m1, &active_key, mode)? else {
                continue;
            };
            if ct1.len() != 32 || ct1[..16] == ct1[16..32] {
                continue;
            }
            // Fresh random repeated-block verification (new random block D || D).
            let Some(ct2) = call_ecb(session, &cand.dispatch_name, &m2, &active_key, mode)? else {
                continue;
            };
            if ct2.len() != 32 || ct2 == m2 || ct2 == ct0 || ct2[..16] != ct2[16..32] {
                continue;
            }

            // Skip if `cand` is the decryption inverse of an already-reported ECB encryptor.
            let mut is_inverse_of_prior = false;
            for (prev_name, prev_mode) in ecb_broken {
                let Some(prev_ct) = call_ecb(session, prev_name, &m1, &active_key, *prev_mode)?
                else {
                    continue;
                };
                let Some(rt) = call_ecb(session, &cand.dispatch_name, &prev_ct, &active_key, mode)?
                else {
                    continue;
                };
                if rt == m1 {
                    is_inverse_of_prior = true;
                    break;
                }
            }
            if is_inverse_of_prior {
                return Ok(None);
            }

            // Measure advantage over fresh random repeated-block queries.
            let trials = 4usize;
            let mut successes = 0usize;
            for _ in 0..trials {
                let block = rng.bytes(16);
                let pt: Vec<u8> = block.iter().chain(block.iter()).copied().collect();
                let Some(ct) = call_ecb(session, &cand.dispatch_name, &pt, &active_key, mode)?
                else {
                    break;
                };
                if ct.len() == 32
                    && ct != pt
                    && ct[..16] == ct[16..32]
                    && ct[..16] != ct0[..16]
                    && ct[16..32] != ct0[16..32]
                {
                    successes += 1;
                }
            }
            if successes != trials {
                continue;
            }
            let adv = successes as f64 / trials as f64;
            let rep_label = if use_bytes { "Bytes" } else { "Byte list" };
            let summary = format!(
                "ECB mode detected on `{}` via proofoven-eval CPA distinguisher: identical random 16-byte blocks B || B produce identical ciphertext blocks C0 == C1 ({rep_label}, measured advantage {adv:.2} over {trials} fresh random block queries).",
                cand.name
            );
            let repairs = vec![
                "Replace ECB mode with an authenticated nonce-based mode (AES-256-GCM, AES-GCM-SIV, or ChaCha20-Poly1305).".to_string(),
                "Ensure each message uses a fresh, unique nonce so identical plaintext blocks never map to identical ciphertext blocks.".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                cand.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-ECB",
                &repairs,
            );
            let witness = AttackWitness {
                attack_id: "BRK-ECB".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Execute `{}` on random repeated block B || B in proofoven-eval ({rep_label}) -> C0 == C1", cand.name),
                    format!("Execute control query on distinct blocks A || B -> C0 != C1"),
                    format!("Re-executed {trials} fresh random repeated-block queries: C0 == C1 in {successes}/{trials} trials (measured advantage {adv:.2}) -> VERIFIED"),
                ],
                recovered_secret: None,
                observed_advantage: Some(adv),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(1),
                data_bytes: Some(32),
                repair_recipe: repairs,
                diagnostic: diag,
            };
            return Ok(Some((witness, mode)));
        }
    }

    Ok(None)
}

