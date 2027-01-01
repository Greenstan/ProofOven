use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict};

use super::bruteforce_helpers::{candidate_keyspace, resolve_key_msg_indices};
use super::driver::CandidateFn;
use super::eval_session::{CallFailure, ProbeOutcome, ProbeRng, call_fn_bounded};
use super::keyspace::fmt_log2;
use super::value_conv::{
    uniform_z26_shift,
    value_to_ascii_z26_vec,
    value_to_z26_vec,
    z26_list_val,
    z26_to_upper_string,
};
use super::vigenere_eq::{call_and_convert, is_declared_scalar};

// ---------------------------------------------------------------------------
// 5c. Caesar / Monoalphabetic Shift (`BRK-19`)
// ---------------------------------------------------------------------------

pub(super) fn probe_caesar_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<ProbeOutcome, CallFailure> {
    // KI-02: every Caesar mode passes the plaintext sequence as the first argument (the
    // shift, when present, is an `Int`), so a first parameter declared as a scalar is not a
    // Caesar target. See `probe_vigenere_eval`.
    if cand.param_canons.first().is_some_and(is_declared_scalar)
        || cand.ret_canon.as_ref().is_some_and(is_declared_scalar)
    {
        return Ok(ProbeOutcome::NoMatch);
    }
    if cand.params.len() == 2 {
        let res_list = check_caesar_two_arg(
            session,
            cand,
            rng,
            "Z_26 list",
            |sess, pt, k| {
                call_and_convert(
                    call_fn_bounded(
                        sess,
                        &cand.dispatch_name,
                        vec![z26_list_val(pt), Value::Int(k as i128)],
                    ),
                    |v| value_to_z26_vec(&v),
                )
            },
        )?;
        if !matches!(res_list, ProbeOutcome::NoMatch) {
            return Ok(res_list);
        }

        let res_str = check_caesar_two_arg(
            session,
            cand,
            rng,
            "ASCII Str",
            |sess, pt, k| {
                call_and_convert(
                    call_fn_bounded(
                        sess,
                        &cand.dispatch_name,
                        vec![Value::Str(z26_to_upper_string(pt)), Value::Int(k as i128)],
                    ),
                    |v| value_to_ascii_z26_vec(&v),
                )
            },
        )?;
        if !matches!(res_str, ProbeOutcome::NoMatch) {
            return Ok(res_str);
        }
        let res_bytes = check_caesar_two_arg(
            session,
            cand,
            rng,
            "ASCII Bytes",
            |sess, pt, k| {
                call_and_convert(
                    call_fn_bounded(
                        sess,
                        &cand.dispatch_name,
                        vec![
                            Value::Bytes(z26_to_upper_string(pt).into_bytes()),
                            Value::Int(k as i128),
                        ],
                    ),
                    |v| value_to_ascii_z26_vec(&v),
                )
            },
        )?;
        if !matches!(res_bytes, ProbeOutcome::NoMatch) {
            return Ok(res_bytes);
        }
    } else if cand.params.len() == 1 {
        for use_str in [false, true] {
            let pt_len = 8 + rng.range_usize(9);
            let pt = rng.z26_vec(pt_len);
            let call_one = |sess: &mut EvalSession, p: &[u8]| -> Result<Option<Vec<u8>>, CallFailure> {
                let arg = if use_str {
                    Value::Str(z26_to_upper_string(p))
                } else {
                    z26_list_val(p)
                };
                call_and_convert(
                    call_fn_bounded(sess, &cand.dispatch_name, vec![arg]),
                    |v| {
                        if use_str {
                            value_to_ascii_z26_vec(&v)
                        } else {
                            value_to_z26_vec(&v)
                        }
                    },
                )
            };
            let mut queries = 0u64;
            queries += 1;
            let Some(ct) = call_one(session, &pt)? else {
                continue;
            };
            let Some(shift) = uniform_z26_shift(&pt, &ct) else {
                continue;
            };
            if shift == 0 {
                continue;
            }
            let mut successes = 0usize;
            let trials = 4usize;
            let mut data_bytes = pt_len as u64;
            for _ in 0..trials {
                let fresh = rng.z26_vec(pt_len);
                queries += 1;
                data_bytes += pt_len as u64;
                let Some(ct_fresh) = call_one(session, &fresh)? else {
                    break;
                };
                if ct_fresh != fresh && uniform_z26_shift(&fresh, &ct_fresh) == Some(shift) {
                    successes += 1;
                }
            }
            if successes == trials {
                let mode_label = if use_str { "ASCII Str" } else { "Z_26 list" };
                return Ok(ProbeOutcome::Witness(build_caesar_eval_witness(
                    cand,
                    shift,
                    mode_label,
                    vec![
                        format!(
                            "Execute `{}(random pt len={pt_len})` in proofoven-eval ({mode_label}) -> uniform shift +{shift} mod 26",
                            cand.name
                        ),
                        format!(
                            "Re-executed {trials} fresh random plaintexts: exact shift +{shift} held {successes}/{trials} -> VERIFIED"
                        ),
                    ],
                    Some(successes as f64 / trials as f64),
                    Some(queries),
                    Some(data_bytes),
                )));
            }
        }
    }

    Ok(ProbeOutcome::NoMatch)
}

fn check_caesar_two_arg<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
    mode_label: &str,
    call: F,
) -> Result<ProbeOutcome, CallFailure>
where
    F: Fn(&mut EvalSession, &[u8], u8) -> Result<Option<Vec<u8>>, CallFailure>,
{
    let pt_len = 8 + rng.range_usize(9);
    let pt = rng.z26_vec(pt_len);
    let s1 = (rng.range(25) + 1) as u8;
    let mut s2 = (rng.range(25) + 1) as u8;
    if s2 == s1 {
        s2 = (s1 % 25) + 1;
    }
    let Some(ct1) = call(session, &pt, s1)? else {
        return Ok(ProbeOutcome::NoMatch);
    };
    let Some(sh1) = uniform_z26_shift(&pt, &ct1) else {
        return Ok(ProbeOutcome::NoMatch);
    };
    let Some(ct2) = call(session, &pt, s2)? else {
        return Ok(ProbeOutcome::NoMatch);
    };
    let Some(sh2) = uniform_z26_shift(&pt, &ct2) else {
        return Ok(ProbeOutcome::NoMatch);
    };

    // Decryption helper `(ct - k) % 26`.
    if sh1 == (26 - s1) % 26 && sh2 == (26 - s2) % 26 {
        return Ok(ProbeOutcome::DecryptHelper);
    }

    // Keyed Caesar: `f(pt, k) = pt + k`.
    if sh1 == s1 && sh2 == s2 {
        let mut matches = Vec::new();
        for s in 0u8..26 {
            if call(session, &pt, s)?.as_deref() == Some(ct1.as_slice()) {
                matches.push(s);
            }
        }
        if matches.as_slice() != [s1] {
            return Ok(ProbeOutcome::NoMatch);
        }
        let mut successes = 0usize;
        let trials = 4usize;
        for _ in 0..trials {
            let fresh = rng.z26_vec(pt_len);
            let k = (rng.range(25) + 1) as u8;
            let Some(ct_fresh) = call(session, &fresh, k)? else {
                break;
            };
            if ct_fresh != fresh && uniform_z26_shift(&fresh, &ct_fresh) == Some(k) {
                successes += 1;
            }
        }
        if successes == trials {
            return Ok(ProbeOutcome::Witness(build_caesar_eval_witness(
                cand,
                s1,
                mode_label,
                vec![
                    format!(
                        "Execute `{}(random pt, {s1})` and `{}(random pt, {s2})` -> exact additive shifts +{s1} and +{s2} mod 26",
                        cand.name, cand.name
                    ),
                    format!("Exhaustive key search s in 0..26 on random plaintext uniquely recovers shift={s1}"),
                    format!(
                        "Re-executed {trials} fresh random (pt, shift) pairs: shift model held {successes}/{trials} -> VERIFIED"
                    ),
                ],
                Some(successes as f64 / trials as f64),
                Some(1),
                Some(pt_len as u64),
            )));
        }
    }

    // Fixed-shift Caesar ignoring `k`.
    if sh1 == sh2 && sh1 != 0 {
        let shift = sh1;
        let mut successes = 0usize;
        let trials = 4usize;
        for _ in 0..trials {
            let fresh = rng.z26_vec(pt_len);
            let k = rng.range(26) as u8;
            let Some(ct_fresh) = call(session, &fresh, k)? else {
                break;
            };
            if ct_fresh != fresh && uniform_z26_shift(&fresh, &ct_fresh) == Some(shift) {
                successes += 1;
            }
        }
        if successes == trials {
            return Ok(ProbeOutcome::Witness(build_caesar_eval_witness(
                cand,
                shift,
                mode_label,
                vec![
                    format!(
                        "Execute `{}(random pt, {s1})` and `{}(random pt, {s2})` -> fixed monoalphabetic shift +{shift} mod 26",
                        cand.name, cand.name
                    ),
                    format!(
                        "Re-executed {trials} fresh random plaintexts: fixed shift +{shift} held {successes}/{trials} -> VERIFIED"
                    ),
                ],
                Some(successes as f64 / trials as f64),
                Some(1),
                Some(pt_len as u64),
            )));
        }
    }

    Ok(ProbeOutcome::NoMatch)
}

fn build_caesar_eval_witness(
    cand: &CandidateFn<'_>,
    shift: u8,
    mode_label: &str,
    trace_steps: Vec<String>,
    observed_advantage: Option<f64>,
    queries: Option<u64>,
    data_bytes: Option<u64>,
) -> AttackWitness {
    let ks = resolve_key_msg_indices(cand).and_then(|(k, _)| candidate_keyspace(cand, k));
    let (total_desc, log2_desc) = match ks.as_ref() {
        Some(ks) => {
            let total = ks
                .total_u128
                .map(|t| t.to_string())
                .unwrap_or_else(|| format!("2^{}", fmt_log2(ks)));
            let log2 = ks
                .exact_pow2_bits
                .map(|b| b.to_string())
                .unwrap_or_else(|| format!("{:.4}", ks.log2));
            (total, log2)
        }
        None => ("26".to_string(), format!("{:.4}", 26f64.log2())),
    };
    let ks_text = format!(
        "Measured keyspace size {total_desc} provides only log2|K| = {log2_desc} bits of security."
    );
    let summary = format!(
        "Caesar / monoalphabetic shift cipher `{}` broken via proofoven-eval exhaustive key search: recovered shift={shift} ({mode_label}; {ks_text}).",
        cand.name
    );
    let repairs = vec![
        "Replace Caesar shift cipher with an IND-CPA / AEAD scheme (e.g., AES-256-GCM or ChaCha20-Poly1305).".to_string(),
        ks_text,
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-19",
        &repairs,
    );
    AttackWitness {
        attack_id: "BRK-19".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps,
        recovered_secret: Some(format!("shift={shift}")),
        observed_advantage,
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries,
        data_bytes,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

