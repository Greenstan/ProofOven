use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict};
use proofoven_ir::type_canon::CanonType;

use super::driver::CandidateFn;
use super::eval_session::{CallFailure, ProbeOutcome, ProbeRng, call_fn_bounded};
use super::value_conv::{
    value_to_ascii_z26_vec,
    value_to_z26_vec,
    z26_list_val,
    z26_to_upper_string,
};
use super::vigenere_two_arg::{check_vigenere_two_arg, vigenere_repairs};

// ---------------------------------------------------------------------------
// 5b. Repeating-Key Polyalphabetic / Vigenere (`BRK-20`)
// ---------------------------------------------------------------------------

/// Map a `call_fn_bounded` result into a probe result, treating argument-shape
/// mismatches as "not applicable" and budget/internal errors as inconclusive.
pub(super) fn call_and_convert<F>(
    res: Result<Value, CallFailure>,
    convert: F,
) -> Result<Option<Vec<u8>>, CallFailure>
where
    F: FnOnce(Value) -> Option<Vec<u8>>,
{
    match res {
        Ok(v) => Ok(convert(v)),
        Err(CallFailure::ShapeMismatch) => Ok(None),
        Err(e) => Err(e),
    }
}

/// A declared scalar type that cannot hold a plaintext/key sequence. Untyped parameters
/// (`Any`), `Bits`/`Bytes`, lists and named types are not scalars here.
pub(super) fn is_declared_scalar(c: &CanonType) -> bool {
    matches!(
        c,
        CanonType::Int
            | CanonType::Nat
            | CanonType::Bool
            | CanonType::Float
            | CanonType::Byte
            | CanonType::ZMod(_)
            | CanonType::Field(_)
    )
}

pub(super) fn probe_vigenere_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<ProbeOutcome, CallFailure> {
    // KI-02: every Vigenère mode passes sequences (Z_26 lists, ASCII `Str` or `Bytes`) as the
    // plaintext and key. A parameter declared as a scalar cannot take either, and an adversary
    // can only submit well-typed inputs, so such a candidate is not a Vigenère target. Calling
    // it anyway (e.g. `complete_subtree_cover(m_leaves: Int, ...)` with `Bytes`) made `Bytes`
    // arithmetic yield a 63-bit loop bound and burned the whole step budget.
    if cand.param_canons.iter().any(is_declared_scalar)
        || cand.ret_canon.as_ref().is_some_and(is_declared_scalar)
    {
        return Ok(ProbeOutcome::NoMatch);
    }
    if cand.params.len() == 2 {
        // Mode 1: Z_26 integer lists — try `(pt, key)` then `(key, pt)`.
        for swapped in [false, true] {
            let outcome = check_vigenere_two_arg(
                session,
                cand,
                rng,
                "Z_26 list",
                |sess, pt, k| {
                    let args = if swapped {
                        vec![z26_list_val(k), z26_list_val(pt)]
                    } else {
                        vec![z26_list_val(pt), z26_list_val(k)]
                    };
                    call_and_convert(
                        call_fn_bounded(sess, &cand.dispatch_name, args),
                        |v| value_to_z26_vec(&v),
                    )
                },
            )?;
            if !matches!(outcome, ProbeOutcome::NoMatch) {
                return Ok(outcome);
            }
        }

        // Mode 2: ASCII `Str` or `Bytes`.
        for use_bytes in [false, true] {
            for swapped in [false, true] {
                let make_val = |xs: &[u8]| -> Value {
                    let s = z26_to_upper_string(xs);
                    if use_bytes {
                        Value::Bytes(s.into_bytes())
                    } else {
                        Value::Str(s)
                    }
                };
                let label = if use_bytes { "ASCII Bytes" } else { "ASCII Str" };
                let outcome = check_vigenere_two_arg(
                    session,
                    cand,
                    rng,
                    label,
                    |sess, pt, k| {
                        let args = if swapped {
                            vec![make_val(k), make_val(pt)]
                        } else {
                            vec![make_val(pt), make_val(k)]
                        };
                        call_and_convert(
                            call_fn_bounded(sess, &cand.dispatch_name, args),
                            |v| value_to_ascii_z26_vec(&v),
                        )
                    },
                )?;
                if !matches!(outcome, ProbeOutcome::NoMatch) {
                    return Ok(outcome);
                }
            }
        }
    } else if cand.params.len() == 1 {
        // 1-arg fixed repeating-key polyalphabetic function `f(pt)` over Z_26.
        let label = "Z_26 list";
        let pt_len = 24 + rng.range_usize(9);
        let c0 = rng.range(26) as u8;
        let m0 = vec![c0; pt_len];
        let Some(ct0) = call_and_convert(
            call_fn_bounded(session, &cand.dispatch_name, vec![z26_list_val(&m0)]),
            |v| value_to_z26_vec(&v),
        )?
        else {
            return Ok(ProbeOutcome::NoMatch);
        };
        if ct0.len() != pt_len {
            return Ok(ProbeOutcome::NoMatch);
        }
        let Some(period) = (2..=12.min(pt_len / 2)).find(|&p| {
            (0..pt_len - p).all(|i| ct0[i] == ct0[i + p])
                && ct0[..p].iter().any(|&x| x != ct0[0])
        }) else {
            return Ok(ProbeOutcome::NoMatch);
        };
        let shifts: Vec<u8> = ct0[..period]
            .iter()
            .map(|&x| (x + 26 - c0) % 26)
            .collect();
        let key_str = z26_to_upper_string(&shifts);
        let key_canon = shifts.clone();
        // Fresh re-execution on new random plaintexts.
        let mut successes = 0usize;
        let trials = 4usize;
        let mut queries = 1u64;
        let mut data_bytes = pt_len as u64;
        for _ in 0..trials {
            let pt = rng.z26_vec(pt_len);
            queries += 1;
            data_bytes += pt_len as u64;
            let Some(ct) = call_and_convert(
                call_fn_bounded(session, &cand.dispatch_name, vec![z26_list_val(&pt)]),
                |v| value_to_z26_vec(&v),
            )?
            else {
                break;
            };
            if ct.len() == pt_len
                && ct != pt
                && pt
                    .iter()
                    .enumerate()
                    .all(|(i, &p)| (p + key_canon[i % period]) % 26 == ct[i])
            {
                successes += 1;
            }
        }
        if successes == trials {
            let repairs = vigenere_repairs();
            let summary = format!(
                "Repeating-key polyalphabetic cipher `{}` broken via proofoven-eval 1-query CPA distinguisher + key recovery: measured period={period}, recovered key \"{key_str}\" ({label}, measured advantage {:.2} over {trials} fresh random trials).",
                cand.name,
                successes as f64 / trials as f64
            );
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                cand.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-20",
                &repairs,
            );
            return Ok(ProbeOutcome::Witness(AttackWitness {
                attack_id: "BRK-20".to_string(),
                attack_class: "KeyRecovery".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!(
                        "Execute `{}(constant {c0} x {pt_len})` in proofoven-eval ({label}) -> exact period {period} ciphertext",
                        cand.name
                    ),
                    format!("Recovered key shifts \"{key_str}\" from constant-plaintext query"),
                    format!(
                        "Re-executed on {trials} fresh random plaintexts: additive model matched {successes}/{trials} -> VERIFIED"
                    ),
                ],
                recovered_secret: Some(key_str),
                observed_advantage: Some(successes as f64 / trials as f64),
                claimed_bound: None,
                goal: Some(AttackGoal::KeyRecovery),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(queries),
                data_bytes: Some(data_bytes),
                repair_recipe: repairs,
                diagnostic: diag,
            }));
        }
    }

    Ok(ProbeOutcome::NoMatch)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn is_budget_error(reason: &str) -> bool {
    let low = reason.to_ascii_lowercase();
    low.contains("step limit")
        || low.contains("budget")
        || low.contains("timeout")
        || low.contains("timed out")
        || low.contains("exceeded")
}

/// Probe `|key| == |pt|` after a short-key call aborted with a non-budget precondition error.
/// A genuine OTP / full-key cipher changes output when the tail half of `eq_key` is mutated
/// and produces non-periodic output on a non-constant key; repeating-key ciphers (`key[i % k]`)
/// produce periodic output ignoring the tail key bytes and are recovered as verified `BRK-20`.
pub(super) fn probe_eq_key_vigenere_or_otp<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
    mode_label: &str,
    pt_len: usize,
    orig_reason: &str,
    call: &F,
) -> Result<ProbeOutcome, CallFailure>
where
    F: Fn(&mut EvalSession, &[u8], &[u8]) -> Result<Option<Vec<u8>>, CallFailure>,
{
    let eq_len = pt_len.max(48);
    let half = eq_len / 2;
    let m0 = vec![0u8; eq_len];
    let mut eq_key = rng.z26_vec(eq_len);
    if eq_key.iter().all(|&x| x == eq_key[0]) {
        eq_key[0] = (eq_key[0] + 1) % 26;
    }

    let eq_ct = match call(session, &m0, &eq_key) {
        Ok(Some(v)) if v.len() == eq_len => v,
        Ok(None) => return Ok(ProbeOutcome::NoMatch),
        _ => return Err(CallFailure::Inconclusive(orig_reason.to_string())),
    };

    let mut eq_key_mut = eq_key.clone();
    for b in &mut eq_key_mut[half..] {
        *b = (*b + 1) % 26;
    }
    let eq_ct_mut = match call(session, &m0, &eq_key_mut) {
        Ok(Some(v)) if v.len() == eq_len => v,
        Ok(None) => return Ok(ProbeOutcome::NoMatch),
        _ => return Err(CallFailure::Inconclusive(orig_reason.to_string())),
    };

    // Check for repeating-key periodicity on `eq_key` (`period <= eq_len / 2`).
    let period_opt = (1..=half).find(|&p| {
        let is_periodic = (0..eq_len).all(|i| eq_ct[i] == eq_ct[i % p]);
        if !is_periodic {
            return false;
        }
        if p == 1 {
            eq_ct[0] != 0
        } else {
            eq_ct[..p].iter().any(|&x| x != eq_ct[0])
        }
    });

    if let Some(period) = period_opt {
        let k_hat = eq_ct[..period].to_vec();

        // Filter out subtraction decryption helpers `(ct - k) % 26`.
        if k_hat != eq_key[..period] {
            let mut p = rng.z26_vec(eq_len);
            if p.iter().all(|&x| x == p[0]) {
                p[0] = (p[0] + 1) % 26;
            }
            let ct = p
                .iter()
                .enumerate()
                .map(|(i, &x)| (x + eq_key[i % period]) % 26)
                .collect::<Vec<_>>();
            if let Some(rt) = call(session, &ct, &eq_key)?
                && rt == p
            {
                return Ok(ProbeOutcome::DecryptHelper);
            }
        }

        // Verify exact repeating-key additive recovery across fresh random plaintexts
        // and fresh tail-randomized equal-length keys sharing `k_hat`.
        let trials = 4usize;
        let mut successes = 0usize;
        for _ in 0..trials {
            let pt = rng.z26_vec(eq_len);
            let mut alt_key = rng.z26_vec(eq_len);
            alt_key[..period].copy_from_slice(&k_hat);
            let Some(c_orig) = call(session, &pt, &eq_key)? else {
                break;
            };
            let Some(c_alt) = call(session, &pt, &alt_key)? else {
                break;
            };
            if c_orig.len() == eq_len
                && c_orig != pt
                && c_orig == c_alt
                && pt
                    .iter()
                    .enumerate()
                    .all(|(i, &x)| (x + k_hat[i % period]) % 26 == c_orig[i])
            {
                successes += 1;
            }
        }
        if successes == trials {
            let key_str = z26_to_upper_string(&k_hat);
            let summary = format!(
                "Repeating-key Vigenere cipher `{}` broken via proofoven-eval CPA distinguisher + exact key recovery (even with |key| >= |pt| guard): recovered key \"{key_str}\" (period={period}, {mode_label}, key tail ignored, measured advantage {:.2} over {trials} fresh random trials).",
                cand.name,
                successes as f64 / trials as f64
            );
            let repairs = vigenere_repairs();
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                cand.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-20",
                &repairs,
            );
            return Ok(ProbeOutcome::Witness(AttackWitness {
                attack_id: "BRK-20".to_string(),
                attack_class: "KeyRecovery".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!(
                        "Execute `{}` with |key| == |pt| == {eq_len} on zero plaintext -> exact period {period} ciphertext",
                        cand.name
                    ),
                    format!(
                        "Mutate key[{half}..] and re-execute with fresh tails: key[{period}..] ignored, recovered repeating key \"{key_str}\""
                    ),
                    format!(
                        "Re-executed {trials} fresh random plaintexts with tail-randomized keys: additive model matched {successes}/{trials} -> VERIFIED"
                    ),
                ],
                recovered_secret: Some(key_str),
                observed_advantage: Some(successes as f64 / trials as f64),
                claimed_bound: None,
                goal: Some(AttackGoal::KeyRecovery),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(2),
                data_bytes: Some((eq_len * 2) as u64),
                repair_recipe: repairs,
                diagnostic: diag,
            }));
        }
        return Err(CallFailure::Inconclusive(orig_reason.to_string()));
    }

    // Only accept as OTP/full-key (`NoMatch`) when mutating the tail half of `eq_key`
    // genuinely changes the output without leaving a trailing suffix untouched.
    let tail_changed = eq_ct_mut != eq_ct;
    let trailing_suffix_unchanged =
        eq_len - half >= 4 && eq_ct_mut[eq_len - 4..] == eq_ct[eq_len - 4..];
    if tail_changed && !trailing_suffix_unchanged {
        Ok(ProbeOutcome::NoMatch)
    } else {
        Err(CallFailure::Inconclusive(orig_reason.to_string()))
    }
}

