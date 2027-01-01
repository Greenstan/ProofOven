use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::EvalSession;
use proofoven_ir::{BurnCause, OvenVerdict};

use super::driver::CandidateFn;
use super::eval_session::{CallFailure, ProbeOutcome, ProbeRng};
use super::value_conv::z26_to_upper_string;
use super::vigenere_eq::{is_budget_error, probe_eq_key_vigenere_or_otp};

pub(super) fn check_vigenere_two_arg<F>(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
    mode_label: &str,
    call: F,
) -> Result<ProbeOutcome, CallFailure>
where
    F: Fn(&mut EvalSession, &[u8], &[u8]) -> Result<Option<Vec<u8>>, CallFailure>,
{
    // Wider key-length family: 1, 5, 11, 20 and random lengths.
    for attempt in 0..6 {
        let key_len = match attempt {
            0 => 1,
            1 => 5,
            2 => 11,
            3 => 20,
            _ => 2 + rng.range_usize(22),
        };
        if key_len == 0 {
            continue;
        }
        let mut key = rng.z26_vec(key_len);
        if key.iter().all(|&x| x == key[0]) {
            key[0] = (key[0] + 1) % 26;
        }
        let pt_len = (key_len * 3).max(24) + rng.range_usize(13);
        if pt_len == key_len {
            continue;
        }
        let m0 = vec![0u8; pt_len];
        let ct0 = match call(session, &m0, &key) {
            Ok(Some(v)) => v,
            // Shape mismatch on this key/plaintext length: try another mode/length.
            Ok(None) => continue,
            Err(CallFailure::Inconclusive(reason)) => {
                // Distinguish genuine OTP preconditions (`|key| >= |pt|` consuming the full key)
                // from length-guarded repeating-key ciphers (`key[i % k]`) and unconditional aborts.
                if !is_budget_error(&reason) {
                    return probe_eq_key_vigenere_or_otp(
                        session,
                        cand,
                        rng,
                        mode_label,
                        pt_len,
                        &reason,
                        &call,
                    );
                }
                return Err(CallFailure::Inconclusive(reason));
            }
            Err(e) => return Err(e),
        };
        if ct0.len() != pt_len {
            continue;
        }
        let periodic = (0..pt_len).all(|i| ct0[i] == ct0[i % key_len]);
        let non_constant = ct0[..key_len].iter().any(|&x| x != ct0[0]);
        if !periodic || !non_constant {
            continue;
        }
        let k_hat = ct0[..key_len].to_vec();

        // Filter out subtraction decryption helpers `(ct - k) % 26`.
        if k_hat != key {
            let mut p = rng.z26_vec(pt_len);
            if p.iter().all(|&x| x == p[0]) {
                p[0] = (p[0] + 1) % 26;
            }
            let ct = p
                .iter()
                .enumerate()
                .map(|(i, &x)| (x + key[i % key_len]) % 26)
                .collect::<Vec<_>>();
            if let Some(rt) = call(session, &ct, &key)?
                && rt == p
            {
                return Ok(ProbeOutcome::DecryptHelper);
            }
        }

        // Control query with random plaintext: additive repeating-key model must hold.
        let mut pt1 = rng.z26_vec(pt_len);
        if pt1.iter().all(|&x| x == pt1[0]) {
            pt1[0] = (pt1[0] + 1) % 26;
        }
        let Some(ct1) = call(session, &pt1, &key)? else {
            continue;
        };
        if ct1.len() != pt_len || ct1 == pt1 {
            continue;
        }
        let additive_ok = k_hat == key
            && ct1
                .iter()
                .enumerate()
                .all(|(i, &c)| (pt1[i] + k_hat[i % key_len]) % 26 == c);
        if additive_ok {
            // Fresh re-execution verifier: separate loop over new random plaintexts,
            // comparing original-key and recovered-key calls.
            let mut successes = 0usize;
            let trials = 4usize;
            for _ in 0..trials {
                let pt = rng.z26_vec(pt_len);
                let Some(c_orig) = call(session, &pt, &key)? else {
                    break;
                };
                let Some(c_rec) = call(session, &pt, &k_hat)? else {
                    break;
                };
                if c_orig.len() == pt_len
                    && c_orig != pt
                    && c_orig == c_rec
                    && pt
                        .iter()
                        .enumerate()
                        .all(|(i, &p)| (p + k_hat[i % key_len]) % 26 == c_orig[i])
                {
                    successes += 1;
                }
            }
            if successes == trials {
                let key_str = z26_to_upper_string(&k_hat);
                let summary = format!(
                    "Repeating-key Vigenere cipher `{}` broken via proofoven-eval CPA distinguisher + exact key recovery: recovered key \"{key_str}\" (len={key_len}, {mode_label}, measured advantage {:.2} over {trials} fresh random trials).",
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
                            "Execute `{}` with random key len={key_len} on constant plaintext -> periodic ciphertext",
                            cand.name
                        ),
                        format!("Recover key \"{key_str}\" from constant-plaintext ciphertext"),
                        format!(
                            "Re-executed fresh random plaintexts: original/recovered key agree and additive model holds {successes}/{trials} -> VERIFIED"
                        ),
                    ],
                    recovered_secret: Some(key_str),
                    observed_advantage: Some(successes as f64 / trials as f64),
                    claimed_bound: None,
                    goal: Some(AttackGoal::KeyRecovery),
                    access_model: Some(AccessModel::ChosenPlaintext),
                    queries: Some(1),
                    data_bytes: Some(pt_len as u64),
                    repair_recipe: repairs,
                    diagnostic: diag,
                }));
            }
            continue;
        }

        // Non-additive periodic cipher: constant random plaintext still reveals the
        // exact period; measure that property across fresh random constant queries.
        let mut hits = 0usize;
        let trials = 4usize;
        for _ in 0..trials {
            let c = rng.range(26) as u8;
            let m = vec![c; pt_len];
            let Some(ct) = call(session, &m, &key)? else {
                break;
            };
            if ct.len() == pt_len
                && ct != m
                && ct != ct0
                && (0..pt_len).all(|i| ct[i] == ct[i % key_len])
                && ct[..key_len].iter().any(|&x| x != ct[0])
            {
                hits += 1;
            }
        }
        if hits == trials {
            let summary = format!(
                "Repeating-key polyalphabetic cipher `{}` broken via proofoven-eval CPA distinguisher: random constant plaintext leaks exact period {key_len} ({mode_label}, measured advantage {:.2} over {trials} fresh queries).",
                cand.name,
                hits as f64 / trials as f64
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
                attack_class: "Distinguisher".to_string(),
                target_name: cand.name.to_string(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Execute `{}` with random key len={key_len} on random constant plaintext -> periodic ciphertext", cand.name),
                    format!("Fresh random constant queries preserved exact period in {hits}/{trials} trials -> VERIFIED"),
                ],
                recovered_secret: None,
                observed_advantage: Some(hits as f64 / trials as f64),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(1),
                data_bytes: Some(pt_len as u64),
                repair_recipe: repairs,
                diagnostic: diag,
            }));
        }
    }

    Ok(ProbeOutcome::NoMatch)
}

pub(super) fn vigenere_repairs() -> Vec<String> {
    vec![
        "Do not reuse keys across positions (`|key|` must be >= `|pt|` with fresh uniform randomness for one-time-pad secrecy).".to_string(),
        "Replace with a modern AEAD cipher (e.g., ChaCha20-Poly1305 or AES-256-GCM) with unique nonces.".to_string(),
    ]
}

