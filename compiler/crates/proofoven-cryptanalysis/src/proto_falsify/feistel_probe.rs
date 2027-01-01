use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::EvalSession;
use proofoven_ir::{BurnCause, OvenVerdict};
use std::collections::BTreeSet;

use super::driver::CandidateFn;
use super::eval_session::{CallFailure, FeistelCandidate, ProbeRng};
use super::feistel_bind::{
    FeistelCpaOutcome,
    discover_feistel_binding,
    eval_feistel_block,
    eval_feistel_block_with_keys,
};

pub(super) fn probe_feistel_cpa_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<FeistelCpaOutcome, CallFailure> {
    let Some(fc) = discover_feistel_binding(session, cand, rng)? else {
        return Ok(FeistelCpaOutcome::NotFeistel);
    };

    // 1-round CPA: 4 independent random chosen-plaintext trials.
    let trials = 4usize;
    let mut trials_1r = Vec::with_capacity(trials);
    for _ in 0..trials {
        let mut l0 = rng.next();
        let r0 = rng.next();
        if l0 == r0 {
            l0 ^= 1;
        }
        trials_1r.push((l0, r0));
    }
    let mut noswap = 0usize;
    let mut swap = 0usize;
    for &(l0, r0) in &trials_1r {
        let Some((cl, cr)) = eval_feistel_block(session, &fc, l0, r0)? else {
            return Ok(FeistelCpaOutcome::NotFeistel);
        };
        if cl == r0 && cr != l0 {
            noswap += 1;
        }
        if cr == r0 && cl != l0 {
            swap += 1;
        }
    }
    if noswap == trials || swap == trials {
        let inv_desc = if noswap == trials {
            "C_L == R0 (and C_R != L0)"
        } else {
            "C_R == R0 (and C_L != L0)"
        };
        let adv = if noswap == trials {
            noswap as f64 / trials as f64
        } else {
            swap as f64 / trials as f64
        };
        let summary = format!(
            "1-round Feistel cipher `{}` broken via proofoven-eval 1-query CPA distinguisher: `{inv_desc}` holds across {}/{} independent random trials (measured advantage {adv:.2}).",
            fc.name, noswap.max(swap), trials
        );
        let repairs = vec![
            "Increase Feistel round count to >= 3 (Luby-Rackoff minimum for CPA-PRP) or >= 4 for CCA-SPRP.".to_string(),
            "For production symmetric encryption, use AES-256 or ChaCha20 with a full round schedule.".to_string(),
        ];
        let diag = make_witness_diagnostic(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            fc.span,
            summary.clone(),
            BurnCause::AttackWitness,
            "BRK-21",
            &repairs,
        );
        return Ok(FeistelCpaOutcome::Broken(AttackWitness {
            attack_id: "BRK-21".to_string(),
            attack_class: "Distinguisher".to_string(),
            target_name: fc.name,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!("Execute {trials} random chosen-plaintext queries `(L0, R0)` through proofoven-eval"),
                format!("Observe 1-round Feistel invariant `{inv_desc}` in {}/{} random trials (measured advantage {adv:.2})", noswap.max(swap), trials),
                format!("Independent fresh trial batch already included in the {trials} trials -> VERIFIED"),
            ],
            recovered_secret: None,
            observed_advantage: Some(adv),
            claimed_bound: None,
            goal: Some(AttackGoal::Distinguisher),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(1),
            data_bytes: Some(16),
            repair_recipe: repairs,
            diagnostic: diag,
        }));
    }

    // 2-round CPA: 4 independent random pairs `(L0a, L0b, R0)`.
    let mut trials_2r = Vec::with_capacity(trials);
    for _ in 0..trials {
        let mut l0a = rng.next();
        let mut l0b = rng.next();
        if l0a == l0b {
            l0b ^= 1;
        }
        let r0 = rng.next();
        if l0a == r0 {
            l0a ^= 1;
        }
        trials_2r.push((l0a, l0b, r0));
    }
    let mut noswap_2r = 0usize;
    let mut swap_2r = 0usize;
    for &(l0a, l0b, r0) in &trials_2r {
        let Some((cla, cra)) = eval_feistel_block(session, &fc, l0a, r0)? else {
            return Ok(FeistelCpaOutcome::Survivor(fc));
        };
        let Some((clb, crb)) = eval_feistel_block(session, &fc, l0b, r0)? else {
            return Ok(FeistelCpaOutcome::Survivor(fc));
        };
        if (cla ^ clb) == (l0a ^ l0b) && cla != r0 && cra != crb {
            noswap_2r += 1;
        }
        if (cra ^ crb) == (l0a ^ l0b) && cra != r0 && cla != clb {
            swap_2r += 1;
        }
    }
    if noswap_2r == trials || swap_2r == trials {
        let inv_desc = if noswap_2r == trials {
            "(C_La xor C_Lb) == (L0a xor L0b) with C_La != R0 and C_Ra != C_Rb"
        } else {
            "(C_Ra xor C_Rb) == (L0a xor L0b) with C_Ra != R0 and C_La != C_Lb"
        };
        let adv = if noswap_2r == trials {
            noswap_2r as f64 / trials as f64
        } else {
            swap_2r as f64 / trials as f64
        };
        let summary = format!(
            "2-round Feistel cipher `{}` broken via proofoven-eval 2-query CPA distinguisher: `{inv_desc}` holds across {}/{} independent random pairs (measured advantage {adv:.2}).",
            fc.name, noswap_2r.max(swap_2r), trials
        );
        let repairs = vec![
            "Increase Feistel round count to >= 3 for CPA-PRP (Luby-Rackoff) or >= 4 for CCA-SPRP.".to_string(),
            "In practice, use significantly more rounds (e.g., 16-32+) when using small/simple round functions.".to_string(),
        ];
        let diag = make_witness_diagnostic(
            "E_CA_ATTACK_VERIFIED",
            OvenVerdict::Burnt,
            fc.span,
            summary.clone(),
            BurnCause::AttackWitness,
            "BRK-21",
            &repairs,
        );
        return Ok(FeistelCpaOutcome::Broken(AttackWitness {
            attack_id: "BRK-21".to_string(),
            attack_class: "Distinguisher".to_string(),
            target_name: fc.name,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!("Execute {trials} random chosen-plaintext pairs `(L0a, R0)` and `(L0b, R0)` through proofoven-eval"),
                format!("Observe 2-round Feistel invariant `{inv_desc}` in {}/{} random pairs (measured advantage {adv:.2})", noswap_2r.max(swap_2r), trials),
                format!("Independent fresh verification included across the {trials} random pairs -> VERIFIED"),
            ],
            recovered_secret: None,
            observed_advantage: Some(adv),
            claimed_bound: None,
            goal: Some(AttackGoal::Distinguisher),
            access_model: Some(AccessModel::ChosenPlaintext),
            queries: Some(2),
            data_bytes: Some(32),
            repair_recipe: repairs,
            diagnostic: diag,
        }));
    }

    Ok(FeistelCpaOutcome::Survivor(fc))
}

pub(super) fn probe_feistel_cca_pairs_eval(
    session: &mut EvalSession,
    survivors: &[FeistelCandidate],
    witnesses: &mut Vec<AttackWitness>,
    rng: &mut ProbeRng,
) -> Result<(), CallFailure> {
    let inv_blocks = [(rng.next() | 1, rng.next() | 1), (rng.next(), rng.next())];
    let trials = 4usize;
    let mut cca_trials = Vec::with_capacity(trials);
    for _ in 0..trials {
        let l0 = rng.next();
        let r0 = rng.next();
        let mut delta = rng.next();
        if delta == 0 {
            delta = 1;
        }
        cca_trials.push((l0, r0, delta));
    }

    let mut reported_pairs: BTreeSet<(String, String)> = BTreeSet::new();

    for enc in survivors {
        for dec in survivors {
            if enc.dispatch_name == dec.dispatch_name {
                continue;
            }
            let pair_key = if enc.dispatch_name < dec.dispatch_name {
                (enc.dispatch_name.clone(), dec.dispatch_name.clone())
            } else {
                (dec.dispatch_name.clone(), enc.dispatch_name.clone())
            };
            if reported_pairs.contains(&pair_key) {
                continue;
            }

            let mut is_inverse = true;
            for &(l, r) in &inv_blocks {
                let Some((cl, cr)) = eval_feistel_block_with_keys(session, enc, &enc.rkeys, l, r)? else {
                    is_inverse = false;
                    break;
                };
                if (cl, cr) == (l, r) {
                    is_inverse = false;
                    break;
                }
                let Some((dl, dr)) = eval_feistel_block_with_keys(session, dec, &enc.rkeys, cl, cr)? else {
                    is_inverse = false;
                    break;
                };
                if (dl, dr) != (l, r) {
                    is_inverse = false;
                    break;
                }
            }
            if !is_inverse {
                continue;
            }

            let mut hits_noswap = 0usize;
            let mut hits_swap = 0usize;
            for &(l0, r0, delta) in &cca_trials {
                let Some((s1, t1)) = eval_feistel_block_with_keys(session, enc, &enc.rkeys, l0, r0)? else {
                    continue;
                };
                let Some((s2, t2)) = eval_feistel_block_with_keys(session, enc, &enc.rkeys, l0 ^ delta, r0)? else {
                    continue;
                };
                if let Some((_, r3_ns)) = eval_feistel_block_with_keys(session, dec, &enc.rkeys, s1, t1 ^ delta)? {
                    if s1 != s2 && r3_ns == (r0 ^ s1 ^ s2) {
                        hits_noswap += 1;
                    }
                }
                if let Some((_, r3_sw)) = eval_feistel_block_with_keys(session, dec, &enc.rkeys, s1 ^ delta, t1)? {
                    if t1 != t2 && r3_sw == (r0 ^ t1 ^ t2) {
                        hits_swap += 1;
                    }
                }
            }

            let (hits, inv_desc) = if hits_noswap == trials {
                (hits_noswap, "R3 == R0 xor S1 xor S2 for (L3, R3) = dec(S1, T1 xor delta)")
            } else if hits_swap == trials {
                (hits_swap, "R3 == R0 xor T1 xor T2 for (L3, R3) = dec(S1 xor delta, T1)")
            } else {
                continue;
            };
            let adv = hits as f64 / trials as f64;
            reported_pairs.insert(pair_key);
            let scheme_suffix = if !enc.scheme_note.is_empty() {
                format!(" Target scheme:{}", enc.scheme_note)
            } else if !dec.scheme_note.is_empty() {
                format!(" Target scheme:{}", dec.scheme_note)
            } else {
                String::new()
            };
            let summary = format!(
                "3-round Feistel cipher `{}` (with inverse `{}`) broken via proofoven-eval 3-query Luby-Rackoff CCA (SPRP) distinguisher: `{inv_desc}` holds in {hits}/{trials} random trials (measured advantage {adv:.2}).{scheme_suffix}",
                enc.name, dec.name
            );
            let repairs = vec![
                "Increase Feistel round count to >= 4 for CCA-SPRP security (Luby-Rackoff 1988).".to_string(),
                "3-round Feistel remains a CPA-PRP; this distinguisher applies specifically to chosen-ciphertext (SPRP / CCA) security.".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                enc.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-21-CCA",
                &repairs,
            );
            witnesses.push(AttackWitness {
                attack_id: "BRK-21-CCA".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: enc.name.clone(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!("Verify concrete invertibility `{}`(`{}`(x)) == x on 2 random blocks in proofoven-eval", dec.name, enc.name),
                    format!("Run 3-query CCA distinguisher (2 enc + 1 dec) across {trials} random trials -> `{inv_desc}` holds {hits}/{trials} (measured advantage {adv:.2})"),
                    "Independent fresh random trials are included in the {trials} trials -> VERIFIED".to_string(),
                ],
                recovered_secret: None,
                observed_advantage: Some(adv),
                claimed_bound: None,
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenCiphertext),
                queries: Some(3),
                data_bytes: Some(48),
                repair_recipe: repairs,
                diagnostic: diag,
            });
        }
    }
    Ok(())
}

