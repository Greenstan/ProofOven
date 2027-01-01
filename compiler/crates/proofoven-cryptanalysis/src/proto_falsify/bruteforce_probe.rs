use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use std::time::Instant;

use super::bruteforce_helpers::{
    candidate_keyspace,
    is_algebraic_mul_operator,
    is_bare_scalar_zmod_helper,
    make_ordered_args,
    resolve_key_msg_indices,
};
use super::driver::CandidateFn;
use super::eval_session::{CA_EVAL_MAX_STEPS, CallFailure, ProbeRng, call_fn_with_budget};
use super::keyspace::{
    BRK22_MAX_EVAL_OPS,
    BRK22_WALL_CLOCK_CAP,
    fmt_log2,
    format_key_value,
    key_value_from_index,
    sample_probe_value,
};

pub(super) fn probe_bounded_bruteforce_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    existing_witnesses: &[AttackWitness],
    extra_diagnostics: &mut Vec<DiagnosticEnvelope>,
    lambda_bits: u64,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let max_keys = proofoven_ir::limits::BRUTE_FORCE_MAX_KEYS;
    let max_log2 = proofoven_ir::limits::BRUTE_FORCE_MAX_KEYS_LOG2;
    if cand.params.len() != 2 {
        return Ok(None);
    }
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
    let Some(key_idx) = key_idx_opt else {
        return Ok(None);
    };
    if is_bare_scalar_zmod_helper(cand, msg_idx, Some(key_idx)) {
        return Ok(None);
    }
    // Alpha-invariant: never gate standalone BRK-22 on `param_name_is_key` (`DEEP-AUX-09`).
    let Some(ks) = candidate_keyspace(cand, Some(key_idx)) else {
        return Ok(None);
    };
    let log2_str = fmt_log2(&ks);

    if ks.log2 > max_log2 as f64 + 1e-9 {
        // Too large to enumerate within the shared 2^24 bounded budget: warn if below λ.
        if ks.log2 < lambda_bits as f64 - 1e-9 {
            let key_label = ks
                .total_u128
                .map(|t| t.to_string())
                .unwrap_or_else(|| format!("2^{log2_str}"));
            let msg = format!(
                "Small keyspace for `{}`{}: measured log2|K| = {log2_str} < λ = {lambda_bits} (key type `{}`, |K| = {key_label}); keyspace exceeds the bounded exhaustive-search budget (2^{max_log2} keys) but is below the required security parameter.",
                cand.name,
                cand.scheme_note(),
                ks.canon
            );
            let already = extra_diagnostics.iter().any(|d| {
                d.code == "W_SMALL_KEYSPACE"
                    && d.message.contains(&format!("`{}`", cand.name))
                    && d.message.contains(&ks.canon.to_string())
            });
            if !already {
                extra_diagnostics.push(
                    DiagnosticEnvelope::warning("W_SMALL_KEYSPACE", cand.span, msg).with_repair(
                        format!(
                            "Use a key type with at least λ = {lambda_bits} bits of entropy (e.g. `Bits({lambda_bits})` or `Byte[{}]`).",
                            (lambda_bits + 7) / 8
                        ),
                    ),
                );
            }
        }
        return Ok(None);
    }

    // Avoid duplicate crossing if this candidate already produced a witness from another probe.
    if existing_witnesses.iter().any(|w| w.target_name == cand.name) {
        return Ok(None);
    }

    let Some(total) = ks.total_u128 else {
        return Ok(None);
    };
    if total == 0 || total > max_keys {
        return Ok(None);
    }
    let msg_canon = &cand.param_canons[msg_idx];
    let mut sample = || -> Option<Value> {
        sample_probe_value(msg_canon, rng.next(), None)
    };
    let Some(pt1) = sample() else {
        return Ok(None);
    };
    let mut pt2 = sample().unwrap_or_else(|| pt1.clone());
    let _pt3 = sample().unwrap_or_else(|| pt1.clone());
    if pt1 == pt2 {
        pt2 = sample_probe_value(msg_canon, rng.next() ^ 0xDEAD_BEEF, None)
            .unwrap_or_else(|| pt1.clone());
    }

    // Secret random key generated via evaluator keygen() when the scheme provides one.
    let mut oracle_key: Option<Value> = None;
    if let Some(sc) = &cand.scheme
        && let Some(kd) = &sc.keygen_dispatch
        && session.has_callable(kd)
    {
        if let Ok(kv) = call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
            oracle_key = Some(kv);
        }
    }
    if oracle_key.is_none() {
        let idx = (rng.next() as u128) % total;
        if let Some(k) = key_value_from_index(&ks.canon, idx) {
            oracle_key = Some(k);
        }
    }
    let Some(oracle_key) = oracle_key else {
        return Ok(None);
    };

    let mut queries = 0u64;
    let Some(args1) = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt1.clone(),
        Some(oracle_key.clone()),
    ) else {
        return Ok(None);
    };
    queries += 1;
    let ct1 = call_fn_with_budget(session, &cand.dispatch_name, args1, CA_EVAL_MAX_STEPS)?;
    let Some(args2) = make_ordered_args(
        cand.params.len(),
        msg_idx,
        Some(key_idx),
        pt2.clone(),
        Some(oracle_key.clone()),
    ) else {
        return Ok(None);
    };
    queries += 1;
    let ct2 = call_fn_with_budget(session, &cand.dispatch_name, args2, CA_EVAL_MAX_STEPS)?;
    if ct1 == pt1 && ct2 == pt2 {
        return Ok(None);
    }

    // For standalone (non-scheme) 2-arg functions, skip genuine algebraic multiplication /
    // bitwise-AND operators (such as `gf_mul`, `*`, or `&`) characterized by two-sided zero
    // absorption, commutativity, and distributivity + identity/idempotence — never purely
    // because `k == 0` outputs `0`.
    if cand.scheme.is_none()
        && is_algebraic_mul_operator(session, cand, msg_idx, key_idx, msg_canon, &ks.canon, total, rng)
    {
        return Ok(None);
    }

    let ops_start = session.op_count;
    let wall_start = Instant::now();
    let mut found: Option<(u128, Value, u128)> = None;
    let mut tried = 0u128;
    let mut hit_budget = false;
    for idx in 0..total {
        if session.op_count.saturating_sub(ops_start) > BRK22_MAX_EVAL_OPS
            || wall_start.elapsed() > BRK22_WALL_CLOCK_CAP
        {
            hit_budget = true;
            break;
        }
        tried += 1;
        let Some(kv) = key_value_from_index(&ks.canon, idx) else {
            continue;
        };
        let Some(args) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt1.clone(),
            Some(kv.clone()),
        ) else {
            continue;
        };
        let out = match call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)
        {
            Ok(v) => v,
            Err(CallFailure::ShapeMismatch) => continue,
            Err(CallFailure::Inconclusive(r)) => {
                return Err(CallFailure::Inconclusive(format!(
                    "brute-force search on `{}` became inconclusive after {tried} key(s): {r}",
                    cand.name
                )));
            }
        };
        if !proofoven_eval::stdlib::values_equal(&out, &ct1) {
            continue;
        }
        let Some(args2) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt2.clone(),
            Some(kv.clone()),
        ) else {
            continue;
        };
        let out2 = match call_fn_with_budget(session, &cand.dispatch_name, args2, CA_EVAL_MAX_STEPS)
        {
            Ok(v) => v,
            Err(CallFailure::ShapeMismatch) => continue,
            Err(CallFailure::Inconclusive(r)) => {
                return Err(CallFailure::Inconclusive(format!(
                    "brute-force search on `{}` became inconclusive during verification: {r}",
                    cand.name
                )));
            }
        };
        if proofoven_eval::stdlib::values_equal(&out2, &ct2) {
            found = Some((idx, kv, tried));
            break;
        }
    }
    let Some((found_idx, found_key, tried)) = found else {
        if hit_budget {
            return Err(CallFailure::Inconclusive(format!(
                "exhaustive key search over {total} keys on `{}` hit the wall-clock/operation cap after {tried} key(s)",
                cand.name
            )));
        }
        return Ok(None);
    };

    // Reject key-independent ciphers: if a different key also maps pt1 -> ct1, no key was recovered.
    if total > 1 {
        let alt_idx = if found_idx == 0 { 1 } else { 0 };
        if let Some(alt_key) = key_value_from_index(&ks.canon, alt_idx) {
            if let Some(args) = make_ordered_args(
                cand.params.len(),
                msg_idx,
                Some(key_idx),
                pt1.clone(),
                Some(alt_key),
            ) {
                if let Ok(alt_out) =
                    call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)
                    && proofoven_eval::stdlib::values_equal(&alt_out, &ct1)
                {
                    return Ok(None);
                }
            }
        }
    }

    // Fresh random-plaintext verification under the secret oracle key vs recovered key;
    // measure the success rate over several fresh inputs.
    let mut successes = 0usize;
    let trials = 4usize;
    let data_bytes = 0u64;
    for _ in 0..trials {
        let Some(pt_fresh) = sample_probe_value(msg_canon, rng.next(), None) else {
            break;
        };
        let Some(args_oracle) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt_fresh.clone(),
            Some(oracle_key.clone()),
        ) else {
            break;
        };
        let Some(args_cand) = make_ordered_args(
            cand.params.len(),
            msg_idx,
            Some(key_idx),
            pt_fresh.clone(),
            Some(found_key.clone()),
        ) else {
            break;
        };
        queries += 1;
        let ct_oracle =
            match call_fn_with_budget(session, &cand.dispatch_name, args_oracle, CA_EVAL_MAX_STEPS) {
                Ok(v) => v,
                Err(CallFailure::ShapeMismatch) => break,
                Err(e) => return Err(e),
            };
        let ct_cand =
            match call_fn_with_budget(session, &cand.dispatch_name, args_cand, CA_EVAL_MAX_STEPS) {
                Ok(v) => v,
                Err(CallFailure::ShapeMismatch) => break,
                Err(e) => return Err(e),
            };
        if proofoven_eval::stdlib::values_equal(&ct_oracle, &ct_cand)
            && !proofoven_eval::stdlib::values_equal(&ct_oracle, &pt_fresh)
        {
            successes += 1;
        }
    }
    if successes != trials || trials == 0 {
        return Ok(None);
    }
    let adv = successes as f64 / trials as f64;
    let total_desc = if let Some(b) = ks.exact_pow2_bits {
        format!("2^{b} = {total}")
    } else {
        total.to_string()
    };
    let key_str = format_key_value(&found_key);
    let summary = format!(
        "Generic bounded brute-force key search on `{}`{} recovered key `{}` over measured keyspace |K| = {} (log2|K| = {log2_str}, derived from `{}`) in {} trial(s); fresh random re-verification succeeded {successes}/{trials} (measured advantage {adv:.2}).",
        cand.name, cand.scheme_note(), key_str, total_desc, ks.canon, tried
    );
    let repairs = vec![
        format!(
            "Use a key type with at least λ = {lambda_bits} bits of entropy (e.g. `Bits({lambda_bits})` or `Byte[{}]`).",
            (lambda_bits + 7) / 8
        ),
        "Replace with a modern AEAD cipher with a full-size random key and unique nonces.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-22",
        &repairs,
    );
    Ok(Some(AttackWitness {
        attack_id: "BRK-22".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Derive keyspace from canonical type `{}`: |K| = {} (measured log2|K| = {log2_str})",
                ks.canon, total_desc
            ),
            "Generated fresh random (pt, ct) pairs under a random secret key".to_string(),
            format!(
                "Exhaustively tested keys 0..{} against both pairs -> unique recovered key `{key_str}` at trial {}",
                total, tried
            ),
            format!(
                "Re-executed {trials} fresh random plaintexts under recovered vs original key: {successes}/{trials} matched (measured advantage {adv:.2}) -> VERIFIED (`{}` -> {})",
                cand.name, cand.dispatch_name
            ),
        ],
        recovered_secret: Some(key_str),
        observed_advantage: Some(adv),
        claimed_bound: None,
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(queries),
        data_bytes: Some(data_bytes + 32),
        repair_recipe: repairs,
        diagnostic: diag,
    }))
}

