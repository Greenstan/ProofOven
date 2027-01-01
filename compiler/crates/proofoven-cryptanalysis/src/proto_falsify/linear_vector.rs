use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict};
use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::type_canon::{CanonType, ModSpec};
use std::collections::BTreeSet;

use super::bruteforce_helpers::resolve_key_msg_indices;
use super::driver::CandidateFn;
use super::eval_session::{CA_EVAL_MAX_STEPS, CallFailure, ProbeRng, call_fn_with_budget};
use super::key_reuse_match::value_message_bytes;
use super::keyspace::{format_key_value, sample_probe_value};
use super::value_conv::{value_to_byte_vec, value_to_z26_vec, z26_list_val};

#[allow(clippy::too_many_arguments)]
pub(super) fn build_linear_witness(
    cand: &CandidateFn<'_>,
    attack_id: &str,
    summary: String,
    secret: String,
    trace_steps: Vec<String>,
    repair: &str,
    observed_advantage: Option<f64>,
    queries: Option<u64>,
    data_bytes: Option<u64>,
) -> AttackWitness {
    let repairs = vec![
        repair.to_string(),
        "Replace with a modern AEAD cipher (e.g. AES-256-GCM or ChaCha20-Poly1305) with unique nonces."
            .to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        attack_id,
        &repairs,
    );
    AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps,
        recovered_secret: Some(secret),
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

pub(super) fn probe_linear_vector_1arg(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    if cand.params.len() != 1 {
        return Ok(None);
    }
    let msg_canon = &cand.param_canons[msg_idx];
    let is_z26_list = matches!(
        msg_canon,
        CanonType::Array(elem, _) if matches!(elem.as_ref(), CanonType::ZMod(ModSpec::Const(26)))
    );
    if is_z26_list {
        // Chosen-plaintext alphabet query is structurally required for an affine table.
        let alphabet: Vec<Value> = (0..26).map(|i| Value::Int(i)).collect();
        let out = match call_fn_with_budget(
            session,
            &cand.dispatch_name,
            vec![Value::List(alphabet)],
            CA_EVAL_MAX_STEPS,
        ) {
            Ok(v) => v,
            Err(CallFailure::ShapeMismatch) => return Ok(None),
            Err(e) => return Err(e),
        };
        let Some(c) = value_to_z26_vec(&out) else {
            return Ok(None);
        };
        if c.len() != 26 {
            return Ok(None);
        }
        let a = (c[1] + 26 - c[0]) % 26;
        let b = c[0] % 26;
        if a == 1 || ((a as u16 * 0 + b as u16) % 26 != c[0] as u16) {
            return Ok(None); // additive shift handled by BRK-19
        }
        // Widen to u16 to avoid u8 overflow for affine multipliers a >= 11 (`R4-CA-09`).
        if !(0..26).all(|i| (((a as u16) * (i as u16) + (b as u16)) % 26) as u8 == c[i as usize]) {
            return Ok(None);
        }
        let trials = 4usize;
        let mut successes = 0usize;
        let mut queries = 1u64;
        let mut data_bytes = 26u64;
        for _ in 0..trials {
            let len = 8 + rng.range_usize(7);
            let fresh = rng.z26_vec(len);
            let fresh_val = z26_list_val(&fresh);
            queries += 1;
            data_bytes += len as u64;
            let ct_fresh = match call_fn_with_budget(
                session,
                &cand.dispatch_name,
                vec![fresh_val],
                CA_EVAL_MAX_STEPS,
            ) {
                Ok(v) => v,
                Err(CallFailure::ShapeMismatch) => break,
                Err(e) => return Err(e),
            };
            let Some(ct_fresh) = value_to_z26_vec(&ct_fresh) else {
                break;
            };
            if ct_fresh.len() == fresh.len()
                && fresh
                    .iter()
                    .zip(ct_fresh.iter())
                    .all(|(&p, &cc)| (((a as u16) * (p as u16) + (b as u16)) % 26) as u8 == cc)
                && ct_fresh != fresh
            {
                successes += 1;
            }
        }
        if successes != trials {
            return Ok(None);
        }
        let adv = successes as f64 / trials as f64;
        return Ok(Some(build_linear_witness(
            cand,
            "BRK-23",
            format!(
                "Affine cipher `{}`{} broken by chosen/known-plaintext recovery: recovered ct = {a}*pt + {b} (mod 26) from alphabet probe; re-verified on {successes}/{trials} random fresh plaintexts (measured advantage {adv:.2}).",
                cand.name, cand.scheme_note()
            ),
            format!("a={a}, b={b}"),
            vec![
                "Query encrypt on alphabet Z_26[0..26] -> solve a = c[1]-c[0], b = c[0] mod 26".to_string(),
                format!("Model ct = {a}*pt + {b} (mod 26) matches all 26 alphabet symbols"),
                format!("Re-executed {trials} random fresh plaintexts: model matched {successes}/{trials} -> VERIFIED"),
            ],
            "Replace affine/linear symbol mixing with a PRP/AEAD cipher.",
            Some(adv),
            Some(queries),
            Some(data_bytes),
        )));
    }

    let is_byte_seq = match msg_canon {
        CanonType::Bytes => true,
        CanonType::Array(elem, _) => {
            matches!(elem.as_ref(), CanonType::Byte | CanonType::Bits(Some(8)))
        }
        _ => false,
    };
    if !is_byte_seq {
        return Ok(None);
    }
    let len = match msg_canon {
        CanonType::Array(_, Some(n)) if *n >= 2 => *n as usize,
        _ => 16,
    };
    let call = |sess: &mut EvalSession, bs: &[u8]| -> Result<Option<Vec<u8>>, CallFailure> {
        match call_fn_with_budget(
            sess,
            &cand.dispatch_name,
            vec![Value::Bytes(bs.to_vec())],
            CA_EVAL_MAX_STEPS,
        ) {
            Ok(out) => Ok(value_to_byte_vec(&out)),
            Err(CallFailure::ShapeMismatch) => Ok(None),
            Err(e) => Err(e),
        }
    };

    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    let pt1 = rng.bytes(len);
    let pt2 = rng.bytes(len);
    let pt3 = rng.bytes(len);
    queries += 3;
    data_bytes += (len * 3) as u64;
    let Some(ct1) = call(session, &pt1)? else {
        return Ok(None);
    };
    let Some(ct2) = call(session, &pt2)? else {
        return Ok(None);
    };
    let Some(ct3) = call(session, &pt3)? else {
        return Ok(None);
    };
    if ct1.len() != len || ct2.len() != len || ct3.len() != len {
        return Ok(None);
    }

    let measure = |model: &dyn Fn(&[u8], &[u8]) -> bool,
                   session: &mut EvalSession,
                   rng: &mut ProbeRng,
                   queries: &mut u64,
                   data_bytes: &mut u64|
     -> Result<(usize, usize), CallFailure> {
        let trials = 4usize;
        let mut hits = 0usize;
        for _ in 0..trials {
            let pt = rng.bytes(len);
            *queries += 1;
            *data_bytes += len as u64;
            let Some(ct) = call(session, &pt)? else {
                break;
            };
            if ct.len() == len && ct != pt && model(&pt, &ct) {
                hits += 1;
            }
        }
        Ok((hits, trials))
    };

    // Constant-byte XOR keystream.
    let kx = ct1[0] ^ pt1[0];
    if kx != 0
        && pt1.iter().zip(&ct1).all(|(&p, &c)| (p ^ kx) == c)
        && pt2.iter().zip(&ct2).all(|(&p, &c)| (p ^ kx) == c)
        && pt3.iter().zip(&ct3).all(|(&p, &c)| (p ^ kx) == c)
        && ct3 != pt3
    {
        let model = |p: &[u8], c: &[u8]| p.iter().zip(c).all(|(&a, &b)| (a ^ kx) == b);
        let (hits, trials) = measure(&model, session, rng, &mut queries, &mut data_bytes)?;
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Fixed-key byte-XOR cipher `{}`{} broken by known-plaintext key recovery: recovered repeating key byte 0x{kx:02x}; re-verified on random fresh plaintexts ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name, cand.scheme_note()
                ),
                format!("key=0x{kx:02x}"),
                vec![
                    format!("Solve constant key byte k = ct[0] xor pt[0] = 0x{kx:02x} from a random known plaintext"),
                    "Check k across all positions and random control plaintexts -> exact match".to_string(),
                    format!("Re-executed {trials} random fresh plaintexts: XOR model held {hits}/{trials} -> VERIFIED"),
                ],
                "Do not reuse a fixed XOR key across blocks/messages; use a PRP/AEAD with unique nonces.",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }

    // Constant-byte additive shift mod 256.
    let ka = ct1[0].wrapping_sub(pt1[0]);
    if ka != 0
        && pt1.iter().zip(&ct1).all(|(&p, &c)| p.wrapping_add(ka) == c)
        && pt2.iter().zip(&ct2).all(|(&p, &c)| p.wrapping_add(ka) == c)
        && pt3.iter().zip(&ct3).all(|(&p, &c)| p.wrapping_add(ka) == c)
        && ct3 != pt3
    {
        let model = |p: &[u8], c: &[u8]| p.iter().zip(c).all(|(&a, &b)| a.wrapping_add(ka) == b);
        let (hits, trials) = measure(&model, session, rng, &mut queries, &mut data_bytes)?;
        if hits == trials {
            let adv = hits as f64 / trials as f64;
            return Ok(Some(build_linear_witness(
                cand,
                "BRK-23",
                format!(
                    "Fixed-key byte additive-shift cipher `{}`{} broken by known-plaintext key recovery: recovered byte key {ka} (mod 256); re-verified on random fresh plaintexts ({hits}/{trials}, measured advantage {adv:.2}).",
                    cand.name, cand.scheme_note()
                ),
                format!("key={ka}"),
                vec![
                    format!("Solve constant shift k = ct[0]-pt[0] mod 256 = {ka} from a random known plaintext"),
                    "Check k across all positions and random control plaintexts -> exact match".to_string(),
                    format!("Re-executed {trials} random fresh plaintexts: additive model held {hits}/{trials} -> VERIFIED"),
                ],
                "Replace bytewise additive key mixing with a PRP/AEAD cipher.",
                Some(adv),
                Some(queries),
                Some(data_bytes),
            )));
        }
    }
    Ok(None)
}

pub(super) fn probe_identity_cipher_eval(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Result<Option<AttackWitness>, CallFailure> {
    let Some(sc) = &cand.scheme else {
        return Ok(None);
    };
    if !matches!(sc.kind, Some(SchemeKind::SymEnc | SchemeKind::BlockCipher))
        || cand.method_role() != Some("encrypt")
    {
        return Ok(None);
    }
    let Some((key_idx_opt, msg_idx)) = resolve_key_msg_indices(cand) else {
        return Ok(None);
    };
    let msg_canon = &cand.param_canons[msg_idx];
    let trials = if matches!(msg_canon, CanonType::Bool | CanonType::Bits(Some(1..=3))) {
        8usize
    } else {
        4usize
    };
    let mut keys: Vec<Option<Value>> = Vec::with_capacity(2);
    if let Some(ki) = key_idx_opt {
        let kcanon = &cand.param_canons[ki];
        let mut k1 = None;
        if let Some(kd) = &sc.keygen_dispatch
            && session.has_callable(kd)
        {
            k1 = match call_fn_with_budget(session, kd, vec![], CA_EVAL_MAX_STEPS) {
                Ok(v) => Some(v),
                Err(CallFailure::ShapeMismatch) => None,
                Err(e) => return Err(e),
            };
        }
        if k1.is_none() {
            k1 = sample_probe_value(kcanon, rng.next(), None);
        }
        let Some(k1) = k1 else {
            return Ok(None);
        };
        let k2 = sample_probe_value(kcanon, rng.next() ^ 0xA5A5_5A5A_1234_5678, None)
            .unwrap_or_else(|| k1.clone());
        keys.push(Some(k1));
        keys.push(Some(k2));
    } else {
        keys.push(None);
    }

    let mut distinct_seen = BTreeSet::new();
    let mut hits = 0usize;
    let mut queries = 0u64;
    let mut data_bytes = 0u64;
    for t in 0..trials {
        let key_val = keys[t % keys.len()].clone();
        let Some(msg_val) = sample_probe_value(msg_canon, rng.next(), None) else {
            return Ok(None);
        };
        distinct_seen.insert(format_key_value(&msg_val));
        let mut args = Vec::with_capacity(cand.params.len());
        for idx in 0..cand.params.len() {
            if idx == msg_idx {
                args.push(msg_val.clone());
            } else if Some(idx) == key_idx_opt {
                let Some(kv) = key_val.clone() else {
                    return Ok(None);
                };
                args.push(kv);
            } else {
                let Some(extra) = sample_probe_value(&cand.param_canons[idx], rng.next(), None)
                else {
                    return Ok(None);
                };
                args.push(extra);
            }
        }
        queries += 1;
        data_bytes += value_message_bytes(&msg_val);
        let ct = call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS)?;
        if ct != msg_val {
            return Ok(None);
        }
        hits += 1;
    }
    if hits != trials || distinct_seen.len() < 2 {
        return Ok(None);
    }
    let adv = hits as f64 / trials as f64;
    let summary = format!(
        "Identity/cleartext cipher `{}`{}: `encrypt` returned the plaintext verbatim (`ct == pt`) on {hits}/{trials} fresh random trials (measured advantage {adv:.2}).",
        cand.name,
        cand.scheme_note()
    );
    let repairs = vec![
        "Replace identity/passthrough encryption with an IND-CPA / AEAD scheme (e.g. AES-256-GCM or ChaCha20-Poly1305) with a random key and unique nonce.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-23",
        &repairs,
    );
    Ok(Some(AttackWitness {
        attack_id: "BRK-23".to_string(),
        attack_class: "MessageRecovery".to_string(),
        target_name: cand.name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Query `{}` on {queries} fresh random plaintexts across distinct keys/nonces", cand.name),
            format!("Every output equaled its input plaintext verbatim (`ct == pt`, {hits}/{trials}) -> VERIFIED"),
        ],
        recovered_secret: None,
        observed_advantage: Some(adv),
        claimed_bound: None,
        goal: Some(AttackGoal::MessageRecovery),
        access_model: Some(AccessModel::CiphertextOnly),
        queries: Some(1),
        data_bytes: Some(data_bytes.max(1)),
        repair_recipe: repairs,
        diagnostic: diag,
    }))
}

