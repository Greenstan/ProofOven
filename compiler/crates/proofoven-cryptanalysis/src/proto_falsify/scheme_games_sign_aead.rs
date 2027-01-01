use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use num_bigint::BigInt;
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict};
use proofoven_ir::type_canon::CanonType;
use std::collections::BTreeMap;

use super::ast_helpers::mod_inv_bigint;
use super::driver::CandidateFn;
use super::eval_session::{ProbeRng, call_fn_bounded};
use super::keyspace::sample_probe_value;
use super::linear_scalar::value_to_scalar_u128;
use super::nonce_slots::is_key_param_name;
use super::scheme_games::{is_aad_param_name, is_ct_param_name, is_pt_param_name, is_tag_param_name};

pub(super) fn probe_cross_call_sign_nonce_reuse(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let nparams = cand.params.len();
    let sk_idx = cand
        .params
        .iter()
        .position(|p| is_key_param_name(&p.name))
        .unwrap_or(0);
    let msg_idx = cand
        .params
        .iter()
        .position(|p| is_pt_param_name(&p.name))
        .or_else(|| (0..nparams).find(|&i| i != sk_idx))?;
    if sk_idx == msg_idx {
        return None;
    }

    let q_val: u64 = 97;
    let g_val: u64 = 5;
    let p_val: u64 = 199;
    let has_q_param = cand.params.iter().any(|p| p.name.eq_ignore_ascii_case("q"));
    let sk1 = 2 + (rng.next() % 90);
    let sk2 = if sk1 < 50 { sk1 + 17 } else { sk1 - 17 };
    let mut build_args = |sk: u64, msg: u64| -> Option<Vec<Value>> {
        let mut args = Vec::with_capacity(nparams);
        for (i, p) in cand.params.iter().enumerate() {
            let v = if i == sk_idx {
                Value::Int(sk as i128)
            } else if i == msg_idx {
                Value::Int(msg as i128)
            } else {
                match p.name.to_ascii_lowercase().as_str() {
                    "q" => Value::Int(q_val as i128),
                    "g" => Value::Int(g_val as i128),
                    "p" => Value::Int(p_val as i128),
                    _ => sample_probe_value(&cand.param_canons[i], rng.next(), Some(8))?,
                }
            };
            args.push(v);
        }
        Some(args)
    };
    let mut recovered_note = None;

    let mut pair_outputs = Vec::new();
    for (m1, m2) in [(10u64, 11u64), (23u64, 29u64)] {
        let (Some(a1), Some(a2)) = (build_args(sk1, m1), build_args(sk1, m2)) else {
            return None;
        };
        let (Ok(Value::Tuple(t1)), Ok(Value::Tuple(t2))) = (
            call_fn_bounded(session, &cand.dispatch_name, a1),
            call_fn_bounded(session, &cand.dispatch_name, a2),
        ) else {
            return None;
        };
        if t1.len() < 2 || t2.len() < 2 {
            return None;
        }
        let (r1, s1) = (&t1[0], &t1[1]);
        let (r2, s2) = (&t2[0], &t2[1]);
        if r1 != r2 || s1 == s2 {
            return None;
        }
        if has_q_param
            && recovered_note.is_none()
            && let (Some(sv1), Some(sv2)) = (value_to_scalar_u128(s1), value_to_scalar_u128(s2))
        {
            use num_integer::Integer;
            let q_bi = BigInt::from(q_val);
            let dm = BigInt::from(m2 - m1);
            if let Some(dm_inv) = mod_inv_bigint(&dm, &q_bi) {
                let ds = (BigInt::from(sv2) - BigInt::from(sv1)).mod_floor(&q_bi);
                let sk_rec = (ds * dm_inv).mod_floor(&q_bi);
                if sk_rec == BigInt::from(sk1) {
                    recovered_note = Some(format!("sk={sk_rec} (mod {q_val})"));
                }
            }
        }
        pair_outputs.push((format!("{r1:?}"), format!("{s1:?}"), format!("{s2:?}")));
    }

    // Confirm signature depends on sk (avoid flagging degenerate non-signing helpers).
    let (Some(a_sk1), Some(a_sk2)) = (build_args(sk1, 10), build_args(sk2, 10)) else {
        return None;
    };
    let (Ok(Value::Tuple(o1)), Ok(Value::Tuple(o2))) = (
        call_fn_bounded(session, &cand.dispatch_name, a_sk1),
        call_fn_bounded(session, &cand.dispatch_name, a_sk2),
    ) else {
        return None;
    };
    if o1.len() < 2 || o2.len() < 2 || o1[1] == o2[1] {
        return None;
    }

    let summary = format!(
        "Cross-call signing nonce reuse in `{}`: distinct messages under the same key produce identical commitment `r` with differing response `s` across two independent message pairs (EUF-CMA/KeyRecovery advantage 1.0).",
        cand.dispatch_name
    );
    let repairs = vec![
        "Sample a fresh CSPRNG nonce per signature, or derive it deterministically from both `sk` and `msg` (RFC 6979 / EdDSA).".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "BRK-SIG-NONCE-REUSE",
        OvenVerdict::Burnt,
        cand.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-SIG-NONCE-REUSE",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-SIG-NONCE-REUSE".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: cand.dispatch_name.clone(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Called `{}` on message pairs (10, 11) and (23, 29) under sk={sk1}",
                cand.dispatch_name
            ),
            format!(
                "Repeated commitment r across distinct messages: pair1={:?}, pair2={:?}",
                pair_outputs[0], pair_outputs[1]
            ),
            "Verified signature response depends on secret key -> VERIFIED nonce reuse!".to_string(),
        ],
        recovered_secret: recovered_note,
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::ActiveProtocol),
        queries: Some(6),
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

pub(super) fn probe_aead_ignore_aad(
    session: &mut EvalSession,
    owner: &str,
    members: &[&CandidateFn<'_>],
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let seal = members.iter().copied().find(|c| {
        matches!(
            c.name.to_ascii_lowercase().as_str(),
            "seal" | "encrypt" | "aead_encrypt" | "enc"
        ) && c.params.iter().any(|p| is_aad_param_name(&p.name))
    })?;
    let open = members.iter().copied().find(|c| {
        matches!(
            c.name.to_ascii_lowercase().as_str(),
            "open" | "decrypt" | "aead_decrypt" | "dec"
        ) && c.params.iter().any(|p| is_aad_param_name(&p.name))
    })?;
    if !session.has_callable(&seal.dispatch_name) || !session.has_callable(&open.dispatch_name) {
        return None;
    }

    for _ in 0..2 {
        let mut env_vals: BTreeMap<String, Value> = BTreeMap::new();
        let mut seal_args = Vec::with_capacity(seal.params.len());
        let mut pt_val: Option<Value> = None;
        for (i, p) in seal.params.iter().enumerate() {
            let v = if is_aad_param_name(&p.name) {
                Value::Bytes(rng.bytes(16))
            } else if is_pt_param_name(&p.name) {
                let pv = match &seal.param_canons[i] {
                    CanonType::Bytes | CanonType::Bits(None) | CanonType::Any => {
                        Value::Bytes(rng.bytes(32))
                    }
                    other => sample_probe_value(other, rng.next(), Some(32))?,
                };
                pt_val = Some(pv.clone());
                pv
            } else {
                sample_probe_value(&seal.param_canons[i], rng.next(), Some(16))?
            };
            env_vals.insert(p.name.to_ascii_lowercase(), v.clone());
            seal_args.push(v);
        }
        let Some(pt) = pt_val else {
            return None;
        };
        let sealed = call_fn_bounded(session, &seal.dispatch_name, seal_args).ok()?;
        let (ct, tag_opt) = match sealed {
            Value::Tuple(mut xs) if xs.len() == 2 => {
                let tag = xs.pop()?;
                let ct = xs.pop()?;
                (ct, Some(tag))
            }
            other => (other, None),
        };
        let honest_aad = seal
            .params
            .iter()
            .find(|p| is_aad_param_name(&p.name))
            .and_then(|p| env_vals.get(&p.name.to_ascii_lowercase()))?;
        let mut aad_tampered = Value::Bytes(rng.bytes(16));
        while &aad_tampered == honest_aad {
            aad_tampered = Value::Bytes(rng.bytes(16));
        }
        let build_open_args = |aad_val: &Value| -> Option<Vec<Value>> {
            let mut args = Vec::with_capacity(open.params.len());
            for p in open.params {
                let plc = p.name.to_ascii_lowercase();
                let v = if is_aad_param_name(&plc) {
                    aad_val.clone()
                } else if is_ct_param_name(&plc) {
                    ct.clone()
                } else if is_tag_param_name(&plc) {
                    tag_opt.clone()?
                } else if let Some(prev) = env_vals.get(&plc) {
                    prev.clone()
                } else {
                    return None;
                };
                args.push(v);
            }
            Some(args)
        };
        let honest_args = build_open_args(honest_aad)?;
        let honest_out = call_fn_bounded(session, &open.dispatch_name, honest_args).ok()?;
        if honest_out != pt {
            return None;
        }
        let tampered_args = build_open_args(&aad_tampered)?;
        let tampered_out = call_fn_bounded(session, &open.dispatch_name, tampered_args).ok()?;
        if tampered_out != pt {
            return None;
        }
    }

    let target = if owner.is_empty() {
        open.dispatch_name.clone()
    } else {
        owner.to_string()
    };
    let summary = format!(
        "AEAD/DEM `{target}` accepts tampered associated data (AAD): `{}` returns the original plaintext after modifying `aad` on 2 independent trials (INT-CTXT / AEAD forgery advantage 1.0).",
        open.dispatch_name
    );
    let repairs = vec![
        "Include the associated data `aad` (with unambiguous length/domain separation) in the MAC/authentication tag computation in both `seal` and `open`.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "BRK-AEAD-IGNORE-AAD",
        OvenVerdict::Burnt,
        open.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-AEAD-IGNORE-AAD",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-AEAD-IGNORE-AAD".to_string(),
        attack_class: "Forgery".to_string(),
        target_name: target,
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Sealed honest plaintext with `{}` and verified honest roundtrip in `{}`", seal.dispatch_name, open.dispatch_name),
            format!("Substituted distinct 16-byte `aad` and called `{}`", open.dispatch_name),
            "Tampered AAD was accepted and decrypted to the original plaintext on 2 independent trials -> VERIFIED!".to_string(),
        ],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        goal: Some(AttackGoal::Forgery),
        access_model: Some(AccessModel::ChosenCiphertext),
        queries: Some(6),
        data_bytes: Some(128),
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

