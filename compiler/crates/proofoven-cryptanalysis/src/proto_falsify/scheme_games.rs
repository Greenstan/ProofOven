use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict, TypedIr};
use proofoven_ir::scheme_roles::{PrimitiveRole, scheme_kind_to_role};
use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::type_canon::CanonType;
use proofoven_syntax::{Span, Spanned, Stmt};
use std::collections::BTreeMap;

use super::driver::CandidateFn;
use super::eval_session::{ProbeRng, build_eval_session, call_fn_bounded};
use super::keyspace::sample_probe_value;
use super::nonce_slots::is_key_param_name;
use super::scheme_games_sign_aead::{probe_aead_ignore_aad, probe_cross_call_sign_nonce_reuse};

// ---------------------------------------------------------------------------
// 9. Executed two-time pad / additive-mask reuse witnesses (`BRK-25`, Spec 18 Phase 6)
// ---------------------------------------------------------------------------

pub(super) const KEY_REUSE_TRIALS: usize = 4;
pub(super) const KEY_REUSE_SYNTH_FN: &str = "__po_brk25_probe";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum KeyReuseRelation {
    Xor,
    Additive(Option<u64>),
}

impl KeyReuseRelation {
    pub(super) fn label(self) -> String {
        match self {
            KeyReuseRelation::Xor => "c1 xor c2 == m1 xor m2".to_string(),
            KeyReuseRelation::Additive(Some(n)) => {
                format!("c1 - c2 == m1 - m2 (mod {n})")
            }
            KeyReuseRelation::Additive(None) => "c1 - c2 == m1 - m2".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct KeyReuseGameTarget {
    pub(super) path: Vec<String>,
    pub(super) name: String,
    pub(super) body: Vec<Spanned<Stmt>>,
    pub(super) span: Span,
    pub(super) has_base_or_patches: bool,
}

pub(super) fn key_reuse_relations(
    group: &[proofoven_ir::freshness::KeyReuseFinding],
) -> Vec<KeyReuseRelation> {
    use proofoven_ir::freshness::ReuseOperation;
    let mut out: Vec<KeyReuseRelation> = Vec::new();
    for f in group {
        let mut push = |rel: KeyReuseRelation| {
            if !out.contains(&rel) {
                out.push(rel);
            }
        };
        match f.operation {
            ReuseOperation::Xor => push(KeyReuseRelation::Xor),
            ReuseOperation::Additive => push(KeyReuseRelation::Additive(f.modulus)),
            ReuseOperation::Unknown => {
                push(KeyReuseRelation::Xor);
                push(KeyReuseRelation::Additive(f.modulus));
            }
        }
    }
    if out.is_empty() {
        out.push(KeyReuseRelation::Xor);
    }
    out
}

fn value_to_raw_bytes(v: &Value) -> Option<Vec<u8>> {
    match v {
        Value::Bytes(bs) | Value::Bits { bytes: bs, .. } if !bs.is_empty() => Some(bs.clone()),
        Value::Int(n) if *n >= 0 => Some((*n as u64).to_be_bytes().to_vec()),
        _ => None,
    }
}

fn xor_bytes(a: &[u8], b: &[u8]) -> Option<Vec<u8>> {
    if a.len() != b.len() {
        return None;
    }
    Some(a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect())
}

pub(super) fn is_aad_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "aad" | "ad" | "associated_data" | "assoc_data"
    )
}

pub(super) fn is_pt_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "pt" | "plaintext" | "msg" | "m" | "data" | "message"
    )
}

pub(super) fn is_ct_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "ct" | "ciphertext" | "c" | "c_dem"
    )
}

pub(super) fn is_tag_param_name(name: &str) -> bool {
    matches!(name.to_ascii_lowercase().as_str(), "tag" | "t" | "mac")
}

/// Active, evaluator-backed security game probes (`Opus:RT-4-5`):
/// 1. Degenerate KEM `keygen()` returning `pk == sk`.
/// 2. Cross-call SymEnc/CTR nonce reuse (`c1 xor c2 == m1 xor m2` across two encrypt calls).
/// 3. Cross-call signature nonce reuse (`r1 == r2` across distinct messages under one key).
/// 4. AEAD/DEM ignoring associated data (`open(..., tampered_aad) == pt`).
pub(super) fn probe_scheme_security_games_eval(
    ir: &TypedIr,
    candidates: &[CandidateFn<'_>],
    attack_opts: crate::AttackOptions,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut rng = ProbeRng::new(attack_opts.seed ^ 0x4741_4D45_5255_4E31);
    let mut session = build_eval_session(&ir.ast, attack_opts.seed);

    let mut by_owner: BTreeMap<String, Vec<&CandidateFn<'_>>> = BTreeMap::new();
    for cand in candidates {
        let owner = cand
            .dispatch_name
            .rsplit_once('.')
            .map(|(p, _)| p.to_string())
            .unwrap_or_default();
        by_owner.entry(owner).or_default().push(cand);
    }

    for (owner, members) in &by_owner {
        if let Some(w) = probe_kem_pk_eq_sk(&mut session, owner, members) {
            if !witnesses
                .iter()
                .any(|x| x.attack_id == w.attack_id && x.target_name == w.target_name)
            {
                witnesses.push(w);
            }
        }
        if let Some(w) = probe_aead_ignore_aad(&mut session, owner, members, &mut rng) {
            if !witnesses
                .iter()
                .any(|x| x.attack_id == w.attack_id && x.target_name == w.target_name)
            {
                witnesses.push(w);
            }
        }
    }

    for cand in candidates {
        if !session.has_callable(&cand.dispatch_name) {
            continue;
        }
        let role = cand.method_role();
        let name_lc = cand.name.to_ascii_lowercase();
        let is_enc = role == Some("encrypt") || matches!(name_lc.as_str(), "encrypt" | "enc");
        if is_enc
            && cand.params.len() == 2
            && !witnesses
                .iter()
                .any(|w| w.attack_id == "BRK-25" && w.target_name == cand.dispatch_name)
        {
            if let Some(w) = probe_cross_call_encrypt_nonce_reuse(&mut session, cand, &mut rng) {
                witnesses.push(w);
            }
        }
        let is_sig_scheme = cand
            .scheme
            .as_ref()
            .and_then(|s| s.kind)
            .is_some_and(|k| scheme_kind_to_role(k) == PrimitiveRole::Signature);
        let is_sign = is_sig_scheme && (role == Some("sign") || name_lc == "sign");
        if is_sign
            && cand.params.len() >= 2
            && !witnesses.iter().any(|w| {
                w.attack_id == "BRK-SIG-NONCE-REUSE" && w.target_name == cand.dispatch_name
            })
        {
            if let Some(w) = probe_cross_call_sign_nonce_reuse(&mut session, cand, &mut rng) {
                witnesses.push(w);
            }
        }
    }
}

fn probe_kem_pk_eq_sk(
    session: &mut EvalSession,
    owner: &str,
    members: &[&CandidateFn<'_>],
) -> Option<AttackWitness> {
    let keygen = members.iter().copied().find(|c| {
        c.params.is_empty()
            && (c.method_role() == Some("keygen") || matches!(c.name, "keygen" | "gen"))
    })?;
    let is_kem_like = keygen
        .scheme
        .as_ref()
        .is_some_and(|s| s.kind == Some(SchemeKind::KEM))
        || (members.iter().any(|c| matches!(c.name, "encaps" | "encap"))
            && members.iter().any(|c| matches!(c.name, "decaps" | "decap")));
    if !is_kem_like || !session.has_callable(&keygen.dispatch_name) {
        return None;
    }
    for _ in 0..2 {
        let out = call_fn_bounded(session, &keygen.dispatch_name, Vec::new()).ok()?;
        let Value::Tuple(xs) = out else {
            return None;
        };
        if xs.len() < 2 {
            return None;
        }
        if matches!(xs[0], Value::Unit) || xs[0] != xs[1] {
            return None;
        }
    }
    let target = if owner.is_empty() {
        keygen.dispatch_name.clone()
    } else {
        owner.to_string()
    };
    let summary = format!(
        "KEM keygen `{}` outputs identical public and secret keys (`pk == sk`) on repeated executions, exposing the secret key directly (IND-CPA/KeyRecovery advantage 1.0).",
        keygen.dispatch_name
    );
    let repairs = vec![
        "Generate a distinct public key from the secret key via a one-way trapdoor/group map (never return `(sk, sk)`).".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "BRK-KEM-PK-EQ-SK",
        OvenVerdict::Burnt,
        keygen.span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-KEM-PK-EQ-SK",
        &repairs,
    );
    Some(AttackWitness {
        attack_id: "BRK-KEM-PK-EQ-SK".to_string(),
        attack_class: "KeyRecovery".to_string(),
        target_name: target,
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Invoked `{}` twice with no arguments", keygen.dispatch_name),
            "Verified returned tuple satisfies `pk == sk` on both independent executions".to_string(),
            "Any adversary holding `pk` immediately recovers `sk = pk` -> VERIFIED!".to_string(),
        ],
        recovered_secret: Some("sk == pk".to_string()),
        observed_advantage: Some(1.0),
        claimed_bound: Some(0.0),
        goal: Some(AttackGoal::KeyRecovery),
        access_model: Some(AccessModel::CiphertextOnly),
        queries: Some(2),
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

fn probe_cross_call_encrypt_nonce_reuse(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let p0 = &cand.params[0].name;
    let p1 = &cand.params[1].name;
    let orderings: Vec<(usize, usize)> = if is_key_param_name(p0) || is_pt_param_name(p1) {
        vec![(1, 0)]
    } else if is_key_param_name(p1) || is_pt_param_name(p0) {
        vec![(0, 1)]
    } else {
        vec![(0, 1), (1, 0)]
    };

    for (pt_idx, key_idx) in orderings {
        let pt_canon = &cand.param_canons[pt_idx];
        let key_canon = &cand.param_canons[key_idx];
        if !matches!(
            pt_canon,
            CanonType::Bytes | CanonType::Bits(_) | CanonType::Any
        ) {
            continue;
        }
        let mut verified = true;
        let mut last_len = 0usize;
        for _ in 0..2 {
            let key_val = cand
                .scheme
                .as_ref()
                .and_then(|sc| sc.keygen_dispatch.as_deref())
                .filter(|kg| session.has_callable(kg))
                .and_then(|kg| call_fn_bounded(session, kg, Vec::new()).ok())
                .or_else(|| sample_probe_value(key_canon, rng.next(), Some(16)));
            let Some(k) = key_val else {
                verified = false;
                break;
            };
            let len_hint = match pt_canon {
                CanonType::Bits(Some(w)) => Some((*w as usize).div_ceil(8).max(1)),
                _ => Some(16),
            };
            let (Some(m1), Some(m2)) = (
                sample_probe_value(pt_canon, rng.next(), len_hint),
                sample_probe_value(pt_canon, rng.next(), len_hint),
            ) else {
                verified = false;
                break;
            };
            let (Some(m1b), Some(m2b)) = (value_to_raw_bytes(&m1), value_to_raw_bytes(&m2)) else {
                verified = false;
                break;
            };
            if m1b.len() < 4 || m1b == m2b {
                verified = false;
                break;
            }
            let mut args1 = vec![Value::Unit; 2];
            args1[pt_idx] = m1;
            args1[key_idx] = k.clone();
            let mut args2 = vec![Value::Unit; 2];
            args2[pt_idx] = m2;
            args2[key_idx] = k;
            let (Ok(c1), Ok(c2)) = (
                call_fn_bounded(session, &cand.dispatch_name, args1),
                call_fn_bounded(session, &cand.dispatch_name, args2),
            ) else {
                verified = false;
                break;
            };
            let (Some(c1b), Some(c2b)) = (value_to_raw_bytes(&c1), value_to_raw_bytes(&c2)) else {
                verified = false;
                break;
            };
            if c1b.len() != m1b.len() || c2b.len() != m2b.len() {
                verified = false;
                break;
            }
            // Reject trivial identity encryption (handled by probe_identity_cipher_eval).
            if c1b == m1b && c2b == m2b {
                verified = false;
                break;
            }
            let (Some(dx_m), Some(dx_c)) = (xor_bytes(&m1b, &m2b), xor_bytes(&c1b, &c2b)) else {
                verified = false;
                break;
            };
            if dx_m != dx_c {
                verified = false;
                break;
            }
            last_len = m1b.len();
        }
        if verified {
            let summary = format!(
                "Cross-call nonce/keystream reuse in `{}`: two encrypt calls under the same key satisfy `(c1 xor c2) == (m1 xor m2)` across 2 independent trials (IND-CPA advantage 1.0).",
                cand.dispatch_name
            );
            let repairs = vec![
                "Sample a fresh CSPRNG nonce/IV on every encrypt call and return `(iv, ct)` (or use a unique counter state).".to_string(),
            ];
            let diag = make_witness_diagnostic(
                "BRK-25",
                OvenVerdict::Burnt,
                cand.span,
                summary.clone(),
                BurnCause::AttackWitness,
                "BRK-25",
                &repairs,
            );
            return Some(AttackWitness {
                attack_id: "BRK-25".to_string(),
                attack_class: "Distinguisher".to_string(),
                target_name: cand.dispatch_name.clone(),
                summary,
                reexecuted_verified: true,
                trace_steps: vec![
                    format!(
                        "Executed `{}` twice under the same key on distinct {last_len}-byte plaintexts",
                        cand.dispatch_name
                    ),
                    "Observed `(c1 xor c2) == (m1 xor m2)` on 2 independent random (key, m1, m2) trials".to_string(),
                    "Identical keystream reused across calls -> VERIFIED IND-CPA break!".to_string(),
                ],
                recovered_secret: None,
                observed_advantage: Some(1.0),
                claimed_bound: Some(0.0),
                goal: Some(AttackGoal::Distinguisher),
                access_model: Some(AccessModel::ChosenPlaintext),
                queries: Some(4),
                data_bytes: Some((last_len * 4) as u64),
                repair_recipe: repairs,
                diagnostic: diag,
            });
        }
    }
    None
}

