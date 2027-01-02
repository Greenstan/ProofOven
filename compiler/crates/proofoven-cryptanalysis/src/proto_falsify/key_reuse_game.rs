use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::{BurnCause, OvenVerdict, TypedIr};
use proofoven_ir::type_canon::{CanonType, types_compatible};
use proofoven_syntax::{Param, Span, Spanned, TopDecl};
use std::collections::BTreeSet;

use super::driver::CandidateFn;
use super::eval_session::{ProbeRng, build_eval_session};
use super::key_reuse_free_vars::{collect_key_reuse_free_stmts, collect_key_reuse_known_names};
use super::key_reuse_match::{
    canon_is_bytes_like,
    fresh_arg_for_canon,
    fresh_message_len,
    fresh_message_pair_for_canons,
    fresh_random_bytes,
    verify_key_reuse_trials,
};
use super::scheme_games::{
    KEY_REUSE_SYNTH_FN,
    KEY_REUSE_TRIALS,
    KeyReuseGameTarget,
    KeyReuseRelation,
    key_reuse_relations,
};

#[allow(clippy::too_many_arguments)]
fn build_key_reuse_witness(
    target_display: &str,
    span: Span,
    var_name: Option<&str>,
    relation: KeyReuseRelation,
    hits: usize,
    trials: usize,
    queries: u64,
    data_bytes: u64,
) -> AttackWitness {
    let rel_desc = relation.label();
    let var_desc = var_name
        .map(|v| format!("sample `{v}`"))
        .unwrap_or_else(|| "sampled pad".to_string());
    let measured_adv = hits as f64 / trials as f64;
    let summary = format!(
        "Two-time pad / additive-mask reuse in `{target_display}`: re-executed `{target_display}` on {trials} fresh random message pairs through proofoven-eval; {rel_desc} held {hits}/{trials} trials (measured advantage {measured_adv:.2}) -> VERIFIED"
    );
    let repairs = vec![
        "Sample a fresh independent one-time pad/mask per message; never reuse a `OneTimeMask` sample across distinct plaintexts.".to_string(),
        "Or use an IND-CPA authenticated encryption scheme (AES-GCM / ChaCha20-Poly1305) with unique nonces.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_CA_ATTACK_VERIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::AttackWitness,
        "BRK-25",
        &repairs,
    );
    AttackWitness {
        attack_id: "BRK-25".to_string(),
        attack_class: "Distinguisher".to_string(),
        target_name: target_display.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Static freshness finding: OneTimeMask {var_desc} is reused as a one-time mask in `{target_display}` (Spec 18)"
            ),
            format!(
                "Re-executed `{target_display}` via proofoven-eval on {trials} fresh random plaintext pairs (AttackOptions probe RNG)"
            ),
            format!("Verified {rel_desc} on {hits}/{trials} trials -> VERIFIED"),
        ],
        recovered_secret: None,
        observed_advantage: Some(measured_adv),
        claimed_bound: None,
        goal: Some(AttackGoal::Distinguisher),
        access_model: Some(AccessModel::KnownPlaintext),
        queries: Some(queries),
        data_bytes: Some(data_bytes),
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

pub(super) fn probe_key_reuse_function(
    session: &mut EvalSession,
    candidates: &[CandidateFn<'_>],
    target: &str,
    group: &[proofoven_ir::freshness::KeyReuseFinding],
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let cand = candidates
        .iter()
        .find(|c| c.dispatch_name == target || c.name == target)?;

    #[derive(Debug, Clone, Copy)]
    enum ArgPlan {
        Pair(usize, usize),
        List(usize),
    }

    let n = cand.params.len();
    let mut plans: Vec<ArgPlan> = Vec::new();
    if n == 1 {
        if canon_is_bytes_like(&cand.param_canons[0])
            || matches!(cand.param_canons[0], CanonType::Array(..))
        {
            plans.push(ArgPlan::List(0));
        }
    } else if n >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                let ci = &cand.param_canons[i];
                let cj = &cand.param_canons[j];
                let compatible = types_compatible(ci, cj)
                    || (canon_is_bytes_like(ci) && canon_is_bytes_like(cj));
                if compatible {
                    plans.push(ArgPlan::Pair(i, j));
                }
            }
        }
    }
    if plans.is_empty() {
        if n >= 2 {
            plans.push(ArgPlan::Pair(0, 1));
        } else if n == 1 {
            plans.push(ArgPlan::List(0));
        }
    }

    let relations = key_reuse_relations(group);
    let var_name = group.first().map(|f| f.var_name.as_str());
    let len_attempts: Vec<Option<usize>> = vec![
        Some(32),
        Some(16),
        Some(24),
        Some(20),
        Some(48),
        Some(64),
        None,
    ];
    for plan in plans {
        for relation in relations.iter().copied() {
            for len_attempt in len_attempts.iter().copied() {
                let verified = match plan {
                    ArgPlan::Pair(i, j) => {
                        let ci = cand.param_canons.get(i)?.clone();
                        let cj = cand.param_canons.get(j)?.clone();
                        verify_key_reuse_trials(
                            session,
                            &cand.dispatch_name,
                            relation,
                            |rng| {
                                let (m1, m2) =
                                    fresh_message_pair_for_canons(&ci, &cj, rng, len_attempt)?;
                                let mut args = Vec::with_capacity(n);
                                for idx in 0..n {
                                    if idx == i {
                                        args.push(m1.clone());
                                    } else if idx == j {
                                        args.push(m2.clone());
                                    } else {
                                        let canon = cand.param_canons.get(idx)?;
                                        args.push(fresh_arg_for_canon(canon, rng, None)?);
                                    }
                                }
                                Some((args, m1, m2))
                            },
                            rng,
                        )
                    }
                    ArgPlan::List(idx) => {
                        let _ = idx;
                        verify_key_reuse_trials(
                            session,
                            &cand.dispatch_name,
                            relation,
                            |rng| {
                                let len = len_attempt.unwrap_or_else(|| fresh_message_len(rng));
                                let m1 = fresh_random_bytes(rng, len);
                                let m2 = fresh_random_bytes(rng, len);
                                if m1 == m2 {
                                    return None;
                                }
                                // Single-argument functions receive a list of two messages.
                                let args = vec![Value::List(vec![m1.clone(), m2.clone()])];
                                Some((args, m1, m2))
                            },
                            rng,
                        )
                    }
                };
                if let Some((hits, data_bytes)) = verified {
                    return Some(build_key_reuse_witness(
                        cand.name,
                        cand.span,
                        var_name,
                        relation,
                        hits,
                        KEY_REUSE_TRIALS,
                        (2 * KEY_REUSE_TRIALS) as u64,
                        data_bytes,
                    ));
                }
            }
        }
    }
    None
}

fn find_key_reuse_game_in(
    items: &[Spanned<TopDecl>],
    prefix: &mut Vec<String>,
    target: &str,
    out: &mut Option<KeyReuseGameTarget>,
) {
    if out.is_some() {
        return;
    }
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                prefix.push(name.clone());
                find_key_reuse_game_in(body, prefix, target, out);
                prefix.pop();
                if out.is_some() {
                    return;
                }
            }
            TopDecl::Game {
                name,
                params,
                base,
                patches,
                body,
                ..
            } => {
                let mut path = prefix.clone();
                path.push(name.clone());
                if path.join(".") == target {
                    *out = Some(KeyReuseGameTarget {
                        path: prefix.clone(),
                        name: name.clone(),
                        body: body.clone(),
                        span: item.span,
                        has_base_or_patches: base.is_some()
                            || !patches.is_empty()
                            || !params.is_empty(),
                    });
                    return;
                }
            }
            TopDecl::Assumption { games, .. } => {
                find_key_reuse_game_in(games, prefix, target, out);
                if out.is_some() {
                    return;
                }
            }
            _ => {}
        }
    }
}

fn insert_key_reuse_probe_fn(
    items: &mut Vec<Spanned<TopDecl>>,
    path: &[String],
    game_name: &str,
    probe_fn: &Spanned<TopDecl>,
) -> bool {
    if path.is_empty() {
        if items
            .iter()
            .any(|it| matches!(&it.node, TopDecl::Game { name, .. } if name == game_name))
        {
            items.push(probe_fn.clone());
            return true;
        }
        return false;
    }
    for item in items.iter_mut() {
        match &mut item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
                if name == &path[0] =>
            {
                if insert_key_reuse_probe_fn(body, &path[1..], game_name, probe_fn) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}


pub(super) fn probe_key_reuse_game(
    ir: &TypedIr,
    target: &str,
    group: &[proofoven_ir::freshness::KeyReuseFinding],
    attack_seed: u64,
    rng: &mut ProbeRng,
) -> Option<AttackWitness> {
    let mut game_opt = None;
    find_key_reuse_game_in(&ir.ast.items, &mut Vec::new(), target, &mut game_opt);
    let game = game_opt?;
    if game.has_base_or_patches {
        return None;
    }

    let mut known = BTreeSet::new();
    collect_key_reuse_known_names(&ir.ast.items, &mut known);
    let mut free_inputs = Vec::new();
    collect_key_reuse_free_stmts(
        &game.body,
        &BTreeSet::new(),
        &known,
        &mut free_inputs,
    );
    if free_inputs.is_empty() {
        return None;
    }

    let probe_params: Vec<Param> = free_inputs
        .iter()
        .map(|name| Param {
            name: name.clone(),
            ty: None,
            default: None,
            is_secparam: false,
            is_const: false,
            attrs: Vec::new(),
        })
        .collect();
    let probe_fn = Spanned::new(
        TopDecl::Fn {
            attrs: Vec::new(),
            name: KEY_REUSE_SYNTH_FN.to_string(),
            params: probe_params,
            ret: None,
            cost: None,
            decreases: None,
            body: game.body.clone(),
        },
        game.span,
    );
    let mut augmented = ir.ast.clone();
    if !insert_key_reuse_probe_fn(&mut augmented.items, &game.path, &game.name, &probe_fn) {
        return None;
    }
    let mut session = build_eval_session(&augmented, attack_seed);
    let dispatch = if game.path.is_empty() {
        KEY_REUSE_SYNTH_FN.to_string()
    } else {
        format!("{}.{KEY_REUSE_SYNTH_FN}", game.path.join("."))
    };

    #[derive(Clone, Copy)]
    enum GamePlan {
        Pair(usize, usize),
        List,
    }
    let n = free_inputs.len();
    let mut plans: Vec<GamePlan> = Vec::new();
    if n == 1 {
        plans.push(GamePlan::List);
    } else if n >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                plans.push(GamePlan::Pair(i, j));
            }
        }
    }

    let relations = key_reuse_relations(group);
    let var_name = group.first().map(|f| f.var_name.as_str());
    let len_attempts: Vec<Option<usize>> = vec![
        Some(32),
        Some(16),
        Some(24),
        Some(20),
        Some(48),
        Some(64),
        None,
    ];
    for plan in plans {
        for relation in relations.iter().copied() {
            for len_attempt in len_attempts.iter().copied() {
                let verified = match plan {
                    GamePlan::Pair(i, j) => verify_key_reuse_trials(
                        &mut session,
                        &dispatch,
                        relation,
                        |rng| {
                            let len = len_attempt.unwrap_or_else(|| fresh_message_len(rng));
                            let m1 = fresh_random_bytes(rng, len);
                            let m2 = fresh_random_bytes(rng, len);
                            if m1 == m2 {
                                return None;
                            }
                            let mut args = Vec::with_capacity(n);
                            for idx in 0..n {
                                if idx == i {
                                    args.push(m1.clone());
                                } else if idx == j {
                                    args.push(m2.clone());
                                } else {
                                    let len = fresh_message_len(rng);
                                    args.push(fresh_random_bytes(rng, len));
                                }
                            }
                            Some((args, m1, m2))
                        },
                        rng,
                    ),
                    GamePlan::List => verify_key_reuse_trials(
                        &mut session,
                        &dispatch,
                        relation,
                        |rng| {
                            let len = len_attempt.unwrap_or_else(|| fresh_message_len(rng));
                            let m1 = fresh_random_bytes(rng, len);
                            let m2 = fresh_random_bytes(rng, len);
                            if m1 == m2 {
                                return None;
                            }
                            let args = vec![Value::List(vec![m1.clone(), m2.clone()])];
                            Some((args, m1, m2))
                        },
                        rng,
                    ),
                };
                if let Some((hits, data_bytes)) = verified {
                    return Some(build_key_reuse_witness(
                        &game.name,
                        game.span,
                        var_name,
                        relation,
                        hits,
                        KEY_REUSE_TRIALS,
                        (2 * KEY_REUSE_TRIALS) as u64,
                        data_bytes,
                    ));
                }
            }
        }
    }
    None
}

