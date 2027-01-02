use super::slice3_sim_arith::{collect_free_raw_vars, eval_raw_mod_expr, extract_z_modulus_strict, lower_affine_mod_q};
use super::slice3_sim_proto::FuncDelivery;
use proofoven_certcheck::core_v3_sim::SimExpr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

/// AUD-SIM-2 / DEEP-KRN-03 / G5 / RT3-1-1: Universally verify protocol honest `output`
/// statements match functionality `deliver(party, Event(payload))` statements BIDIRECTIONALLY
/// over ALL of `Z(q)`!
/// 1. Forward (`deliveries ⊆ party_outputs`): every `deliver(party, ...)` is produced with
///    universally equal payload mod `q` (canonical `AffineModQ`, or exhaustive over `Z_q^k`).
/// 2. Reverse (`party_outputs ⊆ deliveries`): every protocol `output` on EVERY party must
///    either match a declared `deliver(party, ...)` OR be a bare pass-through of an already-
///    simulated received message in `sends_to_lowered[party]` (e.g. `P2: output s2` in Shamir).
///    Rejects any extra/undeclared protocol `output` such as `P2: output secret`!
pub(super) fn validate_sim_honest_outputs(
    deliveries: &[FuncDelivery],
    honest_inputs: &BTreeMap<String, String>,
    sample_vars: &[String],
    q: u64,
    party_outputs: &BTreeMap<String, Vec<(Option<String>, Expr, BTreeMap<String, Expr>)>>,
    party_outputs_lowered: &BTreeMap<String, Vec<(Option<String>, SimExpr)>>,
    sends_to_lowered: &BTreeMap<String, Vec<SimExpr>>,
) -> Result<(), String> {
    let mut known_vars: BTreeSet<String> = honest_inputs.keys().cloned().collect();
    for sv in sample_vars {
        known_vars.insert(sv.clone());
    }
    let mut matched_outputs: BTreeSet<(String, usize)> = BTreeSet::new();

    for del in deliveries {
        let Some(outputs) = party_outputs.get(&del.party) else {
            return Err(format!(
                "functionality delivers to party `{}` but protocol has no `output` for `{}`",
                del.party, del.party
            ));
        };
        let matched = outputs
            .iter()
            .enumerate()
            .find(|(_, (ev, _, _))| match (&del.event_name, ev) {
                (Some(want), Some(got)) => want == got,
                (None, _) => true,
                _ => false,
            });
        let Some((out_idx, (_, out_payload, raw_env))) = matched else {
            return Err(format!(
                "functionality delivers `{:?}` to `{}` which is not output by `{}` in protocol",
                del.event_name, del.party, del.party
            ));
        };
        matched_outputs.insert((del.party.clone(), out_idx));

        // 1. Universal symbolic affine verification over Z(q).
        let mut v1 = BTreeSet::new();
        let mut v2 = BTreeSet::new();
        let want_aff = lower_affine_mod_q(&del.payload_expr, q, &BTreeMap::new(), &known_vars, &mut v1);
        let got_aff = lower_affine_mod_q(out_payload, q, raw_env, &known_vars, &mut v2);
        if let (Some(wa), Some(ga)) = (want_aff, got_aff) {
            if wa != ga {
                return Err(format!(
                    "protocol party `{}` honest output `{}` (symbolic {:?}) != functionality delivery `{}` (symbolic {:?}) mod {q}",
                    del.party,
                    format_expr_compact(out_payload),
                    ga,
                    format_expr_compact(&del.payload_expr),
                    wa,
                ));
            }
            continue;
        }

        // 2. Non-linear expression fallback: exhaustive domain verification over EVERY tuple in Z(q)^k.
        let mut active_set = BTreeSet::new();
        let mut fv1 = BTreeSet::new();
        let mut fv2 = BTreeSet::new();
        collect_free_raw_vars(&del.payload_expr, &BTreeMap::new(), &known_vars, &mut fv1, &mut active_set);
        collect_free_raw_vars(out_payload, raw_env, &known_vars, &mut fv2, &mut active_set);
        let active_vars: Vec<String> = active_set.into_iter().collect();

        let mut total_points: u128 = 1;
        let mut domain_ok = q <= 64;
        for _ in &active_vars {
            total_points = total_points.saturating_mul(q as u128);
            if total_points > 4096 {
                domain_ok = false;
                break;
            }
        }
        if !domain_ok {
            return Err(format!(
                "protocol party `{}` non-linear honest output `{}` cannot be universally verified modulo {q}",
                del.party,
                format_expr_compact(out_payload),
            ));
        }

        for idx in 0..total_points {
            let mut rem = idx;
            let mut vals = BTreeMap::new();
            for var in &active_vars {
                let v = (rem % (q as u128)) as u64;
                rem /= q as u128;
                vals.insert(var.clone(), v);
            }
            let mut ev1 = BTreeSet::new();
            let mut ev2 = BTreeSet::new();
            let want = eval_raw_mod_expr(&del.payload_expr, q, &BTreeMap::new(), &vals, &mut ev1);
            let got = eval_raw_mod_expr(out_payload, q, raw_env, &vals, &mut ev2);
            match (want, got) {
                (Some(w), Some(g)) if w == g => {}
                (Some(w), Some(g)) => {
                    return Err(format!(
                        "protocol party `{}` honest output `{}` evaluates to {g} != functionality delivery `{}` ({w}) mod {q} at {vals:?}",
                        del.party,
                        format_expr_compact(out_payload),
                        format_expr_compact(&del.payload_expr),
                    ));
                }
                _ => {
                    return Err(format!(
                        "protocol party `{}` honest output `{}` cannot be verified against functionality delivery `{}` mod {q}",
                        del.party,
                        format_expr_compact(out_payload),
                        format_expr_compact(&del.payload_expr),
                    ));
                }
            }
        }
    }

    // RT3-1-1: Reverse coverage (`party_outputs ⊆ deliveries`): reject any undeclared protocol
    // `output` statement on any party that does not match a functionality `deliver(party, ...)`
    // (allowing only bare pass-through `output share` where `share` is already in `sends_to[party]`
    // and therefore already proven simulatable with TVD = 0).
    for (party, outputs) in party_outputs {
        let received = sends_to_lowered.get(party);
        let lowered_outs = party_outputs_lowered.get(party);
        for (idx, (ev_name, out_payload, _)) in outputs.iter().enumerate() {
            if matched_outputs.contains(&(party.clone(), idx)) {
                continue;
            }
            let is_received_share_passthrough = ev_name.is_none()
                && received.is_some_and(|msgs| {
                    lowered_outs
                        .and_then(|lo| lo.get(idx))
                        .is_some_and(|(_, lowered_expr)| msgs.contains(lowered_expr))
                });
            if !is_received_share_passthrough {
                return Err(format!(
                    "protocol party `{party}` emits undeclared output `{}` with no matching `deliver({party}, ...)` in functionality",
                    format_expr_compact(out_payload)
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn lower_sim_body(
    body: &[Spanned<Stmt>],
    honest_inputs: &BTreeMap<String, String>,
) -> Result<(u64, String, SimExpr), String> {
    let mut modulus: Option<u64> = None;
    let mut sim_samples: Vec<String> = Vec::new();
    let mut sample_set: BTreeSet<String> = BTreeSet::new();
    let mut locals: BTreeMap<String, SimExpr> = BTreeMap::new();
    let mut const_ints: BTreeMap<String, i128> = BTreeMap::new();
    let mut out_view: Option<SimExpr> = None;

    fn eval_sim_const_int(
        expr: &Expr,
        const_ints: &BTreeMap<String, i128>,
        sample_set: &BTreeSet<String>,
        honest_inputs: &BTreeMap<String, String>,
    ) -> Result<i128, String> {
        match expr {
            Expr::Int(n) => Ok(*n),
            Expr::Ident(name) => {
                if sample_set.contains(name) || honest_inputs.contains_key(name) {
                    return Err(format!(
                        "simulator `%` modulus identifier `{name}` refers to a non-constant variable"
                    ));
                }
                const_ints.get(name).copied().ok_or_else(|| {
                    format!(
                        "simulator `%` modulus identifier `{name}` is not a statically bound constant integer"
                    )
                })
            }
            other => Err(format!(
                "simulator `%` modulus `{}` must be a statically known positive integer equal to sampled Z(q)",
                format_expr_compact(other)
            )),
        }
    }

    fn lower_sim_expr_seq(
        expr: &Expr,
        q_sim: Option<u64>,
        honest_inputs: &BTreeMap<String, String>,
        sample_set: &BTreeSet<String>,
        locals: &BTreeMap<String, SimExpr>,
        const_ints: &BTreeMap<String, i128>,
    ) -> Result<SimExpr, String> {
        match expr {
            Expr::Binary {
                op: BinOp::Mod,
                lhs,
                rhs,
            } => {
                let q = q_sim.ok_or_else(|| {
                    "simulator `%` modulus used before any `Z(q)` sampling".to_string()
                })?;
                let m = eval_sim_const_int(&rhs.node, const_ints, sample_set, honest_inputs)?;
                if m <= 0 || u64::try_from(m).ok() != Some(q) {
                    return Err(format!(
                        "simulator `% {m}` modulus does not match sampled Z({q})"
                    ));
                }
                lower_sim_expr_seq(&lhs.node, q_sim, honest_inputs, sample_set, locals, const_ints)
            }
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => Ok(SimExpr::ModAdd {
                a: Box::new(lower_sim_expr_seq(
                    &lhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
                b: Box::new(lower_sim_expr_seq(
                    &rhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
            }),
            Expr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => Ok(SimExpr::ModMul {
                a: Box::new(lower_sim_expr_seq(
                    &lhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
                b: Box::new(lower_sim_expr_seq(
                    &rhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
            }),
            Expr::Tuple(elems) if elems.len() == 2 => Ok(SimExpr::Pair {
                a: Box::new(lower_sim_expr_seq(
                    &elems[0].node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
                b: Box::new(lower_sim_expr_seq(
                    &elems[1].node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
            }),
            Expr::Int(n) if *n >= 0 => Ok(SimExpr::ConstNat { v: *n as u64 }),
            Expr::Field { base, field } => Ok(SimExpr::HonestInput {
                party: format!("{}.{field}", format_expr_compact(&base.node)),
            }),
            Expr::Ident(v) => {
                if sample_set.contains(v) {
                    Ok(SimExpr::SampleVar { name: v.clone() })
                } else if let Some(party) = honest_inputs.get(v) {
                    Ok(SimExpr::HonestInput {
                        party: party.clone(),
                    })
                } else if let Some(bound) = locals.get(v) {
                    Ok(bound.clone())
                } else {
                    Ok(SimExpr::Leakage { name: v.clone() })
                }
            }
            other => Ok(SimExpr::WrongSimOp {
                tag: format!("unsupported_sim:{}", format_expr_compact(other)),
            }),
        }
    }

    for sp in body {
        if out_view.is_some() {
            return Err("simulator has unreachable statement after output/return".to_string());
        }
        match &sp.node {
            Stmt::Sample { pattern, dist, .. } => {
                // AUD-SIM-1: Validate simulator sampling distribution strictly (`Z(q)` with `q >= 2`).
                let q = extract_z_modulus_strict(&dist.node)?;
                if let Some(prev_q) = modulus {
                    if prev_q != q {
                        return Err(format!(
                            "simulator samples from inconsistent moduli Z({prev_q}) and Z({q})"
                        ));
                    }
                } else {
                    modulus = Some(q);
                }
                if let Pattern::Ident(v) = pattern {
                    // Point-in-time shadowing: sampling kills any prior constant/local binding.
                    locals.remove(v);
                    const_ints.remove(v);
                    sample_set.insert(v.clone());
                    sim_samples.push(v.clone());
                } else {
                    return Err(format!("unsupported simulator sample pattern: {pattern:?}"));
                }
            }
            Stmt::Assign {
                pattern: Pattern::Ident(v),
                value,
                ..
            } => {
                // Point-in-time lowering: evaluate RHS under the state *before* binding `v`,
                // then clear any prior `sample_set` membership (sample-then-assign overwrite).
                let rhs_const =
                    eval_sim_const_int(&value.node, &const_ints, &sample_set, honest_inputs).ok();
                let lowered = lower_sim_expr_seq(
                    &value.node,
                    modulus,
                    honest_inputs,
                    &sample_set,
                    &locals,
                    &const_ints,
                )?;
                sample_set.remove(v);
                locals.insert(v.clone(), lowered);
                if let Some(c) = rhs_const {
                    const_ints.insert(v.clone(), c);
                } else {
                    const_ints.remove(v);
                }
            }
            Stmt::Output(expr) | Stmt::Return(Some(expr)) => {
                out_view = Some(lower_sim_expr_seq(
                    &expr.node,
                    modulus,
                    honest_inputs,
                    &sample_set,
                    &locals,
                    &const_ints,
                )?);
            }
            Stmt::Expr(expr) => {
                if let Expr::Call { callee, args, .. } = &expr.node {
                    if matches!(&callee.node, Expr::Ident(name) if name == "output") {
                        let out_expr = if args.len() == 1 {
                            args[0].value.node.clone()
                        } else if args.len() == 2 {
                            Expr::Tuple(vec![args[0].value.clone(), args[1].value.clone()])
                        } else {
                            return Err("simulator `output` expects 1 or 2 arguments".to_string());
                        };
                        out_view = Some(lower_sim_expr_seq(
                            &out_expr,
                            modulus,
                            honest_inputs,
                            &sample_set,
                            &locals,
                            &const_ints,
                        )?);
                        continue;
                    }
                }
                return Err(format!(
                    "unsupported expression statement in simulator: `{}`",
                    format_expr_compact(&expr.node)
                ));
            }
            other => {
                return Err(format!("unsupported statement in simulator: {other:?}"));
            }
        }
    }

    let q_sim = modulus.ok_or_else(|| {
        "simulator must sample from an explicit modular distribution `Z(q)` (q >= 2)".to_string()
    })?;
    let sim_sample_var = sim_samples
        .first()
        .cloned()
        .ok_or_else(|| "simulator missing sampled variable".to_string())?;
    let sim_view = out_view.unwrap_or_else(|| SimExpr::WrongSimOp {
        tag: "missing_sim_output".to_string(),
    });
    Ok((q_sim, sim_sample_var, sim_view))
}
