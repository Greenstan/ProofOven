use super::slice3_sim_arith::extract_z_modulus_strict;
use proofoven_certcheck::core_v3_sim::SimExpr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{BinOp, Expr, Pattern, ProtoStmt, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub(super) struct FuncDelivery {
    pub(super) party: String,
    pub(super) event_name: Option<String>,
    pub(super) payload_expr: Expr,
}

pub(super) fn collect_func_metadata(
    body: &[Spanned<ProtoStmt>],
    declared_leakage: &mut Vec<String>,
    leaked_in_handlers: &mut BTreeSet<String>,
    honest_inputs: &mut BTreeMap<String, String>,
    deliveries: &mut Vec<FuncDelivery>,
) {
    for sp in body {
        match &sp.node {
            ProtoStmt::OnHandler {
                trigger,
                args,
                body: hbody,
                ..
            } => {
                if trigger == "input" && args.len() >= 2 {
                    if let Expr::Ident(party) = &args[0].node {
                        if let Expr::Call {
                            args: ev_args, ..
                        } = &args[1].node
                        {
                            for a in ev_args {
                                if let Expr::Ident(var) = &a.value.node {
                                    honest_inputs.insert(var.clone(), party.clone());
                                }
                            }
                        } else if let Expr::Ident(var) = &args[1].node {
                            honest_inputs.insert(var.clone(), party.clone());
                        }
                    }
                }
                for st in hbody {
                    match &st.node {
                        Stmt::Leak(leak_args) => {
                            for la in leak_args {
                                if let Some(name) = &la.name {
                                    leaked_in_handlers.insert(name.clone());
                                    if !declared_leakage.contains(name) {
                                        declared_leakage.push(name.clone());
                                    }
                                } else if let Expr::Ident(name) = &la.value.node {
                                    leaked_in_handlers.insert(name.clone());
                                }
                            }
                        }
                        Stmt::Deliver { party, msg } => {
                            let (event_name, payload_expr) = match &msg.node {
                                Expr::Call { callee, args, .. } => {
                                    let ev = match &callee.node {
                                        Expr::Ident(n) => Some(n.clone()),
                                        _ => None,
                                    };
                                    let payload = args
                                        .first()
                                        .map(|a| a.value.node.clone())
                                        .unwrap_or_else(|| msg.node.clone());
                                    (ev, payload)
                                }
                                other => (None, other.clone()),
                            };
                            deliveries.push(FuncDelivery {
                                party: party.clone(),
                                event_name,
                                payload_expr,
                            });
                        }
                        _ => {}
                    }
                }
            }
            ProtoStmt::ManualRound { body: sub, .. }
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_func_metadata(
                    sub,
                    declared_leakage,
                    leaked_in_handlers,
                    honest_inputs,
                    deliveries,
                );
            }
            ProtoStmt::State(_)
            | ProtoStmt::LoopRound { .. }
            | ProtoStmt::PartyBlock { .. }
            | ProtoStmt::SendArrow { .. }
            | ProtoStmt::Stmt(_) => {}
        }
    }
}

/// Chronological (per-round SSA) protocol lowering info for Slice 3 (`DEEP-KRN-01..03`,
/// `AUD-KRN-04`, `AUD-SIM-1/2`).
pub(super) struct ProtoViewInfo {
    pub(super) modulus: Option<u64>,
    pub(super) sample_vars: Vec<String>,
    /// Chronological per-party snapshots of lowered variables at assignment time.
    pub(super) party_assigns_lowered: BTreeMap<String, Vec<(String, SimExpr)>>,
    /// Chronological per-party raw AST RHS expressions of assignments (`RT3-1-1`).
    pub(super) party_assigns_raw: BTreeMap<String, Vec<(String, Expr)>>,
    /// Current chronological SSA environment of lowered expressions.
    pub(super) cur_env: BTreeMap<String, SimExpr>,
    /// Current chronological raw AST environment (for honest output verification).
    pub(super) cur_raw_env: BTreeMap<String, Expr>,
    /// ALL messages sent to each party, lowered at the exact point of `SendArrow` (`AUD-KRN-04`).
    pub(super) sends_to_lowered: BTreeMap<String, Vec<SimExpr>>,
    /// ALL messages sent from each party, lowered at the exact point of `SendArrow`.
    pub(super) sends_from_lowered: BTreeMap<String, Vec<SimExpr>>,
    /// Recorded `output Event(payload)` statements per party (with chronological raw env snapshot).
    pub(super) party_outputs: BTreeMap<String, Vec<(Option<String>, Expr, BTreeMap<String, Expr>)>>,
    /// Chronologically lowered payload of each `output` statement per party (`RT3-1-1`).
    pub(super) party_outputs_lowered: BTreeMap<String, Vec<(Option<String>, SimExpr)>>,
}

/// Lower a protocol expression chronologically using `cur_env`, validating every `% rhs` modulus
/// equals `expected_modulus` (`DEEP-KRN-03`)!
fn lower_real_sim_expr_ssa(
    expr: &Expr,
    expected_modulus: u64,
    honest_inputs: &BTreeMap<String, String>,
    sample_vars: &BTreeSet<String>,
    declared_leakage: &[String],
    cur_env: &BTreeMap<String, SimExpr>,
) -> Result<SimExpr, String> {
    match expr {
        Expr::Binary {
            op: BinOp::Mod,
            lhs,
            rhs,
        } => {
            // DEEP-KRN-03: Validate `%` modulus RHS matches the sampled modulus `Z(q)`!
            let rhs_q = match &rhs.node {
                Expr::Int(q) if *q >= 2 => u64::try_from(*q).map_err(|_| {
                    format!("protocol `%` modulus RHS `{q}` overflows u64")
                })?,
                other => {
                    return Err(format!(
                        "protocol `%` modulus RHS `{}` must be constant integer >= 2",
                        format_expr_compact(other)
                    ));
                }
            };
            if rhs_q != expected_modulus {
                return Err(format!(
                    "protocol `% {rhs_q}` modulus does not match sampled distribution Z({expected_modulus})"
                ));
            }
            lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => Ok(SimExpr::ModAdd {
            a: Box::new(lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
            b: Box::new(lower_real_sim_expr_ssa(
                &rhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
        }),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            // `(a - b) mod q == a + (q - 1) * b mod q`
            let la = lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?;
            let lb = lower_real_sim_expr_ssa(
                &rhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?;
            Ok(SimExpr::ModAdd {
                a: Box::new(la),
                b: Box::new(SimExpr::ModMul {
                    a: Box::new(SimExpr::ConstNat {
                        v: expected_modulus.saturating_sub(1),
                    }),
                    b: Box::new(lb),
                }),
            })
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Ok(SimExpr::ModMul {
            a: Box::new(lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
            b: Box::new(lower_real_sim_expr_ssa(
                &rhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
        }),
        Expr::Tuple(elems) if elems.len() == 2 => Ok(SimExpr::Pair {
            a: Box::new(lower_real_sim_expr_ssa(
                &elems[0].node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
            b: Box::new(lower_real_sim_expr_ssa(
                &elems[1].node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
        }),
        Expr::Int(n) if *n >= 0 => Ok(SimExpr::ConstNat { v: *n as u64 }),
        Expr::Ident(v) => {
            if let Some(bound) = cur_env.get(v) {
                Ok(bound.clone())
            } else if let Some(party) = honest_inputs.get(v) {
                Ok(SimExpr::HonestInput {
                    party: party.clone(),
                })
            } else if sample_vars.contains(v) {
                Ok(SimExpr::SampleVar { name: v.clone() })
            } else if declared_leakage.iter().any(|l| l == v) {
                Ok(SimExpr::Leakage { name: v.clone() })
            } else {
                Ok(SimExpr::WrongSimOp {
                    tag: format!("unknown_real_var:{v}"),
                })
            }
        }
        other => Ok(SimExpr::WrongSimOp {
            tag: format!("unsupported_real:{}", format_expr_compact(other)),
        }),
    }
}

pub(super) fn collect_proto_view_info_ssa(
    body: &[Spanned<ProtoStmt>],
    honest_inputs: &BTreeMap<String, String>,
    declared_leakage: &[String],
    info: &mut ProtoViewInfo,
) -> Result<(), String> {
    for sp in body {
        match &sp.node {
            ProtoStmt::Stmt(Stmt::Sample { pattern, dist, .. }) => {
                let q = extract_z_modulus_strict(&dist.node)?;
                if let Some(prev_q) = info.modulus {
                    if prev_q != q {
                        return Err(format!(
                            "protocol samples from inconsistent moduli Z({prev_q}) and Z({q})"
                        ));
                    }
                } else {
                    info.modulus = Some(q);
                }
                if let Pattern::Ident(v) = pattern {
                    info.sample_vars.push(v.clone());
                    info.cur_env
                        .insert(v.clone(), SimExpr::SampleVar { name: v.clone() });
                } else {
                    return Err(format!("unsupported sample pattern in protocol: {pattern:?}"));
                }
            }
            ProtoStmt::PartyBlock { party, body: stmts } => {
                for st in stmts {
                    match &st.node {
                        Stmt::Sample { pattern, dist, .. } => {
                            let q = extract_z_modulus_strict(&dist.node)?;
                            if let Some(prev_q) = info.modulus {
                                if prev_q != q {
                                    return Err(format!(
                                        "protocol samples from inconsistent moduli Z({prev_q}) and Z({q})"
                                    ));
                                }
                            } else {
                                info.modulus = Some(q);
                            }
                            if let Pattern::Ident(v) = pattern {
                                info.sample_vars.push(v.clone());
                                info.cur_env
                                    .insert(v.clone(), SimExpr::SampleVar { name: v.clone() });
                            } else {
                                return Err(format!(
                                    "unsupported sample pattern in party `{party}`: {pattern:?}"
                                ));
                            }
                        }
                        Stmt::Assign {
                            pattern: Pattern::Ident(v),
                            value,
                            ..
                        } => {
                            let q = info.modulus.ok_or_else(|| {
                                format!(
                                    "party `{party}` assigns `{v}` before any `Z(q)` random sampling"
                                )
                            })?;
                            let sample_set: BTreeSet<String> =
                                info.sample_vars.iter().cloned().collect();
                            let lowered = lower_real_sim_expr_ssa(
                                &value.node,
                                q,
                                honest_inputs,
                                &sample_set,
                                declared_leakage,
                                &info.cur_env,
                            )?;
                            info.sample_vars.retain(|s| s != v);
                            info.cur_env.insert(v.clone(), lowered.clone());
                            info.cur_raw_env.insert(v.clone(), value.node.clone());
                            info.party_assigns_lowered
                                .entry(party.clone())
                                .or_default()
                                .push((v.clone(), lowered));
                            info.party_assigns_raw
                                .entry(party.clone())
                                .or_default()
                                .push((v.clone(), value.node.clone()));
                        }
                        Stmt::Output(expr) => {
                            let (ev_name, payload) = match &expr.node {
                                Expr::Call { callee, args, .. } => {
                                    let ev = match &callee.node {
                                        Expr::Ident(n) => Some(n.clone()),
                                        _ => None,
                                    };
                                    let p = args
                                        .first()
                                        .map(|a| a.value.node.clone())
                                        .unwrap_or_else(|| expr.node.clone());
                                    (ev, p)
                                }
                                other => (None, other.clone()),
                            };
                            let lowered_payload = if let Some(q) = info.modulus {
                                let sample_set: BTreeSet<String> =
                                    info.sample_vars.iter().cloned().collect();
                                lower_real_sim_expr_ssa(
                                    &payload,
                                    q,
                                    honest_inputs,
                                    &sample_set,
                                    declared_leakage,
                                    &info.cur_env,
                                )?
                            } else {
                                SimExpr::WrongSimOp {
                                    tag: format!(
                                        "output_before_sample:{}",
                                        format_expr_compact(&payload)
                                    ),
                                }
                            };
                            info.party_outputs.entry(party.clone()).or_default().push((
                                ev_name.clone(),
                                payload,
                                info.cur_raw_env.clone(),
                            ));
                            info.party_outputs_lowered
                                .entry(party.clone())
                                .or_default()
                                .push((ev_name, lowered_payload));
                        }
                        other => {
                            return Err(format!(
                                "unsupported statement in protocol party `{party}`: {other:?}"
                            ));
                        }
                    }
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let q = info.modulus.ok_or_else(|| {
                    format!("protocol send `{from} -> {to}` occurs before any `Z(q)` sampling")
                })?;
                let sample_set: BTreeSet<String> = info.sample_vars.iter().cloned().collect();
                let lowered = lower_real_sim_expr_ssa(
                    &msg.node,
                    q,
                    honest_inputs,
                    &sample_set,
                    declared_leakage,
                    &info.cur_env,
                )?;
                info.sends_to_lowered
                    .entry(to.clone())
                    .or_default()
                    .push(lowered.clone());
                info.sends_from_lowered
                    .entry(from.clone())
                    .or_default()
                    .push(lowered);
            }
            ProtoStmt::ManualRound { body: sub, .. }
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_proto_view_info_ssa(sub, honest_inputs, declared_leakage, info)?;
            }
            ProtoStmt::State(_) => {
                return Err(
                    "unsupported `state:` declaration/rebinding in protocol for Slice 3 simulation lowering (fail closed)"
                        .to_string(),
                );
            }
            ProtoStmt::LoopRound { var, .. } => {
                return Err(format!(
                    "unsupported loop round `{var}` in protocol for Slice 3 simulation lowering (fail closed)"
                ));
            }
            ProtoStmt::OnHandler { trigger, .. } => {
                return Err(format!(
                    "unsupported `on {trigger}` handler in protocol for Slice 3 simulation lowering (fail closed)"
                ));
            }
            ProtoStmt::Stmt(other) => {
                return Err(format!("unsupported protocol statement: {other:?}"));
            }
        }
    }
    Ok(())
}
