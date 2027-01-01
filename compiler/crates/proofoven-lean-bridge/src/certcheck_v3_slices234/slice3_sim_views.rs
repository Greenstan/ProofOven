use super::slice3_sim_arith::mod_inv_u64;
use super::slice3_sim_proto::{FuncDelivery, ProtoViewInfo};
use proofoven_certcheck::core_v3_sim::{SimExpr, SimStepV3};
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{Expr, ProofItem, Spanned};
use std::collections::{BTreeMap, BTreeSet};

fn collect_raw_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            out.insert(n.clone());
        }
        Expr::Unary { expr: inner, .. } | Expr::Card(inner) | Expr::InlineSample(inner) => {
            collect_raw_expr_idents(&inner.node, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_raw_expr_idents(&lhs.node, out);
            collect_raw_expr_idents(&rhs.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_raw_expr_idents(&x.node, out);
            }
        }
        Expr::Call { callee, args, .. } => {
            collect_raw_expr_idents(&callee.node, out);
            for a in args {
                collect_raw_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_raw_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_raw_expr_idents(&base.node, out);
            collect_raw_expr_idents(&index.node, out);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_raw_expr_idents(&cond.node, out);
            collect_raw_expr_idents(&then_expr.node, out);
            collect_raw_expr_idents(&else_expr.node, out);
        }
        _ => {}
    }
}

fn expr_references_foreign_honest_input(
    expr: &Expr,
    party: &str,
    honest_inputs: &BTreeMap<String, String>,
) -> bool {
    let mut idents = BTreeSet::new();
    collect_raw_expr_idents(expr, &mut idents);
    idents
        .iter()
        .any(|id| honest_inputs.get(id).is_some_and(|owner| owner != party))
}

fn party_output_matches_delivery(
    party: &str,
    ev_name: &Option<String>,
    deliveries: &[FuncDelivery],
) -> bool {
    deliveries.iter().any(|del| {
        del.party == party
            && match (&del.event_name, ev_name) {
                (Some(want), Some(got)) => want == got,
                (None, _) => true,
                _ => false,
            }
    })
}

/// Collect local variables assigned by `party` that exist strictly to compute a declared
/// `deliver(party, ...)` output (and NEVER directly reference another party's honest input).
fn collect_delivery_only_vars(
    party: &str,
    proto_info: &ProtoViewInfo,
    deliveries: &[FuncDelivery],
    honest_inputs: &BTreeMap<String, String>,
) -> BTreeSet<String> {
    let Some(outputs) = proto_info.party_outputs.get(party) else {
        return BTreeSet::new();
    };
    let Some(raw_assigns) = proto_info.party_assigns_raw.get(party) else {
        return BTreeSet::new();
    };
    let mut local_map: BTreeMap<&str, &Expr> = BTreeMap::new();
    for (v, rhs) in raw_assigns {
        local_map.insert(v.as_str(), rhs);
    }

    let mut worklist: Vec<String> = Vec::new();
    for (ev_name, payload, _) in outputs {
        if party_output_matches_delivery(party, ev_name, deliveries)
            && !expr_references_foreign_honest_input(payload, party, honest_inputs)
        {
            let mut ids = BTreeSet::new();
            collect_raw_expr_idents(payload, &mut ids);
            worklist.extend(ids);
        }
    }

    let mut delivery_vars = BTreeSet::new();
    while let Some(var) = worklist.pop() {
        if let Some(&rhs) = local_map.get(var.as_str()) {
            if expr_references_foreign_honest_input(rhs, party, honest_inputs) {
                continue;
            }
            if delivery_vars.insert(var) {
                let mut deps = BTreeSet::new();
                collect_raw_expr_idents(rhs, &mut deps);
                worklist.extend(deps);
            }
        }
    }
    delivery_vars
}

/// DEEP-KRN-01 / DEEP-KRN-02 / RT3-1-1: Collect the UNION of ALL observed expressions for a
/// single corrupted party (received messages + sent messages + non-delivery local assignments +
/// undeclared outputs) — NEVER dropping `party_assigns_lowered` or `party_outputs_lowered` or
/// `sends_from_lowered` just because `sends_to_lowered` is non-empty!
pub(super) fn collect_party_real_views(
    party: &str,
    party_idx: u64,
    proto_info: &ProtoViewInfo,
    deliveries: &[FuncDelivery],
    honest_inputs: &BTreeMap<String, String>,
) -> Vec<SimExpr> {
    let mut views: Vec<SimExpr> = Vec::new();
    let mut push_unique = |e: SimExpr| {
        if !views.contains(&e) {
            views.push(e);
        }
    };

    let owns_input = honest_inputs.values().any(|owner| owner == party);
    let sends_to = proto_info.sends_to_lowered.get(party);
    let has_sends_to = sends_to.is_some_and(|m| !m.is_empty());
    let sends_from = proto_info.sends_from_lowered.get(party);
    let indexed_name = format!("s{party_idx}");
    let delivery_vars = collect_delivery_only_vars(party, proto_info, deliveries, honest_inputs);

    // 1. Base transcript view:
    //    - All messages received by `party` (`-> party: msg`),
    //    - Otherwise `party`'s own indexed share (`s{party_idx}`) if present,
    //    - Otherwise all messages sent by `party` (`party -> ...: msg`).
    if let Some(msgs) = sends_to
        && !msgs.is_empty()
    {
        for m in msgs {
            push_unique(m.clone());
        }
    } else if let Some(assigns) = proto_info.party_assigns_lowered.get(party)
        && let Some((_, rhs)) = assigns.iter().rev().find(|(v, _)| v == &indexed_name)
    {
        push_unique(rhs.clone());
    } else if let Some(msgs) = sends_from
        && !msgs.is_empty()
    {
        for m in msgs {
            push_unique(m.clone());
        }
    }

    // 2. Union ANY messages sent by `party` when `party` also received messages (never drop!).
    if has_sends_to
        && let Some(msgs) = sends_from
    {
        for m in msgs {
            push_unique(m.clone());
        }
    }

    // 3. Union ALL local assignments in `party`'s block that are NOT purely computing a declared
    //    functionality delivery and NOT the dealer's own outgoing share generation.
    if let Some(assigns) = proto_info.party_assigns_lowered.get(party) {
        let raw_assigns = proto_info.party_assigns_raw.get(party);
        for (i, (var, lowered)) in assigns.iter().enumerate() {
            let raw_rhs = raw_assigns.and_then(|r| r.get(i)).map(|(_, e)| e);
            let refs_foreign = raw_rhs
                .is_some_and(|rhs| expr_references_foreign_honest_input(rhs, party, honest_inputs));
            if delivery_vars.contains(var) && !refs_foreign {
                continue;
            }
            let is_dealer_share_or_sent = owns_input
                && !has_sends_to
                && !refs_foreign
                && (var == &indexed_name
                    || sends_from.is_some_and(|sf| sf.contains(lowered)));
            if is_dealer_share_or_sent {
                continue;
            }
            push_unique(lowered.clone());
        }
    }

    // 4. Union ALL protocol `output` payloads on `party` that are NOT legitimate declared
    //    functionality deliveries (e.g., catches `P2: output secret` with non-zero TVD!).
    if let Some(outputs_lowered) = proto_info.party_outputs_lowered.get(party) {
        let raw_outputs = proto_info.party_outputs.get(party);
        for (i, (ev_name, lowered_out)) in outputs_lowered.iter().enumerate() {
            let raw_payload = raw_outputs.and_then(|ro| ro.get(i)).map(|(_, p, _)| p);
            let refs_foreign = raw_payload
                .is_some_and(|p| expr_references_foreign_honest_input(p, party, honest_inputs));
            if party_output_matches_delivery(party, ev_name, deliveries) && !refs_foreign {
                continue;
            }
            push_unique(lowered_out.clone());
        }
    }

    views
}

/// Combine ALL views across ALL corrupted parties into a single `SimExpr` (nested `Pair`s if > 1).
pub(super) fn fold_sim_views(views: Vec<SimExpr>, label: &str) -> SimExpr {
    let mut iter = views.into_iter();
    let Some(first) = iter.next() else {
        return SimExpr::WrongSimOp {
            tag: format!("missing_real_view:{label}"),
        };
    };
    iter.fold(first, |acc, next| SimExpr::Pair {
        a: Box::new(acc),
        b: Box::new(next),
    })
}

pub(super) fn synthesize_sim_step(
    q: u64,
    real_view: &SimExpr,
    sim_view: &SimExpr,
    default_honest_party: &str,
) -> SimStepV3 {
    if let (SimExpr::Pair { a: ra, b: rb }, SimExpr::Pair { a: sa, b: sb }) = (real_view, sim_view)
    {
        if ra == sa {
            return SimStepV3::PairRight {
                step: Box::new(synthesize_sim_step(q, rb, sb, default_honest_party)),
            };
        }
        if rb == sb {
            return SimStepV3::PairLeft {
                step: Box::new(synthesize_sim_step(q, ra, sa, default_honest_party)),
            };
        }
    }

    if let SimExpr::ModAdd { a, b } = real_view {
        // OTP: HonestInput + SampleVar (either order)
        match (a.as_ref(), b.as_ref()) {
            (SimExpr::HonestInput { party }, SimExpr::SampleVar { .. })
            | (SimExpr::SampleVar { .. }, SimExpr::HonestInput { party }) => {
                return SimStepV3::OtpUniformMask {
                    honest_party: party.clone(),
                };
            }
            // Shamir: HonestInput + ModMul(SampleVar, ConstNat(k)) (any order)
            (SimExpr::HonestInput { party }, SimExpr::ModMul { a: ma, b: mb })
            | (SimExpr::ModMul { a: ma, b: mb }, SimExpr::HonestInput { party }) => {
                let k = match (ma.as_ref(), mb.as_ref()) {
                    (SimExpr::SampleVar { .. }, SimExpr::ConstNat { v })
                    | (SimExpr::ConstNat { v }, SimExpr::SampleVar { .. }) => Some(*v),
                    _ => None,
                };
                if let Some(party_idx) = k {
                    let inv_idx = mod_inv_u64(party_idx, q).unwrap_or(0);
                    return SimStepV3::ShamirLinearMask {
                        honest_party: party.clone(),
                        party_idx,
                        inv_idx,
                    };
                }
            }
            _ => {}
        }
    }

    SimStepV3::OtpUniformMask {
        honest_party: default_honest_party.to_string(),
    }
}

pub(super) fn collect_proof_corrupt_cases(
    items: &[Spanned<ProofItem>],
    out: &mut Vec<(String, Vec<String>, Option<String>)>,
) {
    for item in items {
        if let ProofItem::Case {
            kind,
            parties,
            using,
            body,
        } = &item.node
        {
            if kind.eq_ignore_ascii_case("corrupt")
                || kind.eq_ignore_ascii_case("malicious")
                || kind.eq_ignore_ascii_case("sim")
            {
                let sim_name = using.as_ref().map(|u| {
                    let txt = format_expr_compact(&u.node);
                    txt.split('(').next().unwrap_or(&txt).trim().to_string()
                });
                let label = format!("{}({})", kind, parties.join(", "));
                out.push((label, parties.clone(), sim_name));
            }
            collect_proof_corrupt_cases(body, out);
        }
    }
}
