use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Expr, Pattern, ProtoStmt, Spanned, Stmt};

use super::helpers_ast::{
    collect_value_idents,
    is_uniform_sample_dist_expr,
    bits_width_from_dist_expr,
    expr_bit_width,
};

pub(super) fn collect_protocol_mask_facts_stmt(
    stmt: &Stmt,
    samples: &mut Vec<(String, Expr)>,
    assigns: &mut Vec<(String, Expr)>,
    sends: &mut Vec<Expr>,
) {
    match stmt {
        Stmt::Sample { pattern, dist, .. } => {
            if let Pattern::Ident(name) = pattern {
                samples.push((name.clone(), dist.node.clone()));
            }
        }
        Stmt::Assign {
            pattern: Pattern::Ident(name),
            value,
            ..
        } => assigns.push((name.clone(), value.node.clone())),
        Stmt::Send { msg, .. } | Stmt::Output(msg) | Stmt::Deliver { msg, .. } | Stmt::Yield(msg) => {
            sends.push(msg.node.clone());
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                for s in body {
                    collect_protocol_mask_facts_stmt(&s.node, samples, assigns, sends);
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_protocol_mask_facts_proto(
    stmts: &[Spanned<ProtoStmt>],
    samples: &mut Vec<(String, Expr)>,
    assigns: &mut Vec<(String, Expr)>,
    sends: &mut Vec<Expr>,
) {
    for ps in stmts {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::Phase { body, .. }
            | ProtoStmt::LoopRound { body, .. } => {
                collect_protocol_mask_facts_proto(body, samples, assigns, sends);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for st in body {
                    collect_protocol_mask_facts_stmt(&st.node, samples, assigns, sends);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => sends.push(msg.node.clone()),
            ProtoStmt::Stmt(stmt) => {
                collect_protocol_mask_facts_stmt(stmt, samples, assigns, sends)
            }
            ProtoStmt::State(_) => {}
        }
    }
}

pub(super) fn protocol_otp_mask_precondition(body: &[Spanned<ProtoStmt>]) -> Result<(), String> {
    let mut samples = Vec::new();
    let mut assigns = Vec::new();
    let mut sends = Vec::new();
    collect_protocol_mask_facts_proto(body, &mut samples, &mut assigns, &mut sends);

    let mut widths: BTreeMap<String, Option<u64>> = BTreeMap::new();
    let mut mask_vars: BTreeMap<String, Option<u64>> = BTreeMap::new();
    for (name, dist) in &samples {
        if is_uniform_sample_dist_expr(dist) {
            let w = bits_width_from_dist_expr(dist);
            widths.insert(name.clone(), w);
            mask_vars.insert(name.clone(), w);
        }
    }
    if mask_vars.is_empty() {
        return Err("no uniform sampled mask variable found in protocol".to_string());
    }

    // Propagate widths and mask dependence through pure assignments.
    for _ in 0..assigns.len().max(1) {
        let mut changed = false;
        for (lhs, rhs) in &assigns {
            let w = expr_bit_width(rhs, &widths);
            if widths.get(lhs).copied().flatten().is_none() && w.is_some() {
                widths.insert(lhs.clone(), w);
                changed = true;
            }
            let mut ids = BTreeSet::new();
            collect_value_idents(rhs, &mut ids);
            if ids.iter().any(|id| mask_vars.contains_key(id)) {
                let old = mask_vars.get(lhs).copied();
                if !mask_vars.contains_key(lhs) {
                    // Propagate mask width when the rhs is a mask-derived expression.
                    let mask_width = ids
                        .iter()
                        .find_map(|id| mask_vars.get(id).copied().flatten())
                        .or(w);
                    mask_vars.insert(lhs.clone(), mask_width);
                    changed = true;
                } else if old.is_none() && w.is_some() {
                    mask_vars.insert(lhs.clone(), w);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut mask_reaches_output = false;
    let mut combined_with_message = false;
    let mut width_violation: Option<(u64, u64)> = None;

    let mut inspect_expr = |expr: &Expr, is_sent: bool| {
        let mut ids = BTreeSet::new();
        collect_value_idents(expr, &mut ids);
        let mask_ids: Vec<String> = ids
            .iter()
            .filter(|id| mask_vars.contains_key(*id))
            .cloned()
            .collect();
        if mask_ids.is_empty() {
            return;
        }
        let nonmask_ids: Vec<String> = ids
            .iter()
            .filter(|id| !mask_vars.contains_key(*id))
            .cloned()
            .collect();
        if !nonmask_ids.is_empty() {
            combined_with_message = true;
            let msg_width = nonmask_ids
                .iter()
                .find_map(|id| widths.get(id).copied().flatten())
                .or_else(|| expr_bit_width(expr, &widths));
            let mask_width = mask_ids
                .iter()
                .find_map(|id| mask_vars.get(id).copied().flatten())
                .or_else(|| expr_bit_width(expr, &widths));
            if let (Some(pw), Some(mw)) = (mask_width, msg_width) {
                if pw < mw {
                    width_violation = Some((pw, mw));
                }
            }
        }
        if is_sent {
            mask_reaches_output = true;
        }
    };

    for (_, rhs) in &assigns {
        inspect_expr(rhs, false);
    }
    for msg in &sends {
        inspect_expr(msg, true);
    }

    if let Some((pw, mw)) = width_violation {
        return Err(format!(
            "mask width {pw} is smaller than message width {mw} (OTP requires key width >= message width)"
        ));
    }
    if !mask_reaches_output {
        return Err("sampled mask does not flow into any sent/output ciphertext".to_string());
    }
    if !combined_with_message {
        return Err("sampled mask is never combined with a message value".to_string());
    }
    Ok(())
}
