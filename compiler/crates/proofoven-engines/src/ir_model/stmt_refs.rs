use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{Expr, Pattern, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::{
    collect_direct_exposure_idents, collect_exp_used_idents, collect_expr_idents,
    collect_key_position_idents, is_dh_exponent_dist, match_key_owner,
};
use super::inline::expand_user_fns_in_expr;

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_stmt_refs(
    party: &str,
    stmt: &Stmt,
    parties: &[String],
    user_fns: &BTreeMap<String, &TopDecl>,
    schemes: &BTreeMap<String, SchemeInfo>,
    defined: &mut BTreeMap<String, BTreeSet<String>>,
    sampled_nonces: &mut BTreeMap<String, Vec<(String, bool)>>,
    used: &mut BTreeMap<String, BTreeSet<String>>,
    uses_own_sk: &mut BTreeSet<String>,
    uses_peer_pk: &mut BTreeSet<String>,
    var_rhs: &mut BTreeMap<(String, String), Expr>,
    key_pos_idents: &mut BTreeSet<String>,
    exp_used: &mut BTreeMap<String, BTreeSet<String>>,
    directly_sent: &mut BTreeMap<String, BTreeSet<String>>,
    sent_idents: &mut BTreeSet<String>,
    unsupported: &mut Vec<String>,
) {
    let record_expr = |e: &Expr,
                       used: &mut BTreeMap<String, BTreeSet<String>>,
                       uses_own_sk: &mut BTreeSet<String>,
                       uses_peer_pk: &mut BTreeSet<String>,
                       key_pos_idents: &mut BTreeSet<String>,
                       exp_used: &mut BTreeMap<String, BTreeSet<String>>| {
        let exp = expand_user_fns_in_expr(e, user_fns, 0);
        let mut refs = BTreeSet::new();
        collect_expr_idents(&exp, &mut refs);
        for r in &refs {
            if let Some(owner) = match_key_owner(r, "sk_", parties) {
                if owner == party {
                    uses_own_sk.insert(party.to_string());
                }
            }
            if let Some(owner) = match_key_owner(r, "pk_", parties) {
                if owner != party {
                    uses_peer_pk.insert(party.to_string());
                }
            }
        }
        used.entry(party.to_string()).or_default().extend(refs);
        collect_key_position_idents(&exp, schemes, key_pos_idents);
        collect_exp_used_idents(&exp, exp_used.entry(party.to_string()).or_default());
    };

    match stmt {
        Stmt::Sample { pattern, dist, .. } => {
            if let Pattern::Ident(v) = pattern {
                defined.entry(party.to_string()).or_default().insert(v.clone());
                let is_dh = is_dh_exponent_dist(&dist.node);
                sampled_nonces
                    .entry(party.to_string())
                    .or_default()
                    .push((v.clone(), is_dh));
            }
        }
        Stmt::Assign { pattern, value, .. } => {
            match pattern {
                Pattern::Ident(v) => {
                    defined.entry(party.to_string()).or_default().insert(v.clone());
                    var_rhs.insert((party.to_string(), v.clone()), value.node.clone());
                }
                Pattern::Tuple(pats) => {
                    for p in pats {
                        if let Pattern::Ident(v) = p {
                            defined.entry(party.to_string()).or_default().insert(v.clone());
                        }
                    }
                }
                _ => {}
            }
            record_expr(
                &value.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
        }
        Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
            record_expr(
                &cond.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
        }
        Stmt::Output(expr) => {
            let exp = expand_user_fns_in_expr(&expr.node, user_fns, 0);
            record_expr(
                &exp,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            if let Expr::Call { callee, args, .. } = &exp {
                if matches!(&callee.node, Expr::Ident(n) if n == "declassify") {
                    for a in args {
                        collect_expr_idents(&a.value.node, sent_idents);
                        collect_direct_exposure_idents(
                            &a.value.node,
                            directly_sent.entry(party.to_string()).or_default(),
                        );
                    }
                }
            }
        }
        Stmt::Send { msg, .. } => {
            let exp = expand_user_fns_in_expr(&msg.node, user_fns, 0);
            record_expr(
                &exp,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            collect_expr_idents(&exp, sent_idents);
            collect_direct_exposure_idents(
                &exp,
                directly_sent.entry(party.to_string()).or_default(),
            );
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            record_expr(
                &cond.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            for s in then_branch {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    user_fns,
                    schemes,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_refs(
                        party,
                        &s.node,
                        parties,
                        user_fns,
                        schemes,
                        defined,
                        sampled_nonces,
                        used,
                        uses_own_sk,
                        uses_peer_pk,
                        var_rhs,
                        key_pos_idents,
                        exp_used,
                        directly_sent,
                        sent_idents,
                        unsupported,
                    );
                }
            }
        }
        Stmt::For { body, .. } => {
            for s in body {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    user_fns,
                    schemes,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
        }
        Stmt::While { cond, body, .. } => {
            unsupported.push("unbounded `while` loop in symbolic protocol".to_string());
            record_expr(
                &cond.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            for s in body {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    user_fns,
                    schemes,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
        }
        Stmt::Loop { body } => {
            unsupported.push("unbounded `loop` in symbolic protocol".to_string());
            for s in body {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    user_fns,
                    schemes,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
        }
        Stmt::Match { scrutinee, arms } => {
            unsupported.push("`match` statement in symbolic protocol".to_string());
            record_expr(
                &scrutinee.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            for (_, body) in arms {
                for s in body {
                    collect_stmt_refs(
                        party,
                        &s.node,
                        parties,
                        user_fns,
                        schemes,
                        defined,
                        sampled_nonces,
                        used,
                        uses_own_sk,
                        uses_peer_pk,
                        var_rhs,
                        key_pos_idents,
                        exp_used,
                        directly_sent,
                        sent_idents,
                        unsupported,
                    );
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_stmt_only_reads(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
        Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Output(cond) => {
            collect_expr_idents(&cond.node, out)
        }
        Stmt::Send { msg, .. } => collect_expr_idents(&msg.node, out),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_idents(&cond.node, out);
            for s in then_branch {
                collect_stmt_only_reads(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_only_reads(&s.node, out);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_stmt_only_reads(&s.node, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_idents(&cond.node, out);
            for s in body {
                collect_stmt_only_reads(&s.node, out);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_stmt_only_reads(&s.node, out);
                }
            }
        }
        _ => {}
    }
}
