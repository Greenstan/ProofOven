use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::call_schema::resolve_call_args_aead_flex;
use proofoven_ir::schemes::SchemeKind;
use proofoven_syntax::{Expr, Spanned, Stmt};

use super::lower_expr::{expr_callee_name, lower_expr_to_term};
use super::lower_helpers::{
    emit_secret_action, eval_const_bool, extract_msg_field_names, extract_pke_pt_origins,
    pattern_idents, tuple_project_term,
};
use super::lower_proto::{record_lowering_incomplete, LowerProtoState, PendingMsg};
use super::lower_secrets::{
    expr_dist_is_group, extract_msg_field_groups, is_group_elem_term, is_structural_secret,
    type_expr_is_group_elem, type_expr_is_secret,
};
use super::msr_types::MsrFact;
use super::term::Term;

pub(super) struct PartyLowerCtx<'a> {
    pub(super) party: &'a str,
    pub(super) ltk_var: &'a str,
    pub(super) local_env: &'a mut BTreeMap<String, Term>,
    pub(super) group_vars: &'a mut BTreeSet<String>,
    pub(super) local_origin: &'a mut BTreeMap<String, (String, String)>,
    pub(super) peer_vars: &'a mut BTreeMap<String, (String, String)>,
    pub(super) local_pke_pt: &'a mut BTreeMap<String, (Term, Vec<Option<(String, String)>>)>,
    pub(super) new_state_vars: &'a mut Vec<String>,
    pub(super) unpacked_pke_targets: &'a BTreeSet<String>,
    pub(super) premises: &'a mut Vec<MsrFact>,
    pub(super) actions: &'a mut Vec<MsrFact>,
    pub(super) conclusions: &'a mut Vec<MsrFact>,
    pub(super) st: &'a mut LowerProtoState,
}

pub(super) fn extract_pending_pke_info(
    msg_expr: &Expr,
    local_pke_pt: &BTreeMap<String, (Term, Vec<Option<(String, String)>>)>,
    local_env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
    local_origin: &BTreeMap<String, (String, String)>,
) -> (Option<Term>, Vec<Option<(String, String)>>) {
    match msg_expr {
        Expr::Ident(id) => {
            if let Some((pt, origs)) = local_pke_pt.get(id) {
                return (Some(pt.clone()), origs.clone());
            }
            (None, Vec::new())
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node);
            let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
            if tail_lc == "aenc" || tail_lc == "pke_enc" || tail_lc.contains("pke_enc") {
                if let Ok(resolved) = resolve_call_args_aead_flex(&name, args) {
                    if resolved.len() == 2 {
                        let mut _errs = Vec::new();
                        let pt_term = lower_expr_to_term(
                            resolved[1],
                            local_env,
                            group_vars,
                            schemes,
                            &mut _errs,
                        );
                        let origs = extract_pke_pt_origins(resolved[1], local_origin);
                        return (Some(pt_term), origs);
                    }
                }
            }
            (None, Vec::new())
        }
        _ => (None, Vec::new()),
    }
}

pub(super) fn lower_party_stmts(stmts: &[Spanned<Stmt>], ctx: &mut PartyLowerCtx<'_>) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, dist, .. } => {
                let dist_is_group = expr_dist_is_group(&dist.node);
                for ident in pattern_idents(pattern) {
                    let t = Term::var(&ident);
                    ctx.premises.push(MsrFact::fr(t.clone()));
                    ctx.local_env.insert(ident.clone(), t.clone());
                    ctx.local_origin
                        .insert(ident.clone(), (ctx.party.to_string(), ident.clone()));
                    if dist_is_group {
                        ctx.group_vars.insert(ident.clone());
                    }
                    if !ctx.new_state_vars.contains(&ident) {
                        ctx.new_state_vars.push(ident.clone());
                    }
                    if is_structural_secret(&ident, None, true, &ctx.st.secret_info) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            t,
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                }
            }
            Stmt::Assign { pattern, ty, value } => {
                let idents = pattern_idents(pattern);
                if idents.len() == 1 && ctx.unpacked_pke_targets.contains(&idents[0]) {
                    continue;
                }
                let ty_is_secret = ty.as_ref().is_some_and(type_expr_is_secret);
                let ty_is_group = ty.as_ref().is_some_and(type_expr_is_group_elem);
                let is_inline_samp = matches!(value.node, Expr::InlineSample(_));
                // Detect keygen/encaps calls that introduce fresh secrets
                let callee_lc = match &value.node {
                    Expr::Call { callee, .. } => expr_callee_name(&callee.node).to_lowercase(),
                    _ => String::new(),
                };
                if callee_lc.contains("keygen") && idents.len() == 2 {
                    let pk_name = &idents[0];
                    let sk_name = &idents[1];
                    ctx.premises.push(MsrFact::fr(Term::var(sk_name)));
                    ctx.local_env.insert(sk_name.clone(), Term::var(sk_name));
                    ctx.local_env
                        .insert(pk_name.clone(), Term::pk(Term::var(sk_name)));
                    ctx.local_origin
                        .insert(sk_name.clone(), (ctx.party.to_string(), sk_name.clone()));
                    if !ctx.new_state_vars.contains(sk_name) {
                        ctx.new_state_vars.push(sk_name.clone());
                    }
                    if is_structural_secret(sk_name, ty.as_ref(), true, &ctx.st.secret_info) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            Term::var(sk_name),
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                } else if callee_lc.contains("encaps") && idents.len() == 2 {
                    let ct_name = &idents[0];
                    let ss_name = &idents[1];
                    let pk_arg = match &value.node {
                        Expr::Call { callee, args, .. } if !args.is_empty() => {
                            let name = expr_callee_name(&callee.node);
                            let mut errs = Vec::new();
                            let t = match resolve_call_args_aead_flex(&name, args) {
                                Ok(resolved) => {
                                    if resolved.len() != 1 {
                                        errs.push(format!(
                                            "`{name}` expects 1 pk argument in symbolic MSR lowering, got {}",
                                            resolved.len()
                                        ));
                                    }
                                    if let Some(first) = resolved.first() {
                                        lower_expr_to_term(
                                            first,
                                            ctx.local_env,
                                            ctx.group_vars,
                                            &ctx.st.schemes,
                                            &mut errs,
                                        )
                                    } else {
                                        Term::pk(Term::var(ctx.ltk_var))
                                    }
                                }
                                Err(err) => {
                                    errs.push(err);
                                    Term::pk(Term::var(ctx.ltk_var))
                                }
                            };
                            for e in errs {
                                record_lowering_incomplete(ctx.st, e);
                            }
                            t
                        }
                        _ => Term::pk(Term::var(ctx.ltk_var)),
                    };
                    ctx.premises.push(MsrFact::fr(Term::var(ss_name)));
                    ctx.local_env.insert(ss_name.clone(), Term::var(ss_name));
                    ctx.local_env
                        .insert(ct_name.clone(), Term::aenc(Term::var(ss_name), pk_arg));
                    ctx.local_origin
                        .insert(ss_name.clone(), (ctx.party.to_string(), ss_name.clone()));
                    if !ctx.new_state_vars.contains(ss_name) {
                        ctx.new_state_vars.push(ss_name.clone());
                    }
                    if is_structural_secret(ss_name, ty.as_ref(), true, &ctx.st.secret_info) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            Term::var(ss_name),
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                } else if idents.len() == 1 {
                    let v = &idents[0];
                    let mut errs = Vec::new();
                    let t = lower_expr_to_term(
                        &value.node,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        &mut errs,
                    );
                    for e in errs {
                        record_lowering_incomplete(ctx.st, e);
                    }
                    if let (Some(pt), origs) = extract_pending_pke_info(
                        &value.node,
                        ctx.local_pke_pt,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        ctx.local_origin,
                    ) {
                        ctx.local_pke_pt.insert(v.clone(), (pt, origs));
                    }
                    if ty_is_group || is_group_elem_term(&t, ctx.group_vars) {
                        ctx.group_vars.insert(v.clone());
                    }
                    ctx.local_env.insert(v.clone(), t.clone());
                    if is_structural_secret(
                        v,
                        if ty_is_secret { ty.as_ref() } else { None },
                        is_inline_samp,
                        &ctx.st.secret_info,
                    ) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            t,
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                } else {
                    let mut errs = Vec::new();
                    let t = lower_expr_to_term(
                        &value.node,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        &mut errs,
                    );
                    for e in errs {
                        record_lowering_incomplete(ctx.st, e);
                    }
                    let total = idents.len();
                    for (idx, v) in idents.iter().enumerate() {
                        let proj = tuple_project_term(t.clone(), idx, total);
                        if is_group_elem_term(&proj, ctx.group_vars) {
                            ctx.group_vars.insert(v.clone());
                        }
                        ctx.local_env.insert(v.clone(), proj.clone());
                        if is_structural_secret(v, ty.as_ref(), is_inline_samp, &ctx.st.secret_info) {
                            let mal = ctx.st.threat_is_malicious;
                            let pke = ctx.st.uses_party_pke;
                            emit_secret_action(
                                proj,
                                ctx.peer_vars,
                                mal,
                                pke,
                                ctx.st,
                                ctx.actions,
                                ctx.conclusions,
                            );
                        }
                    }
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                ctx.st.has_verify = true;
                let mut errs = Vec::new();
                let cond_term = lower_expr_to_term(
                    &cond.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    &mut errs,
                );
                for e in errs {
                    record_lowering_incomplete(ctx.st, e);
                }
                match eval_const_bool(&cond.node) {
                    Some(true) => {
                        ctx.actions.push(MsrFact::action(
                            "Verified",
                            vec![Term::pub_const(ctx.party), cond_term],
                        ));
                    }
                    Some(false) => {
                        ctx.actions.push(MsrFact::action(
                            "Aborted",
                            vec![Term::pub_const(ctx.party), cond_term],
                        ));
                        return true;
                    }
                    None => {
                        record_lowering_incomplete(
                            ctx.st,
                            "non-trivial runtime `verify`/`assert` guard is not statically decidable in symbolic MSR lowering",
                        );
                    }
                }
            }
            Stmt::Abort(_) => {
                ctx.actions.push(MsrFact::action(
                    "Aborted",
                    vec![Term::pub_const(ctx.party)],
                ));
                return true;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_bool(&cond.node) {
                Some(true) => {
                    if lower_party_stmts(then_branch, ctx) {
                        return true;
                    }
                }
                Some(false) => {
                    if let Some(eb) = else_branch {
                        if lower_party_stmts(eb, ctx) {
                            return true;
                        }
                    }
                }
                None => {
                    record_lowering_incomplete(
                        ctx.st,
                        "non-trivial runtime `if` condition cannot be statically decided in symbolic MSR lowering",
                    );
                }
            },
            Stmt::Match { .. } | Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. } => {
                record_lowering_incomplete(
                    ctx.st,
                    "unsupported control-flow statement (`match`/`for`/`while`/`loop`) in symbolic MSR party block",
                );
            }
            Stmt::Leak(args) => {
                for a in args {
                    let mut errs = Vec::new();
                    let t = lower_expr_to_term(
                        &a.value.node,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        &mut errs,
                    );
                    for e in errs {
                        record_lowering_incomplete(ctx.st, e);
                    }
                    ctx.conclusions.push(MsrFact::out(t));
                }
            }
            Stmt::Send { msg, to } => {
                let mut errs = Vec::new();
                let t = lower_expr_to_term(
                    &msg.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    &mut errs,
                );
                for e in errs {
                    record_lowering_incomplete(ctx.st, e);
                }
                ctx.conclusions.push(MsrFact::out(t.clone()));
                let fnames = extract_msg_field_names(&msg.node);
                let fgroups = extract_msg_field_groups(
                    &msg.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                );
                let (pke_plaintext, pke_elem_origins) = extract_pending_pke_info(
                    &msg.node,
                    ctx.local_pke_pt,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    ctx.local_origin,
                );
                ctx.st
                    .pending_in
                    .entry(to.clone())
                    .or_default()
                    .push(PendingMsg {
                        from: ctx.party.to_string(),
                        field_names: fnames,
                        field_is_group: fgroups,
                        pke_plaintext,
                        pke_elem_origins,
                        expected_shape: t,
                    });
            }
            Stmt::Output(expr) => {
                let mut errs = Vec::new();
                let t = lower_expr_to_term(
                    &expr.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    &mut errs,
                );
                for e in errs {
                    record_lowering_incomplete(ctx.st, e);
                }
                ctx.actions.push(MsrFact::action(
                    "Output",
                    vec![Term::pub_const(ctx.party), t],
                ));
            }
            _ => {}
        }
    }
    false
}
