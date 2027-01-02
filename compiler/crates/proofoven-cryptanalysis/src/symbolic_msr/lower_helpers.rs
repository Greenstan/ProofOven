use std::collections::BTreeMap;

use proofoven_ir::call_schema::resolve_call_args_aead_flex;
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt, UnaryOp};

use super::lower_expr::expr_callee_name;
use super::lower_proto::{match_key_owner, LowerProtoState};
use super::msr_types::MsrFact;
use super::term::Term;

pub(super) fn stmts_sample_fresh(stmts: &[Spanned<Stmt>]) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Sample { .. } => return true,
            Stmt::Assign { value, .. } => {
                if expr_has_inline_sample(&value.node) {
                    return true;
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_sample_fresh(then_branch)
                    || else_branch.as_deref().is_some_and(stmts_sample_fresh)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_has_inline_sample(expr: &Expr) -> bool {
    match expr {
        Expr::InlineSample(_) => true,
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node).to_lowercase();
            if name.contains("keygen") || name.contains("encaps") || name.contains("random") {
                return true;
            }
            args.iter().any(|a| expr_has_inline_sample(&a.value.node))
        }
        _ => false,
    }
}

#[derive(Debug, Clone)]
enum ConstVal {
    Bool(bool),
    Int(i128),
    Bytes(Vec<u8>),
    Str(String),
}

fn eval_const_val(expr: &Expr) -> Option<ConstVal> {
    match expr {
        Expr::Bool(b) => Some(ConstVal::Bool(*b)),
        Expr::Int(n) => Some(ConstVal::Int(*n)),
        Expr::BigInt(s) => s.replace('_', "").parse::<i128>().ok().map(ConstVal::Int),
        Expr::HexBytes(bs) => Some(ConstVal::Bytes(bs.clone())),
        Expr::Str(s) => Some(ConstVal::Str(s.clone())),
        Expr::Unary { op, expr } => match (op, eval_const_val(&expr.node)?) {
            (UnaryOp::Not, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
            (UnaryOp::Neg, ConstVal::Int(n)) => n.checked_neg().map(ConstVal::Int),
            _ => None,
        },
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::And) {
                if let Some(false) = eval_const_bool(&lhs.node) {
                    return Some(ConstVal::Bool(false));
                }
            } else if matches!(op, BinOp::Or) {
                if let Some(true) = eval_const_bool(&lhs.node) {
                    return Some(ConstVal::Bool(true));
                }
            } else if matches!(op, BinOp::Implies) {
                if let Some(false) = eval_const_bool(&lhs.node) {
                    return Some(ConstVal::Bool(true));
                }
            }
            let l = eval_const_val(&lhs.node)?;
            let r = eval_const_val(&rhs.node)?;
            match (op, l, r) {
                (BinOp::Eq, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Eq, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Eq, ConstVal::Bytes(a), ConstVal::Bytes(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Bytes(a), ConstVal::Bytes(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Eq, ConstVal::Str(a), ConstVal::Str(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Str(a), ConstVal::Str(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Lt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a < b)),
                (BinOp::Le, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a <= b)),
                (BinOp::Gt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a > b)),
                (BinOp::Ge, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a >= b)),
                (BinOp::Add, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_add(b).map(ConstVal::Int),
                (BinOp::Sub, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_sub(b).map(ConstVal::Int),
                (BinOp::Mul, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_mul(b).map(ConstVal::Int),
                (BinOp::And, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a && b)),
                (BinOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a || b)),
                (BinOp::Implies, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(!a || b)),
                (BinOp::Iff, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a == b)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn eval_const_bool(expr: &Expr) -> Option<bool> {
    match eval_const_val(expr) {
        Some(ConstVal::Bool(b)) => Some(b),
        _ => None,
    }
}

pub(super) fn flatten_pair_term(term: &Term, out: &mut Vec<Term>) {
    match term {
        Term::Pair(a, b) => {
            out.push((**a).clone());
            flatten_pair_term(b, out);
        }
        other => out.push(other.clone()),
    }
}

pub(super) fn collect_pke_dec_targets(
    stmts: &[Spanned<Stmt>],
    party: &str,
    parties: &[String],
    out: &mut BTreeMap<String, String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                let idents = pattern_idents(pattern);
                if idents.len() == 1 {
                    if let Expr::Call { callee, args, .. } = &value.node {
                        let name = expr_callee_name(&callee.node);
                        let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
                        if tail_lc == "pke_dec" || tail_lc.contains("pke_dec") || tail_lc == "adec" {
                            if let Ok(resolved) = resolve_call_args_aead_flex(&name, args) {
                                if resolved.len() == 2 {
                                    let sk_ok = match resolved[0] {
                                        Expr::Ident(id) if id == "sk" => true,
                                        Expr::Ident(id) => {
                                            match_key_owner(id, "sk_", parties).as_deref()
                                                == Some(party)
                                        }
                                        _ => false,
                                    };
                                    if sk_ok {
                                        if let Expr::Ident(ct_var) = resolved[1] {
                                            out.entry(ct_var.clone())
                                                .or_insert_with(|| idents[0].clone());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_bool(&cond.node) {
                Some(true) => collect_pke_dec_targets(then_branch, party, parties, out),
                Some(false) => {
                    if let Some(eb) = else_branch {
                        collect_pke_dec_targets(eb, party, parties, out);
                    }
                }
                None => {}
            },
            _ => {}
        }
    }
}

pub(super) fn collect_party_key_refs(
    stmts: &[Spanned<Stmt>],
    outgoing: &[(String, Spanned<Expr>)],
    parties: &[String],
    pk_refs: &mut BTreeMap<String, String>,
    sk_refs: &mut BTreeMap<String, String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => collect_expr_key_refs(&value.node, parties, pk_refs, sk_refs),
            Stmt::Send { msg, .. } | Stmt::Output(msg) => {
                collect_expr_key_refs(&msg.node, parties, pk_refs, sk_refs)
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_expr_key_refs(&cond.node, parties, pk_refs, sk_refs)
            }
            Stmt::Leak(args) => {
                for a in args {
                    collect_expr_key_refs(&a.value.node, parties, pk_refs, sk_refs);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_expr_key_refs(&cond.node, parties, pk_refs, sk_refs);
                collect_party_key_refs(then_branch, &[], parties, pk_refs, sk_refs);
                if let Some(eb) = else_branch {
                    collect_party_key_refs(eb, &[], parties, pk_refs, sk_refs);
                }
            }
            _ => {}
        }
    }
    for (_, msg) in outgoing {
        collect_expr_key_refs(&msg.node, parties, pk_refs, sk_refs);
    }
}

fn collect_expr_key_refs(
    expr: &Expr,
    parties: &[String],
    pk_refs: &mut BTreeMap<String, String>,
    sk_refs: &mut BTreeMap<String, String>,
) {
    match expr {
        Expr::Ident(id) => {
            if let Some(owner) = match_key_owner(id, "pk_", parties) {
                pk_refs.insert(id.clone(), owner);
            } else if let Some(owner) = match_key_owner(id, "sk_", parties) {
                sk_refs.insert(id.clone(), owner);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_key_refs(&x.node, parties, pk_refs, sk_refs);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_key_refs(&lhs.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&rhs.node, parties, pk_refs, sk_refs);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) => {
            collect_expr_key_refs(&expr.node, parties, pk_refs, sk_refs);
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_key_refs(&callee.node, parties, pk_refs, sk_refs);
            for a in args {
                collect_expr_key_refs(&a.value.node, parties, pk_refs, sk_refs);
            }
        }
        Expr::Field { base, .. } => collect_expr_key_refs(&base.node, parties, pk_refs, sk_refs),
        Expr::Index { base, index } => {
            collect_expr_key_refs(&base.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&index.node, parties, pk_refs, sk_refs);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_key_refs(&cond.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&then_expr.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&else_expr.node, parties, pk_refs, sk_refs);
        }
        _ => {}
    }
}

pub(super) fn ensure_peer_binding(
    party: &str,
    nominal_peer: &str,
    peer_vars: &mut BTreeMap<String, (String, String)>,
    premises: &mut Vec<MsrFact>,
    new_state_vars: &mut Vec<String>,
) -> (String, String) {
    if let Some(existing) = peer_vars.get(nominal_peer) {
        return existing.clone();
    }
    let peer_var = format!("peer_{party}_{nominal_peer}");
    let pk_peer_var = format!("pk_peer_{party}_{nominal_peer}");
    premises.push(MsrFact::persist(
        "Pk",
        vec![Term::var(&peer_var), Term::var(&pk_peer_var)],
    ));
    if !new_state_vars.contains(&peer_var) {
        new_state_vars.push(peer_var.clone());
    }
    if !new_state_vars.contains(&pk_peer_var) {
        new_state_vars.push(pk_peer_var.clone());
    }
    let entry = (peer_var, pk_peer_var);
    peer_vars.insert(nominal_peer.to_string(), entry.clone());
    entry
}

pub(super) fn emit_secret_action(
    t: Term,
    party_peer_vars: &BTreeMap<String, (String, String)>,
    threat_is_malicious: bool,
    uses_party_pke: bool,
    st: &mut LowerProtoState,
    actions: &mut Vec<MsrFact>,
    conclusions: &mut Vec<MsrFact>,
) {
    st.secrets_emitted.push(t.clone());
    if threat_is_malicious && uses_party_pke && party_peer_vars.len() == 1 {
        let (peer_var, _) = party_peer_vars.values().next().unwrap();
        conclusions.push(MsrFact::linear(
            "ClaimSecret",
            vec![Term::var(peer_var), t],
        ));
        st.uses_claim_secret = true;
    } else {
        actions.push(MsrFact::action("Secret", vec![t]));
    }
}

pub(super) fn extract_pke_pt_origins(
    expr: &Expr,
    local_origin: &BTreeMap<String, (String, String)>,
) -> Vec<Option<(String, String)>> {
    match expr {
        Expr::Tuple(elems) => elems
            .iter()
            .map(|e| match &e.node {
                Expr::Ident(id) => local_origin.get(id).cloned(),
                _ => None,
            })
            .collect(),
        Expr::Ident(id) => vec![local_origin.get(id).cloned()],
        _ => vec![None],
    }
}

pub(super) fn fact_mentions_var(fact: &MsrFact, var_name: &str) -> bool {
    match fact {
        MsrFact::Fr(t) | MsrFact::Out(t) | MsrFact::In(t) | MsrFact::K(t) => {
            t.contains_var(var_name)
        }
        MsrFact::Linear(_, args) | MsrFact::Persist(_, args) | MsrFact::Action(_, args) => {
            args.iter().any(|a| a.contains_var(var_name))
        }
    }
}

pub(super) fn pattern_idents(pat: &Pattern) -> Vec<String> {
    match pat {
        Pattern::Ident(s) => vec![s.clone()],
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            ps.iter().flat_map(pattern_idents).collect()
        }
        Pattern::Wildcard
        | Pattern::Index { .. }
        | Pattern::Field { .. }
        | Pattern::Place { .. }
        | Pattern::Literal(_) => {
            Vec::new()
        }
    }
}

pub(super) fn extract_msg_field_names(expr: &Expr) -> Vec<String> {
    match expr {
        Expr::Ident(id) => vec![id.clone()],
        Expr::Tuple(elems) => elems
            .iter()
            .enumerate()
            .map(|(i, e)| match &e.node {
                Expr::Ident(id) => id.clone(),
                _ => format!("f{i}"),
            })
            .collect(),
        _ => Vec::new(),
    }
}

pub(super) fn tuple_project_term(base: Term, idx: usize, total: usize) -> Term {
    let mut cur = base;
    for _ in 0..idx {
        cur = Term::snd(cur).normalize();
    }
    if idx + 1 < total {
        cur = Term::fst(cur).normalize();
    }
    cur
}

pub(super) fn hex_encode_bytes(bs: &[u8]) -> String {
    let mut out = String::with_capacity(bs.len() * 2);
    for b in bs {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}
