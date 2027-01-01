use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::call_schema::{
    classify_verify_owner_with_schemes, resolve_call_args_aead_flex, VerifyKind,
};
use proofoven_ir::schemes::SchemeKind;
use proofoven_syntax::{Expr, ProtoStmt, Spanned, Stmt, TypeExpr};

use super::lower_expr::{expr_callee_name, lower_expr_to_term};
use super::lower_helpers::pattern_idents;
use super::lower_proto::{match_key_owner, StructuralSecretInfo};
use super::term::Term;

pub(super) fn type_expr_is_secret(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            let hit = path.iter().any(|seg| {
                let lc = seg.to_lowercase();
                matches!(
                    lc.as_str(),
                    "secret"
                        | "secretkey"
                        | "privatekey"
                        | "signingkey"
                        | "symkey"
                        | "kemsecretkey"
                        | "key"
                )
            });
            let is_public = path.iter().any(|seg| {
                let lc = seg.to_lowercase();
                matches!(lc.as_str(), "publickey" | "verifyingkey" | "pubkey")
            });
            (hit && !is_public)
                || args.iter().any(|a| match a {
                    proofoven_syntax::TypeArg::Type(inner) => type_expr_is_secret(inner),
                    proofoven_syntax::TypeArg::Expr(_)
                    | proofoven_syntax::TypeArg::Named { .. }
                    | proofoven_syntax::TypeArg::Star => false,
                })
        }
        TypeExpr::Share { .. } => true,
        TypeExpr::Array { elem, .. } => type_expr_is_secret(elem),
        TypeExpr::Tuple(elems) => elems.iter().any(type_expr_is_secret),
        _ => false,
    }
}

pub(super) fn type_expr_is_group_elem(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => {
            if let Some(last) = path.last() {
                let last_lc = last.to_lowercase();
                if matches!(last_lc.as_str(), "groupelem" | "ecpoint" | "curvepoint" | "point") {
                    return true;
                }
                if last == "Elem" && path.len() >= 2 {
                    let g = &path[path.len() - 2];
                    return g == "G" || g == "G1" || g == "G2" || g == "GT" || g.ends_with("Group");
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn expr_dist_is_group(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(id) => matches!(id.as_str(), "G" | "G1" | "G2" | "GT"),
        Expr::Field { base, field } => {
            field == "Elem"
                && matches!(&base.node, Expr::Ident(id) if matches!(id.as_str(), "G" | "G1" | "G2" | "GT"))
        }
        _ => false,
    }
}

pub(super) fn is_group_elem_term(term: &Term, group_vars: &BTreeSet<String>) -> bool {
    match term {
        Term::Pub(s) => s == "G" || s == "g",
        Term::DhExp(_, _) => true,
        Term::App(name, _) if name == "pair_e" => true,
        Term::Var(v) => group_vars.contains(v),
        _ => false,
    }
}

pub(super) fn extract_msg_field_groups(
    expr: &Expr,
    env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
) -> Vec<bool> {
    let mut _errs = Vec::new();
    match expr {
        Expr::Ident(id) => {
            let is_g = group_vars.contains(id)
                || env
                    .get(id)
                    .is_some_and(|t| is_group_elem_term(t, group_vars));
            vec![is_g]
        }
        Expr::Tuple(elems) => elems
            .iter()
            .map(|e| {
                let t = lower_expr_to_term(&e.node, env, group_vars, schemes, &mut _errs);
                is_group_elem_term(&t, group_vars)
                    || matches!(&e.node, Expr::Ident(id) if group_vars.contains(id))
            })
            .collect(),
        _ => Vec::new(),
    }
}

pub(super) fn collect_structural_secret_info_proto(
    stmts: &[Spanned<ProtoStmt>],
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_structural_secret_info_proto(body, parties, info)
            }
            ProtoStmt::PartyBlock { body, .. } => {
                collect_structural_secret_info_stmts(body, parties, info)
            }
            ProtoStmt::SendArrow { msg, .. } => {
                collect_expr_key_and_declass(&msg.node, parties, info)
            }
            ProtoStmt::OnHandler { body, .. } => {
                collect_structural_secret_info_stmts(body, parties, info)
            }
            ProtoStmt::Stmt(s) => collect_structural_secret_info_stmt(s, parties, info),
            ProtoStmt::State(binds) => {
                for (_, e) in binds {
                    collect_expr_key_and_declass(&e.node, parties, info);
                }
            }
        }
    }
}

fn collect_structural_secret_info_stmts(
    stmts: &[Spanned<Stmt>],
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    for s in stmts {
        collect_structural_secret_info_stmt(&s.node, parties, info);
    }
}

fn collect_structural_secret_info_stmt(
    stmt: &Stmt,
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let idents = pattern_idents(pattern);
            if ty.as_ref().is_some_and(type_expr_is_secret) {
                info.explicit_secret_vars.extend(idents.iter().cloned());
            }
            if let Expr::Call { callee, .. } = &value.node {
                let lc = expr_callee_name(&callee.node).to_lowercase();
                if (lc.contains("keygen") || lc.contains("encaps")) && idents.len() == 2 {
                    info.explicit_secret_vars.insert(idents[1].clone());
                }
            }
            collect_expr_key_and_declass(&value.node, parties, info);
        }
        Stmt::Send { msg, .. } | Stmt::Output(msg) => {
            collect_expr_key_and_declass(&msg.node, parties, info);
        }
        Stmt::Leak(args) => {
            for a in args {
                collect_all_expr_idents(&a.value.node, &mut info.leaked_vars);
                collect_expr_key_and_declass(&a.value.node, parties, info);
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
            collect_structural_secret_info_stmts(then_branch, parties, info);
            if let Some(eb) = else_branch {
                collect_structural_secret_info_stmts(eb, parties, info);
            }
        }
        Stmt::For { iter, body, .. } => {
            collect_expr_key_and_declass(&iter.node, parties, info);
            collect_structural_secret_info_stmts(body, parties, info);
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
            collect_structural_secret_info_stmts(body, parties, info);
        }
        Stmt::Loop { body } => collect_structural_secret_info_stmts(body, parties, info),
        Stmt::Match { scrutinee, arms } => {
            collect_expr_key_and_declass(&scrutinee.node, parties, info);
            for (_, body) in arms {
                collect_structural_secret_info_stmts(body, parties, info);
            }
        }
        Stmt::Expr(e) | Stmt::Return(Some(e)) | Stmt::Yield(e) => {
            collect_expr_key_and_declass(&e.node, parties, info);
        }
        Stmt::Deliver { msg, .. } => collect_expr_key_and_declass(&msg.node, parties, info),
        _ => {}
    }
}

fn collect_all_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_all_expr_idents(&x.node, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_all_expr_idents(&lhs.node, out);
            collect_all_expr_idents(&rhs.node, out);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) => {
            collect_all_expr_idents(&expr.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_all_expr_idents(&callee.node, out);
            for a in args {
                collect_all_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_all_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_all_expr_idents(&base.node, out);
            collect_all_expr_idents(&index.node, out);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_all_expr_idents(&cond.node, out);
            collect_all_expr_idents(&then_expr.node, out);
            collect_all_expr_idents(&else_expr.node, out);
        }
        _ => {}
    }
}

fn collect_expr_key_and_declass(
    expr: &Expr,
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    match expr {
        Expr::Ident(id) => {
            if let Some(owner) = match_key_owner(id, "pk_", parties) {
                info.pke_parties.insert(owner);
            } else if let Some(owner) = match_key_owner(id, "sk_", parties) {
                info.pke_parties.insert(owner);
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node);
            let lc = name.to_lowercase();
            let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
            match resolve_call_args_aead_flex(&name, args) {
                Ok(resolved) => {
                    if tail_lc == "declassify" {
                        for a in resolved {
                            collect_all_expr_idents(a, &mut info.declassified_vars);
                        }
                    } else {
                        let is_senc_sdec = tail_lc == "senc" || tail_lc == "sdec";
                        let is_aead_enc_dec = matches!(
                            tail_lc.as_str(),
                            "encrypt"
                                | "decrypt"
                                | "aead_enc"
                                | "aead_dec"
                                | "aead_encrypt"
                                | "aead_decrypt"
                                | "aes_gcm_enc"
                                | "aes_gcm_dec"
                        ) && !lc.contains("otp")
                            && !lc.contains("xor");
                        let key_idx = if is_senc_sdec && resolved.len() == 2 {
                            Some(1)
                        } else if (is_senc_sdec || is_aead_enc_dec) && resolved.len() >= 2 {
                            Some(0)
                        } else if matches!(
                            tail_lc.as_str(),
                            "sign" | "ds_sign" | "pke_dec" | "adec"
                        ) && resolved.len() >= 2
                        {
                            Some(0)
                        } else if tail_lc.contains("pke_dec") && resolved.len() >= 2 {
                            Some(0)
                        } else if tail_lc.contains("decaps") && resolved.len() >= 2 {
                            Some(0)
                        } else if matches!(
                            tail_lc.as_str(),
                            "hmac"
                                | "hmac_sha256"
                                | "kdf"
                                | "hkdf"
                                | "mac"
                                | "cmac"
                                | "gmac"
                                | "prf"
                        ) && resolved.len() >= 2
                        {
                            Some(0)
                        } else if tail_lc == "verify"
                            && classify_verify_owner_with_schemes(&name, &info.schemes)
                                == VerifyKind::Mac
                            && resolved.len() == 3
                        {
                            Some(0)
                        } else {
                            None
                        };
                        let nonce_idx = if (is_senc_sdec || is_aead_enc_dec)
                            && (resolved.len() == 3 || resolved.len() == 4)
                        {
                            Some(1)
                        } else {
                            None
                        };
                        if let Some(ki) = key_idx {
                            if let Some(Expr::Ident(id)) = resolved.get(ki).copied() {
                                info.key_slot_vars.insert(id.clone());
                            }
                        }
                        if let Some(ni) = nonce_idx {
                            if let Some(Expr::Ident(id)) = resolved.get(ni).copied() {
                                info.nonce_slot_vars.insert(id.clone());
                            }
                        }
                    }
                }
                Err(err) => {
                    info.lowering_errors.push(err);
                }
            }
            for a in args {
                collect_expr_key_and_declass(&a.value.node, parties, info);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_key_and_declass(&lhs.node, parties, info);
            collect_expr_key_and_declass(&rhs.node, parties, info);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            collect_expr_key_and_declass(&expr.node, parties, info);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_key_and_declass(&x.node, parties, info);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
            collect_expr_key_and_declass(&then_expr.node, parties, info);
            collect_expr_key_and_declass(&else_expr.node, parties, info);
        }
        Expr::Field { base, .. } => collect_expr_key_and_declass(&base.node, parties, info),
        Expr::Index { base, index } => {
            collect_expr_key_and_declass(&base.node, parties, info);
            collect_expr_key_and_declass(&index.node, parties, info);
        }
        _ => {}
    }
}

pub(super) fn is_structural_secret(
    name: &str,
    ty: Option<&TypeExpr>,
    is_sampled: bool,
    info: &StructuralSecretInfo,
) -> bool {
    let is_legacy = is_secret_var_name(name);
    let is_typed_secret = ty.is_some_and(type_expr_is_secret);
    let is_explicit = info.explicit_secret_vars.contains(name);
    let is_key_slot = info.key_slot_vars.contains(name);
    let is_leaked = info.leaked_vars.contains(name);
    let is_declassified = info.declassified_vars.contains(name);
    let is_secret_class = is_legacy || is_typed_secret || is_explicit || is_key_slot || is_leaked;
    let is_public_nonce = info.nonce_slot_vars.contains(name) && !is_secret_class;
    is_secret_class || (is_sampled && !is_public_nonce && !is_declassified)
}

fn is_secret_var_name(name: &str) -> bool {
    let lc = name.to_lowercase();
    lc == "sk"
        || lc.starts_with("sk_")
        || lc.starts_with("k_")
        || lc == "priv"
        || lc.starts_with("priv_")
        || lc.starts_with("private")
        || lc == "seckey"
        || lc.starts_with("seckey_")
        || lc == "skey"
        || lc.starts_with("skey_")
        || lc.contains("signing_key")
        || lc.contains("secret")
        || lc.contains("k_sess")
        || lc.contains("session_key")
        || lc.contains("shared_key")
        || lc.contains("shared_secret")
        || lc == "k_ab"
        || lc == "epoch_key"
        || lc == "msg_key"
        || lc == "mk"
}
