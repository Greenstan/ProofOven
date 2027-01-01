use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::call_schema::{
    classify_verify_owner_with_schemes, resolve_call_args_aead_flex, VerifyKind,
};
use proofoven_ir::schemes::SchemeKind;
use proofoven_syntax::{BinOp, CallArg, Expr};

use super::lower_helpers::hex_encode_bytes;
use super::lower_secrets::is_group_elem_term;
use super::term::Term;

pub(super) fn expr_callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_callee_name(&base.node)),
        _ => "call".to_string(),
    }
}

fn resolve_and_lower_call_args(
    name: &str,
    args: &[CallArg],
    env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
    lowering_errors: &mut Vec<String>,
) -> Option<Vec<Term>> {
    match resolve_call_args_aead_flex(name, args) {
        Ok(resolved) => Some(
            resolved
                .into_iter()
                .map(|e| lower_expr_to_term(e, env, group_vars, schemes, lowering_errors))
                .collect(),
        ),
        Err(err) => {
            lowering_errors.push(err);
            None
        }
    }
}

pub(super) fn lower_expr_to_term(
    expr: &Expr,
    env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
    lowering_errors: &mut Vec<String>,
) -> Term {
    match expr {
        Expr::Ident(id) => env
            .get(id)
            .cloned()
            .unwrap_or_else(|| Term::pub_const(id.clone())),
        Expr::Int(n) => Term::pub_const(n.to_string()),
        Expr::BigInt(s) => Term::pub_const(s.clone()),
        Expr::Float(f) => Term::pub_const(f.to_string()),
        Expr::Bool(b) => Term::pub_const(b.to_string()),
        Expr::Str(s) => Term::pub_const(s.clone()),
        Expr::Bits { raw, .. } => Term::pub_const(raw.clone()),
        Expr::HexBytes(bs) => Term::pub_const(format!("hex_{}", hex_encode_bytes(bs))),
        Expr::Tuple(elems) => Term::tuple(
            elems
                .iter()
                .map(|e| lower_expr_to_term(&e.node, env, group_vars, schemes, lowering_errors))
                .collect(),
        ),
        Expr::Binary { op, lhs, rhs } => {
            let l = lower_expr_to_term(&lhs.node, env, group_vars, schemes, lowering_errors);
            let r = lower_expr_to_term(&rhs.node, env, group_vars, schemes, lowering_errors);
            match op {
                BinOp::Xor => Term::xor(l, r).normalize(),
                BinOp::Pow => Term::dh_exp(l, r).normalize(),
                BinOp::Mul => {
                    // Structural group-element check (no variable-name letter heuristics)
                    if is_group_elem_term(&r, group_vars) {
                        Term::dh_exp(r, l).normalize()
                    } else if is_group_elem_term(&l, group_vars) {
                        Term::dh_exp(l, r).normalize()
                    } else {
                        Term::app("mul", vec![l, r])
                    }
                }
                BinOp::Concat => Term::pair(l, r),
                BinOp::Eq => Term::app("eq", vec![l, r]),
                _ => Term::app(format!("{op:?}").to_lowercase(), vec![l, r]),
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node);
            let lc = name.to_lowercase();
            let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
            let Some(lowered) = resolve_and_lower_call_args(
                &name,
                args,
                env,
                group_vars,
                schemes,
                lowering_errors,
            ) else {
                let raw: Vec<Term> = args
                    .iter()
                    .map(|a| {
                        lower_expr_to_term(&a.value.node, env, group_vars, schemes, lowering_errors)
                    })
                    .collect();
                return Term::app(name, raw);
            };
            if matches!(
                tail_lc.as_str(),
                "verifysig" | "verify_sig" | "ds_verify" | "verify"
            ) {
                match classify_verify_owner_with_schemes(&name, schemes) {
                    VerifyKind::Signature => {
                        if lowered.len() == 3 {
                            // Surface convention: VerifySig(pk, msg, sig) -> Term::verify_sig(sig, msg, pk)
                            Term::verify_sig(
                                lowered[2].clone(),
                                lowered[1].clone(),
                                lowered[0].clone(),
                            )
                            .normalize()
                        } else {
                            lowering_errors.push(format!(
                                "signature verify `{name}` expects 3 arguments, got {}",
                                lowered.len()
                            ));
                            Term::app(name, lowered)
                        }
                    }
                    VerifyKind::Mac => {
                        if lowered.len() == 3 {
                            // Surface convention: MAC.verify(key, msg, tag)
                            Term::app(
                                "mac_verify",
                                vec![
                                    Term::kdf(vec![lowered[0].clone(), lowered[1].clone()]),
                                    lowered[2].clone(),
                                ],
                            )
                        } else {
                            lowering_errors.push(format!(
                                "MAC verify `{name}` expects 3 arguments, got {}",
                                lowered.len()
                            ));
                            Term::app(name, lowered)
                        }
                    }
                    VerifyKind::Unknown => {
                        lowering_errors.push(format!(
                            "ambiguous or unknown verify callable `{name}` cannot be lowered to signature or MAC verification"
                        ));
                        Term::app(name, lowered)
                    }
                }
            } else if matches!(
                tail_lc.as_str(),
                "hmac" | "hmac_sha256" | "kdf" | "hkdf" | "mac" | "cmac" | "gmac" | "prf"
            ) || lc.contains("kdf")
                || lc.contains("hmac")
            {
                Term::kdf(lowered)
            } else if tail_lc == "h"
                || lc.contains("sha256")
                || lc.contains("hash")
                || lc.contains("blake3")
            {
                Term::hash(Term::tuple(lowered))
            } else if tail_lc == "senc" {
                match lowered.as_slice() {
                    [pt, k] => Term::senc(pt.clone(), k.clone()),
                    [k, nonce, pt] => {
                        Term::senc(pt.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                    }
                    [k, nonce, aad, pt] => Term::senc(
                        pt.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    ),
                    _ => Term::app(name, lowered),
                }
            } else if matches!(
                tail_lc.as_str(),
                "encrypt" | "aead_enc" | "aead_encrypt" | "aes_gcm_enc"
            ) {
                match lowered.as_slice() {
                    [k, pt] => Term::senc(pt.clone(), k.clone()),
                    [k, nonce, pt] => {
                        Term::senc(pt.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                    }
                    [k, nonce, aad, pt] => Term::senc(
                        pt.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    ),
                    _ => Term::app(name, lowered),
                }
            } else if tail_lc == "sdec" {
                match lowered.as_slice() {
                    [ct, k] => Term::sdec(ct.clone(), k.clone()).normalize(),
                    [k, nonce, ct] => {
                        Term::sdec(ct.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                            .normalize()
                    }
                    [k, nonce, aad, ct, ..] => Term::sdec(
                        ct.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    )
                    .normalize(),
                    _ => Term::app(name, lowered),
                }
            } else if matches!(
                tail_lc.as_str(),
                "decrypt" | "aead_dec" | "aead_decrypt" | "aes_gcm_dec"
            ) {
                match lowered.as_slice() {
                    [k, ct] => Term::sdec(ct.clone(), k.clone()).normalize(),
                    [k, nonce, ct] => {
                        Term::sdec(ct.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                            .normalize()
                    }
                    [k, nonce, aad, ct, ..] => Term::sdec(
                        ct.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    )
                    .normalize(),
                    _ => Term::app(name, lowered),
                }
            } else if tail_lc == "aenc" || tail_lc == "pke_enc" || lc.contains("pke_enc") {
                if lowered.len() == 2 {
                    // Surface convention: PKE_Enc/aenc(pk, msg) -> Term::aenc(msg, pk)
                    Term::aenc(lowered[1].clone(), lowered[0].clone())
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "adec"
                || tail_lc == "pke_dec"
                || lc.contains("pke_dec")
                || lc.contains("decaps")
            {
                if lowered.len() == 2 {
                    // Surface convention: PKE_Dec/adec/decaps(sk, ct) -> Term::adec(ct, sk)
                    Term::adec(lowered[1].clone(), lowered[0].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "sign" || tail_lc == "ds_sign" {
                if lowered.len() == 2 {
                    // Surface convention: Sign(sk, msg) -> Term::sign(msg, sk)
                    Term::sign(lowered[1].clone(), lowered[0].clone())
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "open_sig" {
                if lowered.len() == 2 {
                    Term::open_sig(lowered[0].clone(), lowered[1].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "pk" || tail_lc == "pubkey" {
                if let Some(a) = lowered.into_iter().next() {
                    Term::pk(a)
                } else {
                    Term::app(name, Vec::new())
                }
            } else if tail_lc == "exp" || tail_lc == "dh" || tail_lc == "dh_exp" || tail_lc == "modpow" {
                if lowered.len() >= 2 {
                    Term::dh_exp(lowered[0].clone(), lowered[1].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "pair_e" || tail_lc == "pairing" {
                if lowered.len() >= 2 {
                    Term::pair_e(lowered[0].clone(), lowered[1].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "declassify" && lowered.len() == 1 {
                lowered[0].clone()
            } else {
                Term::app(name, lowered)
            }
        }
        Expr::Field { base, field } => Term::app(
            format!("field_{field}"),
            vec![lower_expr_to_term(
                &base.node,
                env,
                group_vars,
                schemes,
                lowering_errors,
            )],
        ),
        _ => {
            lowering_errors.push(format!(
                "unsupported expression in symbolic MSR lowering: {expr:?}"
            ));
            Term::pub_const("expr")
        }
    }
}
