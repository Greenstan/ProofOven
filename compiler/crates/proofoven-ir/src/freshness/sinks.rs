use crate::primitives::{lookup_primitive_or_alias, PrimitiveInfo};
use proofoven_syntax::{BinOp, CallArg, Expr, Span, Spanned};

pub(super) fn expr_is_multiplicative(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Binary {
            op: BinOp::Mul | BinOp::Div | BinOp::ClMul | BinOp::Pow,
            ..
        }
    )
}

fn callee_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut p = callee_dotted_path(&base.node)?;
            p.push(field.clone());
            Some(p)
        }
        _ => None,
    }
}

fn callee_leaf_name(callee: &Expr) -> Option<String> {
    callee_dotted_path(callee)?.last().cloned()
}

pub(super) fn is_xor_bytes_call(callee: &Expr) -> bool {
    callee_leaf_name(callee).as_deref() == Some("xor_bytes")
}

pub(super) fn resolve_primitive_callee(
    callee: &Expr,
) -> Option<(&'static PrimitiveInfo, String, Vec<String>)> {
    let path = callee_dotted_path(callee)?;
    if path.len() < 2 {
        // Bare function primitive (e.g. HMAC_SHA256) has no nonce/StreamOtp method slot.
        let info = lookup_primitive_or_alias(&path[0])?;
        return Some((info, String::new(), path));
    }
    let method = path.last().cloned().unwrap_or_default();
    let owner = path[..path.len() - 1].join(".");
    let info = lookup_primitive_or_alias(&owner)?;
    Some((info, method, path))
}

pub(super) fn select_nonce_arg_expr<'a>(
    callee: &Expr,
    args: &'a [CallArg],
) -> Option<(&'a Spanned<Expr>, String)> {
    let (receiver_opt, leaf) = match callee {
        Expr::Field { base, field } => {
            let recv = match &base.node {
                Expr::Ident(id) => Some(id.as_str()),
                Expr::Field { field: f, .. } => Some(f.as_str()),
                _ => None,
            };
            (recv, field.as_str())
        }
        Expr::Ident(name) => (None, name.as_str()),
        _ => return None,
    };

    let leaf_lower = leaf.to_ascii_lowercase();
    let recv_lower = receiver_opt.map(|r| r.to_ascii_lowercase());
    let sink_name = match receiver_opt {
        Some(r) => format!("{r}.{leaf}"),
        None => leaf.to_string(),
    };

    let is_enc = matches!(
        leaf_lower.as_str(),
        "encrypt"
            | "enc"
            | "seal"
            | "aead_enc"
            | "aead_encrypt"
            | "aes_gcm_enc"
            | "aes_ctr_enc"
            | "chacha20_encrypt"
            | "chacha20_poly1305_encrypt"
            | "ascon_encrypt"
            | "salsa20_encrypt"
    );
    if is_enc {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "nonce" | "iv" | "n" | "r" | "rand" | "randomness") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        let is_no_explicit_nonce = recv_lower
            .as_deref()
            .is_some_and(|r| r.contains("broadcast") || r == "abe" || r.contains("traitor") || r == "ipfe");
        if is_no_explicit_nonce {
            return None;
        }
        let is_pt_key_iv = recv_lower.as_deref().is_some_and(|r| {
            r.contains("aes_ctr")
                || r.contains("aes_cbc")
                || r.contains("aes_cfb")
                || r.contains("aes_ofb")
        });
        if is_pt_key_iv {
            if args.len() >= 3 {
                return Some((&args[2].value, sink_name));
            }
            return None;
        }
        let is_pke = recv_lower.as_deref().is_some_and(|r| {
            r.contains("elgamal")
                || r.contains("paillier")
                || r.contains("rsa")
                || r.contains("pke")
                || r.contains("kyber")
                || r.contains("mlkem")
                || r.contains("lwe")
        });
        if is_pke {
            if args.len() >= 3 {
                return Some((&args[2].value, sink_name));
            }
            return None;
        }
        if args.len() >= 3 {
            return Some((&args[1].value, sink_name));
        }
        return None;
    }

    let is_sign = matches!(
        leaf_lower.as_str(),
        "sign" | "sign_with_nonce" | "ecdsa_sign" | "schnorr_sign" | "dsa_sign" | "pre_sign"
    );
    if is_sign {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "k" | "nonce" | "r" | "rand" | "randomness") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        if args.len() >= 3 {
            return Some((&args[2].value, sink_name));
        }
        return None;
    }

    if matches!(leaf_lower.as_str(), "commit" | "pedersen_commit") {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "r" | "rand" | "blind" | "opening" | "nonce") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        if args.len() >= 2 {
            return Some((&args[1].value, sink_name));
        }
        return None;
    }
    let _ = span_unused();
    None
}

fn span_unused() -> Span {
    Span::new(0, 0, 0, 0)
}
