use std::collections::BTreeMap;

use num_bigint::BigInt;
use proofoven_ir::call_schema::{
    classify_verify_owner_with_schemes, resolve_call_args_aead_flex, VerifyKind,
};
use proofoven_syntax::{BinOp, Expr, UnaryOp};

use crate::symbolic_msr::Term;

use super::biterm::{eval_mac_verify_term, BiTerm};
use super::lower_api::OvenLowerCtx;
use super::lower_const::{
    canonical_bits_const, eval_const_int_expr, eval_decidable_cond, hex_encode_bytes,
};
use super::lower_proto::{
    flatten_qualified_ident, is_oven_zero_biterm, map_verify_true_tag, oven_callee_name,
    try_inline_user_fn,
};

pub(super) fn lower_oven_expr_to_biterm(expr: &Expr, party: &str, ctx: &mut OvenLowerCtx) -> BiTerm {
    lower_oven_expr_inner(expr, party, None, ctx)
}

pub(super) fn lower_oven_expr_inner(
    expr: &Expr,
    party: &str,
    fn_env: Option<&BTreeMap<String, BiTerm>>,
    ctx: &mut OvenLowerCtx,
) -> BiTerm {
    match expr {
        Expr::Ident(id) => {
            if let Some(env) = fn_env {
                if let Some(bt) = env.get(id) {
                    return bt.clone();
                }
            } else {
                if ctx
                    .party_bound
                    .get(party)
                    .is_some_and(|b| b.contains(id))
                {
                    return BiTerm::var(id);
                }
                if let Some(bt) = ctx.loop_bindings.get(id) {
                    return bt.clone();
                }
            }
            if let Some((qname, cexpr)) = ctx.lookup_scoped_const(id) {
                if ctx.const_stack.contains(&qname) {
                    ctx.lowering_incomplete
                        .push(format!("cyclic const definition `{qname}`"));
                    return BiTerm::pub_const("unsupported_expr");
                }
                ctx.const_stack.push(qname);
                let bt = lower_oven_expr_inner(&cexpr, party, None, ctx);
                ctx.const_stack.pop();
                return bt;
            }
            let tagged = format!("ident:{id}");
            ctx.public_names.insert(tagged.clone());
            BiTerm::pub_const(tagged)
        }
        Expr::Int(n) => {
            let s = format!("int:{n}");
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::BigInt(s) => {
            let cleaned = s.replace('_', "");
            let tagged = match BigInt::parse_bytes(cleaned.as_bytes(), 10) {
                Some(val) => format!("int:{val}"),
                None => format!("int:{cleaned}"),
            };
            ctx.public_names.insert(tagged.clone());
            BiTerm::pub_const(tagged)
        }
        Expr::Float(f) => {
            let norm = if *f == 0.0 { 0.0 } else { *f };
            let s = format!("float:{norm}");
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::Bool(b) => {
            let s = format!("bool:{b}");
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::Str(s) => {
            let tagged = format!("str:{s}");
            ctx.public_names.insert(tagged.clone());
            BiTerm::pub_const(tagged)
        }
        Expr::Bits { raw, width } => {
            let tagged = canonical_bits_const(raw, *width);
            ctx.public_names.insert(tagged.clone());
            BiTerm::pub_const(tagged)
        }
        Expr::HexBytes(bs) => {
            let s = format!("hex:{}", hex_encode_bytes(bs));
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::Tuple(elems) => BiTerm::tuple(
            elems
                .iter()
                .map(|e| lower_oven_expr_inner(&e.node, party, fn_env, ctx))
                .collect(),
        ),
        Expr::List(elems) => BiTerm::app(
            "list",
            elems
                .iter()
                .map(|e| lower_oven_expr_inner(&e.node, party, fn_env, ctx))
                .collect(),
        ),
        Expr::Field { base, field } => {
            if let Some(qname) = flatten_qualified_ident(expr) {
                if let Some((key, cexpr)) = ctx.lookup_scoped_const(&qname) {
                    if ctx.const_stack.contains(&key) {
                        ctx.lowering_incomplete
                            .push(format!("cyclic const definition `{key}`"));
                        return BiTerm::pub_const("unsupported_expr");
                    }
                    ctx.const_stack.push(key);
                    let bt = lower_oven_expr_inner(&cexpr, party, None, ctx);
                    ctx.const_stack.pop();
                    return bt;
                }
            }
            BiTerm::app(
                format!("field_{field}"),
                vec![lower_oven_expr_inner(&base.node, party, fn_env, ctx)],
            )
        }
        Expr::Index { base, index } => BiTerm::app(
            "index",
            vec![
                lower_oven_expr_inner(&base.node, party, fn_env, ctx),
                lower_oven_expr_inner(&index.node, party, fn_env, ctx),
            ],
        ),
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg => {
                if let Some(n) = eval_const_int_expr(expr, party, fn_env, ctx) {
                    let s = format!("int:{n}");
                    ctx.public_names.insert(s.clone());
                    BiTerm::pub_const(s)
                } else {
                    ctx.lowering_incomplete
                        .push(format!("unmodeled unary Neg in `{party}`"));
                    BiTerm::app(
                        "unary_neg",
                        vec![lower_oven_expr_inner(&inner.node, party, fn_env, ctx)],
                    )
                }
            }
            UnaryOp::Not => {
                if let Some(b) = eval_decidable_cond(expr, party, fn_env, ctx) {
                    let s = format!("bool:{b}");
                    ctx.public_names.insert(s.clone());
                    BiTerm::pub_const(s)
                } else {
                    ctx.lowering_incomplete
                        .push(format!("unmodeled unary Not expression in `{party}`"));
                    BiTerm::app(
                        "unary_not",
                        vec![lower_oven_expr_inner(&inner.node, party, fn_env, ctx)],
                    )
                }
            }
            UnaryOp::Inv => BiTerm::app(
                "inv",
                vec![lower_oven_expr_inner(&inner.node, party, fn_env, ctx)],
            )
            .normalize(),
            UnaryOp::BitNot => {
                ctx.lowering_incomplete
                    .push(format!("unmodeled unary BitNot in `{party}`"));
                BiTerm::app(
                    "unary_bitnot",
                    vec![lower_oven_expr_inner(&inner.node, party, fn_env, ctx)],
                )
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            if let Some(b) = eval_decidable_cond(&cond.node, party, fn_env, ctx) {
                return if b {
                    lower_oven_expr_inner(&then_expr.node, party, fn_env, ctx)
                } else {
                    lower_oven_expr_inner(&else_expr.node, party, fn_env, ctx)
                };
            }
            let (l_opt, r_opt, neg) = match &cond.node {
                Expr::Binary {
                    op: BinOp::Eq,
                    lhs,
                    rhs,
                } => (Some(&lhs.node), Some(&rhs.node), false),
                Expr::Binary {
                    op: BinOp::Ne,
                    lhs,
                    rhs,
                } => (Some(&lhs.node), Some(&rhs.node), true),
                Expr::Unary {
                    op: UnaryOp::Not,
                    expr: inner,
                } => match &inner.node {
                    Expr::Binary {
                        op: BinOp::Eq,
                        lhs,
                        rhs,
                    } => (Some(&lhs.node), Some(&rhs.node), true),
                    Expr::Binary {
                        op: BinOp::Ne,
                        lhs,
                        rhs,
                    } => (Some(&lhs.node), Some(&rhs.node), false),
                    _ => (None, None, false),
                },
                _ => (None, None, false),
            };
            if let (Some(le), Some(re)) = (l_opt, r_opt) {
                let l = lower_oven_expr_inner(le, party, fn_env, ctx);
                let r = lower_oven_expr_inner(re, party, fn_env, ctx);
                if l.left.is_ground()
                    && l.right.is_ground()
                    && r.left.is_ground()
                    && r.right.is_ground()
                {
                    let mut cl = l.left.eq_modulo(&r.left);
                    let mut cr = l.right.eq_modulo(&r.right);
                    if neg {
                        cl = !cl;
                        cr = !cr;
                    }
                    let t_bt = lower_oven_expr_inner(&then_expr.node, party, fn_env, ctx);
                    let e_bt = lower_oven_expr_inner(&else_expr.node, party, fn_env, ctx);
                    let res_l = if cl { t_bt.left } else { e_bt.left };
                    let res_r = if cr { t_bt.right } else { e_bt.right };
                    return BiTerm::diff(res_l, res_r);
                }
            }
            ctx.lowering_incomplete
                .push(format!("undecidable IfExpr condition in `{party}`"));
            BiTerm::app(
                "if_expr",
                vec![
                    lower_oven_expr_inner(&cond.node, party, fn_env, ctx),
                    lower_oven_expr_inner(&then_expr.node, party, fn_env, ctx),
                    lower_oven_expr_inner(&else_expr.node, party, fn_env, ctx),
                ],
            )
        }
        Expr::Binary { op, lhs, rhs } => {
            match op {
                BinOp::Xor => {
                    let l = lower_oven_expr_inner(&lhs.node, party, fn_env, ctx);
                    let r = lower_oven_expr_inner(&rhs.node, party, fn_env, ctx);
                    if l == r {
                        let s = "int:0".to_string();
                        ctx.public_names.insert(s.clone());
                        BiTerm::pub_const(s)
                    } else if is_oven_zero_biterm(&l) {
                        r
                    } else if is_oven_zero_biterm(&r) {
                        l
                    } else {
                        BiTerm::xor(l, r)
                    }
                }
                BinOp::Pow => {
                    let l = lower_oven_expr_inner(&lhs.node, party, fn_env, ctx);
                    let r = lower_oven_expr_inner(&rhs.node, party, fn_env, ctx);
                    BiTerm::dh_exp(l, r)
                }
                BinOp::Concat => {
                    let l = lower_oven_expr_inner(&lhs.node, party, fn_env, ctx);
                    let r = lower_oven_expr_inner(&rhs.node, party, fn_env, ctx);
                    BiTerm::pair(l, r)
                }
                BinOp::Sub => {
                    if let Some(v) = eval_const_int_expr(expr, party, fn_env, ctx) {
                        let s = format!("int:{v}");
                        ctx.public_names.insert(s.clone());
                        return BiTerm::pub_const(s);
                    }
                    let l = lower_oven_expr_inner(&lhs.node, party, fn_env, ctx);
                    let r = lower_oven_expr_inner(&rhs.node, party, fn_env, ctx);
                    if l == r {
                        let s = "int:0".to_string();
                        ctx.public_names.insert(s.clone());
                        BiTerm::pub_const(s)
                    } else {
                        ctx.lowering_incomplete
                            .push(format!("unmodeled arithmetic BinOp::Sub in `{party}`"));
                        BiTerm::app("sub", vec![l, r])
                    }
                }
                BinOp::Add
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::Shl
                | BinOp::Shr => {
                    if let Some(v) = eval_const_int_expr(expr, party, fn_env, ctx) {
                        let s = format!("int:{v}");
                        ctx.public_names.insert(s.clone());
                        return BiTerm::pub_const(s);
                    }
                    let l = lower_oven_expr_inner(&lhs.node, party, fn_env, ctx);
                    let r = lower_oven_expr_inner(&rhs.node, party, fn_env, ctx);
                    ctx.lowering_incomplete
                        .push(format!("unmodeled arithmetic BinOp::{op:?} in `{party}`"));
                    BiTerm::app(format!("{op:?}").to_lowercase(), vec![l, r])
                }
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or => {
                    if let Some(b) = eval_decidable_cond(expr, party, fn_env, ctx) {
                        let s = format!("bool:{b}");
                        ctx.public_names.insert(s.clone());
                        return BiTerm::pub_const(s);
                    }
                    let l = lower_oven_expr_inner(&lhs.node, party, fn_env, ctx);
                    let r = lower_oven_expr_inner(&rhs.node, party, fn_env, ctx);
                    ctx.lowering_incomplete.push(format!(
                        "unmodeled comparison/boolean BinOp::{op:?} in `{party}`"
                    ));
                    BiTerm::app(format!("{op:?}").to_lowercase(), vec![l, r])
                }
                _ => {
                    let l = lower_oven_expr_inner(&lhs.node, party, fn_env, ctx);
                    let r = lower_oven_expr_inner(&rhs.node, party, fn_env, ctx);
                    ctx.lowering_incomplete
                        .push(format!("unmodeled binary op BinOp::{op:?} in `{party}`"));
                    BiTerm::app(format!("{op:?}").to_lowercase(), vec![l, r])
                }
            }
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let name = oven_callee_name(&callee.node);
            // Lexical shadowing: resolve user-defined `fn`s BEFORE builtin primitive dispatch!
            if let Some(fn_def) = ctx.lookup_scoped_fn(&name) {
                return try_inline_user_fn(&fn_def, using, args, party, fn_env, ctx);
            }
            if !using.is_empty() {
                ctx.lowering_incomplete.push(format!(
                    "call `{name}` with `using` bindings is unsupported in `{party}`"
                ));
                return BiTerm::pub_const("opaque_call");
            }
            let tail_lc = name
                .rsplit('.')
                .next()
                .unwrap_or(&name)
                .to_ascii_lowercase();
            let is_sym_dec = matches!(
                tail_lc.as_str(),
                "decrypt" | "aead_dec" | "aead_decrypt" | "aes_gcm_dec"
            );
            // Support legacy 5-arg positional detached-tag AEAD decryption `(k, n, ad, ct, tag)`
            // without silently dropping `args[4]`.
            let detached_tag_expr =
                if is_sym_dec && args.len() == 5 && args.iter().all(|a| a.name.is_none()) {
                    Some(&args[4].value.node)
                } else {
                    None
                };
            let schema_args = if detached_tag_expr.is_some() {
                &args[..4]
            } else {
                args
            };
            let ordered = match resolve_call_args_aead_flex(&name, schema_args) {
                Ok(o) => o,
                Err(reason) => {
                    ctx.lowering_incomplete.push(format!(
                        "invalid call arguments for `{name}` in `{party}`: {reason}"
                    ));
                    return BiTerm::pub_const("invalid_call");
                }
            };
            // Native `diff(left_expr, right_expr)` bi-process annotation!
            if tail_lc == "diff" && ordered.len() == 2 {
                ctx.diff_sites += 1;
                let l = lower_oven_expr_inner(ordered[0], party, fn_env, ctx);
                let r = lower_oven_expr_inner(ordered[1], party, fn_env, ctx);
                return BiTerm::diff(l.left, r.right);
            }
            let lowered: Vec<BiTerm> = ordered
                .into_iter()
                .map(|a| lower_oven_expr_inner(a, party, fn_env, ctx))
                .collect();
            match tail_lc.as_str() {
                "senc" => match lowered.as_slice() {
                    [pt, k] => BiTerm::senc(pt.clone(), k.clone()),
                    [k, n, pt] => BiTerm::senc(pt.clone(), BiTerm::kdf(vec![k.clone(), n.clone()])),
                    [k, n, ad, pt] => BiTerm::senc(
                        pt.clone(),
                        BiTerm::kdf(vec![k.clone(), BiTerm::pair(n.clone(), ad.clone())]),
                    ),
                    _ => {
                        ctx.lowering_incomplete
                            .push(format!("unsupported arity for `{name}` in `{party}`"));
                        BiTerm::pub_const("invalid_call")
                    }
                },
                "encrypt" | "aead_enc" | "aead_encrypt" | "aes_gcm_enc" => match lowered.as_slice()
                {
                    [k, pt] => BiTerm::senc(pt.clone(), k.clone()),
                    [k, n, pt] => BiTerm::senc(pt.clone(), BiTerm::kdf(vec![k.clone(), n.clone()])),
                    [k, n, ad, pt] => BiTerm::senc(
                        pt.clone(),
                        BiTerm::kdf(vec![k.clone(), BiTerm::pair(n.clone(), ad.clone())]),
                    ),
                    _ => {
                        ctx.lowering_incomplete
                            .push(format!("unsupported arity for `{name}` in `{party}`"));
                        BiTerm::pub_const("invalid_call")
                    }
                },
                "sdec" => match lowered.as_slice() {
                    [ct, k] => BiTerm::sdec(ct.clone(), k.clone()).normalize(),
                    [k, n, ct] => BiTerm::sdec(ct.clone(), BiTerm::kdf(vec![k.clone(), n.clone()]))
                        .normalize(),
                    [k, n, ad, ct] => BiTerm::sdec(
                        ct.clone(),
                        BiTerm::kdf(vec![k.clone(), BiTerm::pair(n.clone(), ad.clone())]),
                    )
                    .normalize(),
                    _ => {
                        ctx.lowering_incomplete
                            .push(format!("unsupported arity for `{name}` in `{party}`"));
                        BiTerm::pub_const("invalid_call")
                    }
                },
                "decrypt" | "aead_dec" | "aead_decrypt" | "aes_gcm_dec" => match lowered.as_slice()
                {
                    [k, ct] => BiTerm::sdec(ct.clone(), k.clone()).normalize(),
                    [k, n, ct] => BiTerm::sdec(ct.clone(), BiTerm::kdf(vec![k.clone(), n.clone()]))
                        .normalize(),
                    [k, n, ad, ct] => {
                        let derived_key =
                            BiTerm::kdf(vec![k.clone(), BiTerm::pair(n.clone(), ad.clone())]);
                        if let Some(tag_expr) = detached_tag_expr {
                            let tag_bt = lower_oven_expr_inner(tag_expr, party, fn_env, ctx);
                            let expected_tag = derived_key.normalize();
                            let tag_norm = tag_bt.normalize();
                            // Preserve compatibility with legacy placeholder idents (e.g. `rt_w5_09`).
                            let is_placeholder_ident = tag_norm.left == tag_norm.right
                                && matches!(&tag_norm.left, Term::Pub(s) if s.starts_with("ident:"));
                            let matches_expected = tag_norm.left.eq_modulo(&expected_tag.left)
                                && tag_norm.right.eq_modulo(&expected_tag.right);
                            if tag_norm.left != tag_norm.right {
                                ctx.lowering_incomplete.push(format!(
                                    "5-arg detached-tag `{name}` in `{party}` has a `diff` in `args[4]`"
                                ));
                            } else if !matches_expected && !is_placeholder_ident {
                                ctx.lowering_incomplete.push(format!(
                                    "5-arg detached-tag `{name}` in `{party}` has an unverified/mismatched tag in `args[4]`"
                                ));
                            }
                        }
                        BiTerm::sdec(ct.clone(), derived_key).normalize()
                    }
                    _ => {
                        ctx.lowering_incomplete
                            .push(format!("unsupported arity for `{name}` in `{party}`"));
                        BiTerm::pub_const("invalid_call")
                    }
                },
                "h" | "hash" | "sha256" | "blake3" => BiTerm::hash(BiTerm::tuple(lowered)),
                "kdf" | "hkdf" | "hmac" | "hmac_sha256" | "mac" => BiTerm::kdf(lowered),
                // Canonical `call_schema` order: PKE_Enc(pk, msg), PKE_Dec(sk, ct),
                // Sign(sk, msg), Verify(pk, msg, sig), OpenSig(sig, pk).
                "pke_enc" | "aenc" if lowered.len() == 2 => {
                    BiTerm::aenc(lowered[1].clone(), lowered[0].clone())
                }
                "pke_dec" | "adec" if lowered.len() == 2 => {
                    BiTerm::adec(lowered[1].clone(), lowered[0].clone()).normalize()
                }
                "sign" | "ds_sign" if lowered.len() == 2 => {
                    BiTerm::sign(lowered[1].clone(), lowered[0].clone())
                }
                "open_sig" if lowered.len() == 2 => {
                    BiTerm::open_sig(lowered[0].clone(), lowered[1].clone()).normalize()
                }
                "verify" | "verifysig" | "verify_sig" | "ds_verify" => {
                    match classify_verify_owner_with_schemes(&name, &ctx.schemes) {
                        VerifyKind::Signature if lowered.len() == 3 => {
                            let norm = BiTerm::verify_sig(
                                lowered[2].clone(),
                                lowered[1].clone(),
                                lowered[0].clone(),
                            )
                            .normalize();
                            BiTerm {
                                left: map_verify_true_tag(norm.left),
                                right: map_verify_true_tag(norm.right),
                            }
                        }
                        VerifyKind::Mac if lowered.len() == 3 => {
                            let expected =
                                BiTerm::kdf(vec![lowered[0].clone(), lowered[1].clone()])
                                    .normalize();
                            let tag = lowered[2].clone().normalize();
                            BiTerm {
                                left: eval_mac_verify_term(&tag.left, &expected.left)
                                    .unwrap_or_else(|| {
                                        Term::app(
                                            "mac_verify_eq",
                                            vec![tag.left.clone(), expected.left.clone()],
                                        )
                                    }),
                                right: eval_mac_verify_term(&tag.right, &expected.right)
                                    .unwrap_or_else(|| {
                                        Term::app(
                                            "mac_verify_eq",
                                            vec![tag.right.clone(), expected.right.clone()],
                                        )
                                    }),
                            }
                        }
                        VerifyKind::Signature | VerifyKind::Mac => {
                            ctx.lowering_incomplete.push(format!(
                                "unsupported arity ({}) for `{name}` in `{party}`",
                                lowered.len()
                            ));
                            BiTerm::pub_const("invalid_call")
                        }
                        VerifyKind::Unknown => {
                            ctx.lowering_incomplete.push(format!(
                                "ambiguous bare/unknown verify call `{name}` in `{party}`"
                            ));
                            BiTerm::pub_const("opaque_call")
                        }
                    }
                }
                "xor_bytes" if lowered.len() == 2 => {
                    let (l, r) = (&lowered[0], &lowered[1]);
                    if l == r {
                        let s = "int:0".to_string();
                        ctx.public_names.insert(s.clone());
                        BiTerm::pub_const(s)
                    } else if is_oven_zero_biterm(l) {
                        r.clone()
                    } else if is_oven_zero_biterm(r) {
                        l.clone()
                    } else {
                        BiTerm::xor(l.clone(), r.clone()).normalize()
                    }
                }
                "declassify" if lowered.len() == 1 => lowered[0].clone(),
                "pk" | "pubkey" if lowered.len() == 1 => BiTerm::pk(lowered[0].clone()),
                "exp" | "dh" | "dh_exp" if lowered.len() == 2 => {
                    BiTerm::dh_exp(lowered[0].clone(), lowered[1].clone())
                }
                "pair_e" | "pairing" if lowered.len() == 2 => {
                    ctx.enable_pairings = true;
                    BiTerm::pair_e(lowered[0].clone(), lowered[1].clone())
                }
                "fst" if lowered.len() == 1 => BiTerm::fst(lowered[0].clone()).normalize(),
                "snd" if lowered.len() == 1 => BiTerm::snd(lowered[0].clone()).normalize(),
                _ => {
                    ctx.lowering_incomplete
                        .push(format!("unsupported/opaque call `{name}` in `{party}`"));
                    BiTerm::pub_const("opaque_call")
                }
            }
        }
        other => {
            ctx.lowering_incomplete
                .push(format!("unsupported Expr in `{party}`: {other:?}"));
            BiTerm::pub_const("unsupported_expr")
        }
    }
}
