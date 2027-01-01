use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{Expr, Param, Pattern, Spanned, Stmt};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HybridKeygenVal {
    Pk(usize),
    Sk(usize),
    Pair(usize),
}

/// DEEP-KRN-04 / RT2-1-3: Validate `HybridPKE.keygen()` delegates to `K.keygen()` and returns
/// a matched `(pk, sk)` pair from the SAME `K.keygen()` call (rejects `(pk1, sk2)` from two
/// independent `K.keygen()` calls, `(sk, sk)`, or constant keys).
pub(super) fn validate_hybrid_keygen(body: &[Spanned<Stmt>], kem_var: &str) -> Result<(), String> {
    let mut env: BTreeMap<String, HybridKeygenVal> = BTreeMap::new();
    let mut next_kg_id = 0usize;
    let mut ret_ok = false;

    for sp in body {
        if ret_ok {
            return Err("HybridPKE keygen has unreachable statement after return".to_string());
        }
        match &sp.node {
            Stmt::Recv {
                pattern, source, ..
            }
            | Stmt::Assign {
                pattern,
                value: source,
                ..
            } => {
                // Support tuple destructuring `(pk, sk) = pair` preserving keygen call-site ID.
                if let (Pattern::Tuple(ps), Expr::Ident(src)) = (pattern, &source.node)
                    && ps.len() == 2
                    && let Some(HybridKeygenVal::Pair(id)) = env.get(src).copied()
                {
                    if let (Pattern::Ident(pk), Pattern::Ident(sk)) = (&ps[0], &ps[1]) {
                        if pk == sk {
                            return Err(
                                "HybridPKE keygen tuple pattern must bind distinct `(pk, sk)` identifiers"
                                    .to_string(),
                            );
                        }
                        env.insert(pk.clone(), HybridKeygenVal::Pk(id));
                        env.insert(sk.clone(), HybridKeygenVal::Sk(id));
                        continue;
                    }
                    return Err("HybridPKE keygen tuple pattern must bind identifiers".to_string());
                }
                // Support pure variable alias preserving call-site ID.
                if let (Pattern::Ident(dst), Expr::Ident(src)) = (pattern, &source.node)
                    && let Some(&val) = env.get(src)
                {
                    env.insert(dst.clone(), val);
                    continue;
                }

                let is_kg = matches!(
                    &source.node,
                    Expr::Call { callee, args, .. }
                        if args.is_empty()
                            && matches!(
                                &callee.node,
                                Expr::Field { base, field }
                                    if matches!(&base.node, Expr::Ident(o) if o == kem_var)
                                        && field == "keygen"
                            )
                );
                if !is_kg {
                    return Err(format!(
                        "HybridPKE keygen must invoke `{kem_var}.keygen()`, found `{}`",
                        format_expr_compact(&source.node)
                    ));
                }
                next_kg_id += 1;
                let id = next_kg_id;
                match pattern {
                    Pattern::Tuple(ps) if ps.len() == 2 => {
                        if let (Pattern::Ident(pk), Pattern::Ident(sk)) = (&ps[0], &ps[1]) {
                            if pk == sk {
                                return Err(
                                    "HybridPKE keygen tuple pattern must bind distinct `(pk, sk)` identifiers"
                                        .to_string(),
                                );
                            }
                            env.insert(pk.clone(), HybridKeygenVal::Pk(id));
                            env.insert(sk.clone(), HybridKeygenVal::Sk(id));
                        } else {
                            return Err("HybridPKE keygen tuple pattern must bind identifiers".to_string());
                        }
                    }
                    Pattern::Ident(pair) => {
                        env.insert(pair.clone(), HybridKeygenVal::Pair(id));
                    }
                    _ => return Err("unsupported pattern in HybridPKE keygen".to_string()),
                }
            }
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Call { callee, args, .. }
                    if args.is_empty()
                        && matches!(
                            &callee.node,
                            Expr::Field { base, field }
                                if matches!(&base.node, Expr::Ident(o) if o == kem_var)
                                    && field == "keygen"
                        ) =>
                {
                    ret_ok = true;
                }
                Expr::Ident(v) if matches!(env.get(v), Some(HybridKeygenVal::Pair(_))) => {
                    ret_ok = true;
                }
                Expr::Tuple(elems) if elems.len() == 2 => {
                    let a = match &elems[0].node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    let b = match &elems[1].node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    if let (Some(HybridKeygenVal::Pk(id1)), Some(HybridKeygenVal::Sk(id2))) = (a, b)
                        && id1 == id2
                    {
                        ret_ok = true;
                    } else {
                        return Err(format!(
                            "HybridPKE keygen must return matched `(pk, sk)` from the same `{kem_var}.keygen()` call, found `{}`",
                            format_expr_compact(&expr.node)
                        ));
                    }
                }
                other => {
                    return Err(format!(
                        "HybridPKE keygen returns invalid keypair `{}`",
                        format_expr_compact(other)
                    ));
                }
            },
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE keygen: {other:?}"
                ));
            }
        }
    }

    if ret_ok {
        Ok(())
    } else {
        Err("HybridPKE keygen missing return statement".to_string())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HybridDecryptVal {
    Sk,
    Ciphertext(usize),
    CKem(usize),
    CDem(usize),
    Ss { ct_id: usize },
    Pt { ct_id: usize },
}

/// DEEP-KRN-04 / RT2-1-3: Validate `HybridPKE.decrypt(sk, c)` unpacks `(c_kem, c_dem) = c`
/// from the input ciphertext tuple, runs `ss = K.decaps(sk, c_kem)`, and returns
/// `D.decrypt(ss, c_dem)` using the matching `ss` and `c_dem` from that same tuple.
pub(super) fn validate_hybrid_decrypt(
    params: &[Param],
    body: &[Spanned<Stmt>],
    kem_var: &str,
    dem_var: &str,
) -> Result<(), String> {
    if params.len() != 2 {
        return Err(format!(
            "HybridPKE decrypt expects 2 parameters (sk, c), got {}",
            params.len()
        ));
    }
    if params[0].name == params[1].name {
        return Err("HybridPKE decrypt parameters `(sk, c)` must be distinct".to_string());
    }
    let mut env: BTreeMap<String, HybridDecryptVal> = BTreeMap::new();
    env.insert(params[0].name.clone(), HybridDecryptVal::Sk);
    env.insert(params[1].name.clone(), HybridDecryptVal::Ciphertext(0));

    let mut ret_ok = false;
    for sp in body {
        if ret_ok {
            return Err("HybridPKE decrypt has unreachable statement after return".to_string());
        }
        match &sp.node {
            Stmt::Assign {
                pattern, value, ..
            }
            | Stmt::Recv {
                pattern,
                source: value,
                ..
            } => {
                if let (Pattern::Tuple(ps), Expr::Ident(src)) = (pattern, &value.node)
                    && ps.len() == 2
                    && let Some(HybridDecryptVal::Ciphertext(ct_id)) = env.get(src).copied()
                {
                    if let (Pattern::Ident(ck), Pattern::Ident(cd)) = (&ps[0], &ps[1]) {
                        if ck == cd {
                            return Err(
                                "HybridPKE decrypt ciphertext unpack must bind distinct `(c_kem, c_dem)`"
                                    .to_string(),
                            );
                        }
                        env.insert(ck.clone(), HybridDecryptVal::CKem(ct_id));
                        env.insert(cd.clone(), HybridDecryptVal::CDem(ct_id));
                        continue;
                    }
                }
                if let (Pattern::Ident(dst), Expr::Ident(src)) = (pattern, &value.node)
                    && let Some(&val) = env.get(src)
                {
                    env.insert(dst.clone(), val);
                    continue;
                }
                if let (Pattern::Ident(dst), Expr::Call { callee, args, .. }) =
                    (pattern, &value.node)
                    && let Expr::Field { base, field } = &callee.node
                    && let Expr::Ident(obj) = &base.node
                {
                    if obj == kem_var && field == "decaps" && args.len() == 2 {
                        let a0 = match &args[0].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        let a1 = match &args[1].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        if let (Some(HybridDecryptVal::Sk), Some(HybridDecryptVal::CKem(ct_id))) =
                            (a0, a1)
                        {
                            env.insert(dst.clone(), HybridDecryptVal::Ss { ct_id });
                            continue;
                        }
                        return Err(format!(
                            "HybridPKE decrypt must call `{kem_var}.decaps(sk, c_kem)`"
                        ));
                    }
                    if obj == dem_var && field == "decrypt" && args.len() == 2 {
                        let a0 = match &args[0].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        let a1 = match &args[1].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        if let (
                            Some(HybridDecryptVal::Ss { ct_id: id1 }),
                            Some(HybridDecryptVal::CDem(id2)),
                        ) = (a0, a1)
                            && id1 == id2
                        {
                            env.insert(dst.clone(), HybridDecryptVal::Pt { ct_id: id1 });
                            continue;
                        }
                        return Err(format!(
                            "HybridPKE decrypt must call `{dem_var}.decrypt(ss, c_dem)` using matched `(ss, c_dem)`"
                        ));
                    }
                }
                return Err(format!(
                    "unsupported assignment in HybridPKE decrypt: `{}`",
                    format_expr_compact(&value.node)
                ));
            }
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Ident(v) if env.get(v) == Some(&HybridDecryptVal::Pt { ct_id: 0 }) => {
                    ret_ok = true;
                }
                Expr::Call { callee, args, .. }
                    if matches!(
                        &callee.node,
                        Expr::Field { base, field }
                            if matches!(&base.node, Expr::Ident(o) if o == dem_var)
                                && field == "decrypt"
                    ) && args.len() == 2 =>
                {
                    let a0 = match &args[0].value.node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    let a1 = match &args[1].value.node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    if let (
                        Some(HybridDecryptVal::Ss { ct_id: id1 }),
                        Some(HybridDecryptVal::CDem(id2)),
                    ) = (a0, a1)
                        && id1 == id2
                    {
                        ret_ok = true;
                    } else {
                        return Err(format!(
                            "HybridPKE decrypt must return `{dem_var}.decrypt(ss, c_dem)` using matched `(ss, c_dem)`"
                        ));
                    }
                }
                other => {
                    return Err(format!(
                        "HybridPKE decrypt returns invalid plaintext expression `{}`",
                        format_expr_compact(other)
                    ));
                }
            },
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE decrypt: {other:?}"
                ));
            }
        }
    }

    if ret_ok {
        Ok(())
    } else {
        Err("HybridPKE decrypt missing return statement".to_string())
    }
}
