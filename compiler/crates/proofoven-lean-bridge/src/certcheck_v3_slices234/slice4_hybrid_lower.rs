use super::slice2_mac_lower::order_prf_call_args;
use crate::certcheck_v3_bridge::bind_call_args_by_names;
use proofoven_certcheck::core_v3_hybrid::HybridExpr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{Expr, Param, Pattern, Spanned, Stmt, TopDecl, TypeExpr};
use std::collections::BTreeMap;

// ============================================================================
// D. Slice 4: `.oven -> ProofCertificateV3Hybrid` (`CoreV3Hybrid`)
// ============================================================================

fn type_expr_base_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named { path, .. } => path.last().map(String::as_str),
        _ => None,
    }
}

pub(super) fn find_kem_dem_params(params: &[Param]) -> Option<(String, String)> {
    let mut kem: Option<String> = None;
    let mut dem: Option<String> = None;
    for p in params {
        if let Some(ty) = &p.ty {
            match type_expr_base_name(ty) {
                Some("KEM") => kem = Some(p.name.clone()),
                Some("SymEnc") | Some("Aead") | Some("AEAD") | Some("DEM") => {
                    dem = Some(p.name.clone())
                }
                _ => {}
            }
        }
    }
    match (kem, dem) {
        (Some(k), Some(d)) => Some((k, d)),
        _ => None,
    }
}

pub(super) fn is_kem_dem_functor_scheme(decls: &[&Spanned<TopDecl>], scheme_name: &str) -> bool {
    decls.iter().any(|d| match &d.node {
        TopDecl::Scheme { name, params, .. } if name == scheme_name => {
            find_kem_dem_params(params).is_some()
        }
        _ => false,
    })
}

fn lower_hybrid_expr_ast(
    expr: &Expr,
    dem_var: &str,
    env: &BTreeMap<String, HybridExpr>,
    dem_encrypt_calls: &mut usize,
) -> HybridExpr {
    match expr {
        Expr::Ident(v) => env
            .get(v)
            .cloned()
            .unwrap_or_else(|| HybridExpr::WrongHybridOp {
                tag: format!("unknown_var:{v}"),
            }),
        Expr::Int(_) | Expr::Bits { .. } | Expr::HexBytes(_) | Expr::Str(_) => {
            HybridExpr::ConstKey
        }
        Expr::Tuple(elems) if elems.len() == 2 => HybridExpr::pair(
            lower_hybrid_expr_ast(&elems[0].node, dem_var, env, dem_encrypt_calls),
            lower_hybrid_expr_ast(&elems[1].node, dem_var, env, dem_encrypt_calls),
        ),
        Expr::Call { callee, args, .. } => {
            if let Expr::Field { base, field } = &callee.node {
                if let Expr::Ident(obj) = &base.node {
                    if obj == dem_var && field == "encrypt" && args.len() == 2 {
                        // AUD-KRN-10: Enforce single-call DEM encryption (forbids Two-Time OT_IND key reuse).
                        *dem_encrypt_calls += 1;
                        if *dem_encrypt_calls > 1 {
                            return HybridExpr::WrongHybridOp {
                                tag: "multiple_dem_encrypt_calls".to_string(),
                            };
                        }
                        // AUD-KRN-01: Honor named arguments `key = ..., pt = ...`.
                        match order_prf_call_args(args) {
                            Ok((k_expr, m_expr)) => {
                                let k = lower_hybrid_expr_ast(
                                    &k_expr.node,
                                    dem_var,
                                    env,
                                    dem_encrypt_calls,
                                );
                                let m = lower_hybrid_expr_ast(
                                    &m_expr.node,
                                    dem_var,
                                    env,
                                    dem_encrypt_calls,
                                );
                                return HybridExpr::dem_encrypt(k, m);
                            }
                            Err(err) => {
                                return HybridExpr::WrongHybridOp {
                                    tag: format!("bad_dem_args:{err}"),
                                };
                            }
                        }
                    }
                }
            }
            HybridExpr::WrongHybridOp {
                tag: format!("call:{}", format_expr_compact(&callee.node)),
            }
        }
        other => HybridExpr::WrongHybridOp {
            tag: format!("unsupported:{}", format_expr_compact(other)),
        },
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HybridEncryptProv {
    Pk,
    Msg,
    EncapsPair(usize),
    CKem(usize),
    Ss(usize),
    DemCt(usize),
    MatchedCt(usize),
    MismatchedCt,
    Other,
}

fn eval_hybrid_encrypt_prov(
    expr: &Expr,
    dem_var: &str,
    prov_env: &BTreeMap<String, HybridEncryptProv>,
) -> HybridEncryptProv {
    match expr {
        Expr::Ident(v) => prov_env.get(v).copied().unwrap_or(HybridEncryptProv::Other),
        Expr::Call { callee, args, .. } => {
            if let Expr::Field { base, field } = &callee.node
                && matches!(&base.node, Expr::Ident(obj) if obj == dem_var)
                && field == "encrypt"
                && args.len() == 2
                && let Ok((k_expr, m_expr)) = order_prf_call_args(args)
            {
                let kp = eval_hybrid_encrypt_prov(&k_expr.node, dem_var, prov_env);
                let mp = eval_hybrid_encrypt_prov(&m_expr.node, dem_var, prov_env);
                if let (HybridEncryptProv::Ss(id), HybridEncryptProv::Msg) = (kp, mp) {
                    return HybridEncryptProv::DemCt(id);
                }
            }
            HybridEncryptProv::Other
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = eval_hybrid_encrypt_prov(&elems[0].node, dem_var, prov_env);
            let b = eval_hybrid_encrypt_prov(&elems[1].node, dem_var, prov_env);
            match (a, b) {
                (HybridEncryptProv::CKem(id1), HybridEncryptProv::DemCt(id2)) if id1 == id2 => {
                    HybridEncryptProv::MatchedCt(id1)
                }
                (HybridEncryptProv::CKem(_), HybridEncryptProv::DemCt(_)) => {
                    HybridEncryptProv::MismatchedCt
                }
                _ => HybridEncryptProv::Other,
            }
        }
        _ => HybridEncryptProv::Other,
    }
}

pub(super) fn lower_hybrid_encrypt_body(
    params: &[Param],
    body: &[Spanned<Stmt>],
    kem_var: &str,
    dem_var: &str,
    roles: &BTreeMap<String, String>,
) -> HybridExpr {
    if params.len() != 2 {
        return HybridExpr::WrongHybridOp {
            tag: format!("encrypt_arity:{}", params.len()),
        };
    }
    if params[0].name == params[1].name {
        return HybridExpr::WrongHybridOp {
            tag: "duplicate_encrypt_params".to_string(),
        };
    }
    let mut env: BTreeMap<String, HybridExpr> = BTreeMap::new();
    let mut prov_env: BTreeMap<String, HybridEncryptProv> = BTreeMap::new();
    let p0 = params[0].name.as_str();
    let p1 = params[1].name.as_str();
    let pk_role = roles
        .get("pk")
        .or_else(|| roles.get("key"))
        .or_else(|| roles.get("public_key"));
    let msg_role = roles
        .get("msg")
        .or_else(|| roles.get("m"))
        .or_else(|| roles.get("plaintext"));
    if pk_role.is_some_and(|r| r != p0) || msg_role.is_some_and(|r| r != p1) {
        return HybridExpr::WrongHybridOp {
            tag: "roles_contradict_positional_order".to_string(),
        };
    }
    let (pk_param, m_param) = (p0, p1);
    env.insert(pk_param.to_string(), HybridExpr::KemPk);
    env.insert(m_param.to_string(), HybridExpr::PlainMsg);
    prov_env.insert(pk_param.to_string(), HybridEncryptProv::Pk);
    prov_env.insert(m_param.to_string(), HybridEncryptProv::Msg);

    let mut ret_expr: Option<HybridExpr> = None;
    let mut next_encaps_id = 0usize;
    let mut encaps_calls = 0usize;
    let mut dem_encrypt_calls = 0usize;

    for sp in body {
        // DEEP-KRN-04: Fail closed on unreachable statements / early returns!
        if ret_expr.is_some() {
            return HybridExpr::WrongHybridOp {
                tag: "unreachable_stmt_after_return".to_string(),
            };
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
                // Tuple destructuring of a prior `pair <- K.encaps(pk)` preserving call-site ID.
                if let (Pattern::Tuple(pats), Expr::Ident(src)) = (pattern, &source.node)
                    && pats.len() == 2
                    && let Some(HybridEncryptProv::EncapsPair(eid)) = prov_env.get(src).copied()
                {
                    if let (Pattern::Ident(c_kem), Pattern::Ident(ss)) = (&pats[0], &pats[1]) {
                        if c_kem == ss {
                            return HybridExpr::WrongHybridOp {
                                tag: "kem_encaps_duplicate_binding".to_string(),
                            };
                        }
                        env.insert(c_kem.clone(), HybridExpr::KemCt);
                        env.insert(ss.clone(), HybridExpr::KemSsReal);
                        prov_env.insert(c_kem.clone(), HybridEncryptProv::CKem(eid));
                        prov_env.insert(ss.clone(), HybridEncryptProv::Ss(eid));
                        continue;
                    }
                    return HybridExpr::WrongHybridOp {
                        tag: "kem_encaps_bad_destructure".to_string(),
                    };
                }

                // Check for `(c_kem, ss) <- K.encaps(pk)` (or `pair <- K.encaps(pk)`)
                if let Expr::Call { callee, args, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && matches!(&base.node, Expr::Ident(obj) if obj == kem_var)
                    && field == "encaps"
                {
                    // AUD-KRN-10 / RT2-1-3: Enforce single K.encaps invocation AND track unique
                    // call-site provenance ID so mismatched `(c_kem1, D.encrypt(ss2, m))` is
                    // structurally impossible!
                    encaps_calls += 1;
                    if encaps_calls > 1 {
                        return HybridExpr::WrongHybridOp {
                            tag: "multiple_kem_encaps_calls".to_string(),
                        };
                    }
                    // DEEP-KRN-04 & AUD-KRN-01: Validate K.encaps argument is `KemPk` (NOT `m`!).
                    let pk_arg = match bind_call_args_by_names(args, &["pk"]) {
                        Ok(ordered) => ordered[0],
                        Err(_) if args.len() == 1 && args[0].name.is_none() => &args[0].value,
                        Err(err) => {
                            return HybridExpr::WrongHybridOp {
                                tag: format!("bad_kem_encaps_args:{err}"),
                            };
                        }
                    };
                    let pk_lowered =
                        lower_hybrid_expr_ast(&pk_arg.node, dem_var, &env, &mut dem_encrypt_calls);
                    if pk_lowered != HybridExpr::KemPk {
                        return HybridExpr::WrongHybridOp {
                            tag: format!("kem_encaps_wrong_arg:{pk_lowered:?}"),
                        };
                    }
                    next_encaps_id += 1;
                    let eid = next_encaps_id;
                    match pattern {
                        Pattern::Tuple(pats) if pats.len() == 2 => {
                            let Pattern::Ident(c_kem) = &pats[0] else {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_bad_ct_pattern".to_string(),
                                };
                            };
                            let Pattern::Ident(ss) = &pats[1] else {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_bad_ss_pattern".to_string(),
                                };
                            };
                            if c_kem == ss {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_duplicate_binding".to_string(),
                                };
                            }
                            env.insert(c_kem.clone(), HybridExpr::KemCt);
                            env.insert(ss.clone(), HybridExpr::KemSsReal);
                            prov_env.insert(c_kem.clone(), HybridEncryptProv::CKem(eid));
                            prov_env.insert(ss.clone(), HybridEncryptProv::Ss(eid));
                            continue;
                        }
                        Pattern::Ident(pair_var) => {
                            env.insert(
                                pair_var.clone(),
                                HybridExpr::WrongHybridOp {
                                    tag: "raw_encaps_pair".to_string(),
                                },
                            );
                            prov_env.insert(pair_var.clone(), HybridEncryptProv::EncapsPair(eid));
                            continue;
                        }
                        _ => {
                            return HybridExpr::WrongHybridOp {
                                tag: "kem_encaps_bad_destructure".to_string(),
                            };
                        }
                    }
                }

                let prov = eval_hybrid_encrypt_prov(&source.node, dem_var, &prov_env);
                let lowered =
                    lower_hybrid_expr_ast(&source.node, dem_var, &env, &mut dem_encrypt_calls);
                match pattern {
                    Pattern::Ident(var) => {
                        env.insert(var.clone(), lowered);
                        prov_env.insert(var.clone(), prov);
                    }
                    other => {
                        return HybridExpr::WrongHybridOp {
                            tag: format!("unsupported_pattern:{other:?}"),
                        };
                    }
                }
            }
            Stmt::Return(Some(expr)) | Stmt::Expr(expr) => {
                let prov = eval_hybrid_encrypt_prov(&expr.node, dem_var, &prov_env);
                if prov == HybridEncryptProv::MismatchedCt {
                    return HybridExpr::WrongHybridOp {
                        tag: "mismatched_kem_encaps_provenance".to_string(),
                    };
                }
                ret_expr = Some(lower_hybrid_expr_ast(
                    &expr.node,
                    dem_var,
                    &env,
                    &mut dem_encrypt_calls,
                ));
            }
            // DEEP-KRN-04: Fail closed on ANY unsupported statement (`If`, `Match`, `Abort`, `Loop`, etc.)!
            other => {
                return HybridExpr::WrongHybridOp {
                    tag: format!("unsupported_stmt:{other:?}"),
                };
            }
        }
    }

    ret_expr.unwrap_or_else(|| HybridExpr::WrongHybridOp {
        tag: "missing_return".to_string(),
    })
}
