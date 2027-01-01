use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{Expr, Pattern, Spanned, Stmt, TopDecl};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DemRedVal {
    CDem,
    KemPair(usize),
    KemPk(usize),
    KemSk(usize),
    CKem {
        keygen_id: usize,
        encaps_id: usize,
    },
    KemSs {
        keygen_id: usize,
        encaps_id: usize,
    },
    ChallengeCt {
        keygen_id: usize,
        encaps_id: usize,
    },
    Guess {
        keygen_id: usize,
        encaps_id: usize,
    },
}

fn eval_dem_red_expr(
    expr: &Expr,
    env: &BTreeMap<String, DemRedVal>,
) -> Option<DemRedVal> {
    match expr {
        Expr::Ident(v) => env.get(v).copied(),
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = eval_dem_red_expr(&elems[0].node, env)?;
            let b = eval_dem_red_expr(&elems[1].node, env)?;
            if let (
                DemRedVal::CKem {
                    keygen_id,
                    encaps_id,
                },
                DemRedVal::CDem,
            ) = (a, b)
            {
                Some(DemRedVal::ChallengeCt {
                    keygen_id,
                    encaps_id,
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

/// DEEP-KRN-04 / G4 / RT2-1-2: Instance-ID provenance verification for Slice 4 `R_DEM(A)`
/// (`for OT_IND(D)`):
/// - Calls `(pk, sk) <- K.keygen()` (assigning unique `keygen_id`),
/// - Calls `(c_kem, _) <- K.encaps(pk)` STRICTLY passing `KemPk(keygen_id)` (NEVER `sk`!) and
///   assigning unique `encaps_id` paired with `keygen_id`,
/// - Calls `b2 <- A.guess((c_kem, c_dem))` STRICTLY passing BOTH `CKem { keygen_id, encaps_id }`
///   and challenge `c_dem`, binding `b2 -> Guess { keygen_id, encaps_id }`,
/// - Returns `b2` verified to have `Guess { .. }` provenance at the return site.
pub(super) fn validate_hybrid_dem_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assump: &str,
    kem_var: &str,
) -> Result<(), String> {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            params,
            assumption,
            body,
            methods,
            ..
        } if name == reduction_name => Some((
            params
                .first()
                .map(|p| p.name.clone())
                .unwrap_or_else(|| "A".to_string()),
            assumption.as_ref().map(|a| format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((adv_var, red_assump, red_body, methods)) = red else {
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}` not found in module scope"
        ));
    };
    if let Some(ra) = red_assump {
        if ra != expected_assump {
            return Err(format!(
                "HybridPKE DEM reduction `{reduction_name}` targets `{ra}`, expected `{expected_assump}`"
            ));
        }
    }
    let Some((dist_params, stmts)) = methods.iter().find_map(|m| match &m.node {
        TopDecl::Fn {
            name, params, body, ..
        } if name == "distinguish" => Some((params.as_slice(), body.as_slice())),
        _ => None,
    }) else {
        if red_body.is_empty() {
            return Err(format!(
                "HybridPKE DEM reduction `{reduction_name}` missing `distinguish(c_dem)` method"
            ));
        }
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}` must define `distinguish(c_dem)`"
        ));
    };
    if dist_params.len() != 1 {
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}.distinguish` expects 1 parameter `(c_dem)`, got {}",
            dist_params.len()
        ));
    }

    let mut env: BTreeMap<String, DemRedVal> = BTreeMap::new();
    env.insert(dist_params[0].name.clone(), DemRedVal::CDem);

    let mut next_id = 0usize;
    let mut returned_guess = false;

    for sp in stmts {
        if returned_guess {
            return Err(format!(
                "HybridPKE DEM reduction `{reduction_name}` has unreachable statement after return"
            ));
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
                // Tuple destructuring of a prior `pair <- K.keygen()` preserving `keygen_id`.
                if let (Pattern::Tuple(ps), Expr::Ident(src)) = (pattern, &source.node)
                    && ps.len() == 2
                    && let Some(DemRedVal::KemPair(kg_id)) = env.get(src).copied()
                {
                    if let Pattern::Ident(pk) = &ps[0] {
                        env.insert(pk.clone(), DemRedVal::KemPk(kg_id));
                        if let Pattern::Ident(sk) = &ps[1] {
                            if sk == pk {
                                return Err(format!(
                                    "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` must bind distinct `(pk, sk)`"
                                ));
                            }
                            env.insert(sk.clone(), DemRedVal::KemSk(kg_id));
                        }
                        continue;
                    }
                }

                if let Expr::Call { callee, args, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && let Expr::Ident(obj) = &base.node
                {
                    if obj == kem_var && field == "keygen" && args.is_empty() {
                        next_id += 1;
                        let kg_id = next_id;
                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                let Pattern::Ident(pk) = &ps[0] else {
                                    return Err(format!(
                                        "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` must bind `pk` identifier"
                                    ));
                                };
                                env.insert(pk.clone(), DemRedVal::KemPk(kg_id));
                                match &ps[1] {
                                    Pattern::Ident(sk) => {
                                        if sk == pk {
                                            return Err(format!(
                                                "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` must bind distinct `(pk, sk)`"
                                            ));
                                        }
                                        env.insert(sk.clone(), DemRedVal::KemSk(kg_id));
                                    }
                                    Pattern::Wildcard => {}
                                    _ => {
                                        return Err(format!(
                                            "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` has invalid secret key pattern"
                                        ));
                                    }
                                }
                            }
                            Pattern::Ident(pair) => {
                                env.insert(pair.clone(), DemRedVal::KemPair(kg_id));
                            }
                            _ => {
                                return Err(format!(
                                    "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` has unsupported pattern"
                                ));
                            }
                        }
                        continue;
                    }
                    if obj == kem_var
                        && matches!(field.as_str(), "encaps" | "encapsulate")
                        && args.len() == 1
                    {
                        let Some(DemRedVal::KemPk(kg_id)) =
                            eval_dem_red_expr(&args[0].value.node, &env)
                        else {
                            return Err(format!(
                                "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must pass public key `pk` from `{kem_var}.keygen()` (NEVER `sk` or other value; got `{}`)",
                                format_expr_compact(&args[0].value.node)
                            ));
                        };
                        next_id += 1;
                        let enc_id = next_id;
                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                let Pattern::Ident(ck) = &ps[0] else {
                                    return Err(format!(
                                        "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must bind `c_kem` identifier"
                                    ));
                                };
                                env.insert(
                                    ck.clone(),
                                    DemRedVal::CKem {
                                        keygen_id: kg_id,
                                        encaps_id: enc_id,
                                    },
                                );
                                match &ps[1] {
                                    Pattern::Ident(ss) => {
                                        if ss == ck {
                                            return Err(format!(
                                                "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must bind distinct `(c_kem, ss)`"
                                            ));
                                        }
                                        env.insert(
                                            ss.clone(),
                                            DemRedVal::KemSs {
                                                keygen_id: kg_id,
                                                encaps_id: enc_id,
                                            },
                                        );
                                    }
                                    Pattern::Wildcard => {}
                                    _ => {
                                        return Err(format!(
                                            "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` has invalid shared-secret pattern"
                                        ));
                                    }
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must destructure `(c_kem, ss)`"
                                ));
                            }
                        }
                        continue;
                    }
                    if obj == &adv_var && field == "guess" {
                        let ids = match args.as_slice() {
                            [single] => match eval_dem_red_expr(&single.value.node, &env) {
                                Some(DemRedVal::ChallengeCt {
                                    keygen_id,
                                    encaps_id,
                                }) => Some((keygen_id, encaps_id)),
                                _ => None,
                            },
                            [a, b] => match (
                                eval_dem_red_expr(&a.value.node, &env),
                                eval_dem_red_expr(&b.value.node, &env),
                            ) {
                                (
                                    Some(DemRedVal::CKem {
                                        keygen_id,
                                        encaps_id,
                                    }),
                                    Some(DemRedVal::CDem),
                                ) => Some((keygen_id, encaps_id)),
                                _ => None,
                            },
                            _ => None,
                        };
                        let Some((keygen_id, encaps_id)) = ids else {
                            return Err(format!(
                                "HybridPKE DEM reduction `{reduction_name}` `{adv_var}.guess` must receive `(c_kem, c_dem)`"
                            ));
                        };
                        let Pattern::Ident(gv) = pattern else {
                            return Err(format!(
                                "HybridPKE DEM reduction `{reduction_name}` `{adv_var}.guess` must bind guess identifier"
                            ));
                        };
                        env.insert(
                            gv.clone(),
                            DemRedVal::Guess {
                                keygen_id,
                                encaps_id,
                            },
                        );
                        continue;
                    }
                    return Err(format!(
                        "HybridPKE DEM reduction `{reduction_name}` has unexpected call `{obj}.{field}(...)`"
                    ));
                }

                // Pure intermediate binding (e.g. `ct = (c_kem, c_dem)`).
                if let Pattern::Ident(v) = pattern
                    && let Some(val) = eval_dem_red_expr(&source.node, &env)
                {
                    env.insert(v.clone(), val);
                } else {
                    return Err(format!(
                        "HybridPKE DEM reduction `{reduction_name}` has unsupported binding `{}`",
                        format_expr_compact(&source.node)
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                if !matches!(
                    eval_dem_red_expr(&expr.node, &env),
                    Some(DemRedVal::Guess { .. })
                ) {
                    return Err(format!(
                        "HybridPKE DEM reduction `{reduction_name}` must return adversary guess `b2` from `{adv_var}.guess((c_kem, c_dem))`, found `{}`",
                        format_expr_compact(&expr.node)
                    ));
                }
                returned_guess = true;
            }
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE DEM reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }

    if !returned_guess {
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}` missing return statement"
        ));
    }
    Ok(())
}
