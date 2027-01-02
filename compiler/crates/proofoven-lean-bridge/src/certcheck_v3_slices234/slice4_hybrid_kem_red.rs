use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt, TopDecl, UnaryOp};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KemRedVal {
    Pk,
    CKem,
    Ss,
    Msg0(usize),
    Msg1(usize),
    Coin(usize),
    SelectedMsg {
        coin_id: usize,
        choose_id: usize,
    },
    CDem {
        coin_id: usize,
        choose_id: usize,
    },
    ChallengeCt {
        coin_id: usize,
        choose_id: usize,
    },
    Guess {
        coin_id: usize,
        choose_id: usize,
    },
    WinBit {
        coin_id: usize,
        choose_id: usize,
    },
}

fn eval_kem_red_expr(
    expr: &Expr,
    env: &BTreeMap<String, KemRedVal>,
) -> Option<KemRedVal> {
    match expr {
        Expr::Ident(v) => env.get(v).copied(),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let coin_id = match &cond.node {
                Expr::Ident(v) => match env.get(v) {
                    Some(KemRedVal::Coin(bid)) => Some(*bid),
                    _ => None,
                },
                Expr::Unary {
                    op: UnaryOp::Not,
                    expr: inner,
                } => match &inner.node {
                    Expr::Ident(v) => match env.get(v) {
                        Some(KemRedVal::Coin(bid)) => Some(*bid),
                        _ => None,
                    },
                    _ => None,
                },
                Expr::Binary {
                    op: BinOp::Eq | BinOp::Ne,
                    lhs,
                    rhs,
                } => {
                    let coin_of = |e: &Expr| match e {
                        Expr::Ident(v) => match env.get(v) {
                            Some(KemRedVal::Coin(bid)) => Some(*bid),
                            _ => None,
                        },
                        _ => None,
                    };
                    let is_bit_lit = |e: &Expr| matches!(e, Expr::Int(0 | 1) | Expr::Bool(_));
                    if let Some(bid) = coin_of(&lhs.node)
                        && is_bit_lit(&rhs.node)
                    {
                        Some(bid)
                    } else if let Some(bid) = coin_of(&rhs.node)
                        && is_bit_lit(&lhs.node)
                    {
                        Some(bid)
                    } else {
                        None
                    }
                }
                _ => None,
            }?;
            let tv = eval_kem_red_expr(&then_expr.node, env)?;
            let ev = eval_kem_red_expr(&else_expr.node, env)?;
            match (tv, ev) {
                (KemRedVal::Msg0(c1), KemRedVal::Msg1(c2))
                | (KemRedVal::Msg1(c1), KemRedVal::Msg0(c2))
                    if c1 == c2 =>
                {
                    Some(KemRedVal::SelectedMsg {
                        coin_id,
                        choose_id: c1,
                    })
                }
                _ => None,
            }
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = eval_kem_red_expr(&elems[0].node, env)?;
            let b = eval_kem_red_expr(&elems[1].node, env)?;
            if let (
                KemRedVal::CKem,
                KemRedVal::CDem {
                    coin_id,
                    choose_id,
                },
            ) = (a, b)
            {
                Some(KemRedVal::ChallengeCt { coin_id, choose_id })
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let l = eval_kem_red_expr(&lhs.node, env)?;
            let r = eval_kem_red_expr(&rhs.node, env)?;
            match (l, r) {
                (
                    KemRedVal::Guess {
                        coin_id: id1,
                        choose_id,
                    },
                    KemRedVal::Coin(id2),
                )
                | (
                    KemRedVal::Coin(id2),
                    KemRedVal::Guess {
                        coin_id: id1,
                        choose_id,
                    },
                ) if id1 == id2 => Some(KemRedVal::WinBit {
                    coin_id: id1,
                    choose_id,
                }),
                _ => None,
            }
        }
        _ => None,
    }
}

/// DEEP-KRN-04 / G4 / RT2-1-2: Instance-ID provenance verification for Slice 4 `R_KEM(A)`
/// (`for IND_CPA(K)`):
/// - Calls `(m0, m1) <- A.choose(pk)` using challenge `pk` (assigns `choose_id`),
/// - Samples `b <-$ Bool` (assigns unique `coin_id`),
/// - Computes `c_dem <- D.encrypt(ss, if b then m1 else m0)` requiring matching `choose_id` and
///   recording `coin_id`,
/// - Calls `b2 <- A.guess((c_kem, c_dem))` propagating `(coin_id, choose_id)` into `Guess`,
/// - Returns `b2 == b` proving `b2`'s `coin_id` equals `b`'s `coin_id` (rejects two-coin `b1`/`b_fresh`!).
pub(super) fn validate_hybrid_kem_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assump: &str,
    dem_var: &str,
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
            "HybridPKE KEM reduction `{reduction_name}` not found in module scope"
        ));
    };
    if let Some(ra) = red_assump {
        if ra != expected_assump {
            return Err(format!(
                "HybridPKE KEM reduction `{reduction_name}` targets `{ra}`, expected `{expected_assump}`"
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
                "HybridPKE KEM reduction `{reduction_name}` missing `distinguish(pk, c_kem, ss)` method"
            ));
        }
        return Err(format!(
            "HybridPKE KEM reduction `{reduction_name}` must define `distinguish(pk, c_kem, ss)`"
        ));
    };
    if dist_params.len() != 3 {
        return Err(format!(
            "HybridPKE KEM reduction `{reduction_name}.distinguish` expects 3 parameters `(pk, c_kem, ss)`, got {}",
            dist_params.len()
        ));
    }

    let mut env: BTreeMap<String, KemRedVal> = BTreeMap::new();
    env.insert(dist_params[0].name.clone(), KemRedVal::Pk);
    env.insert(dist_params[1].name.clone(), KemRedVal::CKem);
    env.insert(dist_params[2].name.clone(), KemRedVal::Ss);

    let mut next_id = 0usize;
    let mut returned_win = false;

    for sp in stmts {
        if returned_win {
            return Err(format!(
                "HybridPKE KEM reduction `{reduction_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            Stmt::Sample {
                pattern: Pattern::Ident(v),
                dist,
                ..
            } => {
                let is_bool = matches!(&dist.node, Expr::Ident(n) if n == "Bool")
                    || matches!(
                        &dist.node,
                        Expr::Call { callee, args, .. }
                            if matches!(&callee.node, Expr::Ident(n) if n == "Bits")
                                && args.len() == 1
                                && matches!(args[0].value.node, Expr::Int(1))
                    );
                if !is_bool {
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` must sample coin `b <-$ Bool`, found `{}`",
                        format_expr_compact(&dist.node)
                    ));
                }
                next_id += 1;
                env.insert(v.clone(), KemRedVal::Coin(next_id));
            }
            Stmt::Recv {
                pattern, source, ..
            }
            | Stmt::Assign {
                pattern,
                value: source,
                ..
            } => {
                if let Expr::Call { callee, args, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && let Expr::Ident(obj) = &base.node
                {
                    if obj == &adv_var && field == "choose" {
                        let pk_ok = args.len() == 1
                            && eval_kem_red_expr(&args[0].value.node, &env) == Some(KemRedVal::Pk);
                        if !pk_ok {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` must call `{adv_var}.choose(pk)` with challenge `pk`"
                            ));
                        }
                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                if let (Pattern::Ident(m0), Pattern::Ident(m1)) = (&ps[0], &ps[1]) {
                                    if m0 == m1 {
                                        return Err(format!(
                                            "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.choose(pk)` must bind distinct `(m0, m1)`"
                                        ));
                                    }
                                    next_id += 1;
                                    let cid = next_id;
                                    env.insert(m0.clone(), KemRedVal::Msg0(cid));
                                    env.insert(m1.clone(), KemRedVal::Msg1(cid));
                                    continue;
                                }
                            }
                            _ => {}
                        }
                        return Err(format!(
                            "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.choose(pk)` must bind `(m0, m1)`"
                        ));
                    }
                    if obj == dem_var && field == "encrypt" && args.len() == 2 {
                        let k_ok =
                            eval_kem_red_expr(&args[0].value.node, &env) == Some(KemRedVal::Ss);
                        let m_val = eval_kem_red_expr(&args[1].value.node, &env);
                        if !k_ok {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{dem_var}.encrypt` must use challenge shared secret `ss`"
                            ));
                        }
                        let Some(KemRedVal::SelectedMsg { coin_id, choose_id }) = m_val else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{dem_var}.encrypt` must encrypt bit-selected message `if b then m1 else m0` using matched `(m0, m1)` from `{adv_var}.choose(pk)`"
                            ));
                        };
                        let Pattern::Ident(cv) = pattern else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{dem_var}.encrypt` must bind ciphertext identifier"
                            ));
                        };
                        env.insert(cv.clone(), KemRedVal::CDem { coin_id, choose_id });
                        continue;
                    }
                    if obj == &adv_var && field == "guess" {
                        let ct_ids = match args.as_slice() {
                            [single] => match eval_kem_red_expr(&single.value.node, &env) {
                                Some(KemRedVal::ChallengeCt { coin_id, choose_id }) => {
                                    Some((coin_id, choose_id))
                                }
                                _ => None,
                            },
                            [a, b] => match (
                                eval_kem_red_expr(&a.value.node, &env),
                                eval_kem_red_expr(&b.value.node, &env),
                            ) {
                                (
                                    Some(KemRedVal::CKem),
                                    Some(KemRedVal::CDem { coin_id, choose_id }),
                                ) => Some((coin_id, choose_id)),
                                _ => None,
                            },
                            _ => None,
                        };
                        let Some((coin_id, choose_id)) = ct_ids else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.guess` must receive `(c_kem, c_dem)`"
                            ));
                        };
                        let Pattern::Ident(gv) = pattern else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.guess` must bind guess identifier"
                            ));
                        };
                        env.insert(gv.clone(), KemRedVal::Guess { coin_id, choose_id });
                        continue;
                    }
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` has unexpected call `{obj}.{field}(...)`"
                    ));
                }

                // Pure intermediate binding (e.g. `m_b = if b then m1 else m0`, `ct = (c_kem, c_dem)`, `win = b2 == b`).
                if let Pattern::Ident(v) = pattern
                    && let Some(val) = eval_kem_red_expr(&source.node, &env)
                {
                    env.insert(v.clone(), val);
                } else {
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` has unsupported binding `{}`",
                        format_expr_compact(&source.node)
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                if !matches!(
                    eval_kem_red_expr(&expr.node, &env),
                    Some(KemRedVal::WinBit { .. })
                ) {
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` must return `b2 == b` comparing adversary guess against the SAME sampled coin `b` used in `{dem_var}.encrypt`, found `{}`",
                        format_expr_compact(&expr.node)
                    ));
                }
                returned_win = true;
            }
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE KEM reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }

    if !returned_win {
        return Err(format!(
            "HybridPKE KEM reduction `{reduction_name}` missing valid return statement"
        ));
    }
    Ok(())
}
