use super::slice2_mac_lower::eval_const_bits_expr;
use crate::certcheck_v3_bridge::{check_no_invalid_stdlib_notion_shadowing, normalize_assumption_name, stmts_eq_ignore_span};
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{Expr, Pattern, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KemGameSsKind {
    Real,
    Random,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KemGameVal {
    Pk(usize),
    Sk(usize),
    CKem { keygen_id: usize, encaps_id: usize },
    SsReal { keygen_id: usize, encaps_id: usize },
    SsRand(usize),
    Out { ss_kind: KemGameSsKind },
    Other,
}

/// G1 / RT2-1-1: Semantically validate any locally-declared KEM assumption (e.g. local
/// `assumption IND_CPA(K)` shadowing stdlib `IND_CPA`) using SSA call-site provenance tracking.
/// Rejects vacuous `return false`, dead post-guess `K.encaps`/`Sample`, and mismatched
/// `(pk1, c_kem2, ss)` tuples!
pub(super) fn validate_local_kem_assumption(
    decls: &[&Spanned<TopDecl>],
    kem_base: &str,
) -> Result<(), String> {
    check_no_invalid_stdlib_notion_shadowing(decls, kem_base)?;
    let want_norm = normalize_assumption_name(kem_base);
    for d in decls {
        if let TopDecl::Assumption {
            name,
            params,
            body,
            games,
            ..
        } = &d.node
        {
            if normalize_assumption_name(name) != want_norm {
                continue;
            }
            if !body.is_empty() {
                return Err(format!(
                    "local KEM assumption `{name}` shadows stdlib `{kem_base}` with unexpected body statements"
                ));
            }
            let kem_param = params
                .first()
                .map(|p| p.name.as_str())
                .ok_or_else(|| format!("local KEM assumption `{name}` missing KEM parameter"))?;
            let mut seen_game_names: BTreeSet<String> = BTreeSet::new();
            let mut real_game: Option<(&str, &[Spanned<Stmt>])> = None;
            let mut ideal_game: Option<(&str, &[Spanned<Stmt>])> = None;
            for g in games {
                if let TopDecl::Game {
                    name: gname,
                    params: gparams,
                    body: gbody,
                    ..
                } = &g.node
                {
                    let low = gname.to_ascii_lowercase();
                    if !seen_game_names.insert(low.clone()) {
                        return Err(format!(
                            "local KEM assumption `{name}` declares duplicate game `{gname}` (case-insensitive collision)"
                        ));
                    }
                    let adv = gparams
                        .first()
                        .map(|p| p.name.as_str())
                        .unwrap_or("A");
                    if low == "real" {
                        real_game = Some((adv, gbody.as_slice()));
                    } else if low == "ideal" {
                        ideal_game = Some((adv, gbody.as_slice()));
                    }
                }
            }
            let (Some((r_adv, r_body)), Some((i_adv, i_body))) = (real_game, ideal_game) else {
                return Err(format!(
                    "local KEM assumption `{name}` shadows stdlib `{kem_base}` without both `Real` and `Ideal` games"
                ));
            };
            if stmts_eq_ignore_span(r_body, i_body) {
                return Err(format!(
                    "local KEM assumption `{name}` shadows stdlib `{kem_base}` with identical vacuous `Real`/`Ideal` games"
                ));
            }

            let check_kem_game =
                |gname: &str, adv: &str, stmts: &[Spanned<Stmt>]| -> Result<KemGameSsKind, String> {
                    let mut env: BTreeMap<String, KemGameVal> = BTreeMap::new();
                    let mut next_id = 0usize;
                    let mut returned_kind: Option<KemGameSsKind> = None;

                    for sp in stmts {
                        if returned_kind.is_some() {
                            return Err(format!(
                                "local KEM assumption `{name}.{gname}` has unreachable statement after return"
                            ));
                        }
                        match &sp.node {
                            Stmt::Sample {
                                pattern: Pattern::Ident(v),
                                dist,
                                ..
                            } => {
                                let valid_ss_dist = match &dist.node {
                                    Expr::Call { callee, args, .. }
                                        if matches!(&callee.node, Expr::Ident(n) if n == "Bits")
                                            && args.len() == 1 =>
                                    {
                                        eval_const_bits_expr(&args[0].value.node, decls)
                                            .is_some_and(|b| b >= 128)
                                    }
                                    Expr::Field { base, field }
                                        if matches!(&base.node, Expr::Ident(o) if o == kem_param)
                                            && matches!(field.as_str(), "SharedSecret" | "Key") =>
                                    {
                                        true
                                    }
                                    _ => false,
                                };
                                if !valid_ss_dist {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` samples invalid shared-secret distribution `{}`",
                                        format_expr_compact(&dist.node)
                                    ));
                                }
                                next_id += 1;
                                env.insert(v.clone(), KemGameVal::SsRand(next_id));
                            }
                            Stmt::Recv {
                                pattern, source, ..
                            }
                            | Stmt::Assign {
                                pattern,
                                value: source,
                                ..
                            } => {
                                if let (Pattern::Ident(dst), Expr::Ident(src)) =
                                    (pattern, &source.node)
                                {
                                    let val = env.get(src).copied().unwrap_or(KemGameVal::Other);
                                    env.insert(dst.clone(), val);
                                    continue;
                                }
                                let Expr::Call { callee, args, .. } = &source.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` has unsupported statement"
                                    ));
                                };
                                let Expr::Field { base, field } = &callee.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` expects method call"
                                    ));
                                };
                                let Expr::Ident(obj) = &base.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` expects ident receiver"
                                    ));
                                };
                                if obj == kem_param && field == "keygen" && args.is_empty() {
                                    if let Pattern::Tuple(ps) = pattern
                                        && ps.len() == 2
                                        && let Pattern::Ident(pk) = &ps[0]
                                    {
                                        next_id += 1;
                                        let kg_id = next_id;
                                        env.insert(pk.clone(), KemGameVal::Pk(kg_id));
                                        if let Pattern::Ident(sk) = &ps[1] {
                                            if sk == pk {
                                                return Err(format!(
                                                    "local KEM assumption `{name}.{gname}` `{kem_param}.keygen()` must bind distinct `(pk, sk)`"
                                                ));
                                            }
                                            env.insert(sk.clone(), KemGameVal::Sk(kg_id));
                                        }
                                    } else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{kem_param}.keygen()` must bind `(pk, sk)`"
                                        ));
                                    }
                                } else if obj == kem_param
                                    && matches!(field.as_str(), "encaps" | "encapsulate")
                                    && args.len() == 1
                                {
                                    let Some(KemGameVal::Pk(kg_id)) = (match &args[0].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    }) else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{kem_param}.{field}` must pass `pk` from `{kem_param}.keygen()`"
                                        ));
                                    };
                                    if let Pattern::Tuple(ps) = pattern
                                        && ps.len() == 2
                                        && let (Pattern::Ident(ck), Pattern::Ident(ss)) =
                                            (&ps[0], &ps[1])
                                        && ck != ss
                                    {
                                        next_id += 1;
                                        let enc_id = next_id;
                                        env.insert(
                                            ck.clone(),
                                            KemGameVal::CKem {
                                                keygen_id: kg_id,
                                                encaps_id: enc_id,
                                            },
                                        );
                                        env.insert(
                                            ss.clone(),
                                            KemGameVal::SsReal {
                                                keygen_id: kg_id,
                                                encaps_id: enc_id,
                                            },
                                        );
                                    } else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{kem_param}.{field}` must bind distinct `(c_kem, ss)`"
                                        ));
                                    }
                                } else if obj == adv
                                    && matches!(field.as_str(), "distinguish" | "guess")
                                    && args.len() == 3
                                {
                                    let Pattern::Ident(ov) = pattern else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{adv}.{field}` must bind output identifier"
                                        ));
                                    };
                                    let a0 = match &args[0].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    };
                                    let a1 = match &args[1].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    };
                                    let a2 = match &args[2].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    };
                                    let out_val = match (a0, a1, a2) {
                                        (
                                            Some(KemGameVal::Pk(kg0)),
                                            Some(KemGameVal::CKem {
                                                keygen_id: kg1,
                                                encaps_id: enc1,
                                            }),
                                            Some(KemGameVal::SsReal {
                                                keygen_id: kg2,
                                                encaps_id: enc2,
                                            }),
                                        ) if kg0 == kg1 && kg0 == kg2 && enc1 == enc2 => {
                                            KemGameVal::Out {
                                                ss_kind: KemGameSsKind::Real,
                                            }
                                        }
                                        (
                                            Some(KemGameVal::Pk(kg0)),
                                            Some(KemGameVal::CKem { keygen_id: kg1, .. }),
                                            Some(KemGameVal::SsRand(_)),
                                        ) if kg0 == kg1 => KemGameVal::Out {
                                            ss_kind: KemGameSsKind::Random,
                                        },
                                        _ => KemGameVal::Other,
                                    };
                                    env.insert(ov.clone(), out_val);
                                } else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` has unsupported call `{obj}.{field}(...)`"
                                    ));
                                }
                            }
                            Stmt::Return(Some(expr)) => {
                                let Expr::Ident(ret_var) = &expr.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` must return adversary output variable"
                                    ));
                                };
                                let Some(KemGameVal::Out { ss_kind }) = env.get(ret_var).copied()
                                else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` returns `{ret_var}` which is not a valid `{adv}.distinguish(pk, c_kem, ss)` result with matched `(pk, c_kem, ss)` provenance"
                                    ));
                                };
                                returned_kind = Some(ss_kind);
                            }
                            other => {
                                return Err(format!(
                                    "unsupported statement in local KEM assumption `{name}.{gname}`: {other:?}"
                                ));
                            }
                        }
                    }
                    returned_kind.ok_or_else(|| {
                        format!(
                            "local KEM assumption `{name}.{gname}` missing return statement"
                        )
                    })
                };

            let r_real = check_kem_game("Real", r_adv, r_body)?;
            let i_real = check_kem_game("Ideal", i_adv, i_body)?;
            if r_real == i_real {
                return Err(format!(
                    "local KEM assumption `{name}` does not distinguish real `ss` from fresh random `ss'`"
                ));
            }
        }
    }
    Ok(())
}
