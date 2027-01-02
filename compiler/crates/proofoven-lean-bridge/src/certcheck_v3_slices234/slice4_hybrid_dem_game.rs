use super::slice2_mac_lower::eval_const_bits_expr;
use crate::certcheck_v3_bridge::{extract_assumption_real_ideal, normalize_assumption_name, stmts_eq_ignore_span};
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{Expr, Pattern, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

/// DEEP-KRN-05: Recognize real KEM & DEM cryptographic indistinguishability assumption names
/// (rejects arbitrary vacuous names like `TRIVIAL_K(K)` / `TRIVIAL_D(D)`!).
pub(super) fn is_valid_kem_assumption_base(base: &str) -> bool {
    matches!(
        base,
        "IND_CPA" | "IND_CCA" | "IND_CCA1" | "IND_CCA2" | "KEM_IND_CPA" | "KEM_IND_CCA" | "KEM_IND"
    )
}

pub(super) fn is_valid_dem_assumption_base(base: &str) -> bool {
    matches!(
        base,
        "OT_IND"
            | "IND_OT"
            | "ONE_TIME_IND"
            | "IND_CPA"
            | "IND_CCA"
            | "IND_CCA2"
            | "IND_EAV"
            | "DEM_IND"
            | "AEAD_IND"
            | "IND_OT_CPA"
            | "IND_OT_CCA"
    )
}

/// G1: Reject custom `assumption Foo(...): game Real: ... game Ideal: ...` whose `Real` and
/// `Ideal` games are span-free structurally identical (NEVER `format!("{:?}", s.node)` on
/// `Spanned` ASTs!).
pub(super) fn assumption_is_trivially_vacuous(decls: &[&Spanned<TopDecl>], assump_base: &str) -> bool {
    let want_norm = normalize_assumption_name(assump_base);
    for d in decls {
        if let TopDecl::Assumption { name, games, .. } = &d.node {
            if normalize_assumption_name(name) == want_norm {
                match extract_assumption_real_ideal(games) {
                    Ok((Some(rb), Some(ib))) => {
                        if stmts_eq_ignore_span(rb, ib) {
                            return true;
                        }
                    }
                    Err(_) => {
                        // Opus R2-2: Duplicate game names inside an assumption fail closed!
                        return true;
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DemMsgChoice {
    Msg0,
    Msg1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DemGameVal {
    Key(usize),
    FreshBits(usize),
    Msg0(usize),
    Msg1(usize),
    Enc {
        key_id: usize,
        choose_id: usize,
        msg_kind: DemMsgChoice,
    },
    UniformCt(usize),
    NonChallenge,
    Guess {
        ct_prov: Box<DemGameVal>,
        chose_before_guess: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DemGameChallengeKind {
    EncryptMsg0,
    EncryptMsg1,
    UniformRandom,
}

/// RT2-1-1: SSA per-variable value-provenance checker for local DEM assumptions (`OT_IND(D)`).
/// Every variable's provenance is captured immutably at call sites (`A.choose()`, `D.encrypt()`,
/// `A.guess()`), so dead post-guess `D.encrypt(k, m0/m1)` or variable overwrites can NEVER
/// retroactively alter the returned adversary guess provenance!
fn validate_dem_ind_game(
    game_name: &str,
    dem_param: &str,
    adv_param: &str,
    body: &[Spanned<Stmt>],
    decls: &[&Spanned<TopDecl>],
) -> Result<DemGameChallengeKind, String> {
    let mut env: BTreeMap<String, DemGameVal> = BTreeMap::new();
    let mut next_id = 0usize;
    let mut has_choose = false;
    let mut leaked_key_ids: BTreeSet<usize> = BTreeSet::new();
    let mut used_as_enc_key_ids: BTreeSet<usize> = BTreeSet::new();
    let mut returned_kind: Option<DemGameChallengeKind> = None;

    for sp in body {
        if returned_kind.is_some() {
            return Err(format!(
                "DEM assumption game `{game_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            Stmt::Sample {
                pattern: Pattern::Ident(v),
                dist,
                ..
            } => {
                let bits = match &dist.node {
                    Expr::Call { callee, args, .. }
                        if matches!(&callee.node, Expr::Ident(n) if n == "Bits")
                            && args.len() == 1 =>
                    {
                        eval_const_bits_expr(&args[0].value.node, decls)
                    }
                    _ => None,
                };
                if bits.is_some_and(|b| b >= 128) {
                    next_id += 1;
                    env.insert(v.clone(), DemGameVal::FreshBits(next_id));
                } else if matches!(
                    &dist.node,
                    Expr::Field { base, field }
                        if matches!(&base.node, Expr::Ident(o) if o == dem_param)
                            && matches!(field.as_str(), "Key" | "KeySpace")
                ) {
                    next_id += 1;
                    env.insert(v.clone(), DemGameVal::Key(next_id));
                } else if matches!(
                    &dist.node,
                    Expr::Field { base, field }
                        if matches!(&base.node, Expr::Ident(o) if o == dem_param)
                            && matches!(field.as_str(), "Ciphertext" | "CtSpace")
                ) {
                    next_id += 1;
                    env.insert(v.clone(), DemGameVal::UniformCt(next_id));
                } else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` sample must be `Bits(n)` with n >= 128 (or `{dem_param}.Key`), found `{}`",
                        format_expr_compact(&dist.node)
                    ));
                }
            }
            Stmt::Recv {
                pattern, source, ..
            }
            | Stmt::Assign {
                pattern,
                value: source,
                ..
            } => {
                // Pure alias binding preserves immutable SSA provenance.
                if let (Pattern::Ident(dst), Expr::Ident(src)) = (pattern, &source.node) {
                    let val = env
                        .get(src)
                        .cloned()
                        .unwrap_or(DemGameVal::NonChallenge);
                    env.insert(dst.clone(), val);
                    continue;
                }
                let Expr::Call { callee, args, .. } = &source.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` has unsupported statement `{}`",
                        format_expr_compact(&source.node)
                    ));
                };
                let Expr::Field { base, field } = &callee.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` expects method call, found `{}`",
                        format_expr_compact(&source.node)
                    ));
                };
                let Expr::Ident(obj) = &base.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` expects identifier receiver"
                    ));
                };
                if obj == dem_param && field == "keygen" && args.is_empty() {
                    if let Pattern::Ident(v) = pattern {
                        next_id += 1;
                        env.insert(v.clone(), DemGameVal::Key(next_id));
                    } else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` keygen must bind identifier"
                        ));
                    }
                } else if obj == adv_param && field == "choose" {
                    if !args.is_empty() {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{adv_param}.choose()` must take 0 arguments (cannot leak secret key)"
                        ));
                    }
                    match pattern {
                        Pattern::Tuple(ps) if ps.len() == 2 => {
                            if let (Pattern::Ident(m0), Pattern::Ident(m1)) = (&ps[0], &ps[1]) {
                                if m0 == m1 {
                                    return Err(format!(
                                        "DEM assumption game `{game_name}` `{adv_param}.choose()` must bind two distinct messages"
                                    ));
                                }
                                next_id += 1;
                                let cid = next_id;
                                env.insert(m0.clone(), DemGameVal::Msg0(cid));
                                env.insert(m1.clone(), DemGameVal::Msg1(cid));
                                has_choose = true;
                            } else {
                                return Err(format!(
                                    "DEM assumption game `{game_name}` `{adv_param}.choose()` must bind message identifiers"
                                ));
                            }
                        }
                        _ => {
                            return Err(format!(
                                "DEM assumption game `{game_name}` `{adv_param}.choose()` must return `(m0, m1)`"
                            ));
                        }
                    }
                } else if obj == dem_param && field == "encrypt" && args.len() == 2 {
                    let Pattern::Ident(cv) = pattern else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{dem_param}.encrypt` must bind ciphertext identifier"
                        ));
                    };
                    let key_id = match &args[0].value.node {
                        Expr::Ident(k) => match env.get(k) {
                            Some(DemGameVal::Key(kid)) | Some(DemGameVal::FreshBits(kid)) => {
                                Some(*kid)
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    let Some(kid) = key_id else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{dem_param}.encrypt` must use a freshly sampled `>= 128`-bit key"
                        ));
                    };
                    used_as_enc_key_ids.insert(kid);
                    let enc_val = match &args[1].value.node {
                        Expr::Ident(m) => match env.get(m) {
                            Some(DemGameVal::Msg0(cid)) => DemGameVal::Enc {
                                key_id: kid,
                                choose_id: *cid,
                                msg_kind: DemMsgChoice::Msg0,
                            },
                            Some(DemGameVal::Msg1(cid)) => DemGameVal::Enc {
                                key_id: kid,
                                choose_id: *cid,
                                msg_kind: DemMsgChoice::Msg1,
                            },
                            _ => DemGameVal::NonChallenge,
                        },
                        _ => DemGameVal::NonChallenge,
                    };
                    env.insert(cv.clone(), enc_val);
                } else if obj == adv_param && matches!(field.as_str(), "guess" | "distinguish") {
                    if args.len() != 1 {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{adv_param}.{field}` expects 1 ciphertext argument"
                        ));
                    }
                    let Pattern::Ident(gv) = pattern else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{adv_param}.{field}` must bind guess identifier"
                        ));
                    };
                    // Capture argument's SSA provenance AT THIS EXACT CALL SITE!
                    let arg_prov = match &args[0].value.node {
                        Expr::Ident(v) => match env.get(v) {
                            Some(DemGameVal::FreshBits(id)) => {
                                leaked_key_ids.insert(*id);
                                if used_as_enc_key_ids.contains(id) {
                                    DemGameVal::NonChallenge
                                } else {
                                    DemGameVal::UniformCt(*id)
                                }
                            }
                            Some(DemGameVal::Key(id)) => {
                                leaked_key_ids.insert(*id);
                                DemGameVal::NonChallenge
                            }
                            Some(other) => other.clone(),
                            None => DemGameVal::NonChallenge,
                        },
                        _ => DemGameVal::NonChallenge,
                    };
                    env.insert(
                        gv.clone(),
                        DemGameVal::Guess {
                            ct_prov: Box::new(arg_prov),
                            chose_before_guess: has_choose,
                        },
                    );
                } else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` has unsupported call `{obj}.{field}(...)`"
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                let Expr::Ident(ret_var) = &expr.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` must return adversary guess variable, found `{}`",
                        format_expr_compact(&expr.node)
                    ));
                };
                let Some(DemGameVal::Guess {
                    ct_prov,
                    chose_before_guess,
                }) = env.get(ret_var)
                else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` returns `{ret_var}` which is not an adversary guess from `{adv_param}.guess(c)`"
                    ));
                };
                if !*chose_before_guess {
                    return Err(format!(
                        "DEM assumption game `{game_name}` calls `{adv_param}.guess(...)` before `{adv_param}.choose()`"
                    ));
                }
                let kind = match ct_prov.as_ref() {
                    DemGameVal::Enc {
                        key_id,
                        msg_kind,
                        ..
                    } => {
                        if leaked_key_ids.contains(key_id) {
                            return Err(format!(
                                "DEM assumption game `{game_name}` leaked its encryption key to `{adv_param}`"
                            ));
                        }
                        match msg_kind {
                            DemMsgChoice::Msg0 => DemGameChallengeKind::EncryptMsg0,
                            DemMsgChoice::Msg1 => DemGameChallengeKind::EncryptMsg1,
                        }
                    }
                    DemGameVal::UniformCt(_) => DemGameChallengeKind::UniformRandom,
                    _ => {
                        return Err(format!(
                            "DEM assumption game `{game_name}` passed non-challenge ciphertext to `{adv_param}.guess(...)` (must be `{dem_param}.encrypt(k, m0/m1)` or fresh uniform `Bits(>=128)`)"
                        ));
                    }
                };
                returned_kind = Some(kind);
            }
            other => {
                return Err(format!(
                    "unsupported statement in DEM assumption game `{game_name}`: {other:?}"
                ));
            }
        }
    }

    returned_kind.ok_or_else(|| {
        format!("DEM assumption game `{game_name}` missing return statement")
    })
}

/// G1 / RT2-1-1: Semantically validate any locally-declared DEM assumption (e.g. `assumption OT_IND(D):`).
pub(super) fn validate_local_dem_assumption(
    decls: &[&Spanned<TopDecl>],
    dem_base: &str,
) -> Result<(), String> {
    let want_norm = normalize_assumption_name(dem_base);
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
                    "local DEM assumption `{name}` has unexpected top-level body statements"
                ));
            }
            let dem_param = params
                .first()
                .map(|p| p.name.as_str())
                .ok_or_else(|| format!("local DEM assumption `{name}` missing DEM parameter"))?;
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
                            "local DEM assumption `{name}` declares duplicate game `{gname}` (case-insensitive collision)"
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
                    "local DEM assumption `{name}` must define both `game Real` and `game Ideal`"
                ));
            };
            if stmts_eq_ignore_span(r_body, i_body) {
                return Err(format!(
                    "local DEM assumption `{name}` is vacuous (`Real` and `Ideal` games are identical)"
                ));
            }
            let r_kind = validate_dem_ind_game("Real", dem_param, r_adv, r_body, decls)?;
            let i_kind = validate_dem_ind_game("Ideal", dem_param, i_adv, i_body, decls)?;
            let distinguishes = matches!(
                (r_kind, i_kind),
                (
                    DemGameChallengeKind::EncryptMsg0,
                    DemGameChallengeKind::EncryptMsg1
                ) | (
                    DemGameChallengeKind::EncryptMsg1,
                    DemGameChallengeKind::EncryptMsg0
                ) | (
                    DemGameChallengeKind::EncryptMsg0 | DemGameChallengeKind::EncryptMsg1,
                    DemGameChallengeKind::UniformRandom
                ) | (
                    DemGameChallengeKind::UniformRandom,
                    DemGameChallengeKind::EncryptMsg0 | DemGameChallengeKind::EncryptMsg1
                )
            );
            if !distinguishes {
                return Err(format!(
                    "local DEM assumption `{name}` does not distinguish `D.encrypt(k, m0)` from `D.encrypt(k, m1)` (or uniform random)"
                ));
            }
        }
    }
    Ok(())
}
