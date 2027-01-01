use super::types::{loop_bound_var, GameStmt};
use super::vars::{expr_free_vars, stmts_has_opaque_env_effect, stmts_writes};
use crate::crypto_expr::{extract_canonical_key_pair_id, has_sample, CryptoExpr, CryptoUnOp};
use std::collections::{BTreeMap, BTreeSet};

/// Returns `true` iff `s` contains the key-pair provenance tag `"$kp$"` (`RT3-2-1`).
pub fn contains_kp_tag(s: &str) -> bool {
    s.contains("$kp$")
}

fn is_canonical_keygen_fn(fn_name: &str) -> bool {
    matches!(
        fn_name,
        "keygen" | "kem_keygen" | "pke_keygen" | "tdp_keygen"
    )
}

pub(super) fn kp_id_of_var(v: &str) -> Option<&str> {
    extract_canonical_key_pair_id("pk", v)
        .or_else(|| extract_canonical_key_pair_id("sk", v))
        .or_else(|| extract_canonical_key_pair_id("td", v))
}

/// Validate that any `GameStmt::Assign` targeting a `"$kp$"`-tagged identifier uses an exact
/// canonical role (`pk$kp$<id>` / `sk$kp$<id>` / `td$kp$<id>`) and pure keygen projection (`RT3-2-1`).
pub(super) fn valid_kp_assign(var: &str, expr: &CryptoExpr) -> bool {
    if !contains_kp_tag(var) {
        return true;
    }
    match expr {
        CryptoExpr::UnOp(CryptoUnOp::ProjFst, inner) => match inner.as_ref() {
            CryptoExpr::App(fn_name, _) => {
                extract_canonical_key_pair_id("pk", var).is_some()
                    && is_canonical_keygen_fn(fn_name)
                    && !has_sample(expr)
            }
            _ => false,
        },
        CryptoExpr::UnOp(CryptoUnOp::ProjSnd, inner) => match inner.as_ref() {
            CryptoExpr::App(fn_name, _) => {
                (extract_canonical_key_pair_id("sk", var).is_some()
                    || extract_canonical_key_pair_id("td", var).is_some())
                    && is_canonical_keygen_fn(fn_name)
                    && !has_sample(expr)
            }
            _ => false,
        },
        _ => false,
    }
}

pub(super) type KpActiveMap = BTreeMap<String, Option<(CryptoExpr, BTreeSet<String>)>>;

fn kp_taint_by_var(active: &mut KpActiveMap, mutated: &str) {
    for val in active.values_mut() {
        if let Some((_, fvs)) = val {
            if fvs.contains(mutated) {
                *val = None;
            }
        }
    }
}

fn kp_taint_by_vars(active: &KpActiveMap, mutated: &BTreeSet<String>) -> KpActiveMap {
    active
        .iter()
        .map(|(k, v)| match v {
            Some((e, fvs)) if fvs.iter().any(|fv| mutated.contains(fv)) => (k.clone(), None),
            Some((e, fvs)) => (k.clone(), Some((e.clone(), fvs.clone()))),
            None => (k.clone(), None),
        })
        .collect()
}

fn kp_taint_all(active: &KpActiveMap) -> KpActiveMap {
    active.keys().map(|k| (k.clone(), None)).collect()
}

fn kp_join_bindings(
    b1: &KpActiveMap,
    b2: &KpActiveMap,
    w1: &BTreeSet<String>,
    w2: &BTreeSet<String>,
    opaque1: bool,
    opaque2: bool,
) -> KpActiveMap {
    let mut keys: BTreeSet<&str> = BTreeSet::new();
    for k in b1.keys() {
        keys.insert(k.as_str());
    }
    for k in b2.keys() {
        keys.insert(k.as_str());
    }
    let mut out = KpActiveMap::new();
    for id in keys {
        let joined = match (b1.get(id), b2.get(id)) {
            (Some(Some((e1, fvs1))), Some(Some((e2, _)))) => {
                if e1 == e2 {
                    Some((e1.clone(), fvs1.clone()))
                } else {
                    None
                }
            }
            (Some(Some((e1, fvs1))), None) => {
                if opaque2 || fvs1.iter().any(|fv| w2.contains(fv)) {
                    None
                } else {
                    Some((e1.clone(), fvs1.clone()))
                }
            }
            (None, Some(Some((e2, fvs2)))) => {
                if opaque1 || fvs2.iter().any(|fv| w1.contains(fv)) {
                    None
                } else {
                    Some((e2.clone(), fvs2.clone()))
                }
            }
            _ => None,
        };
        out.insert(id.to_string(), joined);
    }
    out
}

fn kp_reads_bound(
    must_bound: &BTreeSet<String>,
    vars: &BTreeSet<String>,
    game_name: &str,
) -> Result<(), String> {
    for x in vars {
        if contains_kp_tag(x) && !must_bound.contains(x.as_str()) {
            return Err(format!(
                "game `{game_name}` reads unbound `$kp$`-tagged variable `{x}`"
            ));
        }
    }
    Ok(())
}

/// Forward path-sensitive `$kp$` key-pair provenance check mirroring
/// `GameIr.checkKpProvenanceStmts` 1-to-1 (`EXT-GW5-80`, `EXT-GW5-101`).
pub(super) fn check_kp_provenance_stmts(
    stmts: &[GameStmt],
    must_in: &BTreeSet<String>,
    maybe_in: &BTreeSet<String>,
    active_in: &KpActiveMap,
    loop_mutated: Option<(&BTreeSet<String>, bool)>,
    game_name: &str,
) -> Result<(BTreeSet<String>, BTreeSet<String>, KpActiveMap), String> {
    let mut must_bound = must_in.clone();
    let mut maybe_bound = maybe_in.clone();
    let mut active = active_in.clone();

    for stmt in stmts {
        match stmt {
            GameStmt::Assign { var, expr } => {
                kp_reads_bound(&must_bound, &expr_free_vars(expr), game_name)?;
                if contains_kp_tag(var) {
                    if !valid_kp_assign(var, expr) {
                        return Err(format!(
                            "game `{game_name}` illegally assigns `$kp$`-tagged variable `{var}` without canonical keygen projection"
                        ));
                    }
                    if maybe_bound.contains(var.as_str()) {
                        return Err(format!(
                            "game `{game_name}` illegally reassigns `$kp$`-tagged variable `{var}`"
                        ));
                    }
                    let Some(kp_id) = kp_id_of_var(var) else {
                        return Err(format!(
                            "game `{game_name}` has non-canonical `$kp$` variable `{var}`"
                        ));
                    };
                    let CryptoExpr::UnOp(CryptoUnOp::ProjFst | CryptoUnOp::ProjSnd, app_expr) =
                        expr
                    else {
                        return Err(format!(
                            "game `{game_name}` illegally assigns `$kp$` variable `{var}` without projection"
                        ));
                    };
                    let fvs = expr_free_vars(app_expr);
                    if let Some((muts, has_opq)) = loop_mutated {
                        if has_opq || fvs.iter().any(|fv| muts.contains(fv)) {
                            return Err(format!(
                                "game `{game_name}` illegally assigns `$kp$` variable `{var}` inside loop with mutated/opaque keygen dependency"
                            ));
                        }
                    }
                    match active.get(kp_id) {
                        None => {}
                        Some(Some((prev_e, _))) if prev_e == app_expr.as_ref() => {}
                        Some(Some(_)) => {
                            return Err(format!(
                                "game `{game_name}` has conflicting keygen expressions for `$kp${kp_id}`"
                            ));
                        }
                        Some(None) => {
                            return Err(format!(
                                "game `{game_name}` keygen dependency for `$kp${kp_id}` was mutated/tainted before assigning `{var}`"
                            ));
                        }
                    }
                    must_bound.insert(var.clone());
                    maybe_bound.insert(var.clone());
                    active.insert(kp_id.to_string(), Some((app_expr.as_ref().clone(), fvs)));
                } else {
                    kp_taint_by_var(&mut active, var);
                }
            }
            GameStmt::Sample { var, .. } => {
                if contains_kp_tag(var) {
                    return Err(format!(
                        "game `{game_name}` illegally samples into `$kp$`-tagged variable `{var}`"
                    ));
                }
                kp_taint_by_var(&mut active, var);
            }
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                kp_reads_bound(&must_bound, &expr_free_vars(cond), game_name)?;
                let (must_t, maybe_t, act_t) = check_kp_provenance_stmts(
                    then_stmts,
                    &must_bound,
                    &maybe_bound,
                    &active,
                    loop_mutated,
                    game_name,
                )?;
                let (must_f, maybe_f, act_f) = check_kp_provenance_stmts(
                    else_stmts,
                    &must_bound,
                    &maybe_bound,
                    &active,
                    loop_mutated,
                    game_name,
                )?;
                must_bound = must_t.intersection(&must_f).cloned().collect();
                maybe_bound = maybe_t.union(&maybe_f).cloned().collect();
                active = kp_join_bindings(
                    &act_t,
                    &act_f,
                    &stmts_writes(then_stmts),
                    &stmts_writes(else_stmts),
                    stmts_has_opaque_env_effect(then_stmts),
                    stmts_has_opaque_env_effect(else_stmts),
                );
            }
            GameStmt::Loop {
                bound_expr,
                idx_var,
                body,
                ..
            } => {
                if let Some(bv) = loop_bound_var(bound_expr) {
                    if contains_kp_tag(bv) && !must_bound.contains(bv) {
                        return Err(format!(
                            "game `{game_name}` reads unbound `$kp$`-tagged loop bound `{bv}`"
                        ));
                    }
                }
                if contains_kp_tag(idx_var) {
                    return Err(format!(
                        "game `{game_name}` illegally uses `$kp$`-tagged `{idx_var}` as loop idx_var"
                    ));
                }
                let mut loop_writes = stmts_writes(body);
                loop_writes.insert(idx_var.clone());
                let loop_opaque = stmts_has_opaque_env_effect(body);
                let act_in_loop = if loop_opaque {
                    kp_taint_all(&active)
                } else {
                    kp_taint_by_vars(&active, &loop_writes)
                };
                let mut inner_mutated = loop_writes.clone();
                let mut inner_opaque = loop_opaque;
                if let Some((outer_writes, outer_opaque)) = loop_mutated {
                    inner_mutated.extend(outer_writes.iter().cloned());
                    inner_opaque |= outer_opaque;
                }
                let (_, maybe_b, act_b) = check_kp_provenance_stmts(
                    body,
                    &must_bound,
                    &maybe_bound,
                    &act_in_loop,
                    Some((&inner_mutated, inner_opaque)),
                    game_name,
                )?;
                maybe_bound = maybe_b;
                active = kp_join_bindings(
                    &active,
                    &act_b,
                    &BTreeSet::new(),
                    &loop_writes,
                    false,
                    loop_opaque,
                );
            }
            GameStmt::OracleCall { dst, args, .. } => {
                if contains_kp_tag(dst) {
                    return Err(format!(
                        "game `{game_name}` illegally assigns `$kp$`-tagged variable `{dst}` via OracleCall"
                    ));
                }
                for arg in args {
                    kp_reads_bound(&must_bound, &expr_free_vars(arg), game_name)?;
                }
                active = kp_taint_all(&active);
            }
            GameStmt::AdvCall {
                dst,
                args,
                read_state,
                write_state,
                ..
            } => {
                if contains_kp_tag(dst) || write_state.iter().any(|w| contains_kp_tag(w)) {
                    return Err(format!(
                        "game `{game_name}` illegally mutates `$kp$`-tagged variable via AdvCall"
                    ));
                }
                for arg in args {
                    kp_reads_bound(&must_bound, &expr_free_vars(arg), game_name)?;
                }
                for r in read_state {
                    if contains_kp_tag(r) && !must_bound.contains(r.as_str()) {
                        return Err(format!(
                            "game `{game_name}` reads unbound `$kp$`-tagged variable `{r}` in AdvCall read_state"
                        ));
                    }
                }
                active = kp_taint_all(&active);
            }
            GameStmt::SetFlag { bad_flag } => {
                if contains_kp_tag(bad_flag) {
                    return Err(format!(
                        "game `{game_name}` illegally uses `$kp$`-tagged variable `{bad_flag}` as SetFlag"
                    ));
                }
                kp_taint_by_var(&mut active, bad_flag);
            }
            GameStmt::Return { expr } => {
                kp_reads_bound(&must_bound, &expr_free_vars(expr), game_name)?;
            }
        }
    }

    Ok((must_bound, maybe_bound, active))
}
