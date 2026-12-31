//! Deep-embedded cryptographic game IR (`GameIr`, `GameStmt`, `Domain`),
//! verified pRHL program-equivalence step replayer (`PrhlStep`, `apply_prhl_step`,
//! `replay_prhl_steps`), oracle inlining with private-state isolation
//! (`inline_oracle_at`, `inline_all_oracle_calls`), and structural identical-until-bad
//! verification (`is_identical_until_bad`), mirroring `ProofOven.Kernel.GameIr` 1-to-1.

use crate::cert::CheckLimits;
use crate::crypto_expr::{
    extract_canonical_key_pair_id, has_sample, rename_free_var, replay_crypto_expr_steps,
    subst_expr, validate_expr_limits, CryptoConst, CryptoExpr, CryptoExprStep, CryptoUnOp,
};
use serde::{Deserialize, Serialize};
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

fn kp_id_of_var(v: &str) -> Option<&str> {
    extract_canonical_key_pair_id("pk", v)
        .or_else(|| extract_canonical_key_pair_id("sk", v))
        .or_else(|| extract_canonical_key_pair_id("td", v))
}

/// Validate that any `GameStmt::Assign` targeting a `"$kp$"`-tagged identifier uses an exact
/// canonical role (`pk$kp$<id>` / `sk$kp$<id>` / `td$kp$<id>`) and pure keygen projection (`RT3-2-1`).
fn valid_kp_assign(var: &str, expr: &CryptoExpr) -> bool {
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

fn is_loop_bound_ident(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// If `bound_expr` (trimmed) is a symbolic identifier (not a numeric literal), return `Some(ident)`
/// so `stmt_reads`, `collect_stmts_all_vars`, `callee_is_closed`, and `rename_var_in_stmts` track it (`RT3-2-2`).
fn loop_bound_var(bound_expr: &str) -> Option<&str> {
    let t = bound_expr.trim();
    if is_loop_bound_ident(t) {
        Some(t)
    } else {
        None
    }
}

/// Validate `GameStmt::Loop` `bound_expr` ↔ `bound_val` consistency (`RT3-2-2`),
/// mirroring `GameIr.isValidLoopBound` 1-to-1.
fn is_valid_loop_bound(bound_expr: &str, bound_val: u64) -> bool {
    let t = bound_expr.trim();
    if t.is_empty() {
        return false;
    }
    if t.bytes().all(|b| b.is_ascii_digit()) {
        // Pure non-negative ASCII decimal literal: must parse equal to `bound_val`.
        return t.parse::<u64>().ok() == Some(bound_val);
    }
    is_loop_bound_ident(t)
}

/// Maximum supported exponent `n` for exact `2^n` rational denominators (`<= 1024`).
pub const MAX_POW2_BITS: u64 = 1024;

/// Maximum loop iteration count permitted for explicit `PrhlStep::LoopUnroll`.
pub const MAX_LOOP_UNROLL: u64 = 16;

/// Uniform sampling domain in `GameIr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Domain {
    Bits { n: u64 },
    Fin { q: u64 },
    Group { name: String, order_bits: u64 },
    Named { name: String, card: u64 },
}

impl Domain {
    /// Returns `true` iff this sampling domain is non-empty and within kernel limits.
    pub fn is_valid(&self) -> bool {
        match self {
            Domain::Bits { n } => *n > 0 && *n <= MAX_POW2_BITS,
            Domain::Fin { q } => *q > 0,
            Domain::Group { name, order_bits } => {
                !name.trim().is_empty() && *order_bits > 0 && *order_bits <= MAX_POW2_BITS
            }
            Domain::Named { name, card } => !name.trim().is_empty() && *card > 0,
        }
    }
}

/// Deep-embedded imperative probabilistic game statement mirroring `ProofOven.Kernel.GameStmt`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum GameStmt {
    Assign {
        var: String,
        expr: CryptoExpr,
    },
    Sample {
        var: String,
        domain: Domain,
    },
    If {
        cond: CryptoExpr,
        #[serde(default)]
        then_stmts: Vec<GameStmt>,
        #[serde(default)]
        else_stmts: Vec<GameStmt>,
    },
    Loop {
        bound_expr: String,
        bound_val: u64,
        idx_var: String,
        #[serde(default)]
        body: Vec<GameStmt>,
    },
    OracleCall {
        dst: String,
        oracle_name: String,
        #[serde(default)]
        args: Vec<CryptoExpr>,
    },
    AdvCall {
        dst: String,
        adv_id: String,
        #[serde(default)]
        args: Vec<CryptoExpr>,
        #[serde(default)]
        read_state: Vec<String>,
        #[serde(default)]
        write_state: Vec<String>,
    },
    /// Strictly monotonic bad-event flag setter (`false -> true` only).
    SetFlag {
        bad_flag: String,
    },
    Return {
        expr: CryptoExpr,
    },
}

/// Deep-embedded cryptographic game definition mirroring `ProofOven.Kernel.GameIr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GameIr {
    pub name: String,
    #[serde(default)]
    pub params: Vec<String>,
    #[serde(default)]
    pub private_state: Vec<String>,
    #[serde(default)]
    pub stmts: Vec<GameStmt>,
}

/// Verified pRHL program-equivalence step mirroring `ProofOven.Kernel.PrhlStep`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum PrhlStep {
    AlphaRename {
        old_var: String,
        new_var: String,
    },
    DeadAssignElim {
        stmt_idx: usize,
    },
    SwapIndependent {
        stmt_idx: usize,
    },
    BijectiveSample {
        stmt_idx: usize,
        var: String,
        param_var: String,
        fwd_expr: CryptoExpr,
        inv_expr: CryptoExpr,
        #[serde(default)]
        fwd_inv_steps: Vec<CryptoExprStep>,
        #[serde(default)]
        inv_fwd_steps: Vec<CryptoExprStep>,
    },
    ExprRewriteAt {
        stmt_idx: usize,
        expected_rhs: CryptoExpr,
        #[serde(default)]
        steps: Vec<CryptoExprStep>,
    },
    InlineCall {
        stmt_idx: usize,
        callee: GameIr,
    },
    LoopUnroll {
        stmt_idx: usize,
    },
    BranchCollapse {
        stmt_idx: usize,
    },
}

/// Iteratively validate resource limits (nesting depth, total statements, non-blank/distinct
/// `params` and `private_state`, sampling domains, and all embedded `CryptoExpr` limits) on a
/// `GameIr`, mirroring `GameIr.isValid` 1-to-1 (`RT2-2-2`).
pub fn validate_game_limits(g: &GameIr, limits: &CheckLimits) -> Result<(), String> {
    let mut seen_params = BTreeSet::new();
    for p in &g.params {
        if p.trim().is_empty() {
            return Err(format!("game `{}` has empty param identifier", g.name));
        }
        if contains_kp_tag(p) {
            return Err(format!(
                "game `{}` param `{p}` cannot carry `$kp$` key-pair provenance tag",
                g.name
            ));
        }
        if !seen_params.insert(p.as_str()) {
            return Err(format!("game `{}` has duplicate param `{p}`", g.name));
        }
    }
    let mut seen_priv = BTreeSet::new();
    for pv in &g.private_state {
        if pv.trim().is_empty() {
            return Err(format!(
                "game `{}` has empty private_state identifier",
                g.name
            ));
        }
        if contains_kp_tag(pv) {
            return Err(format!(
                "game `{}` private_state `{pv}` cannot carry `$kp$` key-pair provenance tag",
                g.name
            ));
        }
        if !seen_priv.insert(pv.as_str()) {
            return Err(format!(
                "game `{}` has duplicate private_state `{pv}`",
                g.name
            ));
        }
    }

    let mut stack: Vec<(&[GameStmt], usize)> = vec![(&g.stmts, 1)];
    let mut total_stmts: usize = 0;
    let mut kp_keygens: BTreeMap<&str, &CryptoExpr> = BTreeMap::new();

    while let Some((stmts, depth)) = stack.pop() {
        if depth > limits.max_expr_depth {
            return Err(format!(
                "game `{}` statement nesting depth {} exceeds limit {}",
                g.name, depth, limits.max_expr_depth
            ));
        }
        for stmt in stmts {
            total_stmts = total_stmts.saturating_add(1);
            if total_stmts > limits.max_expr_nodes {
                return Err(format!(
                    "game `{}` statement count {} exceeds limit {}",
                    g.name, total_stmts, limits.max_expr_nodes
                ));
            }
            match stmt {
                GameStmt::Assign { var, expr } => {
                    if var.trim().is_empty() {
                        return Err(format!("game `{}` has empty Assign var", g.name));
                    }
                    if !valid_kp_assign(var, expr) {
                        return Err(format!(
                            "game `{}` illegally assigns `$kp$`-tagged variable `{var}` without canonical keygen projection",
                            g.name
                        ));
                    }
                    if let Some(kp_id) = kp_id_of_var(var) {
                        if let CryptoExpr::UnOp(
                            CryptoUnOp::ProjFst | CryptoUnOp::ProjSnd,
                            app_expr,
                        ) = expr
                        {
                            if let Some(prev) = kp_keygens.insert(kp_id, app_expr.as_ref()) {
                                if prev != app_expr.as_ref() {
                                    return Err(format!(
                                        "game `{}` has conflicting keygen expressions for `$kp${kp_id}`",
                                        g.name
                                    ));
                                }
                            }
                        }
                    }
                    validate_expr_limits(expr, limits.max_expr_depth, limits.max_expr_nodes)
                        .map_err(|e| format!("game `{}` Assign expr: {e}", g.name))?;
                }
                GameStmt::Sample { var, domain } => {
                    if var.trim().is_empty() {
                        return Err(format!("game `{}` has empty Sample var", g.name));
                    }
                    if contains_kp_tag(var) {
                        return Err(format!(
                            "game `{}` illegally samples into `$kp$`-tagged variable `{var}`",
                            g.name
                        ));
                    }
                    if !domain.is_valid() {
                        return Err(format!(
                            "game `{}` has invalid Sample domain {:?}",
                            g.name, domain
                        ));
                    }
                }
                GameStmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                } => {
                    validate_expr_limits(cond, limits.max_expr_depth, limits.max_expr_nodes)
                        .map_err(|e| format!("game `{}` If cond: {e}", g.name))?;
                    stack.push((else_stmts, depth + 1));
                    stack.push((then_stmts, depth + 1));
                }
                GameStmt::Loop {
                    bound_expr,
                    bound_val,
                    idx_var,
                    body,
                } => {
                    if idx_var.trim().is_empty() {
                        return Err(format!("game `{}` has empty Loop idx_var", g.name));
                    }
                    if contains_kp_tag(idx_var) {
                        return Err(format!(
                            "game `{}` illegally uses `$kp$`-tagged variable `{idx_var}` as Loop idx_var",
                            g.name
                        ));
                    }
                    if !is_valid_loop_bound(bound_expr, *bound_val) {
                        return Err(format!(
                            "game `{}` has invalid or mismatched Loop bound_expr `{bound_expr}` vs bound_val `{bound_val}`",
                            g.name
                        ));
                    }
                    stack.push((body, depth + 1));
                }
                GameStmt::OracleCall {
                    dst,
                    oracle_name,
                    args,
                } => {
                    if dst.trim().is_empty() || oracle_name.trim().is_empty() {
                        return Err(format!(
                            "game `{}` has empty OracleCall dst or oracle_name",
                            g.name
                        ));
                    }
                    if contains_kp_tag(dst) {
                        return Err(format!(
                            "game `{}` illegally assigns `$kp$`-tagged variable `{dst}` via OracleCall",
                            g.name
                        ));
                    }
                    for arg in args {
                        validate_expr_limits(arg, limits.max_expr_depth, limits.max_expr_nodes)
                            .map_err(|e| format!("game `{}` OracleCall arg: {e}", g.name))?;
                    }
                }
                GameStmt::AdvCall {
                    dst,
                    adv_id,
                    args,
                    write_state,
                    ..
                } => {
                    if dst.trim().is_empty() || adv_id.trim().is_empty() {
                        return Err(format!(
                            "game `{}` has empty AdvCall dst or adv_id",
                            g.name
                        ));
                    }
                    if contains_kp_tag(dst) || write_state.iter().any(|w| contains_kp_tag(w)) {
                        return Err(format!(
                            "game `{}` illegally mutates `$kp$`-tagged variable via AdvCall",
                            g.name
                        ));
                    }
                    for arg in args {
                        validate_expr_limits(arg, limits.max_expr_depth, limits.max_expr_nodes)
                            .map_err(|e| format!("game `{}` AdvCall arg: {e}", g.name))?;
                    }
                }
                GameStmt::SetFlag { bad_flag } => {
                    if bad_flag.trim().is_empty() {
                        return Err(format!("game `{}` has empty SetFlag bad_flag", g.name));
                    }
                    if contains_kp_tag(bad_flag) {
                        return Err(format!(
                            "game `{}` illegally uses `$kp$`-tagged variable `{bad_flag}` as SetFlag",
                            g.name
                        ));
                    }
                }
                GameStmt::Return { expr } => {
                    validate_expr_limits(expr, limits.max_expr_depth, limits.max_expr_nodes)
                        .map_err(|e| format!("game `{}` Return expr: {e}", g.name))?;
                }
            }
        }
    }

    check_kp_provenance_stmts(
        &g.stmts,
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        None,
        &g.name,
    )?;

    Ok(())
}

type KpActiveMap = BTreeMap<String, Option<(CryptoExpr, BTreeSet<String>)>>;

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

fn kp_reads_bound(must_bound: &BTreeSet<String>, vars: &BTreeSet<String>, game_name: &str) -> Result<(), String> {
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
fn check_kp_provenance_stmts(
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

/// Collect free variables of a `CryptoExpr`, respecting `LetBind` and `Sample` binders.
pub fn expr_free_vars(expr: &CryptoExpr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    expr_free_vars_rec(expr, &mut BTreeSet::new(), &mut out);
    out
}

fn expr_free_vars_rec<'a>(
    expr: &'a CryptoExpr,
    bound: &mut BTreeSet<&'a str>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        CryptoExpr::Var(v) => {
            if !bound.contains(v.as_str()) {
                out.insert(v.clone());
            }
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => expr_free_vars_rec(e, bound, out),
        CryptoExpr::BinOp(_, l, r) => {
            expr_free_vars_rec(l, bound, out);
            expr_free_vars_rec(r, bound, out);
        }
        CryptoExpr::LetBind(x, val, body) => {
            expr_free_vars_rec(val, bound, out);
            let inserted = bound.insert(x.as_str());
            expr_free_vars_rec(body, bound, out);
            if inserted {
                bound.remove(x.as_str());
            }
        }
        CryptoExpr::Sample(x, _, body) => {
            let inserted = bound.insert(x.as_str());
            expr_free_vars_rec(body, bound, out);
            if inserted {
                bound.remove(x.as_str());
            }
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                expr_free_vars_rec(a, bound, out);
            }
        }
    }
}

fn collect_expr_all_vars(expr: &CryptoExpr, out: &mut BTreeSet<String>) {
    match expr {
        CryptoExpr::Var(v) => {
            out.insert(v.clone());
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_expr_all_vars(e, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_expr_all_vars(l, out);
            collect_expr_all_vars(r, out);
        }
        CryptoExpr::LetBind(x, val, body) => {
            out.insert(x.clone());
            collect_expr_all_vars(val, out);
            collect_expr_all_vars(body, out);
        }
        CryptoExpr::Sample(x, _, body) => {
            out.insert(x.clone());
            collect_expr_all_vars(body, out);
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_expr_all_vars(a, out);
            }
        }
    }
}

/// Set of variables read by a single `GameStmt`.
pub fn stmt_reads(stmt: &GameStmt) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match stmt {
        GameStmt::Assign { expr, .. } => {
            out.extend(expr_free_vars(expr));
        }
        GameStmt::Sample { .. } | GameStmt::SetFlag { .. } => {}
        GameStmt::If {
            cond,
            then_stmts,
            else_stmts,
        } => {
            out.extend(expr_free_vars(cond));
            out.extend(stmts_reads(then_stmts));
            out.extend(stmts_reads(else_stmts));
        }
        GameStmt::Loop {
            bound_expr,
            idx_var,
            body,
            ..
        } => {
            if let Some(bv) = loop_bound_var(bound_expr) {
                out.insert(bv.to_string());
            }
            let mut body_reads = stmts_reads(body);
            body_reads.remove(idx_var.as_str());
            out.extend(body_reads);
        }
        GameStmt::OracleCall { args, .. } => {
            for a in args {
                out.extend(expr_free_vars(a));
            }
        }
        GameStmt::AdvCall {
            args, read_state, ..
        } => {
            for a in args {
                out.extend(expr_free_vars(a));
            }
            for r in read_state {
                out.insert(r.clone());
            }
        }
        GameStmt::Return { expr } => {
            out.extend(expr_free_vars(expr));
        }
    }
    out
}

/// Set of variables written by a single `GameStmt`.
pub fn stmt_writes(stmt: &GameStmt) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match stmt {
        GameStmt::Assign { var, .. } | GameStmt::Sample { var, .. } => {
            out.insert(var.clone());
        }
        GameStmt::If {
            then_stmts,
            else_stmts,
            ..
        } => {
            out.extend(stmts_writes(then_stmts));
            out.extend(stmts_writes(else_stmts));
        }
        GameStmt::Loop { idx_var, body, .. } => {
            out.insert(idx_var.clone());
            out.extend(stmts_writes(body));
        }
        GameStmt::OracleCall { dst, .. } => {
            out.insert(dst.clone());
        }
        GameStmt::AdvCall {
            dst, write_state, ..
        } => {
            out.insert(dst.clone());
            for w in write_state {
                out.insert(w.clone());
            }
        }
        GameStmt::SetFlag { bad_flag } => {
            out.insert(bad_flag.clone());
        }
        GameStmt::Return { .. } => {}
    }
    out
}

/// Union of variables read across a slice of `GameStmt`s.
pub fn stmts_reads(stmts: &[GameStmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        out.extend(stmt_reads(s));
    }
    out
}

/// Union of variables written across a slice of `GameStmt`s.
pub fn stmts_writes(stmts: &[GameStmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        out.extend(stmt_writes(s));
    }
    out
}

fn collect_stmts_all_vars(stmts: &[GameStmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            GameStmt::Assign { var, expr } => {
                out.insert(var.clone());
                collect_expr_all_vars(expr, out);
            }
            GameStmt::Sample { var, .. } => {
                out.insert(var.clone());
            }
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                collect_expr_all_vars(cond, out);
                collect_stmts_all_vars(then_stmts, out);
                collect_stmts_all_vars(else_stmts, out);
            }
            GameStmt::Loop {
                bound_expr,
                idx_var,
                body,
                ..
            } => {
                if let Some(bv) = loop_bound_var(bound_expr) {
                    out.insert(bv.to_string());
                }
                out.insert(idx_var.clone());
                collect_stmts_all_vars(body, out);
            }
            GameStmt::OracleCall { dst, args, .. } => {
                out.insert(dst.clone());
                for a in args {
                    collect_expr_all_vars(a, out);
                }
            }
            GameStmt::AdvCall {
                dst,
                args,
                read_state,
                write_state,
                ..
            } => {
                out.insert(dst.clone());
                for a in args {
                    collect_expr_all_vars(a, out);
                }
                for r in read_state {
                    out.insert(r.clone());
                }
                for w in write_state {
                    out.insert(w.clone());
                }
            }
            GameStmt::SetFlag { bad_flag } => {
                out.insert(bad_flag.clone());
            }
            GameStmt::Return { expr } => {
                collect_expr_all_vars(expr, out);
            }
        }
    }
}

/// Collect EVERY identifier (parameters, private state, local reads/writes, expression vars,
/// flags, adversary read/write state) occurring anywhere in `g`.
pub fn game_all_vars(g: &GameIr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in &g.params {
        out.insert(p.clone());
    }
    for s in &g.private_state {
        out.insert(s.clone());
    }
    collect_stmts_all_vars(&g.stmts, &mut out);
    out
}

fn rename_ident(s: &str, old_var: &str, new_var: &str) -> String {
    if s == old_var {
        new_var.to_string()
    } else {
        s.to_string()
    }
}

fn rename_var_in_stmts(stmts: &[GameStmt], old_var: &str, new_var: &str) -> Vec<GameStmt> {
    stmts
        .iter()
        .map(|stmt| match stmt {
            GameStmt::Assign { var, expr } => GameStmt::Assign {
                var: rename_ident(var, old_var, new_var),
                expr: rename_free_var(old_var, new_var, expr),
            },
            GameStmt::Sample { var, domain } => GameStmt::Sample {
                var: rename_ident(var, old_var, new_var),
                domain: domain.clone(),
            },
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => GameStmt::If {
                cond: rename_free_var(old_var, new_var, cond),
                then_stmts: rename_var_in_stmts(then_stmts, old_var, new_var),
                else_stmts: rename_var_in_stmts(else_stmts, old_var, new_var),
            },
            GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } => GameStmt::Loop {
                bound_expr: if loop_bound_var(bound_expr) == Some(old_var) {
                    new_var.to_string()
                } else {
                    bound_expr.clone()
                },
                bound_val: *bound_val,
                idx_var: rename_ident(idx_var, old_var, new_var),
                body: rename_var_in_stmts(body, old_var, new_var),
            },
            GameStmt::OracleCall {
                dst,
                oracle_name,
                args,
            } => GameStmt::OracleCall {
                dst: rename_ident(dst, old_var, new_var),
                oracle_name: oracle_name.clone(),
                args: args
                    .iter()
                    .map(|a| rename_free_var(old_var, new_var, a))
                    .collect(),
            },
            GameStmt::AdvCall {
                dst,
                adv_id,
                args,
                read_state,
                write_state,
            } => GameStmt::AdvCall {
                dst: rename_ident(dst, old_var, new_var),
                adv_id: adv_id.clone(),
                args: args
                    .iter()
                    .map(|a| rename_free_var(old_var, new_var, a))
                    .collect(),
                read_state: read_state
                    .iter()
                    .map(|r| rename_ident(r, old_var, new_var))
                    .collect(),
                write_state: write_state
                    .iter()
                    .map(|w| rename_ident(w, old_var, new_var))
                    .collect(),
            },
            GameStmt::SetFlag { bad_flag } => GameStmt::SetFlag {
                bad_flag: rename_ident(bad_flag, old_var, new_var),
            },
            GameStmt::Return { expr } => GameStmt::Return {
                expr: rename_free_var(old_var, new_var, expr),
            },
        })
        .collect()
}

/// Alpha-rename local/private variable `old_var` to `new_var` throughout `g`.
pub fn rename_var_in_game(g: &GameIr, old_var: &str, new_var: &str) -> GameIr {
    GameIr {
        name: g.name.clone(),
        params: g.params.clone(),
        private_state: g
            .private_state
            .iter()
            .map(|v| rename_ident(v, old_var, new_var))
            .collect(),
        stmts: rename_var_in_stmts(&g.stmts, old_var, new_var),
    }
}

fn subst_single_expr(expr: &CryptoExpr, x: &str, rep: &CryptoExpr) -> CryptoExpr {
    let mut m = BTreeMap::new();
    m.insert(x.to_string(), rep.clone());
    subst_expr(&m, expr)
}

/// Capture-avoiding substitution `x -> rep` across a sequence of `GameStmt`s,
/// stopping substitution in a block once `x` is shadowed/overwritten.
pub fn subst_var_in_stmts(stmts: &[GameStmt], x: &str, rep: &CryptoExpr) -> Vec<GameStmt> {
    let mut map = BTreeMap::new();
    map.insert(x.to_string(), rep.clone());
    subst_var_in_stmts_with_map(stmts, x, &map)
}

fn var_is_locally_bound_in_stmts(stmts: &[GameStmt], var: &str) -> bool {
    fn check(stmts: &[GameStmt], var: &str, mut bound: bool) -> (bool, bool) {
        for stmt in stmts {
            match stmt {
                GameStmt::Assign { var: w, expr } => {
                    if !bound && expr_free_vars(expr).contains(var) {
                        return (false, bound);
                    }
                    if w == var {
                        bound = true;
                    }
                }
                GameStmt::Sample { var: w, .. } => {
                    if w == var {
                        bound = true;
                    }
                }
                GameStmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                } => {
                    if !bound && expr_free_vars(cond).contains(var) {
                        return (false, bound);
                    }
                    let (ok_t, bound_t) = check(then_stmts, var, bound);
                    let (ok_e, bound_e) = check(else_stmts, var, bound);
                    if !ok_t || !ok_e {
                        return (false, bound);
                    }
                    if bound_t && bound_e {
                        bound = true;
                    }
                }
                GameStmt::Loop {
                    bound_expr,
                    idx_var,
                    body,
                    ..
                } => {
                    if !bound && loop_bound_var(bound_expr) == Some(var) {
                        return (false, bound);
                    }
                    if idx_var == var {
                        // Loop binds `idx_var` locally inside its body.
                        continue;
                    }
                    let (ok_b, _) = check(body, var, bound);
                    if !ok_b {
                        return (false, bound);
                    }
                }
                GameStmt::OracleCall { dst, args, .. } => {
                    if !bound && args.iter().any(|a| expr_free_vars(a).contains(var)) {
                        return (false, bound);
                    }
                    if dst == var {
                        bound = true;
                    }
                }
                GameStmt::AdvCall {
                    dst,
                    args,
                    read_state,
                    write_state,
                    ..
                } => {
                    if !bound
                        && (args.iter().any(|a| expr_free_vars(a).contains(var))
                            || read_state.iter().any(|r| r == var))
                    {
                        return (false, bound);
                    }
                    if dst == var || write_state.iter().any(|w| w == var) {
                        bound = true;
                    }
                }
                GameStmt::SetFlag { bad_flag } => {
                    if bad_flag == var {
                        bound = true;
                    }
                }
                GameStmt::Return { expr } => {
                    if !bound && expr_free_vars(expr).contains(var) {
                        return (false, bound);
                    }
                    return (true, bound);
                }
            }
        }
        (true, bound)
    }

    if !stmts_writes(stmts).contains(var) {
        return false;
    }
    let (ok, _) = check(stmts, var, false);
    ok
}

fn subst_var_in_stmts_with_map(
    stmts: &[GameStmt],
    x: &str,
    map: &BTreeMap<String, CryptoExpr>,
) -> Vec<GameStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    let mut shadowed = false;

    for stmt in stmts {
        if shadowed {
            out.push(stmt.clone());
            continue;
        }
        match stmt {
            GameStmt::Assign { var, expr } => {
                out.push(GameStmt::Assign {
                    var: var.clone(),
                    expr: subst_expr(map, expr),
                });
                if var == x {
                    shadowed = true;
                }
            }
            GameStmt::Sample { var, domain } => {
                out.push(GameStmt::Sample {
                    var: var.clone(),
                    domain: domain.clone(),
                });
                if var == x {
                    shadowed = true;
                }
            }
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                let writes_x =
                    stmts_writes(then_stmts).contains(x) || stmts_writes(else_stmts).contains(x);
                out.push(GameStmt::If {
                    cond: subst_expr(map, cond),
                    then_stmts: subst_var_in_stmts_with_map(then_stmts, x, map),
                    else_stmts: subst_var_in_stmts_with_map(else_stmts, x, map),
                });
                // R4-PRV-04: if either branch mutates `x`, `x` is shadowed after the `If`.
                if writes_x {
                    shadowed = true;
                }
            }
            GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } => {
                let writes_x = idx_var == x || stmts_writes(body).contains(x);
                let new_body = if idx_var == x {
                    body.clone()
                } else {
                    subst_var_in_stmts_with_map(body, x, map)
                };
                out.push(GameStmt::Loop {
                    bound_expr: bound_expr.clone(),
                    bound_val: *bound_val,
                    idx_var: idx_var.clone(),
                    body: new_body,
                });
                if writes_x {
                    shadowed = true;
                }
            }
            GameStmt::OracleCall {
                dst,
                oracle_name,
                args,
            } => {
                out.push(GameStmt::OracleCall {
                    dst: dst.clone(),
                    oracle_name: oracle_name.clone(),
                    args: args.iter().map(|a| subst_expr(map, a)).collect(),
                });
                if dst == x {
                    shadowed = true;
                }
            }
            GameStmt::AdvCall {
                dst,
                adv_id,
                args,
                read_state,
                write_state,
            } => {
                out.push(GameStmt::AdvCall {
                    dst: dst.clone(),
                    adv_id: adv_id.clone(),
                    args: args.iter().map(|a| subst_expr(map, a)).collect(),
                    read_state: read_state.clone(),
                    write_state: write_state.clone(),
                });
                if dst == x || write_state.iter().any(|w| w == x) {
                    shadowed = true;
                }
            }
            GameStmt::SetFlag { bad_flag } => {
                out.push(GameStmt::SetFlag {
                    bad_flag: bad_flag.clone(),
                });
                // R4-PRV-04: SetFlag writes `bad_flag = 1`, shadowing any prior binding of `x`.
                if bad_flag == x {
                    shadowed = true;
                }
            }
            GameStmt::Return { expr } => {
                out.push(GameStmt::Return {
                    expr: subst_expr(map, expr),
                });
            }
        }
    }

    out
}

fn contains_return(stmts: &[GameStmt]) -> bool {
    for stmt in stmts {
        match stmt {
            GameStmt::Return { .. } => return true,
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if contains_return(then_stmts) || contains_return(else_stmts) {
                    return true;
                }
            }
            GameStmt::Loop { body, .. } => {
                if contains_return(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmt_closed_under(stmt: &GameStmt, bound: &BTreeSet<String>) -> (bool, BTreeSet<String>) {
    match stmt {
        GameStmt::Assign { var, expr } => {
            if !expr_free_vars(expr).iter().all(|x| bound.contains(x)) {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            next.insert(var.clone());
            (true, next)
        }
        GameStmt::Sample { var, .. } => {
            let mut next = bound.clone();
            next.insert(var.clone());
            (true, next)
        }
        GameStmt::If {
            cond,
            then_stmts,
            else_stmts,
        } => {
            if !expr_free_vars(cond).iter().all(|x| bound.contains(x)) {
                return (false, bound.clone());
            }
            let (ok_t, bound_t) = stmts_closed_under(then_stmts, bound);
            let (ok_f, bound_f) = stmts_closed_under(else_stmts, bound);
            if !ok_t || !ok_f {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            for v in bound_t.intersection(&bound_f) {
                next.insert(v.clone());
            }
            (true, next)
        }
        GameStmt::Loop {
            bound_expr,
            idx_var,
            body,
            ..
        } => {
            if let Some(bv) = loop_bound_var(bound_expr) {
                if !bound.contains(bv) {
                    return (false, bound.clone());
                }
            }
            let mut loop_bound = bound.clone();
            loop_bound.insert(idx_var.clone());
            let (ok_b, _) = stmts_closed_under(body, &loop_bound);
            (ok_b, bound.clone())
        }
        GameStmt::OracleCall { dst, args, .. } => {
            if !args
                .iter()
                .all(|a| expr_free_vars(a).iter().all(|x| bound.contains(x)))
            {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            next.insert(dst.clone());
            (true, next)
        }
        GameStmt::AdvCall {
            dst,
            args,
            read_state,
            write_state,
            ..
        } => {
            if !args
                .iter()
                .all(|a| expr_free_vars(a).iter().all(|x| bound.contains(x)))
                || !read_state.iter().all(|r| bound.contains(r))
            {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            next.insert(dst.clone());
            for w in write_state {
                next.insert(w.clone());
            }
            (true, next)
        }
        GameStmt::SetFlag { bad_flag } => {
            let mut next = bound.clone();
            next.insert(bad_flag.clone());
            (true, next)
        }
        GameStmt::Return { expr } => {
            let ok = expr_free_vars(expr).iter().all(|x| bound.contains(x));
            (ok, bound.clone())
        }
    }
}

/// Forward path-sensitive closedness check mirroring `GameIr.stmtsClosedUnder` 1-to-1 (`G9`, `RT-2-2`).
fn stmts_closed_under(stmts: &[GameStmt], bound: &BTreeSet<String>) -> (bool, BTreeSet<String>) {
    let mut cur = bound.clone();
    for stmt in stmts {
        let (ok, next) = stmt_closed_under(stmt, &cur);
        if !ok {
            return (false, next);
        }
        cur = next;
    }
    (true, cur)
}

/// Check that every variable read before being written on any path in `callee.stmts`
/// belongs to `callee.params ∪ callee.private_state` (`G9`, `RT-2-2`).
pub fn callee_is_closed(callee: &GameIr) -> bool {
    let mut bound: BTreeSet<String> = callee.params.iter().cloned().collect();
    bound.extend(callee.private_state.iter().cloned());
    stmts_closed_under(&callee.stmts, &bound).0
}

fn validate_callee_for_inlining(callee: &GameIr) -> Result<(&[GameStmt], &CryptoExpr), String> {
    let Some((last, prefix)) = callee.stmts.split_last() else {
        return Err(format!("callee `{}` has empty statement list", callee.name));
    };
    let GameStmt::Return { expr: ret_expr } = last else {
        return Err(format!(
            "callee `{}` must end with a Return statement",
            callee.name
        ));
    };
    if contains_return(prefix) {
        return Err(format!(
            "callee `{}` contains an early Return before its final statement",
            callee.name
        ));
    }
    if !callee_is_closed(callee) {
        return Err(format!(
            "callee `{}` is not closed: reads free variable outside params ∪ private_state",
            callee.name
        ));
    }
    Ok((prefix, ret_expr))
}

fn splice_callee_call(
    dst: &str,
    args: &[CryptoExpr],
    callee: &GameIr,
    prefix: &[GameStmt],
    ret_expr: &CryptoExpr,
    caller_live_after: &BTreeSet<String>,
) -> Result<Vec<GameStmt>, String> {
    if args.len() != callee.params.len() {
        return Err(format!(
            "oracle call to `{}` arity mismatch: got {} args, expected {}",
            callee.name,
            args.len(),
            callee.params.len()
        ));
    }
    // R4-PRV-01: Reject duplicate callee parameters and sequential-assignment clobbering
    // (e.g. `O_CPA(m1, m0)` with `params = ["m0", "m1"]` where `m0 = m1` clobbers `m0`
    // before `m1 = m0` evaluates).
    let mut seen_params = BTreeSet::new();
    for (i, p) in callee.params.iter().enumerate() {
        if !seen_params.insert(p.as_str()) {
            return Err(format!(
                "callee `{}` has duplicate parameter `{p}`",
                callee.name
            ));
        }
        for later_arg in &args[i + 1..] {
            if expr_free_vars(later_arg).contains(p.as_str()) {
                return Err(format!(
                    "oracle call to `{}` clobbers parameter `{p}` referenced by a later argument",
                    callee.name
                ));
            }
        }
    }
    // R4-PRV-01: Callee params and local writes must not clobber any caller variable that
    // remains live after the call site (or caller params/private state).
    let mut callee_writes = stmts_writes(prefix);
    for p in &callee.params {
        callee_writes.insert(p.clone());
    }
    for w in &callee_writes {
        if w != dst && caller_live_after.contains(w.as_str()) {
            return Err(format!(
                "oracle call to `{}` clobbers live caller variable `{w}`",
                callee.name
            ));
        }
    }

    let mut spliced = Vec::with_capacity(callee.params.len() + prefix.len() + 1);
    for (p, a) in callee.params.iter().zip(args.iter()) {
        spliced.push(GameStmt::Assign {
            var: p.clone(),
            expr: a.clone(),
        });
    }
    spliced.extend_from_slice(prefix);
    spliced.push(GameStmt::Assign {
        var: dst.to_string(),
        expr: ret_expr.clone(),
    });
    Ok(spliced)
}

/// Inline a single `OracleCall` at `stmts[idx]` with `callee`, enforcing private-state isolation
/// against `ctx_private` and variables referenced in `stmts`, matching `oracle_name`, and
/// prohibiting caller-variable clobbering.
pub fn inline_oracle_at(
    stmts: &[GameStmt],
    idx: usize,
    callee: &GameIr,
    ctx_private: &[String],
) -> Result<Vec<GameStmt>, String> {
    let Some(stmt) = stmts.get(idx) else {
        return Err(format!(
            "InlineCall stmt_idx {} out of bounds (len {})",
            idx,
            stmts.len()
        ));
    };
    let GameStmt::OracleCall {
        dst,
        oracle_name,
        args,
    } = stmt
    else {
        return Err(format!(
            "InlineCall at stmt_idx {} requires an OracleCall statement",
            idx
        ));
    };
    if callee.name != *oracle_name {
        return Err(format!(
            "InlineCall oracle_name mismatch: call targets `{}`, but callee is `{}`",
            oracle_name, callee.name
        ));
    }

    let mut seen_callee_priv = BTreeSet::new();
    for priv_v in &callee.private_state {
        if !seen_callee_priv.insert(priv_v.as_str()) {
            return Err(format!(
                "callee `{}` has duplicate private_state `{}`",
                callee.name, priv_v
            ));
        }
    }

    let mut ctx_vars: BTreeSet<String> = ctx_private.iter().cloned().collect();
    collect_stmts_all_vars(stmts, &mut ctx_vars);
    for priv_v in &callee.private_state {
        if ctx_vars.contains(priv_v.as_str()) {
            return Err(format!(
                "private_state_leak: callee `{}` private variable `{}` collides with caller context",
                callee.name, priv_v
            ));
        }
    }

    // G9 (`RT-2-3`): 1-to-1 parity with Lean `GameIr.inlineOracleAt` — require the entire
    // callee footprint `(callee.params ∪ callee.private_state ∪ stmts_writes(callee.stmts))`
    // to be strictly disjoint from `(stmts_all_vars(stmts) ∪ ctx_private)`.
    let mut callee_footprint = stmts_writes(&callee.stmts);
    for p in &callee.params {
        callee_footprint.insert(p.clone());
    }
    for pv in &callee.private_state {
        callee_footprint.insert(pv.clone());
    }
    for w in &callee_footprint {
        if ctx_vars.contains(w.as_str()) {
            return Err(format!(
                "oracle call to `{}` footprint variable `{w}` collides with caller variables",
                callee.name
            ));
        }
    }

    let tail = &stmts[idx + 1..];
    let leaks_scope = stmts_has_opaque_env_effect(tail)
        && (!callee.params.is_empty() || stmts_writes(&callee.stmts).iter().any(|w| w != dst));
    if leaks_scope {
        return Err(format!(
            "InlineCall rejected: callee `{}` introduces params/locals that leak into full GameEnv before a later OracleCall/AdvCall",
            callee.name
        ));
    }

    let mut caller_live_after: BTreeSet<String> = ctx_private.iter().cloned().collect();
    caller_live_after.extend(stmts_reads(tail));

    let (prefix, ret_expr) = validate_callee_for_inlining(callee)?;
    let spliced = splice_callee_call(dst, args, callee, prefix, ret_expr, &caller_live_after)?;

    let mut out = Vec::with_capacity(stmts.len() + spliced.len());
    out.extend_from_slice(&stmts[..idx]);
    out.extend(spliced);
    out.extend_from_slice(tail);
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn inline_calls_recursive(
    stmts: &[GameStmt],
    oracle_name: &str,
    callee: &GameIr,
    prefix: &[GameStmt],
    ret_expr: &CryptoExpr,
    outer_live: &BTreeSet<String>,
    in_loop: bool,
    count: &mut usize,
) -> Result<Vec<GameStmt>, String> {
    let mut out = Vec::with_capacity(stmts.len());
    for (idx, stmt) in stmts.iter().enumerate() {
        let mut live_after = outer_live.clone();
        live_after.extend(stmts_reads(&stmts[idx + 1..]));
        match stmt {
            GameStmt::OracleCall {
                dst,
                oracle_name: call_name,
                args,
            } if call_name == oracle_name => {
                // R4-PRV-02: Forbid inlining a single-challenge / stateless oracle inside a loop
                // (prevents N-iteration amplification at 1*Adv cost).
                if in_loop {
                    return Err(format!(
                        "oracle `{oracle_name}` cannot be inlined inside a Loop without explicit multi-query accounting"
                    ));
                }
                let spliced = splice_callee_call(dst, args, callee, prefix, ret_expr, &live_after)?;
                *count += 1;
                // R4-PRV-02: Forbid uncharged multi-call amplification and stateless PRF two-time-pad.
                if *count > 1 {
                    return Err(format!(
                        "oracle `{oracle_name}` called {} times: multi-call / stateful oracle inlining is unsupported in ReductionV2",
                        *count
                    ));
                }
                out.extend(spliced);
            }
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                let t = inline_calls_recursive(
                    then_stmts,
                    oracle_name,
                    callee,
                    prefix,
                    ret_expr,
                    &live_after,
                    in_loop,
                    count,
                )?;
                let e = inline_calls_recursive(
                    else_stmts,
                    oracle_name,
                    callee,
                    prefix,
                    ret_expr,
                    &live_after,
                    in_loop,
                    count,
                )?;
                out.push(GameStmt::If {
                    cond: cond.clone(),
                    then_stmts: t,
                    else_stmts: e,
                });
            }
            GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } => {
                let b = inline_calls_recursive(
                    body,
                    oracle_name,
                    callee,
                    prefix,
                    ret_expr,
                    &live_after,
                    true,
                    count,
                )?;
                out.push(GameStmt::Loop {
                    bound_expr: bound_expr.clone(),
                    bound_val: *bound_val,
                    idx_var: idx_var.clone(),
                    body: b,
                });
            }
            other => out.push(other.clone()),
        }
    }
    Ok(out)
}

/// Inline ALL `OracleCall`s to `oracle_name` inside `ctx` (recursively into `If`/`Loop`)
/// with `callee`, enforcing strict private-state isolation (`callee.private_state ∩ game_all_vars(ctx) == ∅`),
/// no caller-variable clobbering, single non-loop invocation, and at least one matching call site.
pub fn inline_all_oracle_calls(
    ctx: &GameIr,
    oracle_name: &str,
    callee: &GameIr,
) -> Result<GameIr, String> {
    if oracle_name.trim().is_empty() {
        return Err("oracle_name must be non-empty".to_string());
    }

    let mut seen_ctx_priv = BTreeSet::new();
    for pv in &ctx.private_state {
        if !seen_ctx_priv.insert(pv.as_str()) {
            return Err(format!(
                "reduction context `{}` has duplicate private_state `{pv}`",
                ctx.name
            ));
        }
    }
    let mut seen_callee_priv = BTreeSet::new();
    for pv in &callee.private_state {
        if !seen_callee_priv.insert(pv.as_str()) {
            return Err(format!(
                "callee `{}` has duplicate private_state `{pv}`",
                callee.name
            ));
        }
    }

    let ctx_vars = game_all_vars(ctx);
    for priv_v in &callee.private_state {
        if ctx_vars.contains(priv_v.as_str()) {
            return Err(format!(
                "private_state_leak: reduction context `{}` accesses assumption private variable `{}`",
                ctx.name, priv_v
            ));
        }
    }

    let mut outer_live: BTreeSet<String> = ctx.params.iter().cloned().collect();
    outer_live.extend(ctx.private_state.iter().cloned());

    let (prefix, ret_expr) = validate_callee_for_inlining(callee)?;
    let mut inlined_count = 0usize;
    let new_stmts = inline_calls_recursive(
        &ctx.stmts,
        oracle_name,
        callee,
        prefix,
        ret_expr,
        &outer_live,
        false,
        &mut inlined_count,
    )?;

    if inlined_count == 0 {
        return Err(format!(
            "reduction context `{}` contains no OracleCall to `{}`",
            ctx.name, oracle_name
        ));
    }

    let mut private_state = ctx.private_state.clone();
    private_state.extend(callee.private_state.iter().cloned());

    Ok(GameIr {
        name: ctx.name.clone(),
        params: ctx.params.clone(),
        private_state,
        stmts: new_stmts,
    })
}

fn stmts_has_opaque_env_effect(stmts: &[GameStmt]) -> bool {
    stmts.iter().any(|s| match s {
        GameStmt::OracleCall { .. } | GameStmt::AdvCall { .. } => true,
        GameStmt::If {
            then_stmts,
            else_stmts,
            ..
        } => {
            stmts_has_opaque_env_effect(then_stmts)
                || stmts_has_opaque_env_effect(else_stmts)
        }
        GameStmt::Loop { body, .. } => stmts_has_opaque_env_effect(body),
        _ => false,
    })
}

/// Infer the proven bit-width of variable `var` from `prefix_stmts` (`RT-W1-9`, `Opus R2-3`),
/// mirroring `GameIr.inferVarBitsRev` 1-to-1 (strictly fail-closed: stops immediately at any
/// opaque `OracleCall`/`AdvCall` and returns `None` for any untracked or non-`Bits` variable).
fn infer_var_bits(var: &str, prefix_stmts: &[GameStmt]) -> Option<u64> {
    let mut cur = var;
    for stmt in prefix_stmts.iter().rev() {
        if stmts_has_opaque_env_effect(std::slice::from_ref(stmt)) {
            return None;
        }
        match stmt {
            GameStmt::Sample { var: x, domain } if x == cur => {
                return match domain {
                    Domain::Bits { n } => Some(*n),
                    _ => None,
                };
            }
            GameStmt::Assign { var: x, expr } if x == cur => match expr {
                CryptoExpr::Var(u) => cur = u.as_str(),
                CryptoExpr::Const(CryptoConst::Zero) => return Some(0),
                CryptoExpr::Const(CryptoConst::One) => return Some(1),
                _ => return None,
            },
            other => {
                if stmt_writes(other).contains(cur) {
                    return None;
                }
            }
        }
    }
    None
}

/// Mirrors `GameIr.natFitsInBits` 1-to-1 (`RT-5-14`).
fn nat_fits_in_bits(c: u64, n: u64) -> bool {
    if n == 0 {
        c == 0
    } else if n >= 64 {
        true
    } else {
        c < (1u64 << n)
    }
}

/// Domain-preservation check mirroring `GameIr.exprPreservesDomain` (`R2-LEAN-05`, `RT-W1-9`, `RT-5-14`).
/// Strictly fail-closed: unknown/untyped variables are rejected (`None => false`).
fn expr_preserves_domain(
    prefix_stmts: &[GameStmt],
    dom: &Domain,
    param_var: &str,
    fwd_expr: &CryptoExpr,
) -> bool {
    if matches!(fwd_expr, CryptoExpr::Var(x) if x == param_var) {
        return true;
    }
    match (dom, fwd_expr) {
        (Domain::Bits { n }, CryptoExpr::BinOp(crate::CryptoBinOp::Xor, l, r)) => {
            let other = if matches!(l.as_ref(), CryptoExpr::Var(x) if x == param_var) {
                Some(r.as_ref())
            } else if matches!(r.as_ref(), CryptoExpr::Var(x) if x == param_var) {
                Some(l.as_ref())
            } else {
                None
            };
            match other {
                Some(CryptoExpr::Const(CryptoConst::Zero)) => true,
                Some(CryptoExpr::Const(CryptoConst::One)) => *n >= 1,
                Some(CryptoExpr::Const(CryptoConst::Nat(c))) => nat_fits_in_bits(*c, *n),
                Some(CryptoExpr::Var(u)) => match infer_var_bits(u, prefix_stmts) {
                    Some(n_other) => n_other <= *n,
                    None => false,
                },
                _ => false,
            }
        }
        _ => false,
    }
}

/// Apply a single verified `PrhlStep` to `g` under deterministic `CheckLimits`.
pub fn apply_prhl_step(
    g: &GameIr,
    step: &PrhlStep,
    limits: &CheckLimits,
) -> Result<GameIr, String> {
    let next = match step {
        PrhlStep::AlphaRename { old_var, new_var } => {
            if old_var.trim().is_empty() || new_var.trim().is_empty() {
                return Err("AlphaRename variable names must be non-empty".to_string());
            }
            if old_var == new_var {
                return Err("AlphaRename old_var and new_var must differ".to_string());
            }
            if g.params.iter().any(|p| p == old_var) {
                return Err(format!(
                    "AlphaRename cannot rename game parameter `{old_var}`"
                ));
            }
            // R4-PRV-03: `old_var` must be locally bound in `g.stmts` before any read
            // (prevents renaming ambient/free variables like `secret` to `public_zero`).
            if !var_is_locally_bound_in_stmts(&g.stmts, old_var) {
                return Err(format!(
                    "AlphaRename rejected: `{old_var}` is not locally bound in game `{}`",
                    g.name
                ));
            }
            // RT2-2-1 / RT-2-2 / RT-2-3: Cannot rename any local when an opaque `OracleCall`
            // or `AdvCall` is present (both receive full `GameEnv`).
            if stmts_has_opaque_env_effect(&g.stmts) {
                return Err(format!(
                    "AlphaRename rejected: game `{}` contains an opaque OracleCall/AdvCall that receives full GameEnv",
                    g.name
                ));
            }
            // RT3-2-1: Cannot forge or break `$kp$` key-pair provenance via AlphaRename.
            if contains_kp_tag(old_var) || contains_kp_tag(new_var) {
                return Err(format!(
                    "AlphaRename rejected: cannot rename `$kp$`-tagged identifier (`{old_var}` -> `{new_var}`)"
                ));
            }
            if game_all_vars(g).contains(new_var.as_str()) {
                return Err(format!(
                    "AlphaRename target `{new_var}` already occurs in game `{}` (variable capture)",
                    g.name
                ));
            }
            rename_var_in_game(g, old_var, new_var)
        }

        PrhlStep::DeadAssignElim { stmt_idx } => {
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "DeadAssignElim stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let var = match stmt {
                GameStmt::Assign { var, .. } | GameStmt::Sample { var, .. } => var,
                _ => {
                    return Err(format!(
                        "DeadAssignElim at stmt_idx {} requires Assign or Sample",
                        stmt_idx
                    ));
                }
            };
            let rest = &g.stmts[*stmt_idx + 1..];
            if stmts_reads(rest).contains(var.as_str()) || stmts_has_opaque_env_effect(rest) {
                return Err(format!(
                    "DeadAssignElim rejected: variable `{var}` is still observable after stmt_idx {stmt_idx}"
                ));
            }
            let mut new_stmts = Vec::with_capacity(g.stmts.len().saturating_sub(1));
            new_stmts.extend_from_slice(&g.stmts[..*stmt_idx]);
            new_stmts.extend_from_slice(rest);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::SwapIndependent { stmt_idx } => {
            let Some(next_idx) = stmt_idx.checked_add(1) else {
                return Err(format!(
                    "SwapIndependent stmt_idx {} overflows usize",
                    stmt_idx
                ));
            };
            let (Some(s1), Some(s2)) = (g.stmts.get(*stmt_idx), g.stmts.get(next_idx)) else {
                return Err(format!(
                    "SwapIndependent stmt_idx {} requires stmt_idx + 1 < len {}",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let is_assign_or_sample =
                |s: &GameStmt| matches!(s, GameStmt::Assign { .. } | GameStmt::Sample { .. });
            if !is_assign_or_sample(s1) || !is_assign_or_sample(s2) {
                return Err(format!(
                    "SwapIndependent at stmt_idx {} requires two adjacent Assign/Sample statements",
                    stmt_idx
                ));
            }
            let r1 = stmt_reads(s1);
            let w1 = stmt_writes(s1);
            let r2 = stmt_reads(s2);
            let w2 = stmt_writes(s2);
            if !w1.is_disjoint(&r2) || !w1.is_disjoint(&w2) || !w2.is_disjoint(&r1) {
                return Err(format!(
                    "SwapIndependent at stmt_idx {} failed data-dependence check",
                    stmt_idx
                ));
            }
            let mut new_stmts = g.stmts.clone();
            new_stmts.swap(*stmt_idx, next_idx);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::BijectiveSample {
            stmt_idx,
            var,
            param_var,
            fwd_expr,
            inv_expr,
            fwd_inv_steps,
            inv_fwd_steps,
        } => {
            if var.trim().is_empty() || param_var.trim().is_empty() {
                return Err("BijectiveSample var and param_var must be non-empty".to_string());
            }
            if fwd_inv_steps.len() > limits.max_hops || inv_fwd_steps.len() > limits.max_hops {
                return Err("BijectiveSample rewrite steps exceed max_hops".to_string());
            }
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "BijectiveSample stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let GameStmt::Sample { var: v, domain } = stmt else {
                return Err(format!(
                    "BijectiveSample at stmt_idx {} requires a Sample statement",
                    stmt_idx
                ));
            };
            if v != var {
                return Err(format!(
                    "BijectiveSample var `{var}` does not match sampled variable `{v}`"
                ));
            }
            if !domain.is_valid() {
                return Err(format!(
                    "BijectiveSample sampled domain {:?} is invalid",
                    domain
                ));
            }

            let prefix = &g.stmts[..*stmt_idx];
            let rest = &g.stmts[*stmt_idx + 1..];
            if !expr_preserves_domain(prefix, domain, param_var, fwd_expr) {
                return Err(format!(
                    "BijectiveSample fwd_expr does not preserve sampled domain {:?} (`R2-LEAN-05`)",
                    domain
                ));
            }
            let rest_writes = stmts_writes(rest);
            if rest_writes.contains(var.as_str()) {
                return Err(format!(
                    "BijectiveSample variable `{var}` is overwritten after stmt_idx {stmt_idx}"
                ));
            }
            if stmts_has_opaque_env_effect(rest) {
                return Err(format!(
                    "BijectiveSample rejected: opaque OracleCall/AdvCall in tail can observe or overwrite `{var}` or bijection parameters"
                ));
            }

            let fwd_free = expr_free_vars(fwd_expr);
            let inv_free = expr_free_vars(inv_expr);
            for fv in fwd_free.union(&inv_free) {
                if fv == param_var {
                    continue;
                }
                if fv == var {
                    return Err(format!(
                        "BijectiveSample bijection expression illegally references sampled var `{var}` directly"
                    ));
                }
                if rest_writes.contains(fv.as_str()) {
                    return Err(format!(
                        "BijectiveSample parameter `{fv}` is mutated after stmt_idx {stmt_idx}"
                    ));
                }
            }

            validate_expr_limits(fwd_expr, limits.max_expr_depth, limits.max_expr_nodes)
                .map_err(|e| format!("BijectiveSample fwd_expr: {e}"))?;
            validate_expr_limits(inv_expr, limits.max_expr_depth, limits.max_expr_nodes)
                .map_err(|e| format!("BijectiveSample inv_expr: {e}"))?;

            let target_param = CryptoExpr::Var(param_var.clone());
            let fwd_of_inv = subst_single_expr(fwd_expr, param_var, inv_expr);
            replay_crypto_expr_steps(
                &fwd_of_inv,
                &target_param,
                fwd_inv_steps,
                limits.max_expr_depth,
                limits.max_expr_nodes,
            )
            .map_err(|e| format!("BijectiveSample fwd(inv(x)) == x check failed: {e}"))?;

            let inv_of_fwd = subst_single_expr(inv_expr, param_var, fwd_expr);
            replay_crypto_expr_steps(
                &inv_of_fwd,
                &target_param,
                inv_fwd_steps,
                limits.max_expr_depth,
                limits.max_expr_nodes,
            )
            .map_err(|e| format!("BijectiveSample inv(fwd(x)) == x check failed: {e}"))?;

            let replacement = subst_single_expr(fwd_expr, param_var, &CryptoExpr::Var(var.clone()));
            let new_rest = subst_var_in_stmts(rest, var, &replacement);
            let mut new_stmts = Vec::with_capacity(g.stmts.len());
            new_stmts.extend_from_slice(&g.stmts[..=*stmt_idx]);
            new_stmts.extend(new_rest);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::ExprRewriteAt {
            stmt_idx,
            expected_rhs,
            steps,
        } => {
            if steps.len() > limits.max_hops {
                return Err("ExprRewriteAt steps exceed max_hops".to_string());
            }
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "ExprRewriteAt stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let new_stmt = match stmt {
                GameStmt::Assign { var, expr } => {
                    replay_crypto_expr_steps(
                        expr,
                        expected_rhs,
                        steps,
                        limits.max_expr_depth,
                        limits.max_expr_nodes,
                    )
                    .map_err(|e| format!("ExprRewriteAt stmt_idx {stmt_idx} Assign failed: {e}"))?;
                    GameStmt::Assign {
                        var: var.clone(),
                        expr: expected_rhs.clone(),
                    }
                }
                GameStmt::Return { expr } => {
                    replay_crypto_expr_steps(
                        expr,
                        expected_rhs,
                        steps,
                        limits.max_expr_depth,
                        limits.max_expr_nodes,
                    )
                    .map_err(|e| format!("ExprRewriteAt stmt_idx {stmt_idx} Return failed: {e}"))?;
                    GameStmt::Return {
                        expr: expected_rhs.clone(),
                    }
                }
                GameStmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                } => {
                    replay_crypto_expr_steps(
                        cond,
                        expected_rhs,
                        steps,
                        limits.max_expr_depth,
                        limits.max_expr_nodes,
                    )
                    .map_err(|e| format!("ExprRewriteAt stmt_idx {stmt_idx} If cond failed: {e}"))?;
                    GameStmt::If {
                        cond: expected_rhs.clone(),
                        then_stmts: then_stmts.clone(),
                        else_stmts: else_stmts.clone(),
                    }
                }
                _ => {
                    return Err(format!(
                        "ExprRewriteAt at stmt_idx {} requires Assign, Return, or If",
                        stmt_idx
                    ));
                }
            };
            let mut new_stmts = g.stmts.clone();
            new_stmts[*stmt_idx] = new_stmt;
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::InlineCall { stmt_idx, callee } => {
            validate_game_limits(callee, limits)?;
            let mut caller_protected = g.private_state.clone();
            for p in &g.params {
                if !caller_protected.contains(p) {
                    caller_protected.push(p.clone());
                }
            }
            for pv in &callee.private_state {
                if g.params.contains(pv) {
                    return Err(format!(
                        "private_state_leak: callee `{}` private variable `{}` collides with game param",
                        callee.name, pv
                    ));
                }
            }
            let new_stmts = inline_oracle_at(&g.stmts, *stmt_idx, callee, &caller_protected)?;
            let mut private_state = g.private_state.clone();
            private_state.extend(callee.private_state.iter().cloned());
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state,
                stmts: new_stmts,
            }
        }

        PrhlStep::LoopUnroll { stmt_idx } => {
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "LoopUnroll stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } = stmt
            else {
                return Err(format!(
                    "LoopUnroll at stmt_idx {} requires a Loop statement",
                    stmt_idx
                ));
            };
            if *bound_val == 0 || *bound_val > MAX_LOOP_UNROLL {
                return Err(format!(
                    "LoopUnroll bound_val {} must be in 1..={}",
                    bound_val, MAX_LOOP_UNROLL
                ));
            }
            if idx_var.trim().is_empty() {
                return Err("LoopUnroll requires non-empty idx_var".to_string());
            }
            // RT3-2-2: Require exact canonical decimal agreement between `bound_expr` and `bound_val`.
            if bound_expr.trim() != bound_val.to_string() {
                return Err(format!(
                    "LoopUnroll rejected: bound_expr `{bound_expr}` does not match canonical bound_val `{bound_val}`"
                ));
            }
            // R4-PRV-04 / R2-LEAN-05 / RT2-2-1: Reject unrolling if the loop body writes `idx_var`
            // (including inside `If` branches or `SetFlag`), if `idx_var` is read after the loop,
            // or if `idx_var` is observable via `OracleCall` (as `private_state`) or `AdvCall`.
            let tail = &g.stmts[*stmt_idx + 1..];
            if stmts_writes(body).contains(idx_var.as_str()) {
                return Err(format!(
                    "LoopUnroll rejected: loop body mutates index variable `{idx_var}`"
                ));
            }
            if stmts_reads(tail).contains(idx_var.as_str()) {
                return Err(format!(
                    "LoopUnroll rejected: loop index `{idx_var}` is read after the loop"
                ));
            }
            if stmts_has_opaque_env_effect(body) || stmts_has_opaque_env_effect(tail) {
                return Err(format!(
                    "LoopUnroll rejected: loop index `{idx_var}` is observable via OracleCall/AdvCall"
                ));
            }

            let mut unrolled = Vec::new();
            for i in 0..*bound_val {
                let iter_stmts =
                    subst_var_in_stmts(body, idx_var, &CryptoExpr::Const(CryptoConst::Nat(i)));
                unrolled.extend(iter_stmts);
            }

            let mut new_stmts = Vec::with_capacity(g.stmts.len() + unrolled.len());
            new_stmts.extend_from_slice(&g.stmts[..*stmt_idx]);
            new_stmts.extend(unrolled);
            new_stmts.extend_from_slice(&g.stmts[*stmt_idx + 1..]);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::BranchCollapse { stmt_idx } => {
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "BranchCollapse stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } = stmt
            else {
                return Err(format!(
                    "BranchCollapse at stmt_idx {} requires an If statement",
                    stmt_idx
                ));
            };
            let chosen: &[GameStmt] = if *cond == CryptoExpr::Const(CryptoConst::One) {
                then_stmts
            } else if *cond == CryptoExpr::Const(CryptoConst::Zero) {
                else_stmts
            } else if then_stmts == else_stmts {
                then_stmts
            } else {
                return Err(format!(
                    "BranchCollapse at stmt_idx {} requires cond One/Zero or identical branches",
                    stmt_idx
                ));
            };
            let mut new_stmts = Vec::with_capacity(g.stmts.len() + chosen.len());
            new_stmts.extend_from_slice(&g.stmts[..*stmt_idx]);
            new_stmts.extend_from_slice(chosen);
            new_stmts.extend_from_slice(&g.stmts[*stmt_idx + 1..]);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }
    };

    validate_game_limits(&next, limits)?;
    Ok(next)
}

/// Replay a sequence of `PrhlStep`s from `g_from` to `g_to` under `limits`.
/// Succeeds iff every step is valid and final `params` and `stmts` equal `g_to`.
pub fn replay_prhl_steps(
    g_from: &GameIr,
    g_to: &GameIr,
    steps: &[PrhlStep],
    limits: &CheckLimits,
) -> Result<(), String> {
    if steps.len() > limits.max_hops {
        return Err(format!(
            "pRHL step count {} exceeds max_hops {}",
            steps.len(),
            limits.max_hops
        ));
    }
    validate_game_limits(g_from, limits)?;
    validate_game_limits(g_to, limits)?;

    let mut cur = g_from.clone();
    for (idx, step) in steps.iter().enumerate() {
        cur = apply_prhl_step(&cur, step, limits)
            .map_err(|e| format!("pRHL step {idx}: {e}"))?;
    }

    if cur.params == g_to.params
        && cur.private_state == g_to.private_state
        && cur.stmts == g_to.stmts
    {
        Ok(())
    } else {
        Err(format!(
            "pRHL replay mismatch: final game does not match target `{}` (params, private_state, and stmts must match)",
            g_to.name
        ))
    }
}

fn check_flag_monotonic(stmts: &[GameStmt], bad_flag: &str, game_name: &str) -> Result<(), String> {
    for stmt in stmts {
        match stmt {
            GameStmt::Assign { var, expr } => {
                if var == bad_flag && *expr != CryptoExpr::Const(CryptoConst::One) {
                    return Err(format!(
                        "game `{game_name}` non-monotonically assigns `{bad_flag}` to non-One expression"
                    ));
                }
            }
            GameStmt::Sample { var, .. } => {
                if var == bad_flag {
                    return Err(format!(
                        "game `{game_name}` illegally samples into bad_flag `{bad_flag}`"
                    ));
                }
            }
            GameStmt::OracleCall { dst, .. } => {
                if dst == bad_flag {
                    return Err(format!(
                        "game `{game_name}` illegally overwrites bad_flag `{bad_flag}` via OracleCall"
                    ));
                }
            }
            GameStmt::AdvCall {
                dst, write_state, ..
            } => {
                if dst == bad_flag || write_state.iter().any(|w| w == bad_flag) {
                    return Err(format!(
                        "game `{game_name}` illegally mutates bad_flag `{bad_flag}` via AdvCall"
                    ));
                }
            }
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                check_flag_monotonic(then_stmts, bad_flag, game_name)?;
                check_flag_monotonic(else_stmts, bad_flag, game_name)?;
            }
            GameStmt::Loop { idx_var, body, .. } => {
                if idx_var == bad_flag {
                    return Err(format!(
                        "game `{game_name}` illegally uses bad_flag `{bad_flag}` as Loop idx_var"
                    ));
                }
                check_flag_monotonic(body, bad_flag, game_name)?;
            }
            GameStmt::SetFlag { .. } | GameStmt::Return { .. } => {}
        }
    }
    Ok(())
}

fn contains_flag_set(stmts: &[GameStmt], bad_flag: &str) -> bool {
    for stmt in stmts {
        match stmt {
            GameStmt::Return { .. } => return false,
            GameStmt::SetFlag { bad_flag: f } if f == bad_flag => return true,
            GameStmt::Assign { var, expr }
                if var == bad_flag && *expr == CryptoExpr::Const(CryptoConst::One) =>
            {
                return true;
            }
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if contains_flag_set(then_stmts, bad_flag)
                    || contains_flag_set(else_stmts, bad_flag)
                {
                    return true;
                }
            }
            GameStmt::Loop { body, .. } => {
                if contains_flag_set(body, bad_flag) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmts_guarantee_bad(stmts: &[GameStmt], bad_flag: &str) -> bool {
    for stmt in stmts {
        match stmt {
            // R4-PRV-06: Dead SetFlag after Return is unreachable and does NOT guarantee `bad`.
            GameStmt::Return { .. } => return false,
            GameStmt::SetFlag { bad_flag: f } if f == bad_flag => return true,
            GameStmt::Assign { var, expr }
                if var == bad_flag && *expr == CryptoExpr::Const(CryptoConst::One) =>
            {
                return true;
            }
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if stmts_guarantee_bad(then_stmts, bad_flag)
                    && stmts_guarantee_bad(else_stmts, bad_flag)
                {
                    return true;
                }
            }
            // Loops may execute 0 times or conditionally; never propagate bad_guaranteed out.
            GameStmt::Loop { .. } => {}
            _ => {}
        }
    }
    false
}

fn check_stmts_identical_until_bad(
    s1s: &[GameStmt],
    s2s: &[GameStmt],
    bad_flag: &str,
    mut bad_guaranteed: bool,
) -> Result<bool, String> {
    if bad_guaranteed {
        return Ok(true);
    }

    let max_len = s1s.len().max(s2s.len());
    for i in 0..max_len {
        if bad_guaranteed {
            return Ok(true);
        }
        let (Some(s1), Some(s2)) = (s1s.get(i), s2s.get(i)) else {
            return Err(format!(
                "games have differing lengths at stmt_idx {i} before `{bad_flag}` is guaranteed set"
            ));
        };

        if s1 == s2 {
            match s1 {
                GameStmt::Return { .. } => {
                    return Ok(bad_guaranteed);
                }
                GameStmt::SetFlag { bad_flag: f } if f == bad_flag => {
                    bad_guaranteed = true;
                }
                GameStmt::Assign { var, expr }
                    if var == bad_flag && *expr == CryptoExpr::Const(CryptoConst::One) =>
                {
                    bad_guaranteed = true;
                }
                GameStmt::If {
                    then_stmts,
                    else_stmts,
                    ..
                } => {
                    if stmts_guarantee_bad(then_stmts, bad_flag)
                        && stmts_guarantee_bad(else_stmts, bad_flag)
                    {
                        bad_guaranteed = true;
                    }
                }
                _ => {}
            }
            continue;
        }

        match (s1, s2) {
            (
                GameStmt::If {
                    cond: c1,
                    then_stmts: t1,
                    else_stmts: e1,
                },
                GameStmt::If {
                    cond: c2,
                    then_stmts: t2,
                    else_stmts: e2,
                },
            ) if c1 == c2 => {
                if *c1 == CryptoExpr::Var(bad_flag.to_string()) {
                    // Inside `then`, `bad_flag` is guaranteed true, so `t1` and `t2` may differ.
                    let else_bad = check_stmts_identical_until_bad(e1, e2, bad_flag, false)?;
                    if else_bad {
                        bad_guaranteed = true;
                    }
                } else {
                    let then_bad = check_stmts_identical_until_bad(t1, t2, bad_flag, false)?;
                    let else_bad = check_stmts_identical_until_bad(e1, e2, bad_flag, false)?;
                    if then_bad && else_bad {
                        bad_guaranteed = true;
                    }
                }
            }
            (
                GameStmt::Loop {
                    bound_expr: be1,
                    bound_val: bv1,
                    idx_var: iv1,
                    body: b1,
                },
                GameStmt::Loop {
                    bound_expr: be2,
                    bound_val: bv2,
                    idx_var: iv2,
                    body: b2,
                },
            ) if be1 == be2 && bv1 == bv2 && iv1 == iv2 => {
                // Verify body is identical until bad, but DO NOT propagate `bad_guaranteed` outside.
                let _ = check_stmts_identical_until_bad(b1, b2, bad_flag, false)?;
            }
            _ => {
                return Err(format!(
                    "games diverge at stmt_idx {i} before `{bad_flag}` is guaranteed set"
                ));
            }
        }
    }

    Ok(bad_guaranteed)
}

/// Structurally verify the Fundamental Lemma of Game Playing (`is_identical_until_bad`):
/// - `bad_flag` is non-empty and NOT a game parameter (`bad_flag ∉ g.params`),
/// - `g_from.params == g_to.params`,
/// - `bad_flag` is strictly monotonic (`false -> true` only) in BOTH games,
/// - `bad_flag` is actually set in at least one of the two games,
/// - statements may differ ONLY once `bad_flag` is guaranteed true (after `SetFlag(bad_flag)`
///   in the same block or inside the `then` branch of `If(Var(bad_flag), _, _)`).
pub fn is_identical_until_bad(
    g_from: &GameIr,
    g_to: &GameIr,
    bad_flag: &str,
) -> Result<(), String> {
    if bad_flag.trim().is_empty() {
        return Err("bad_flag must be non-empty".to_string());
    }
    if g_from.params != g_to.params {
        return Err(format!(
            "identical-until-bad parameter mismatch between `{}` and `{}`",
            g_from.name, g_to.name
        ));
    }
    // R4-PRV-06: `bad_flag` must start at `false`, so it cannot be an attacker-controlled parameter.
    if g_from.params.iter().any(|p| p == bad_flag) || g_to.params.iter().any(|p| p == bad_flag) {
        return Err(format!(
            "bad_flag `{bad_flag}` cannot be a game parameter in `{}` / `{}`",
            g_from.name, g_to.name
        ));
    }

    check_flag_monotonic(&g_from.stmts, bad_flag, &g_from.name)?;
    check_flag_monotonic(&g_to.stmts, bad_flag, &g_to.name)?;

    if !contains_flag_set(&g_from.stmts, bad_flag) && !contains_flag_set(&g_to.stmts, bad_flag) {
        return Err(format!(
            "bad_flag `{bad_flag}` is never set in `{}` or `{}`",
            g_from.name, g_to.name
        ));
    }

    let _ = check_stmts_identical_until_bad(&g_from.stmts, &g_to.stmts, bad_flag, false)?;
    Ok(())
}
