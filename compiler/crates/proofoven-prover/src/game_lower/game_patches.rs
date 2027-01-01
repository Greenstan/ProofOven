use proofoven_syntax::{CallArg, Expr, GamePatch, Pattern, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::lower_stmt::lower_syntax_stmts;
use super::resolve_games::{ResolvedGame, expr_eq_ignore_span, extract_param_group_vars, extract_param_non_group_vars, extract_param_types, replace_expr_in_stmts};

fn stmt_binding_ident(stmt: &Stmt) -> Option<&str> {
    match stmt {
        Stmt::Assign {
            pattern: Pattern::Ident(v),
            ..
        }
        | Stmt::Sample {
            pattern: Pattern::Ident(v),
            ..
        }
        | Stmt::Recv {
            pattern: Pattern::Ident(v),
            ..
        } => Some(v.as_str()),
        _ => None,
    }
}

fn insert_stmt_preserving_return(stmts: &mut Vec<Spanned<Stmt>>, new_stmt: Spanned<Stmt>) {
    if matches!(new_stmt.node, Stmt::Return(_)) {
        if let Some(last) = stmts.last_mut() {
            if matches!(last.node, Stmt::Return(_)) {
                *last = new_stmt;
            } else {
                stmts.push(new_stmt);
            }
        } else {
            stmts.push(new_stmt);
        }
        return;
    }
    // R3-PRV-09: If the patch rebinds an existing variable (`k = 0:128` patching `k <-$ Bits(128)`),
    // replace that statement IN PLACE at its original position rather than appending dead code!
    if let Some(target_var) = stmt_binding_ident(&new_stmt.node) {
        if let Some(pos) = stmts
            .iter()
            .position(|s| stmt_binding_ident(&s.node) == Some(target_var))
        {
            stmts[pos] = new_stmt;
            return;
        }
    }
    if matches!(stmts.last().map(|s| &s.node), Some(Stmt::Return(_))) {
        let idx = stmts.len() - 1;
        stmts.insert(idx, new_stmt);
    } else {
        stmts.push(new_stmt);
    }
}

fn stmts_eq_ignore_span(a: &[Spanned<Stmt>], b: &[Spanned<Stmt>]) -> bool {
    lower_syntax_stmts(a) == lower_syntax_stmts(b)
}

/// Apply `GamePatch` entries and any extra body statements on top of `base_stmts` (Spec 14 PRF-13),
/// collecting validation errors for unmatched `replace` targets (`R3-PRV-09`).
pub fn apply_game_patches_checked(
    base_stmts: &[Spanned<Stmt>],
    patches: &[Spanned<GamePatch>],
    extra_body: &[Spanned<Stmt>],
) -> (Vec<Spanned<Stmt>>, Vec<String>) {
    let mut stmts = base_stmts.to_vec();
    let mut errors = Vec::new();
    for patch in patches {
        match &patch.node {
            GamePatch::Replace {
                target,
                replacement,
            } => {
                let next = replace_expr_in_stmts(&stmts, &target.node, replacement);
                if stmts_eq_ignore_span(&stmts, &next)
                    && !expr_eq_ignore_span(&target.node, &replacement.node)
                {
                    errors.push(format!(
                        "game patch `replace` target did not match any expression in base game"
                    ));
                }
                stmts = next;
            }
            GamePatch::Stmt(s) => {
                insert_stmt_preserving_return(&mut stmts, Spanned::new(s.clone(), patch.span));
            }
            GamePatch::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                let marker = Spanned::new(
                    Stmt::Expr(Spanned::new(
                        Expr::Call {
                            callee: Box::new(Spanned::new(
                                Expr::Ident(format!("__on_{trigger}")),
                                patch.span,
                            )),
                            using: Vec::new(),
                            args: args
                                .iter()
                                .map(|a| CallArg {
                                    name: None,
                                    value: a.clone(),
                                })
                                .collect(),
                        },
                        patch.span,
                    )),
                    patch.span,
                );
                insert_stmt_preserving_return(&mut stmts, marker);
                if let Some(g) = guard {
                    insert_stmt_preserving_return(
                        &mut stmts,
                        Spanned::new(
                            Stmt::If {
                                cond: g.clone(),
                                then_branch: body.clone(),
                                else_branch: None,
                            },
                            patch.span,
                        ),
                    );
                } else {
                    for bs in body {
                        insert_stmt_preserving_return(&mut stmts, bs.clone());
                    }
                }
            }
        }
    }
    for s in extra_body {
        stmts.push(s.clone());
    }
    (stmts, errors)
}

/// Apply `GamePatch` entries and any extra body statements on top of `base_stmts` (Spec 14 PRF-13).
pub fn apply_game_patches(
    base_stmts: &[Spanned<Stmt>],
    patches: &[Spanned<GamePatch>],
    extra_body: &[Spanned<Stmt>],
) -> Vec<Spanned<Stmt>> {
    apply_game_patches_checked(base_stmts, patches, extra_body).0
}

fn extract_base_game_name(base: &Expr) -> Option<String> {
    match base {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Call { callee, .. } => match &callee.node {
            Expr::Ident(s) => Some(s.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Resolve all `TopDecl::Game` declarations transitively, applying `base` inheritance and
/// `with:` patches (`Replace`, `Stmt`, `OnHandler`) cleanly before lowering (Spec 14 PRF-13).
/// Rejects unknown base games, cyclic inheritance, and unmatched `replace` targets (`R3-PRV-09`).
pub fn collect_resolved_games(decls: &[&Spanned<TopDecl>]) -> BTreeMap<String, ResolvedGame> {
    struct RawGame<'a> {
        params: Vec<String>,
        param_types: BTreeMap<String, String>,
        group_params: BTreeSet<String>,
        non_group_params: BTreeSet<String>,
        base: Option<&'a Spanned<Expr>>,
        patches: &'a [Spanned<GamePatch>],
        body: &'a [Spanned<Stmt>],
    }

    let mut raw: BTreeMap<String, RawGame<'_>> = BTreeMap::new();
    for d in decls {
        if let TopDecl::Game {
            name,
            params,
            base,
            patches,
            body,
            ..
        } = &d.node
        {
            raw.insert(
                name.clone(),
                RawGame {
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    param_types: extract_param_types(params),
                    group_params: extract_param_group_vars(params),
                    non_group_params: extract_param_non_group_vars(params),
                    base: base.as_ref(),
                    patches: patches.as_slice(),
                    body: body.as_slice(),
                },
            );
        }
    }

    fn resolve_rec(
        name: &str,
        raw: &BTreeMap<String, RawGame<'_>>,
        cache: &mut BTreeMap<String, ResolvedGame>,
        visiting: &mut BTreeSet<String>,
    ) -> ResolvedGame {
        if let Some(existing) = cache.get(name) {
            return existing.clone();
        }
        let Some(rg) = raw.get(name) else {
            return ResolvedGame::default();
        };
        if !visiting.insert(name.to_string()) {
            return ResolvedGame {
                params: rg.params.clone(),
                body: rg.body.to_vec(),
                param_types: rg.param_types.clone(),
                group_params: rg.group_params.clone(),
                non_group_params: rg.non_group_params.clone(),
                patch_errors: vec![format!("cyclic game inheritance involving '{name}'")],
            };
        }
        let mut errors = Vec::new();
        let (base_params, base_types, base_groups, base_non_groups, base_stmts) =
            if let Some(base_expr) = rg.base {
                if let Some(bn) = extract_base_game_name(&base_expr.node) {
                    if raw.contains_key(&bn) {
                        let res = resolve_rec(&bn, raw, cache, visiting);
                        errors.extend(res.patch_errors);
                        (
                            res.params,
                            res.param_types,
                            res.group_params,
                            res.non_group_params,
                            res.body,
                        )
                    } else {
                        errors.push(format!(
                            "game '{name}' inherits from unknown base game '{bn}'"
                        ));
                        (
                            Vec::new(),
                            BTreeMap::new(),
                            BTreeSet::new(),
                            BTreeSet::new(),
                            Vec::new(),
                        )
                    }
                } else {
                    errors.push(format!(
                        "game '{name}' has invalid base game expression"
                    ));
                    (
                        Vec::new(),
                        BTreeMap::new(),
                        BTreeSet::new(),
                        BTreeSet::new(),
                        Vec::new(),
                    )
                }
            } else {
                (
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeSet::new(),
                    BTreeSet::new(),
                    Vec::new(),
                )
            };
        visiting.remove(name);

        let params = if rg.params.is_empty() {
            base_params
        } else {
            rg.params.clone()
        };
        let mut param_types = base_types;
        for (k, v) in &rg.param_types {
            param_types.insert(k.clone(), v.clone());
        }
        let mut group_params = base_groups;
        let mut non_group_params = base_non_groups;
        for g in &rg.group_params {
            group_params.insert(g.clone());
            non_group_params.remove(g);
        }
        for ng in &rg.non_group_params {
            non_group_params.insert(ng.clone());
            group_params.remove(ng);
        }
        let (body, patch_errs) = apply_game_patches_checked(&base_stmts, rg.patches, rg.body);
        errors.extend(patch_errs);
        let resolved = ResolvedGame {
            params,
            body,
            param_types,
            group_params,
            non_group_params,
            patch_errors: errors,
        };
        cache.insert(name.to_string(), resolved.clone());
        resolved
    }

    let mut cache = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    let names: Vec<String> = raw.keys().cloned().collect();
    for name in names {
        resolve_rec(&name, &raw, &mut cache, &mut visiting);
    }
    cache
}

/// Resolve a proof-local `ProofItem::Game` (`game H2 = H1 with: ...`) against already-resolved games.
pub fn resolve_local_game(
    base: Option<&Spanned<Expr>>,
    patches: &[Spanned<GamePatch>],
    body: &[Spanned<Stmt>],
    known_games: &BTreeMap<String, ResolvedGame>,
) -> ResolvedGame {
    let mut errors = Vec::new();
    let (params, param_types, group_params, non_group_params, base_stmts) = if let Some(b) = base {
        if let Some(bn) = extract_base_game_name(&b.node) {
            if let Some(g) = known_games.get(&bn) {
                errors.extend(g.patch_errors.clone());
                (
                    g.params.clone(),
                    g.param_types.clone(),
                    g.group_params.clone(),
                    g.non_group_params.clone(),
                    g.body.clone(),
                )
            } else {
                errors.push(format!("local game inherits from unknown base game '{bn}'"));
                (
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeSet::new(),
                    BTreeSet::new(),
                    Vec::new(),
                )
            }
        } else {
            errors.push("local game has invalid base game expression".to_string());
            (
                Vec::new(),
                BTreeMap::new(),
                BTreeSet::new(),
                BTreeSet::new(),
                Vec::new(),
            )
        }
    } else {
        (
            Vec::new(),
            BTreeMap::new(),
            BTreeSet::new(),
            BTreeSet::new(),
            Vec::new(),
        )
    };
    let (resolved_body, patch_errs) = apply_game_patches_checked(&base_stmts, patches, body);
    errors.extend(patch_errs);
    ResolvedGame {
        params,
        body: resolved_body,
        param_types,
        group_params,
        non_group_params,
        patch_errors: errors,
    }
}

