//! Stdlib assumption/notion shadowing guards and `@roles`/named-arg helpers.

use super::ast_eq::normalize_assumption_name;
use super::stmt_eq::stmts_eq_ignore_span;
use proofoven_prover::{lookup_std_assumption, lookup_std_notion};
use proofoven_syntax::{parse, CallArg, Expr, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

/// Extract `(real_body, ideal_body)` from an assumption's nested `games`, failing closed
/// on duplicate game names (case-insensitively, e.g. `Real` + `real` or two `Real` games — Opus R2-2).
pub(crate) fn extract_assumption_real_ideal<'a>(
    games: &'a [Spanned<TopDecl>],
) -> Result<(Option<&'a [Spanned<Stmt>]>, Option<&'a [Spanned<Stmt>]>), String> {
    let mut seen_names: BTreeSet<String> = BTreeSet::new();
    let mut real_body = None;
    let mut ideal_body = None;
    for g in games {
        if let TopDecl::Game { name, body, .. } = &g.node {
            let low = name.to_ascii_lowercase();
            if !seen_names.insert(low.clone()) {
                return Err(format!(
                    "assumption declares duplicate game `{name}` (case-insensitive collision)"
                ));
            }
            if low == "real" {
                real_body = Some(body.as_slice());
            } else if low == "ideal" {
                ideal_body = Some(body.as_slice());
            }
        }
    }
    Ok((real_body, ideal_body))
}

/// G1: Reject any local `assumption <Name>` that shadows a stdlib assumption (e.g. `DDH`, `PRF`,
/// `PRP`, `CDH`, etc.) unless its `Real` and `Ideal` games are span-free structurally equivalent
/// to the canonical stdlib definition.
pub(crate) fn check_no_invalid_stdlib_assumption_shadowing(
    decls: &[&Spanned<TopDecl>],
    referenced_assump: &str,
) -> Result<(), String> {
    let want_norm = normalize_assumption_name(referenced_assump);
    for d in decls {
        if let TopDecl::Assumption {
            name, body, games, ..
        } = &d.node
        {
            if normalize_assumption_name(name) != want_norm {
                continue;
            }
            let Some(std_spec) = lookup_std_assumption(&want_norm) else {
                // Non-stdlib assumption base shadowing a built-in slice primitive (e.g. `BlockCipher`):
                return Err(format!(
                    "local assumption `{name}` shadows built-in assumption `{referenced_assump}`"
                ));
            };
            let std_ast = parse(std_spec.source).map_err(|e| {
                format!("failed to parse std.assump.{}: {e:?}", std_spec.name)
            })?;
            let std_decl = std_ast.items.iter().find_map(|it| match &it.node {
                TopDecl::Assumption {
                    body: sb,
                    games: sg,
                    ..
                } => Some((sb.as_slice(), sg.as_slice())),
                _ => None,
            });
            let Some((std_body, std_games)) = std_decl else {
                return Err(format!(
                    "local assumption `{name}` shadows stdlib `{}`",
                    std_spec.name
                ));
            };
            if !stmts_eq_ignore_span(body, std_body) || games.len() != std_games.len() {
                return Err(format!(
                    "local assumption `{name}` shadows stdlib `{}` with non-canonical definition",
                    std_spec.name
                ));
            }
            let (loc_real, loc_ideal) = extract_assumption_real_ideal(games)?;
            let (std_real, std_ideal) = extract_assumption_real_ideal(std_games)?;
            let matches_canonical = match ((loc_real, std_real), (loc_ideal, std_ideal)) {
                ((Some(lr), Some(sr)), (Some(li), Some(si))) => {
                    stmts_eq_ignore_span(lr, sr) && stmts_eq_ignore_span(li, si)
                }
                ((None, None), (None, None)) => stmts_eq_ignore_span(body, std_body),
                _ => false,
            };
            if !matches_canonical {
                return Err(format!(
                    "local assumption `{name}` shadows stdlib `{}` with non-canonical Real/Ideal games",
                    std_spec.name
                ));
            }
        }
    }
    Ok(())
}

/// G1: Reject any local `game <Notion>` that shadows a stdlib security notion (e.g. `IND_CPA`,
/// `EUF_CMA`) with a non-canonical game body.
pub(crate) fn check_no_invalid_stdlib_notion_shadowing(
    decls: &[&Spanned<TopDecl>],
    referenced_notion: &str,
) -> Result<(), String> {
    let want_norm = normalize_assumption_name(referenced_notion);
    let Some(std_spec) = lookup_std_notion(&want_norm) else {
        return Ok(());
    };
    let std_ast = parse(std_spec.source)
        .map_err(|e| format!("failed to parse std.notions.{}: {e:?}", std_spec.name))?;
    let std_body = std_ast.items.iter().find_map(|it| match &it.node {
        TopDecl::Game { body, .. } => Some(body.as_slice()),
        _ => None,
    });
    for d in decls {
        if let TopDecl::Game { name, body, .. } = &d.node {
            if normalize_assumption_name(name) == want_norm {
                let matches = std_body.is_some_and(|sb| stmts_eq_ignore_span(body, sb));
                if !matches {
                    return Err(format!(
                        "local game `{name}` shadows stdlib notion `{}` with non-canonical definition",
                        std_spec.name
                    ));
                }
            }
        }
    }
    Ok(())
}

/// AUD-KRN-01: Extract `@roles(...)` key-value bindings (e.g. `@roles(msg="m", pk="pk")`)
/// from an attribute list.
pub(crate) fn extract_roles_map(attrs: &[proofoven_syntax::Attr]) -> BTreeMap<String, String> {
    let mut roles = BTreeMap::new();
    for attr in attrs {
        if attr.name == "roles" {
            for arg in &attr.args {
                if let Some(role_key) = &arg.name {
                    let val = match &arg.value.node {
                        Expr::Str(s) => Some(s.clone()),
                        Expr::Ident(s) => Some(s.clone()),
                        _ => None,
                    };
                    if let Some(v) = val {
                        roles.insert(role_key.clone(), v);
                    }
                }
            }
        }
    }
    roles
}

/// AUD-KRN-01: Order call arguments against formal parameter names (honoring named arguments
/// like `f(pt = k, key = m)` and rejecting duplicate or unknown named arguments).
pub(crate) fn bind_call_args_by_names<'a>(
    args: &'a [CallArg],
    param_names: &[&str],
) -> Result<Vec<&'a Spanned<Expr>>, String> {
    if args.len() != param_names.len() {
        return Err(format!(
            "arity mismatch: expected {} args, got {}",
            param_names.len(),
            args.len()
        ));
    }
    let has_named = args.iter().any(|a| a.name.is_some());
    if !has_named {
        return Ok(args.iter().map(|a| &a.value).collect());
    }
    let mut slots: Vec<Option<&'a Spanned<Expr>>> = vec![None; param_names.len()];
    let mut next_pos = 0usize;
    for arg in args {
        if let Some(name) = &arg.name {
            let Some(pos) = param_names.iter().position(|p| p == name) else {
                return Err(format!(
                    "unknown named argument `{name}` (expected one of [{}])",
                    param_names.join(", ")
                ));
            };
            if slots[pos].is_some() {
                return Err(format!("duplicate argument for parameter `{name}`"));
            }
            slots[pos] = Some(&arg.value);
        } else {
            while next_pos < slots.len() && slots[next_pos].is_some() {
                next_pos += 1;
            }
            if next_pos >= slots.len() {
                return Err("too many positional arguments".to_string());
            }
            slots[next_pos] = Some(&arg.value);
            next_pos += 1;
        }
    }
    slots
        .into_iter()
        .enumerate()
        .map(|(i, opt)| opt.ok_or_else(|| format!("missing argument for parameter `{}`", param_names[i])))
        .collect()
}
