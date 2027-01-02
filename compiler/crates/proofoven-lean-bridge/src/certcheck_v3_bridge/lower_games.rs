//! `IND_CPA` and `DDH` game lowering into `CoreV3` programs.

use super::algebra::{order_encrypt_args_with_roles, verify_pke_decrypt_correctness};
use super::extract::{
    find_algebra_and_trusted_instance, find_reduction_distinguish, find_scheme_methods,
    parse_assumption_base_and_group, SchemeMethodsV3,
};
use super::guards::{
    check_no_invalid_stdlib_assumption_shadowing, check_no_invalid_stdlib_notion_shadowing,
};
use super::lower::CoreV3Lowerer;
use super::scope::{collect_theorem_scope_decls, FnDeclRef, ReductionCostCounters};
use super::LoweredCoreV3Bundle;
use proofoven_certcheck::core_v3::{CoreExpr, CoreProg, CoreStmt, CoreType};
use proofoven_ir::TypedIr;
use proofoven_prover::{STD_ASSUMP_DDH_SRC, STD_NOTION_IND_CPA_SRC};
use proofoven_syntax::{parse, Expr, Pattern, Spanned, Stmt, TopDecl};
use std::collections::BTreeMap;

/// Lower `IND_CPA(S, A)` from `STD_NOTION_IND_CPA_SRC` with the user's `keygen` and `encrypt`.
fn lower_ind_cpa_real_game(
    group_name: &str,
    scheme_name: &str,
    methods: &SchemeMethodsV3<'_>,
) -> Result<CoreProg, String> {
    let notion_ast = parse(STD_NOTION_IND_CPA_SRC)
        .map_err(|e| format!("failed to parse std.notions.IND_CPA: {e:?}"))?;
    let game = notion_ast.items.iter().find_map(|it| match &it.node {
        TopDecl::Game {
            name, params, body, ..
        } if name == "IND_CPA" => Some((params.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((game_params, game_body)) = game else {
        return Err("std.notions.IND_CPA missing `game IND_CPA`".to_string());
    };
    let scheme_param = game_params
        .first()
        .map(|p| p.name.as_str())
        .unwrap_or("S");
    let adv_param = game_params.get(1).map(|p| p.name.as_str()).unwrap_or("A");

    let mut lowerer = CoreV3Lowerer::new(group_name.to_string());
    let mut scope: BTreeMap<String, CoreExpr> = BTreeMap::new();

    for sp in game_body {
        match &sp.node {
            Stmt::Sample { pattern, dist, .. } => {
                let Pattern::Ident(raw) = pattern else {
                    return Err("IND_CPA sample pattern must be identifier".to_string());
                };
                let ty = lowerer.lower_sample_dist(&dist.node)?;
                let var = lowerer.alloc_name(raw);
                match ty {
                    CoreType::Scalar => {
                        lowerer.stmts.push(CoreStmt::SampleScalar { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Scalar);
                    }
                    CoreType::Bool => {
                        lowerer.stmts.push(CoreStmt::SampleBool { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Bool);
                    }
                    other => return Err(format!("unsupported sample type: {other:?}")),
                }
                scope.insert(raw.clone(), CoreExpr::Var(var));
            }
            Stmt::Assign { pattern, value, .. } => {
                let expr = lowerer.lower_expr(&value.node, &scope, false, false);
                lowerer.bind_pattern(pattern, expr, &mut scope)?;
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let Expr::Call { callee, args, .. } = &source.node else {
                    return Err("IND_CPA recv source must be a method call".to_string());
                };
                let Expr::Field { base, field } = &callee.node else {
                    return Err("IND_CPA recv callee must be a method field".to_string());
                };
                let Expr::Ident(obj) = &base.node else {
                    return Err("IND_CPA recv receiver must be an identifier".to_string());
                };
                if obj == scheme_param {
                    let arg_exprs: Vec<CoreExpr> = args
                        .iter()
                        .map(|a| lowerer.lower_expr(&a.value.node, &scope, false, false))
                        .collect();
                    let (fn_ref, ordered_args) = match field.as_str() {
                        "keygen" => {
                            if methods.keygen_name != "keygen" {
                                return Err(format!(
                                    "IND_CPA calls literal `S.keygen()`, but scheme `{scheme_name}` declares `{}` (runtime namespace only registers declared method names)",
                                    methods.keygen_name
                                ));
                            }
                            (methods.keygen, arg_exprs)
                        }
                        "encrypt" => {
                            if methods.encrypt_name != "encrypt" {
                                return Err(format!(
                                    "IND_CPA calls literal `S.encrypt(...)`, but scheme `{scheme_name}` declares `{}` (runtime namespace only registers declared method names)",
                                    methods.encrypt_name
                                ));
                            }
                            if arg_exprs.len() != 2 {
                                return Err(format!(
                                    "IND_CPA encrypt expects 2 args, got {}",
                                    arg_exprs.len()
                                ));
                            }
                            let ordered = order_encrypt_args_with_roles(
                                methods.encrypt,
                                arg_exprs[0].clone(),
                                arg_exprs[1].clone(),
                                &methods.encrypt_roles,
                            )?;
                            (methods.encrypt, ordered)
                        }
                        other => {
                            return Err(format!(
                                "IND_CPA invoked unknown scheme method `{other}`"
                            ));
                        }
                    };
                    let ret = lowerer.inline_pure_fn(fn_ref, ordered_args, None, false, false)?;
                    lowerer.bind_pattern(pattern, ret, &mut scope)?;
                } else if obj == adv_param {
                    match field.as_str() {
                        "choose" => {
                            lowerer.lower_adv_choose(pattern, args, &mut scope, false, false)?;
                        }
                        "guess" => {
                            lowerer.lower_adv_guess(pattern, args, &mut scope, false, false)?;
                        }
                        other => {
                            return Err(format!(
                                "IND_CPA invoked unknown adversary method `{other}`"
                            ));
                        }
                    }
                } else {
                    return Err(format!(
                        "IND_CPA recv on unknown receiver `{obj}.{field}`"
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                let ret = lowerer.lower_expr(&expr.node, &scope, false, false);
                lowerer.stmts.push(CoreStmt::ReturnBool { expr: ret });
            }
            other => {
                return Err(format!("unsupported IND_CPA statement: {other:?}"));
            }
        }
    }

    Ok(lowerer.stmts)
}

/// Lower `DDH.Real` or `DDH.Ideal` from `STD_ASSUMP_DDH_SRC` composed with user's `R.distinguish`.
fn lower_ddh_composed_game(
    ddh_game_name: &str,
    group_name: &str,
    red_adv_param: &str,
    distinguish: FnDeclRef<'_>,
) -> Result<(CoreProg, ReductionCostCounters), String> {
    let ddh_ast = parse(STD_ASSUMP_DDH_SRC)
        .map_err(|e| format!("failed to parse std.assump.DDH: {e:?}"))?;
    let games = ddh_ast.items.iter().find_map(|it| match &it.node {
        TopDecl::Assumption { name, games, .. } if name == "DDH" => Some(games.as_slice()),
        _ => None,
    });
    let Some(games) = games else {
        return Err("std.assump.DDH missing `assumption DDH`".to_string());
    };
    let game = games.iter().find_map(|g| match &g.node {
        TopDecl::Game {
            name, params, body, ..
        } if name == ddh_game_name => Some((params.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((game_params, game_body)) = game else {
        return Err(format!(
            "std.assump.DDH missing `game {ddh_game_name}`"
        ));
    };
    let b_param = game_params
        .first()
        .map(|p| p.name.as_str())
        .unwrap_or("B");

    let mut lowerer = CoreV3Lowerer::new(group_name.to_string());
    let mut scope: BTreeMap<String, CoreExpr> = BTreeMap::new();

    let mut idx = 0usize;
    while idx < game_body.len() {
        let sp = &game_body[idx];
        match &sp.node {
            Stmt::Sample { pattern, dist, .. } => {
                let Pattern::Ident(raw) = pattern else {
                    return Err("DDH sample pattern must be identifier".to_string());
                };
                let ty = lowerer.lower_sample_dist(&dist.node)?;
                let var = lowerer.alloc_name(raw);
                match ty {
                    CoreType::Scalar => {
                        lowerer.stmts.push(CoreStmt::SampleScalar { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Scalar);
                    }
                    CoreType::Bool => {
                        lowerer.stmts.push(CoreStmt::SampleBool { var: var.clone() });
                        lowerer.env_types.bind(var.clone(), CoreType::Bool);
                    }
                    other => return Err(format!("unsupported sample type: {other:?}")),
                }
                scope.insert(raw.clone(), CoreExpr::Var(var));
            }
            Stmt::Assign { pattern, value, .. } => {
                let expr = lowerer.lower_expr(&value.node, &scope, true, false);
                lowerer.bind_pattern(pattern, expr, &mut scope)?;
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let Expr::Call { callee, args, .. } = &source.node else {
                    return Err("DDH recv source must be a method call".to_string());
                };
                let Expr::Field { base, field } = &callee.node else {
                    return Err("DDH recv callee must be a method field".to_string());
                };
                let Expr::Ident(obj) = &base.node else {
                    return Err("DDH recv receiver must be identifier".to_string());
                };
                if obj != b_param || field != "distinguish" {
                    return Err(format!(
                        "DDH expected `{b_param}.distinguish(...)`, found `{obj}.{field}(...)`"
                    ));
                }
                // Lower DDH challenge tuple `(G.g ^ a, G.g ^ b, G.g ^ (a*b) | G.g ^ c)` as `GExp(...)`.
                let challenge_args: Vec<CoreExpr> = args
                    .iter()
                    .map(|a| lowerer.lower_expr(&a.value.node, &scope, true, false))
                    .collect();
                let ret = lowerer.inline_pure_fn(
                    distinguish,
                    challenge_args,
                    Some(red_adv_param),
                    false,
                    true,
                )?;

                // Tail-return optimization: `out <- B.distinguish(...); return out`
                // directly returns `ret` without a spurious `LetBind("out", ret)`.
                let is_tail_return = matches!(
                    (pattern, game_body.get(idx + 1).map(|s| &s.node)),
                    (
                        Pattern::Ident(p_name),
                        Some(Stmt::Return(Some(Spanned { node: Expr::Ident(r_name), .. })))
                    ) if p_name == r_name && idx + 2 == game_body.len()
                );
                if is_tail_return {
                    lowerer.stmts.push(CoreStmt::ReturnBool { expr: ret });
                    break;
                }
                lowerer.bind_pattern(pattern, ret, &mut scope)?;
            }
            Stmt::Return(Some(expr)) => {
                let ret = lowerer.lower_expr(&expr.node, &scope, false, false);
                lowerer.stmts.push(CoreStmt::ReturnBool { expr: ret });
            }
            other => {
                return Err(format!("unsupported DDH statement: {other:?}"));
            }
        }
        idx += 1;
    }

    Ok((lowerer.stmts, lowerer.cost))
}

/// Faithfully lower a user's `.oven` `scheme` + `reduction` against parsed
/// `std.notions.IND_CPA` and `std.assump.DDH` into `CoreV3` programs.
pub fn lower_scheme_ind_cpa_ddh_to_core_v3(
    ir: &TypedIr,
    theorem_name: &str,
    scheme_name: &str,
    notion_name: &str,
    assumption_name: &str,
    reduction_name: &str,
) -> Result<LoweredCoreV3Bundle, String> {
    if notion_name != "IND_CPA" {
        return Err(format!(
            "CoreV3 Slice 1 lowering supports notion `IND_CPA`, found `{notion_name}`"
        ));
    }
    let (assumption_base, preferred_group) = parse_assumption_base_and_group(assumption_name);
    if assumption_base != "DDH" {
        return Err(format!(
            "CoreV3 Slice 1 lowering supports assumption `DDH`, found `{assumption_name}`"
        ));
    }

    let decls = collect_theorem_scope_decls(&ir.ast.items, theorem_name);

    // G1: Reject local vacuous/modified shadowing of stdlib `DDH` or `IND_CPA`.
    check_no_invalid_stdlib_assumption_shadowing(&decls, &assumption_base)?;
    check_no_invalid_stdlib_notion_shadowing(&decls, notion_name)?;

    // AUD-PRV-2: Check theorem's `assuming` header and reduction's `for <assump>` target match group!
    let thm_assumptions: Vec<String> = decls
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Theorem { name, headers, .. } if name == theorem_name => Some(
                headers
                    .assuming
                    .iter()
                    .map(|e| proofoven_prover::bound_algebra::format_expr_compact(&e.node))
                    .collect(),
            ),
            _ => None,
        })
        .unwrap_or_default();
    let thm_ddh_group: Option<String> = thm_assumptions.iter().find_map(|a| {
        let (b, g) = parse_assumption_base_and_group(a);
        if b == "DDH" { g } else { None }
    });
    let effective_pref_group = preferred_group.as_deref().or(thm_ddh_group.as_deref());

    let (group_name, trusted_instance) = find_algebra_and_trusted_instance(
        &decls,
        &ir.ast.source,
        theorem_name,
        effective_pref_group,
    )?;
    let scheme_methods = find_scheme_methods(&decls, scheme_name)?;
    let (red_adv_param, red_assump_opt, distinguish) =
        find_reduction_distinguish(&decls, reduction_name)?;

    if let Some(red_assump) = &red_assump_opt {
        let (red_base, red_group) = parse_assumption_base_and_group(red_assump);
        if red_base != "DDH" {
            return Err(format!(
                "reduction `{reduction_name}` targets `{red_assump}`, expected `DDH({group_name})`"
            ));
        }
        if let Some(rg) = red_group {
            if rg != group_name {
                return Err(format!(
                    "reduction `{reduction_name}` targets group `{rg}` (`{red_assump}`), which does not match theorem assumption group `{group_name}`"
                ));
            }
        }
    }

    // Kimi:RT-1-38: Fail closed if `decrypt` also uses an alias instead of literal `decrypt`
    // (or `keygen`/`encrypt` before even checking decrypt correctness).
    if scheme_methods.keygen_name != "keygen"
        || scheme_methods.encrypt_name != "encrypt"
        || scheme_methods.decrypt_name != "decrypt"
    {
        return Err(format!(
            "scheme `{scheme_name}` declares non-canonical method names (`{}`, `{}`, `{}`); CoreV3 Slice 1 requires literal `keygen`/`encrypt`/`decrypt` to match runtime namespace",
            scheme_methods.keygen_name, scheme_methods.encrypt_name, scheme_methods.decrypt_name
        ));
    }

    let decrypt_check_error = verify_pke_decrypt_correctness(
        &group_name,
        scheme_methods.keygen,
        scheme_methods.encrypt,
        scheme_methods.decrypt,
        &scheme_methods.encrypt_roles,
        &scheme_methods.decrypt_roles,
    )
    .err();

    let real_game = lower_ind_cpa_real_game(&group_name, scheme_name, &scheme_methods)?;
    let (ddh_real_composed, cost_counters) =
        lower_ddh_composed_game("Real", &group_name, &red_adv_param, distinguish)?;
    let (ddh_ideal_composed, _) =
        lower_ddh_composed_game("Ideal", &group_name, &red_adv_param, distinguish)?;

    let cost_summary = cost_counters.format_summary(reduction_name, &red_adv_param);

    Ok(LoweredCoreV3Bundle {
        scheme_name: scheme_name.to_string(),
        notion_name: notion_name.to_string(),
        assumption_name: assumption_name.to_string(),
        assumption_base,
        reduction_name: reduction_name.to_string(),
        group_name,
        adv_name: red_adv_param,
        trusted_instance,
        cost_summary,
        real_game,
        ddh_real_composed,
        ddh_ideal_composed,
        decrypt_check_error,
    })
}
