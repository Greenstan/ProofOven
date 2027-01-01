use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::TypedIr;
use proofoven_syntax::TopDecl;

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    parse_bound_ast_with_consts,
    BoundExpr,
};
use crate::estimator::RefineProfile;
use crate::game_lower::{
    collect_file_lower_context,
    collect_impure_fns,
    extract_assumption_games,
    ResolvedGame,
};
use crate::types::ProverConfig;

use super::secret_ownership::SecretOwnershipContext;
use super::context::{ProofContext, ReductionDecl};
use super::helpers_ast::{mentions_rom_or_fs, mentions_zkp};
use super::helpers_decls::{
    collect_decls_with_scope,
    collect_qualified_games,
    collect_consts_from_decls,
    scoped_key,
    endpoint_model_name,
};
use super::helpers_builtins::extract_claim_game_endpoints;
use super::helpers_params::{
    flatten_assumption_disjunction,
    scoped_decls_for_theorem,
    is_scheme_kind_param,
};

impl<'a> ProofContext<'a> {
    pub(super) fn build(ir: &'a TypedIr, cfg: &'a ProverConfig) -> Self {
        let mut all_decls = Vec::new();
        let mut decl_scopes = Vec::new();
        collect_decls_with_scope(&ir.ast.items, &[], &mut all_decls, &mut decl_scopes);

        let mut lemma_bounds = BTreeMap::new();
        let mut lemma_claims: BTreeMap<String, (String, String)> = BTreeMap::new();
        let mut lemma_assumptions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut lemma_keys = BTreeSet::new();
        let impure_fns = collect_impure_fns(&all_decls);
        let file_lower_ctx = collect_file_lower_context(&all_decls);
        let mut known_decls = BTreeSet::new();
        let mut declared_callables = BTreeSet::new();
        let mut declared_assumptions = BTreeSet::new();
        let mut imported_assumptions = BTreeSet::new();
        let mut imported_notions = BTreeSet::new();
        let mut qualified_games: BTreeMap<String, ResolvedGame> = BTreeMap::new();
        collect_qualified_games(&ir.ast.items, &[], &mut qualified_games);
        let mut reductions = BTreeMap::new();
        let mut assumption_games = BTreeMap::new();
        let mut defined_protocols = BTreeSet::new();
        let mut defined_functionalities = BTreeSet::new();
        let mut defined_modules = BTreeSet::new();
        let mut defined_schemes = BTreeSet::new();
        let mut defined_functor_schemes = BTreeSet::new();
        let mut declared_scheme_params = BTreeSet::new();
        let mut defined_stubs = BTreeSet::new();
        let mut defined_simulators = BTreeSet::new();
        let mut protocol_threats = BTreeMap::new();
        let mut protocol_realizes: BTreeMap<String, Option<String>> = BTreeMap::new();
        let mut protocol_assumptions: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut functionality_parties: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut protocol_parties_raw: Vec<(String, Vec<String>, Option<String>)> = Vec::new();
        let mut simulators = BTreeMap::new();
        let mut simulator_targets: BTreeMap<String, (String, String)> = BTreeMap::new();
        let mut refine_map = BTreeMap::new();
        let mut has_file_rom_or_fs = false;
        let mut has_file_zkp = false;

        for (decl_idx, decl) in all_decls.iter().enumerate() {
            let decl_scope = decl_scopes[decl_idx].as_str();
            match &decl.node {
                TopDecl::Module { name, params, .. } => {
                    known_decls.insert(name.clone());
                    declared_callables.insert(name.clone());
                    for p in params {
                        declared_callables.insert(p.name.clone());
                    }
                    defined_modules.insert(name.clone());
                }
                TopDecl::Scheme { name, params, .. } => {
                    known_decls.insert(name.clone());
                    declared_callables.insert(name.clone());
                    for p in params {
                        declared_callables.insert(p.name.clone());
                        declared_scheme_params.insert(p.name.clone());
                    }
                    if !params.is_empty() && params.iter().any(is_scheme_kind_param) {
                        defined_functor_schemes.insert(name.clone());
                    }
                    defined_schemes.insert(name.clone());
                }
                TopDecl::Import(items) => {
                    for imp in items {
                        let full = imp.path.join(".");
                        if mentions_rom_or_fs(&full)
                            || imp.group.iter().any(|g| mentions_rom_or_fs(g))
                        {
                            has_file_rom_or_fs = true;
                        }
                        if mentions_zkp(&full) || imp.group.iter().any(|g| mentions_zkp(g)) {
                            has_file_zkp = true;
                        }
                        if let Some(alias) = &imp.alias {
                            declared_callables.insert(alias.clone());
                        }
                        if let Some(last) = imp.path.last() {
                            if last != "*" {
                                declared_callables.insert(last.clone());
                            }
                        }
                        for g in &imp.group {
                            if g != "*" {
                                declared_callables.insert(g.clone());
                            }
                        }
                        let is_assump_import = imp.path.len() >= 2
                            && imp.path[0].eq_ignore_ascii_case("std")
                            && imp.path[1].eq_ignore_ascii_case("assump");
                        if is_assump_import {
                            if let Some(alias) = &imp.alias {
                                imported_assumptions.insert(alias.to_ascii_lowercase());
                            }
                            if imp.path.len() >= 3 {
                                if let Some(last) = imp.path.last() {
                                    if last != "*" {
                                        imported_assumptions.insert(last.to_ascii_lowercase());
                                    }
                                }
                            }
                            for g in &imp.group {
                                if g != "*" {
                                    imported_assumptions.insert(g.to_ascii_lowercase());
                                }
                            }
                        }
                        let is_notion_import = imp.path.len() >= 2
                            && imp.path[0].eq_ignore_ascii_case("std")
                            && imp.path[1].eq_ignore_ascii_case("notions");
                        if is_notion_import {
                            if let Some(alias) = &imp.alias {
                                imported_notions.insert(alias.to_ascii_lowercase());
                            }
                            if imp.path.len() >= 3 {
                                if let Some(last) = imp.path.last() {
                                    if last != "*" {
                                        imported_notions.insert(last.to_ascii_lowercase());
                                    }
                                }
                            }
                            for g in &imp.group {
                                if g != "*" {
                                    imported_notions.insert(g.to_ascii_lowercase());
                                }
                            }
                        }
                    }
                }
                TopDecl::Fn { name, .. }
                | TopDecl::Const { name, .. }
                | TopDecl::TypeAlias { name, .. }
                | TopDecl::Struct { name, .. }
                | TopDecl::Algebra { name, .. }
                | TopDecl::SBox { name, .. }
                | TopDecl::SecParam { name, .. }
                | TopDecl::ZkTx { name, .. }
                | TopDecl::Scenario { name, .. }
                | TopDecl::Detector { name, .. }
                | TopDecl::AttackModel { name, .. } => {
                    declared_callables.insert(name.clone());
                }
                TopDecl::Enum { name, variants, .. } => {
                    declared_callables.insert(name.clone());
                    for (vname, _) in variants {
                        declared_callables.insert(vname.clone());
                    }
                }
                TopDecl::Lemma { name, headers, .. } => {
                    known_decls.insert(name.clone());
                    let lkey = scoped_key(decl_scope, name);
                    lemma_keys.insert(lkey.clone());
                    let (lem_decls, _) = scoped_decls_for_theorem(&ir.ast.items, decl.span);
                    let lem_consts = collect_consts_from_decls(&lem_decls);
                    if let Some(b) = &headers.bound {
                        lemma_bounds.insert(
                            lkey.clone(),
                            parse_bound_ast_with_consts(&b.node, &lem_consts),
                        );
                    } else {
                        lemma_bounds.insert(lkey.clone(), BoundExpr::zero());
                    }
                    if let Some(claim) = &headers.claim {
                        if let Some((lhs_g, rhs_g)) = extract_claim_game_endpoints(&claim.node) {
                            lemma_claims.insert(lkey.clone(), (lhs_g, rhs_g));
                        }
                    }
                    let mut lem_assumps = Vec::new();
                    for a in &headers.assuming {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            lem_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    for a in &headers.requires {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            if proofoven_ir::assumptions::is_precondition_expr(branch) {
                                continue;
                            }
                            lem_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    lemma_assumptions.insert(lkey, lem_assumps);
                }
                TopDecl::Theorem { name, .. } => {
                    known_decls.insert(name.clone());
                }
                TopDecl::Game { name, .. } => {
                    known_decls.insert(name.clone());
                }
                TopDecl::Reduction {
                    name,
                    params,
                    assumption,
                    body,
                    methods,
                    ..
                } => {
                    known_decls.insert(name.clone());
                    reductions.insert(
                        name.clone(),
                        ReductionDecl {
                            params: params.as_slice(),
                            assumption: assumption.as_ref(),
                            body: body.as_slice(),
                            methods: methods.as_slice(),
                        },
                    );
                }
                TopDecl::Simulator {
                    name,
                    for_proto,
                    realizing,
                    body,
                    ..
                } => {
                    known_decls.insert(name.clone());
                    defined_simulators.insert(name.clone());
                    simulators.insert(name.clone(), (decl.span, body.as_slice()));
                    simulator_targets.insert(
                        name.clone(),
                        (
                            endpoint_model_name(&for_proto.node),
                            endpoint_model_name(&realizing.node),
                        ),
                    );
                }
                TopDecl::Oracle { name, .. } => {
                    known_decls.insert(name.clone());
                    has_file_rom_or_fs = true;
                }
                TopDecl::Stub { name, as_ideal, .. } => {
                    known_decls.insert(name.clone());
                    defined_stubs.insert(name.clone());
                    if let Some(ideal) = as_ideal {
                        if ideal.node.is_rom_or_fs() {
                            has_file_rom_or_fs = true;
                        }
                    }
                }
                TopDecl::Protocol {
                    name,
                    parties,
                    realizes,
                    oracles,
                    requires,
                    assuming,
                    threat,
                    ..
                } => {
                    known_decls.insert(name.clone());
                    defined_protocols.insert(name.clone());
                    if let Some(t) = threat {
                        protocol_threats.insert(name.clone(), t.clone());
                    }
                    let mut p_assumps = Vec::new();
                    for a in assuming {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            p_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    for a in requires {
                        let mut branches = Vec::new();
                        flatten_assumption_disjunction(&a.node, &mut branches);
                        for branch in branches {
                            if proofoven_ir::assumptions::is_precondition_expr(branch) {
                                continue;
                            }
                            p_assumps.push(canonical_assump_name(&format_expr_compact(branch)));
                        }
                    }
                    protocol_assumptions.insert(name.clone(), p_assumps);
                    let realizes_name = realizes.as_ref().map(|r| endpoint_model_name(&r.node));
                    protocol_realizes.insert(name.clone(), realizes_name.clone());
                    protocol_parties_raw.push((name.clone(), parties.clone(), realizes_name));
                    for (oname, oexpr) in oracles {
                        if mentions_rom_or_fs(oname)
                            || mentions_rom_or_fs(&format_expr_compact(&oexpr.node))
                        {
                            has_file_rom_or_fs = true;
                        }
                    }
                    for req in requires {
                        if mentions_zkp(&format_expr_compact(&req.node)) {
                            has_file_zkp = true;
                        }
                    }
                }
                TopDecl::Assumption { name, games, .. } => {
                    known_decls.insert(name.clone());
                    declared_callables.insert(name.clone());
                    let base = name
                        .split('(')
                        .next()
                        .unwrap_or(name)
                        .trim()
                        .to_ascii_lowercase();
                    declared_assumptions.insert(base.clone());
                    if let Some(pair) = extract_assumption_games(games) {
                        assumption_games.insert(base, pair);
                    }
                }
                TopDecl::Functionality { name, parties, .. } => {
                    known_decls.insert(name.clone());
                    defined_functionalities.insert(name.clone());
                    functionality_parties.insert(name.clone(), parties.clone());
                }
                TopDecl::Refine { target, body } => {
                    refine_map.insert(
                        target.clone(),
                        RefineProfile::from_refine_stmts(body, &ir.ast.source),
                    );
                }
                _ => {}
            }
        }

        // Resolve protocol parties (explicit `parties:` or inherited from `realizes F`).
        let mut protocol_parties = BTreeMap::new();
        for (pname, explicit_parties, realizes_func) in protocol_parties_raw {
            let effective = if !explicit_parties.is_empty() {
                explicit_parties
            } else if let Some(fname) = realizes_func {
                functionality_parties
                    .get(&fname)
                    .cloned()
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            protocol_parties.insert(pname, effective);
        }

        let rewrite_rule_ids = proofoven_rewrite::rule_manifest()
            .into_iter()
            .map(|r| r.id)
            .collect();
        let secrets = SecretOwnershipContext::build(ir, &all_decls);

        Self {
            ir,
            cfg,
            lemma_bounds,
            lemma_claims,
            lemma_assumptions,
            lemma_keys,
            impure_fns,
            file_lower_ctx,
            known_decls,
            declared_callables,
            declared_assumptions,
            imported_assumptions,
            imported_notions,
            qualified_games,
            reductions,
            assumption_games,
            defined_protocols,
            defined_functionalities,
            defined_modules,
            defined_schemes,
            defined_functor_schemes,
            declared_scheme_params,
            defined_stubs,
            defined_simulators,
            protocol_threats,
            protocol_realizes,
            protocol_assumptions,
            functionality_parties,
            protocol_parties,
            simulators,
            simulator_targets,
            refine_map,
            all_decls,
            decl_scopes,
            rewrite_rule_ids,
            secrets,
            has_file_rom_or_fs,
            has_file_zkp,
        }
    }

}
