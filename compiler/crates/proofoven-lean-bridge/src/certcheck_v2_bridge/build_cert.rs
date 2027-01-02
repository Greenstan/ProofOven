//! `try_emit_certcheck_v2` & `emit_certcheck_v2` (Spec 14 PRF-17 fail-closed).

use super::lower::{
    allowed_axioms_vec, canonical_typed_ir_blake3, collect_ast_games,
    collect_ast_reductions_and_assumptions, convert_level, find_theorem_claim_endpoints_v2,
    AstReduction,
};
use super::prhl_synth::find_real_prhl_steps;
use super::reduction_lower::{
    extract_assumption_name, extract_reduction_name_from_detail, infer_advantage_factor,
    lower_assumption_pair_from_stmts, lower_oracle_reduction_ctx,
};
use crate::certcheck_bridge::parse_rat_bound;
use crate::emit::{derive_module_name, sanitize_ident};
use proofoven_certcheck::{
    canonical_assumption_games, check_certificate_v2, inline_all_oracle_calls, validate_hop_v2,
    CheckLimits, GameIr, HopEvidenceV2, HopProofV2, ProofCertificateV2, RigorLevel,
};
use proofoven_ir::TypedIr;
use proofoven_prover::game_lower::builtin_assumption_games;
use proofoven_prover::{HopStatus, HopVerification, ProverReport, TheoremProofReport};
use proofoven_syntax::{Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

fn find_theorem_item<'a>(
    ir: &'a TypedIr,
    thm_name: &str,
    used_ir_items: &mut [bool],
) -> Option<&'a proofoven_ir::TheoremItem> {
    if let Some((idx, item)) = ir
        .theorem_items
        .iter()
        .enumerate()
        .find(|(idx, t)| !used_ir_items[*idx] && t.name == thm_name)
    {
        used_ir_items[idx] = true;
        return Some(item);
    }
    if let Some((idx, item)) = ir.theorem_items.iter().enumerate().find(|(idx, t)| {
        !used_ir_items[*idx] && t.name.rsplit('.').next().unwrap_or(&t.name) == thm_name
    }) {
        used_ir_items[idx] = true;
        return Some(item);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_emit_theorem_v2(
    ir: &TypedIr,
    thm: &TheoremProofReport,
    item: Option<&proofoven_ir::TheoremItem>,
    ast_games: &BTreeMap<String, GameIr>,
    ast_reductions: &BTreeMap<String, AstReduction<'_>>,
    ast_assumptions: &BTreeMap<String, (Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)>,
    protocol_name: &str,
    rigor_level: RigorLevel,
    limits: &CheckLimits,
) -> Result<Vec<ProofCertificateV2>, String> {
    let typed_ir_blake3 = canonical_typed_ir_blake3(ir, Some(thm));
    // Spec 14 PRF-17: NEVER mutate or inflate `claimed_bound`!
    let claimed_bound = parse_rat_bound(&thm.claimed_bound);

    if thm.admit_count > 0 {
        return Err(format!(
            "theorem '{}' has {} open admit/unchecked gap(s) and cannot emit a V2 certificate",
            thm.theorem_name, thm.admit_count
        ));
    }

    let mut case_groups: Vec<(String, Vec<&HopVerification>)> = Vec::new();
    for h in &thm.hops {
        if let Some((_, list)) = case_groups.iter_mut().find(|(k, _)| k == &h.case_name) {
            list.push(h);
        } else {
            case_groups.push((h.case_name.clone(), vec![h]));
        }
    }
    if case_groups.is_empty() {
        case_groups.push(("default".to_string(), Vec::new()));
    }

    let multi_case = case_groups.len() > 1;
    let claim_endpoints = find_theorem_claim_endpoints_v2(&ir.ast.items, &thm.theorem_name);
    let mut certs = Vec::new();

    for (case_name, case_hops) in case_groups {
        let mut declared_assumptions: BTreeSet<String> = BTreeSet::new();
        if let Some(i) = item {
            for a in &i.assuming {
                let trimmed = a.trim();
                if !trimmed.is_empty() {
                    declared_assumptions.insert(trimmed.to_string());
                }
            }
        }

        let mut games: BTreeMap<String, GameIr> = BTreeMap::new();
        let mut hops: Vec<HopProofV2> = Vec::with_capacity(case_hops.len());

        // Empty hop list: ONLY valid if claim endpoints are syntactically identical AND defined in AST!
        if case_hops.is_empty() {
            match &claim_endpoints {
                Some((lhs, rhs, true)) => {
                    let Some(g) = ast_games.get(lhs).cloned() else {
                        return Err(format!(
                            "missing concrete AST GameIr for reflexive claim endpoint '{lhs}' in '{}' (PRF-17)",
                            thm.theorem_name
                        ));
                    };
                    games.insert(lhs.clone(), g);
                    let theorem_name = if multi_case {
                        format!("{}__{}", thm.theorem_name, sanitize_ident(&case_name))
                    } else {
                        thm.theorem_name.clone()
                    };
                    let mut cert = ProofCertificateV2 {
                        schema_version: 2,
                        rigor_level,
                        protocol_name: protocol_name.to_string(),
                        theorem_name,
                        typed_ir_blake3: typed_ir_blake3.clone(),
                        proof_pure_digest: String::new(),
                        claim_start: lhs.clone(),
                        claim_end: rhs.clone(),
                        games,
                        declared_assumptions: declared_assumptions.into_iter().collect(),
                        claimed_bound: claimed_bound.clone(),
                        hops: Vec::new(),
                        axioms: allowed_axioms_vec(),
                        lrat_proofs: Vec::new(),
                    };
                    cert.seal_pure_digest();
                    let res = check_certificate_v2(&cert, limits);
                    if !res.accepted {
                        return Err(format!(
                            "V2 certificate for '{}' failed self-check: {:?}",
                            thm.theorem_name, res.reject_reason
                        ));
                    }
                    certs.push(cert);
                    continue;
                }
                _ => {
                    return Err(format!(
                        "unproved theorem '{}' has empty proof with non-identical endpoints (PRF-01 / PRF-17)",
                        thm.theorem_name
                    ));
                }
            }
        }

        for (hop_idx, h) in case_hops.iter().enumerate() {
            // Spec 14 PRF-17: NEVER inflate `loss` or fabricate evidence for unverified hops!
            if h.status != HopStatus::Verified {
                return Err(format!(
                    "theorem '{}' hop #{hop_idx} ({} ~> {}) is not mechanically verified (status {:?}, strategy '{}')",
                    thm.theorem_name, h.from_game, h.to_game, h.status, h.strategy
                ));
            }
            let loss = parse_rat_bound(&h.loss_expr);
            let strat_lower = h.strategy.to_ascii_lowercase();

            // Spec 14 PRF-17: Both endpoint games MUST come strictly from real AST games!
            let Some(g_from) = ast_games.get(&h.from_game).cloned() else {
                return Err(format!(
                    "theorem '{}' hop #{hop_idx}: missing concrete AST GameIr for '{}' (refusing default_canonical_game per PRF-17)",
                    thm.theorem_name, h.from_game
                ));
            };
            let Some(g_to) = ast_games.get(&h.to_game).cloned() else {
                return Err(format!(
                    "theorem '{}' hop #{hop_idx}: missing concrete AST GameIr for '{}' (refusing default_canonical_game per PRF-17)",
                    thm.theorem_name, h.to_game
                ));
            };

            let evidence = if (strat_lower == "egg"
                || strat_lower == "canonicalize"
                || strat_lower == "rewrite")
                && loss.is_zero()
            {
                let Some(steps) =
                    find_real_prhl_steps(&g_from, &g_to, h.proof_trace.as_ref(), limits)
                else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx} ({} ~> {}): could not construct replayable V2 pRHL steps over real AST GameIrs without fabrication (PRF-17)",
                        thm.theorem_name, h.from_game, h.to_game
                    ));
                };
                HopEvidenceV2::ProgramEquiv { steps }
            } else if strat_lower == "reduce"
                && h.reduction_real_trace.is_some()
                && h.reduction_ideal_trace.is_some()
            {
                let assumption_name = extract_assumption_name(h, item);
                let Some(red_name) = extract_reduction_name_from_detail(&h.detail) else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: missing declared reduction name for V2 ReductionV2 (PRF-17)",
                        thm.theorem_name
                    ));
                };
                let Some(red_decl) = ast_reductions.get(&red_name) else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: reduction '{red_name}' not found in AST (PRF-17)",
                        thm.theorem_name
                    ));
                };
                if loss.is_zero() {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: ReductionV2 cannot have zero loss (PRF-17)",
                        thm.theorem_name
                    ));
                }
                let advantage_factor = infer_advantage_factor(&loss, &assumption_name);
                let oracle_name = format!("O_{}", sanitize_ident(&assumption_name));
                let Some(reduction_ctx) =
                    lower_oracle_reduction_ctx(&red_name, red_decl, &oracle_name)
                else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx}: reduction '{red_name}' cannot be lowered faithfully to V2 GameIr OracleCall without game substitution (PRF-17)",
                        thm.theorem_name
                    ));
                };

                let assump_base_low = assumption_name
                    .split('(')
                    .next()
                    .unwrap_or(&assumption_name)
                    .trim()
                    .to_ascii_lowercase();

                let mut candidate_pairs: Vec<(GameIr, GameIr, Option<(GameIr, GameIr)>)> = Vec::new();
                if let Some((ur, ui)) = ast_assumptions.get(&assump_base_low) {
                    let pair = lower_assumption_pair_from_stmts(&assumption_name, ur, ui);
                    candidate_pairs.push((pair.0.clone(), pair.1.clone(), Some(pair)));
                }
                if let Some((cr, ci)) = canonical_assumption_games(&assumption_name) {
                    candidate_pairs.push((cr, ci, None));
                }
                if let Some((br, bi)) = builtin_assumption_games(&assumption_name) {
                    let pair = lower_assumption_pair_from_stmts(&assumption_name, &br, &bi);
                    candidate_pairs.push((pair.0.clone(), pair.1.clone(), Some(pair)));
                }

                let mut built_ev: Option<HopEvidenceV2> = None;
                let decl_refs: BTreeSet<&str> = declared_assumptions
                    .iter()
                    .map(String::as_str)
                    .chain(std::iter::once(assumption_name.as_str()))
                    .collect();

                for (l_a, r_a, custom_opt) in candidate_pairs {
                    let (Ok(inst_r), Ok(inst_i)) = (
                        inline_all_oracle_calls(&reduction_ctx, &oracle_name, &l_a),
                        inline_all_oracle_calls(&reduction_ctx, &oracle_name, &r_a),
                    ) else {
                        continue;
                    };
                    // Try forward orientation: g_from == inst_r && inst_i == g_to
                    if let (Some(rs), Some(is)) = (
                        find_real_prhl_steps(&g_from, &inst_r, None, limits),
                        find_real_prhl_steps(&inst_i, &g_to, None, limits),
                    ) {
                        let cand = HopEvidenceV2::ReductionV2 {
                            assumption_name: assumption_name.clone(),
                            reduction_ctx: reduction_ctx.clone(),
                            oracle_name: oracle_name.clone(),
                            real_steps: rs,
                            ideal_steps: is,
                            advantage_factor: advantage_factor.clone(),
                            reduction_loss_term: loss.clone(),
                            custom_assumption_games: custom_opt.clone(),
                        };
                        if validate_hop_v2(
                            hop_idx, &g_from, &g_to, &loss, &cand, &decl_refs, limits, 0,
                        )
                        .is_ok()
                        {
                            built_ev = Some(cand);
                            break;
                        }
                    }
                    // Try reversed orientation: g_from == inst_i && inst_r == g_to
                    if let (Some(rs), Some(is)) = (
                        find_real_prhl_steps(&g_from, &inst_i, None, limits),
                        find_real_prhl_steps(&inst_r, &g_to, None, limits),
                    ) {
                        let cand = HopEvidenceV2::ReductionV2 {
                            assumption_name: assumption_name.clone(),
                            reduction_ctx: reduction_ctx.clone(),
                            oracle_name: oracle_name.clone(),
                            real_steps: rs,
                            ideal_steps: is,
                            advantage_factor: advantage_factor.clone(),
                            reduction_loss_term: loss.clone(),
                            custom_assumption_games: custom_opt,
                        };
                        if validate_hop_v2(
                            hop_idx, &g_from, &g_to, &loss, &cand, &decl_refs, limits, 0,
                        )
                        .is_ok()
                        {
                            built_ev = Some(cand);
                            break;
                        }
                    }
                }

                let Some(ev) = built_ev else {
                    return Err(format!(
                        "theorem '{}' hop #{hop_idx} ({} ~> {}): verified reduction '{red_name}' lacks replayable V2 pRHL endpoint steps over real AST GameIrs (refusing to fabricate games or bounds per PRF-17)",
                        thm.theorem_name, h.from_game, h.to_game
                    ));
                };
                declared_assumptions.insert(assumption_name);
                ev
            } else {
                // Spec 14 PRF-17: Refuse to fabricate HybridLiftV2, BadEventV2, HCoeffV2, IndiffV2,
                // AgmV2, QromO2hV2, TreeForkingV2, or StatisticalV2 from hop labels!
                return Err(format!(
                    "theorem '{}' hop #{hop_idx} ({} ~> {}): tactic '{}' lacks concrete non-fabricated V2 GameIr evidence (PRF-17)",
                    thm.theorem_name, h.from_game, h.to_game, h.strategy
                ));
            };

            games.insert(h.from_game.clone(), g_from);
            games.insert(h.to_game.clone(), g_to);
            hops.push(HopProofV2 {
                from_game: h.from_game.clone(),
                to_game: h.to_game.clone(),
                loss,
                evidence,
            });
        }

        let claim_endpoints: Option<(String, String)> = item
            .and_then(|t| t.claim.as_deref())
            .and_then(|claim_txt| {
                for op in ["===", "~=_c", "~=_s", "~="] {
                    if let Some((l, r)) = claim_txt.split_once(op) {
                        let lhs = l.trim().split('(').next().unwrap_or("").trim();
                        let rhs = r.trim().split('(').next().unwrap_or("").trim();
                        if !lhs.is_empty() && !rhs.is_empty() {
                            return Some((lhs.to_string(), rhs.to_string()));
                        }
                    }
                }
                None
            });
        let (claim_start, claim_end) = match claim_endpoints {
            Some((lhs, rhs)) => (lhs, rhs),
            None => match (hops.first(), hops.last()) {
                (Some(first), Some(last)) => (first.from_game.clone(), last.to_game.clone()),
                _ => {
                    return Err(format!(
                        "theorem '{}' produced no hops for V2 certificate",
                        thm.theorem_name
                    ));
                }
            },
        };
        let theorem_name = if multi_case {
            format!("{}__{}", thm.theorem_name, sanitize_ident(&case_name))
        } else {
            thm.theorem_name.clone()
        };

        let mut cert = ProofCertificateV2 {
            schema_version: 2,
            rigor_level,
            protocol_name: protocol_name.to_string(),
            theorem_name,
            typed_ir_blake3: typed_ir_blake3.clone(),
            proof_pure_digest: String::new(),
            claim_start,
            claim_end,
            games,
            declared_assumptions: declared_assumptions.into_iter().collect(),
            claimed_bound: claimed_bound.clone(),
            hops,
            axioms: allowed_axioms_vec(),
            lrat_proofs: Vec::new(),
        };
        cert.seal_pure_digest();

        // Fail-closed self-check: NEVER return a V2 certificate that violates claimed_bound or V2 checks!
        let check = check_certificate_v2(&cert, limits);
        if !check.accepted {
            return Err(format!(
                "theorem '{}' V2 certificate failed check_certificate_v2: {:?}",
                thm.theorem_name, check.reject_reason
            ));
        }

        certs.push(cert);
    }

    Ok(certs)
}

/// Fallible Phase 10 `ProofCertificateV2` emitter (Spec 14 PRF-13 & PRF-17):
/// derives `GameIr` strictly from resolved `.oven` AST games (with `with:` patches applied),
/// NEVER substitutes `default_canonical_game`, NEVER fabricates evidence from hop labels,
/// and NEVER inflates `hop_loss` or `claimed_bound`. Returns `Err(...)` whenever real evidence
/// is missing.
pub fn try_emit_certcheck_v2(
    ir: &TypedIr,
    report: &ProverReport,
    _strict_l3: bool,
) -> Result<Vec<ProofCertificateV2>, String> {
    let mut ast_games = BTreeMap::new();
    collect_ast_games(&ir.ast.items, &mut ast_games);
    let (ast_reductions, ast_assumptions) = collect_ast_reductions_and_assumptions(&ir.ast.items);

    let mut certs = Vec::new();
    let rigor_level = convert_level(ir.level);
    let limits = CheckLimits::default();
    let protocol_name = ir
        .proto_items
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| {
            derive_module_name(ir, report)
                .rsplit('.')
                .next()
                .unwrap_or("ProofOvenModule")
                .to_string()
        });

    let mut used_ir_items = vec![false; ir.theorem_items.len()];
    for thm in &report.theorems {
        let item = find_theorem_item(ir, &thm.theorem_name, &mut used_ir_items);
        certs.extend(try_emit_theorem_v2(
            ir,
            thm,
            item,
            &ast_games,
            &ast_reductions,
            &ast_assumptions,
            &protocol_name,
            rigor_level,
            &limits,
        )?);
    }

    Ok(certs)
}

/// Lower verified ProofOven `(TypedIr, ProverReport)` theorems into canonical Phase 10
/// `ProofCertificateV2` certificates, returning BOTH the emitted certificates and
/// `(theorem_name, error)` for every theorem whose V2 certificate could not be synthesized
/// (W1-P2-28: callers must NEVER silently swallow uncertified theorems in multi-theorem files).
pub fn emit_certcheck_v2_with_errors(
    ir: &TypedIr,
    report: &ProverReport,
    _strict_l3: bool,
) -> (Vec<ProofCertificateV2>, Vec<(String, String)>) {
    let mut ast_games = BTreeMap::new();
    collect_ast_games(&ir.ast.items, &mut ast_games);
    let (ast_reductions, ast_assumptions) = collect_ast_reductions_and_assumptions(&ir.ast.items);

    let mut certs = Vec::new();
    let mut errors = Vec::new();
    let rigor_level = convert_level(ir.level);
    let limits = CheckLimits::default();
    let protocol_name = ir
        .proto_items
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| {
            derive_module_name(ir, report)
                .rsplit('.')
                .next()
                .unwrap_or("ProofOvenModule")
                .to_string()
        });

    let mut used_ir_items = vec![false; ir.theorem_items.len()];
    for thm in &report.theorems {
        let item = find_theorem_item(ir, &thm.theorem_name, &mut used_ir_items);
        match try_emit_theorem_v2(
            ir,
            thm,
            item,
            &ast_games,
            &ast_reductions,
            &ast_assumptions,
            &protocol_name,
            rigor_level,
            &limits,
        ) {
            Ok(thm_certs) => certs.extend(thm_certs),
            Err(err) => errors.push((thm.theorem_name.clone(), err)),
        }
    }

    (certs, errors)
}

/// Lower verified ProofOven `(TypedIr, ProverReport)` theorems into canonical Phase 10
/// `ProofCertificateV2` certificates when real non-fabricated V2 evidence exists (PRF-17).
/// Theorems with missing AST games, open admits, or unchecked tactics are omitted rather than
/// fabricated. Use [`try_emit_certcheck_v2`] or [`emit_certcheck_v2_with_errors`] to inspect
/// the exact error reason.
pub fn emit_certcheck_v2(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> Vec<ProofCertificateV2> {
    emit_certcheck_v2_with_errors(ir, report, strict_l3).0
}
