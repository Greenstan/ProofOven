//! `emit_certcheck_v1`: `(TypedIr, ProverReport)` -> `Vec<ProofCertificateV1>`.

use super::bound_parse::parse_rat_bound;
use super::evidence::convert_hop_evidence;
use super::extract::allowed_axioms_vec;
use crate::emit::{derive_module_name, sanitize_ident};
use proofoven_certcheck::{HopEvidence, HopProof, ProofCertificateV1, RatBound, RigorLevel};
use proofoven_ir::TypedIr;
use proofoven_prover::game_lower::expr_eq_ignore_span;
use proofoven_prover::{HopStatus, HopVerification, ProverReport, TheoremProofReport};
use proofoven_syntax::{BinOp, Expr, Level, Spanned, TopDecl};
use std::collections::BTreeSet;

fn convert_level(level: Level) -> RigorLevel {
    match level {
        Level::L0 => RigorLevel::L0,
        Level::L1 => RigorLevel::L1,
        Level::L2 => RigorLevel::L2,
        Level::L3 => RigorLevel::L3,
    }
}

fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn canonical_typed_ir_blake3(ir: &TypedIr, thm: Option<&TheoremProofReport>) -> String {
    if let Some(t) = thm {
        if is_valid_blake3_hex(&t.protocol_blake3) {
            return t.protocol_blake3.clone();
        }
    }
    if is_valid_blake3_hex(&ir.blake3_digest) {
        return ir.blake3_digest.clone();
    }
    blake3::hash(ir.ast.source.as_bytes()).to_hex().to_string()
}

fn find_theorem_claim_endpoints_v1(
    items: &[Spanned<TopDecl>],
    target_name: &str,
) -> Option<(String, String, bool)> {
    for item in items {
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(found) = find_theorem_claim_endpoints_v1(body, target_name) {
                    return Some(found);
                }
            }
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. }
                if name == target_name =>
            {
                if let Some(claim) = &headers.claim {
                    if let Expr::Binary {
                        op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                        lhs,
                        rhs,
                    } = &claim.node
                    {
                        let l = proofoven_prover::bound_algebra::format_expr_compact(&lhs.node);
                        let r = proofoven_prover::bound_algebra::format_expr_compact(&rhs.node);
                        let identical = expr_eq_ignore_span(&lhs.node, &rhs.node);
                        return Some((l, r, identical));
                    }
                }
                return None;
            }
            _ => {}
        }
    }
    None
}

fn unqualified_decl_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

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
        !used_ir_items[*idx] && unqualified_decl_name(&t.name) == thm_name
    }) {
        used_ir_items[idx] = true;
        return Some(item);
    }
    None
}

fn try_emit_theorem_certcheck_v1(
    ir: &TypedIr,
    thm: &TheoremProofReport,
    item: Option<&proofoven_ir::TheoremItem>,
    protocol_name: &str,
    rigor_level: RigorLevel,
    strict_l3: bool,
) -> Result<Vec<ProofCertificateV1>, String> {
    let mut certs = Vec::new();
    let typed_ir_blake3 = canonical_typed_ir_blake3(ir, Some(thm));
    let claimed_bound = parse_rat_bound(&thm.claimed_bound);

    // Group hops by proof case so multi-case UC/simulation proofs emit one contiguous
    // chain per case (mirroring `emit.rs`).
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
    let logged_admits = thm
        .hops
        .iter()
        .filter(|h| h.status == HopStatus::Admitted)
        .count();
    let extra_admits = thm.admit_count.saturating_sub(logged_admits);
    let claim_endpoints = find_theorem_claim_endpoints_v1(&ir.ast.items, &thm.theorem_name);

    for (case_idx, (case_name, case_hops)) in case_groups.into_iter().enumerate() {
        let mut declared_assumptions: BTreeSet<String> = BTreeSet::new();
        if let Some(i) = item {
            for a in &i.assuming {
                let trimmed = a.trim();
                if !trimmed.is_empty() {
                    declared_assumptions.insert(trimmed.to_string());
                }
            }
        }

        let mut hops: Vec<HopProof> = Vec::with_capacity(case_hops.len());
        for h in &case_hops {
            let loss = parse_rat_bound(&h.loss_expr);
            let evidence = convert_hop_evidence(h, &loss, item, ir, &mut declared_assumptions);
            hops.push(HopProof {
                from_game: h.from_game.clone(),
                to_game: h.to_game.clone(),
                loss,
                evidence,
            });
        }

        if case_idx == 0 && extra_admits > 0 && (strict_l3 || ir.level == Level::L3) {
            for extra in 0..extra_admits {
                let from = hops
                    .last()
                    .map(|h| h.to_game.clone())
                    .unwrap_or_else(|| format!("G_open_{extra}"));
                hops.push(HopProof {
                    from_game: from,
                    to_game: format!("G_target_{extra}"),
                    loss: RatBound::zero(),
                    evidence: HopEvidence::Admit {
                        reason: "unlogged admit".to_string(),
                    },
                });
            }
        }

        // Spec 14 PRF-01 / PRF-16 & Spec 17 R3-PRV-02: Bind `claim_start`/`claim_end` to
        // `claim: LHS === RHS` (or `~=_c`/`~=_s`) whenever present so an unanchored chain
        // like `Real ~> Real` for `claim: Real === Ideal` is rejected by `check_certificate`.
        let (claim_start, claim_end) = match (&claim_endpoints, hops.first(), hops.last()) {
            (Some((lhs, rhs, _)), Some(_), Some(_))
                if !lhs.trim().is_empty() && !rhs.trim().is_empty() =>
            {
                (lhs.clone(), rhs.clone())
            }
            (_, Some(first), Some(last)) => (first.from_game.clone(), last.to_game.clone()),
            (Some((lhs, rhs, true)), None, None) => {
                if lhs.trim().is_empty() || thm.admit_count > 0 {
                    return Err(format!(
                        "unproved theorem cannot emit certificate: '{}'",
                        thm.theorem_name
                    ));
                }
                (lhs.clone(), rhs.clone())
            }
            _ => {
                return Err(format!(
                    "unproved theorem cannot emit certificate: '{}' has empty proof with non-identical endpoints",
                    thm.theorem_name
                ));
            }
        };

        let theorem_name = if multi_case {
            format!("{}__{}", thm.theorem_name, sanitize_ident(&case_name))
        } else {
            thm.theorem_name.clone()
        };

        let mut cert = ProofCertificateV1 {
            schema_version: 1,
            rigor_level,
            protocol_name: protocol_name.to_string(),
            theorem_name,
            typed_ir_blake3: typed_ir_blake3.clone(),
            proof_pure_digest: String::new(),
            claim_start,
            claim_end,
            declared_assumptions: declared_assumptions.into_iter().collect(),
            claimed_bound: claimed_bound.clone(),
            hops,
            axioms: allowed_axioms_vec(),
            lrat_proofs: Vec::new(),
        };
        cert.seal_pure_digest();
        certs.push(cert);
    }

    Ok(certs)
}

/// Fallible V1 certificate emitter (Spec 14 PRF-01 / PRF-16): returns `Err(...)` whenever any
/// theorem has an empty proof with non-identical endpoints instead of synthesizing `G0 == G0`.
pub fn try_emit_certcheck_v1(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> Result<Vec<ProofCertificateV1>, String> {
    let mut certs = Vec::new();
    let rigor_level = convert_level(ir.level);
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
        certs.extend(try_emit_theorem_certcheck_v1(
            ir,
            thm,
            item,
            &protocol_name,
            rigor_level,
            strict_l3,
        )?);
    }

    Ok(certs)
}

/// Emit canonical `ProofCertificateV1` structs for all theorems in `report`, returning both
/// the emitted certificates and `(theorem_name, error)` for any theorem whose certificate
/// could not be synthesized (W1-P2-28: callers must NEVER silently swallow failed theorems).
pub fn emit_certcheck_v1_with_errors(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> (Vec<ProofCertificateV1>, Vec<(String, String)>) {
    let mut certs = Vec::new();
    let mut errors = Vec::new();
    let rigor_level = convert_level(ir.level);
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
        match try_emit_theorem_certcheck_v1(ir, thm, item, &protocol_name, rigor_level, strict_l3) {
            Ok(thm_certs) => certs.extend(thm_certs),
            Err(err) => errors.push((thm.theorem_name.clone(), err)),
        }
    }

    (certs, errors)
}

/// Convert ProofOven's `(TypedIr, ProverReport)` into canonical `ProofCertificateV1` structs
/// verifiable directly by `proofoven_certcheck::check_certificate` AND `emit_lean_from_cert_v1`.
/// Unproved theorems with empty proofs and non-identical endpoints are NEVER synthesized into
/// vacuous `G0 == G0` certificates (Spec 14 PRF-01 / PRF-16).
pub fn emit_certcheck_v1(
    ir: &TypedIr,
    report: &ProverReport,
    strict_l3: bool,
) -> Vec<ProofCertificateV1> {
    emit_certcheck_v1_with_errors(ir, report, strict_l3).0
}
