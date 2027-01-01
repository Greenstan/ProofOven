use super::common::{find_theorem_decl, find_theorem_scheme_notion};
use super::slice4_hybrid_dem_game::{assumption_is_trivially_vacuous, is_valid_dem_assumption_base, is_valid_kem_assumption_base, validate_local_dem_assumption};
use super::slice4_hybrid_dem_red::validate_hybrid_dem_reduction;
use super::slice4_hybrid_kem_game::validate_local_kem_assumption;
use super::slice4_hybrid_kem_red::validate_hybrid_kem_reduction;
use super::slice4_hybrid_lower::{find_kem_dem_params, lower_hybrid_encrypt_body};
use super::slice4_hybrid_methods::{validate_hybrid_decrypt, validate_hybrid_keygen};
use super::unified::{V3AnyCert, V3AnySynthesisOutcome, run_and_audit_lean_v3};
use crate::certcheck_v3_bridge::{LeanV3CertResult, check_no_invalid_stdlib_notion_shadowing, check_v3_theorem_l3_no_admit, collect_theorem_scope_decls, extract_roles_map, find_refine_stmts_checked};
use proofoven_certcheck::core_v3_hybrid::{CORE_V3_HYBRID_KIND, CORE_V3_HYBRID_SCHEMA_VERSION, HybridExpr, ProofCertificateV3Hybrid, check_hybrid_cert_v3, emit_lean_v3_hybrid_module};
use proofoven_ir::TypedIr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_prover::TheoremProofReport;
use proofoven_syntax::{BinOp, Expr, Param, ProofItem, Spanned, Stmt, TopDecl};
use std::path::Path;

fn subst_kem_ss_real_to_ideal(expr: &HybridExpr) -> HybridExpr {
    match expr {
        HybridExpr::KemSsReal => HybridExpr::KemSsIdeal,
        HybridExpr::DemEncrypt { key, msg } => HybridExpr::dem_encrypt(
            subst_kem_ss_real_to_ideal(key),
            subst_kem_ss_real_to_ideal(msg),
        ),
        HybridExpr::Pair { a, b } => {
            HybridExpr::pair(subst_kem_ss_real_to_ideal(a), subst_kem_ss_real_to_ideal(b))
        }
        other => other.clone(),
    }
}

fn subst_dem_ideal_encrypt(expr: &HybridExpr) -> HybridExpr {
    match expr {
        HybridExpr::DemEncrypt { key, msg }
            if matches!(key.as_ref(), HybridExpr::KemSsIdeal)
                && matches!(msg.as_ref(), HybridExpr::PlainMsg) =>
        {
            HybridExpr::DemIdealCt
        }
        HybridExpr::DemEncrypt { key, msg } => HybridExpr::dem_encrypt(
            subst_dem_ideal_encrypt(key),
            subst_dem_ideal_encrypt(msg),
        ),
        HybridExpr::Pair { a, b } => {
            HybridExpr::pair(subst_dem_ideal_encrypt(a), subst_dem_ideal_encrypt(b))
        }
        other => other.clone(),
    }
}

fn assumption_targets_param(assump: &str, param_name: &str) -> bool {
    if let Some((_, rest)) = assump.split_once('(') {
        let arg = rest.strip_suffix(')').unwrap_or(rest).trim();
        arg == param_name
    } else {
        false
    }
}

fn extract_hybrid_bound_coeffs(
    bound_expr: Option<&Expr>,
    kem_assump: &str,
    dem_assump: &str,
    kem_var: &str,
    dem_var: &str,
) -> (u64, u64) {
    fn collect_terms(
        e: &Expr,
        mult: u64,
        kem_assump: &str,
        dem_assump: &str,
        kem_var: &str,
        dem_var: &str,
        kem_acc: &mut u64,
        dem_acc: &mut u64,
    ) {
        match e {
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => {
                collect_terms(
                    &lhs.node, mult, kem_assump, dem_assump, kem_var, dem_var, kem_acc, dem_acc,
                );
                collect_terms(
                    &rhs.node, mult, kem_assump, dem_assump, kem_var, dem_var, kem_acc, dem_acc,
                );
            }
            Expr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => {
                if let Expr::Int(c) = lhs.node {
                    if c >= 0 {
                        collect_terms(
                            &rhs.node,
                            mult.saturating_mul(c as u64),
                            kem_assump,
                            dem_assump,
                            kem_var,
                            dem_var,
                            kem_acc,
                            dem_acc,
                        );
                        return;
                    }
                }
                if let Expr::Int(c) = rhs.node {
                    if c >= 0 {
                        collect_terms(
                            &lhs.node,
                            mult.saturating_mul(c as u64),
                            kem_assump,
                            dem_assump,
                            kem_var,
                            dem_var,
                            kem_acc,
                            dem_acc,
                        );
                        return;
                    }
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Ident(fn_name) = &callee.node {
                    if fn_name == "Adv" && args.len() == 1 {
                        let inner = format_expr_compact(&args[0].value.node);
                        if inner == kem_assump || assumption_targets_param(&inner, kem_var) {
                            *kem_acc = kem_acc.saturating_add(mult);
                        } else if inner == dem_assump || assumption_targets_param(&inner, dem_var) {
                            *dem_acc = dem_acc.saturating_add(mult);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut kem_c = 0u64;
    let mut dem_c = 0u64;
    if let Some(e) = bound_expr {
        collect_terms(e, 1, kem_assump, dem_assump, kem_var, dem_var, &mut kem_c, &mut dem_c);
    }
    (kem_c, dem_c)
}

/// Lower a Slice 4 generic functor `HybridPKE(K: KEM, D: SymEnc)` `.oven` theorem into
/// `ProofCertificateV3Hybrid` and verify it with `check_hybrid_cert_v3`.
pub fn synthesize_v3_hybrid_for_theorem(
    ir: &TypedIr,
    thm_report: &TheoremProofReport,
) -> V3AnySynthesisOutcome {
    let decls = collect_theorem_scope_decls(&ir.ast.items, &thm_report.theorem_name);
    let fail = |msg: String| V3AnySynthesisOutcome {
        certificate: None,
        rust_accepted: false,
        failure_reason: Some(msg),
        core_blake3: None,
        proved_statement: None,
        trusted_base: Vec::new(),
        counterexample_summary: None,
        slice1_outcome: None,
    };

    if let Err(err) = check_v3_theorem_l3_no_admit(ir, &decls, thm_report) {
        return fail(err);
    }
    if let Err(err) = find_refine_stmts_checked(&decls, &thm_report.theorem_name) {
        return fail(err);
    }

    // G2: Preserve BOTH `scheme_name` and `notion_name` — NEVER discard `notion_name`!
    let scheme_and_notion = thm_report
        .scheme_notion_claim
        .as_ref()
        .map(|c| (c.scheme_name.clone(), c.notion_name.clone()))
        .or_else(|| find_theorem_scheme_notion(&decls, &thm_report.theorem_name));

    let Some((scheme_name, notion_name)) = scheme_and_notion else {
        return fail(format!(
            "theorem `{}` does not specify a HybridPKE scheme claim",
            thm_report.theorem_name
        ));
    };

    if notion_name != "IND_CPA" {
        return fail(format!(
            "CoreV3Hybrid Slice 4 only certifies IND_CPA (claimed: {notion_name})"
        ));
    }
    if let Err(err) = check_no_invalid_stdlib_notion_shadowing(&decls, &notion_name) {
        return fail(err);
    }

    let scheme_decl = decls.iter().find_map(|d| match &d.node {
        TopDecl::Scheme {
            attrs,
            name,
            params,
            body,
            ..
        } if name == &scheme_name => Some((attrs.as_slice(), params.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((scheme_attrs, scheme_params, scheme_body)) = scheme_decl else {
        return fail(format!(
            "functor scheme `{scheme_name}` not found in theorem module scope"
        ));
    };

    let Some((kem_var, dem_var)) = find_kem_dem_params(scheme_params) else {
        return fail(format!(
            "scheme `{scheme_name}` does not declare `(K: KEM, D: SymEnc)` functor parameters"
        ));
    };

    let scheme_roles = extract_roles_map(scheme_attrs);
    let mut encrypt_roles = scheme_roles.clone();
    let mut keygen_fn: Option<&[Spanned<Stmt>]> = None;
    let mut encrypt_fn: Option<(&[Param], &[Spanned<Stmt>])> = None;
    let mut decrypt_fn: Option<(&[Param], &[Spanned<Stmt>])> = None;
    for item in scheme_body {
        if let TopDecl::Fn {
            attrs,
            name,
            params,
            body,
            ..
        } = &item.node
        {
            match name.as_str() {
                "keygen" => {
                    if keygen_fn.is_some() {
                        return fail(format!(
                            "HybridPKE `{scheme_name}` declares duplicate `keygen` method"
                        ));
                    }
                    keygen_fn = Some(body.as_slice());
                }
                "encrypt" => {
                    if encrypt_fn.is_some() {
                        return fail(format!(
                            "HybridPKE `{scheme_name}` declares duplicate `encrypt` method"
                        ));
                    }
                    for (k, v) in extract_roles_map(attrs) {
                        encrypt_roles.insert(k, v);
                    }
                    encrypt_fn = Some((params.as_slice(), body.as_slice()));
                }
                "decrypt" => {
                    if decrypt_fn.is_some() {
                        return fail(format!(
                            "HybridPKE `{scheme_name}` declares duplicate `decrypt` method"
                        ));
                    }
                    decrypt_fn = Some((params.as_slice(), body.as_slice()));
                }
                _ => {}
            }
        }
    }

    // DEEP-KRN-04: Validate `keygen` and `decrypt` methods!
    if let Some(kg_body) = keygen_fn {
        if let Err(err) = validate_hybrid_keygen(kg_body, &kem_var) {
            return fail(err);
        }
    } else {
        return fail(format!("HybridPKE `{scheme_name}` missing `keygen` method"));
    }
    if let Some((dec_params, dec_body)) = decrypt_fn {
        if let Err(err) = validate_hybrid_decrypt(dec_params, dec_body, &kem_var, &dem_var) {
            return fail(err);
        }
    } else {
        return fail(format!("HybridPKE `{scheme_name}` missing `decrypt` method"));
    }

    let real_cipher_expr = match encrypt_fn {
        Some((params, body)) => {
            lower_hybrid_encrypt_body(params, body, &kem_var, &dem_var, &encrypt_roles)
        }
        None => HybridExpr::WrongHybridOp {
            tag: "missing_encrypt".to_string(),
        },
    };
    let h1_cipher_expr = subst_kem_ss_real_to_ideal(&real_cipher_expr);
    let ideal_cipher_expr = subst_dem_ideal_encrypt(&h1_cipher_expr);

    let thm_decl = find_theorem_decl(&decls, &thm_report.theorem_name);
    let thm_headers = thm_decl.map(|(_, h, _, _)| h);
    let assumptions: Vec<String> = thm_headers
        .map(|h| {
            h.assuming
                .iter()
                .map(|e| format_expr_compact(&e.node))
                .collect()
        })
        .filter(|v: &Vec<String>| !v.is_empty())
        .or_else(|| {
            thm_report
                .scheme_notion_claim
                .as_ref()
                .map(|c| c.assumptions.clone())
        })
        .unwrap_or_default();

    let kem_assump = assumptions
        .iter()
        .find(|a| assumption_targets_param(a, &kem_var))
        .cloned()
        .unwrap_or_default();
    let dem_assump = assumptions
        .iter()
        .find(|a| assumption_targets_param(a, &dem_var))
        .cloned()
        .unwrap_or_default();

    // DEEP-KRN-05 / G1: Reject arbitrary vacuous assumptions like `TRIVIAL_K(K)` / `TRIVIAL_D(D)`
    // AND semantically validate any locally-declared KEM (`IND_CPA(K)`) or DEM (`OT_IND(D)`)
    // assumption using true span-free AST equality + structural game checks!
    if !kem_assump.is_empty() {
        let kem_base = kem_assump.split('(').next().unwrap_or(&kem_assump).trim();
        if !is_valid_kem_assumption_base(kem_base)
            || assumption_is_trivially_vacuous(&decls, kem_base)
        {
            return fail(format!(
                "invalid or vacuous KEM assumption `{kem_assump}` (must be a standard KEM IND assumption such as IND_CPA/IND_CCA)"
            ));
        }
        if let Err(err) = validate_local_kem_assumption(&decls, kem_base) {
            return fail(err);
        }
    }
    if !dem_assump.is_empty() {
        let dem_base = dem_assump.split('(').next().unwrap_or(&dem_assump).trim();
        if !is_valid_dem_assumption_base(dem_base)
            || assumption_is_trivially_vacuous(&decls, dem_base)
        {
            return fail(format!(
                "invalid or vacuous DEM assumption `{dem_assump}` (must be a standard DEM IND assumption such as OT_IND/IND_CPA/IND_CCA)"
            ));
        }
        if let Err(err) = validate_local_dem_assumption(&decls, dem_base) {
            return fail(err);
        }
    }

    let bound_ast = thm_headers.and_then(|h| h.bound.as_ref().map(|b| &b.node));
    let (claimed_kem_coeff, claimed_dem_coeff) =
        extract_hybrid_bound_coeffs(bound_ast, &kem_assump, &dem_assump, &kem_var, &dem_var);

    let mut cert = ProofCertificateV3Hybrid {
        schema_version: CORE_V3_HYBRID_SCHEMA_VERSION,
        kind: CORE_V3_HYBRID_KIND.to_string(),
        theorem_name: thm_report.theorem_name.clone(),
        scheme_name: scheme_name.clone(),
        notion_name: notion_name.clone(),
        kem_param: kem_assump.clone(),
        dem_param: dem_assump.clone(),
        real_cipher_expr,
        h1_cipher_expr,
        ideal_cipher_expr,
        assumptions,
        claimed_kem_coeff,
        claimed_dem_coeff,
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();

    let digest = cert.core_blake3.clone();
    let trusted_base = vec![
        "Lean 4 kernel (ProofOven.Kernel.CoreV3Hybrid)".to_string(),
        format!(".oven -> CoreV3Hybrid lowering (blake3:{digest})"),
    ];

    let check = check_hybrid_cert_v3(&cert);
    if !check.accepted {
        let cex = format!(
            "hybrid 2-step check failed: real={:?}, h1={:?}, ideal={:?}, coeffs=({}, {}), assumptions={:?}",
            cert.real_cipher_expr,
            cert.h1_cipher_expr,
            cert.ideal_cipher_expr,
            cert.claimed_kem_coeff,
            cert.claimed_dem_coeff,
            cert.assumptions
        );
        return V3AnySynthesisOutcome {
            certificate: Some(V3AnyCert::HybridKemDem(cert)),
            rust_accepted: false,
            failure_reason: check
                .error
                .or_else(|| Some("check_hybrid_cert_v3 rejected certificate".to_string())),
            core_blake3: Some(digest),
            proved_statement: None,
            trusted_base,
            counterexample_summary: Some(cex),
            slice1_outcome: None,
        };
    }

    // DEEP-KRN-04: Validate `R_KEM` and `R_DEM` reductions referenced in the proof
    // (run after `check_hybrid_cert_v3` so missing-assumption mutants still emit a rejected cert
    // + counterexample for live Lean 4 verification, while broken reductions never pass!).
    if let Some((_, _, proof_items, _)) = thm_decl {
        let mut checked_kem_red = false;
        let mut checked_dem_red = false;
        for item in proof_items {
            if let ProofItem::ByStrategy(strat) = &item.node {
                if strat.kind == "reduce" && strat.args.len() >= 2 {
                    let assump_str = format_expr_compact(&strat.args[0].node);
                    let red_str = format_expr_compact(&strat.args[1].node);
                    if assump_str == kem_assump {
                        if let Err(err) = validate_hybrid_kem_reduction(
                            &decls,
                            &red_str,
                            &kem_assump,
                            &dem_var,
                        ) {
                            return fail(err);
                        }
                        checked_kem_red = true;
                    } else if assump_str == dem_assump {
                        if let Err(err) = validate_hybrid_dem_reduction(
                            &decls,
                            &red_str,
                            &dem_assump,
                            &kem_var,
                        ) {
                            return fail(err);
                        }
                        checked_dem_red = true;
                    }
                }
            }
        }
        if !checked_kem_red {
            return fail(format!(
                "theorem `{}` proof missing valid `by reduce {kem_assump} using <R_KEM>`",
                thm_report.theorem_name
            ));
        }
        if !checked_dem_red {
            return fail(format!(
                "theorem `{}` proof missing valid `by reduce {dem_assump} using <R_DEM>`",
                thm_report.theorem_name
            ));
        }
    }
    if thm_report.admit_count > 0 {
        return fail(format!(
            "theorem `{}` contains {} open admit(s) (forbidden at L3)",
            thm_report.theorem_name, thm_report.admit_count
        ));
    }

    let proved_statement = format!(
        "∀(K: KEM, D: SymEnc), ∀A. Adv_IND_CPA({scheme}(K, D), A) ≤ {kc} * Adv({ka}) + {dc} * Adv({da})",
        scheme = cert.scheme_name,
        kc = cert.claimed_kem_coeff,
        ka = cert.kem_param,
        dc = cert.claimed_dem_coeff,
        da = cert.dem_param,
    );

    V3AnySynthesisOutcome {
        certificate: Some(V3AnyCert::HybridKemDem(cert)),
        rust_accepted: true,
        failure_reason: None,
        core_blake3: Some(digest),
        proved_statement: Some(proved_statement),
        trusted_base,
        counterexample_summary: None,
        slice1_outcome: None,
    }
}

/// Certify a `ProofCertificateV3Hybrid` live with Lean 4 (`ProofOven.Kernel.CoreV3Hybrid`)
/// and audit `#print axioms hybrid_security_theorem` against `V3_ALLOWED_AXIOMS`.
pub fn certify_v3_hybrid_with_lean(
    cert: &ProofCertificateV3Hybrid,
    lean_root: Option<&Path>,
) -> LeanV3CertResult {
    let lean_source = emit_lean_v3_hybrid_module(cert);
    run_and_audit_lean_v3(
        lean_source,
        lean_root,
        "v3_hybrid_cert",
        "hybrid_security_theorem",
    )
}
