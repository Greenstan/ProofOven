use super::common::{find_theorem_decl, find_theorem_scheme_notion};
use super::slice2_mac_bounds::{extract_mac_guessing_fraction, parse_profile_query_param};
use super::slice2_mac_lower::{extract_bits_width, lower_mac_method_body, parse_prf_target_from_assumption, validate_mac_keygen};
use super::slice2_mac_reduction::validate_mac_reduction;
use super::unified::{V3AnyCert, V3AnySynthesisOutcome, run_and_audit_lean_v3};
use crate::certcheck_v3_bridge::{LeanV3CertResult, check_no_invalid_stdlib_assumption_shadowing, check_no_invalid_stdlib_notion_shadowing, check_v3_theorem_l3_no_admit, collect_theorem_scope_decls, extract_roles_map, find_refine_stmts_checked};
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
use proofoven_certcheck::core_v3_mac::{CORE_V3_MAC_KIND, CORE_V3_MAC_SCHEMA_VERSION, MacFinAdvStrategy, MacFinAdversary, ProofCertificateV3Mac, check_mac_cert_v3, emit_lean_v3_mac_module, eval_euf_cma_fin_rust};
use proofoven_ir::TypedIr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_prover::estimator::RefineProfile;
use proofoven_prover::{SchemeNotionClaimInfo, TheoremProofReport};
use proofoven_syntax::{Param, ProofItem, Spanned, Stmt, TopDecl, TypeExpr};
use std::path::Path;

fn find_mac_counterexample_summary(cert: &ProofCertificateV3Mac) -> String {
    let scheme = cert.to_scheme();
    let tag_space = 16u64;
    let q_v_small = (cert.q_v as usize).clamp(1, 16);
    let strategies = [
        ("KeyLeakForger", MacFinAdvStrategy::KeyLeakForger, 1usize),
        ("ReplayForger", MacFinAdvStrategy::ReplayForger, 1usize),
        (
            "GuessOrConstantForger",
            MacFinAdvStrategy::GuessOrConstantForger,
            1usize,
        ),
        (
            "MultiVerifyGuessForger",
            MacFinAdvStrategy::MultiVerifyGuessForger,
            q_v_small,
        ),
    ];

    let mut best_label = "GuessOrConstantForger";
    let mut best_wins = 0u128;
    let mut best_total = 256u128;
    for (label, strategy, qv) in strategies {
        let adv = MacFinAdversary {
            name: label.to_string(),
            q_t: 1,
            q_v: qv,
            strategy,
        };
        let (wins, total) = eval_euf_cma_fin_rust(tag_space, &scheme, &adv);
        if total > 0 && wins * best_total > best_wins * total {
            best_label = label;
            best_wins = wins;
            best_total = total;
        }
    }
    let rate = if best_total > 0 {
        (best_wins as f64) / (best_total as f64)
    } else {
        0.0
    };
    format!(
        "finite T={tag_space} EUF-CMA counterexample ({best_label}): {best_wins}/{best_total} forgery wins ({rate:.4})"
    )
}

/// Lower a Slice 2 PRF-MAC EUF-CMA `.oven` theorem into `ProofCertificateV3Mac`,
/// verify it with `proofoven_certcheck::core_v3_mac::check_mac_cert_v3`, and report
/// a small-instance finite counterexample on rejection.
pub fn synthesize_v3_mac_for_theorem(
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

    let claim: SchemeNotionClaimInfo = match &thm_report.scheme_notion_claim {
        Some(c) => c.clone(),
        None => match extract_mac_claim_from_ast(&decls, &thm_report.theorem_name) {
            Some(c) => c,
            None => {
                return fail(format!(
                    "theorem `{}` is not a recognized EUF-CMA MAC claim",
                    thm_report.theorem_name
                ));
            }
        },
    };

    if claim.notion_name != "EUF_CMA" && claim.notion_name != "UF_CMA" {
        return fail(format!(
            "CoreV3Mac Slice 2 only certifies EUF_CMA/UF_CMA (claimed: {})",
            claim.notion_name
        ));
    }

    // G1: Reject local vacuous/modified shadowing of stdlib `PRF`/`PRP` or `EUF_CMA`.
    if let Err(err) = check_no_invalid_stdlib_assumption_shadowing(&decls, &claim.assumption_name) {
        return fail(err);
    }
    if let Err(err) = check_no_invalid_stdlib_notion_shadowing(&decls, &claim.notion_name) {
        return fail(err);
    }

    let prf_target = match parse_prf_target_from_assumption(&claim.assumption_name) {
        Ok(t) => t,
        Err(err) => return fail(err),
    };

    let scheme_decl = decls.iter().find_map(|d| match &d.node {
        TopDecl::Scheme {
            attrs, name, body, ..
        } if name == &claim.scheme_name => Some((attrs.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((scheme_attrs, scheme_body)) = scheme_decl else {
        return fail(format!(
            "MAC scheme `{}` not found in theorem module scope",
            claim.scheme_name
        ));
    };

    let mut roles = extract_roles_map(scheme_attrs);
    let mut tag_fn: Option<(&[Param], Option<&TypeExpr>, &[Spanned<Stmt>])> = None;
    let mut verify_fn: Option<(&[Param], &[Spanned<Stmt>])> = None;
    let mut keygen_fn: Option<(Option<&TypeExpr>, &[Spanned<Stmt>])> = None;

    for item in scheme_body {
        if let TopDecl::Fn {
            attrs,
            name,
            params,
            ret,
            body,
            ..
        } = &item.node
        {
            for (k, v) in extract_roles_map(attrs) {
                roles.insert(k, v);
            }
            match name.as_str() {
                "tag" => tag_fn = Some((params.as_slice(), ret.as_ref(), body.as_slice())),
                "verify" => verify_fn = Some((params.as_slice(), body.as_slice())),
                "keygen" => keygen_fn = Some((ret.as_ref(), body.as_slice())),
                _ => {}
            }
        }
    }

    // DEEP-KRN-06: Validate keygen samples a uniform key (no constant/backdoor keygen).
    if let Some((_, kg_body)) = keygen_fn {
        if let Err(err) = validate_mac_keygen(kg_body, &decls) {
            return fail(err);
        }
    } else {
        return fail(format!(
            "MAC scheme `{}` missing `keygen` method",
            claim.scheme_name
        ));
    }

    let (tag_expr, tag_bits) = match tag_fn {
        Some((params, ret, body)) => {
            if params.len() != 2 {
                return fail(format!(
                    "MAC `tag` expects 2 parameters (k, m), got {}",
                    params.len()
                ));
            }
            let p0 = params[0].name.as_str();
            let p1 = params[1].name.as_str();
            let key_role = roles.get("key").or_else(|| roles.get("k"));
            let msg_role = roles.get("msg").or_else(|| roles.get("m"));
            let swapped = key_role.is_some_and(|r| r == p1) || msg_role.is_some_and(|r| r == p0);
            let (k_name, m_name) = if swapped { (p1, p0) } else { (p0, p1) };

            let expr = lower_mac_method_body(body, &prf_target, k_name, m_name, None);
            // DEEP-KRN-07 / AUD-KRN-02: Require explicit parseable `Bits(n)` tag return width —
            // NEVER silently default to 128 bits!
            let Some(bits) = extract_bits_width(ret, &decls) else {
                return fail(format!(
                    "MAC `tag` return type must be a statically known `Bits(n)` (n > 0); cannot infer tag width"
                ));
            };
            (expr, bits)
        }
        None => {
            return fail(format!(
                "MAC scheme `{}` missing `tag` method",
                claim.scheme_name
            ));
        }
    };

    let verify_expr = match verify_fn {
        Some((params, body)) => {
            if params.len() != 3 {
                return fail(format!(
                    "MAC `verify` expects 3 parameters (k, m, t), got {}",
                    params.len()
                ));
            }
            if let Some(t_ty) = params[2].ty.as_ref() {
                if let Some(t_bits) = extract_bits_width(Some(t_ty), &decls) {
                    if t_bits != tag_bits {
                        return fail(format!(
                            "MAC `verify` tag width Bits({t_bits}) does not match `tag` return width Bits({tag_bits})"
                        ));
                    }
                }
            }
            let k_name = params[0].name.as_str();
            let m_name = params[1].name.as_str();
            let t_name = params[2].name.as_str();
            lower_mac_method_body(body, &prf_target, k_name, m_name, Some(t_name))
        }
        None => {
            return fail(format!(
                "MAC scheme `{}` missing `verify` method",
                claim.scheme_name
            ));
        }
    };

    // AUD-KRN-03: Validate `R_Mac` reduction body and freshness guard.
    let checks_fresh_msg =
        match validate_mac_reduction(&decls, &claim.reduction_name, &claim.assumption_name) {
            Ok(fresh) => fresh,
            Err(err) => return fail(err),
        };

    // R5-PRV-03: Reject external + inline refine split-brain.
    let refine_stmts = match find_refine_stmts_checked(&decls, &thm_report.theorem_name) {
        Ok(s) => s,
        Err(err) => return fail(err),
    };

    // R5-PRV-01 / AUD-EST-5: Parse `q_T` and `q_V` with arbitrary-precision `BigUint`,
    // failing closed on unparseable / negative / zero values (NEVER `.unwrap_or(16)`!).
    let (q_t_big, q_v_big, profile_lambda) = match refine_stmts {
        Some(stmts) => {
            let profile = RefineProfile::from_refine_stmts(stmts, &ir.ast.source);
            let qt = match parse_profile_query_param(&profile, &["q_T", "q_t"], &decls) {
                Ok(Some(v)) => v,
                Ok(None) => BigUint::from(16u64),
                Err(err) => return fail(err),
            };
            let qv = match parse_profile_query_param(&profile, &["q_V", "q_v"], &decls) {
                Ok(Some(v)) => v,
                Ok(None) => BigUint::from(16u64),
                Err(err) => return fail(err),
            };
            let pl = profile
                .lambda
                .filter(|v| v.is_finite() && *v >= 1.0 && *v <= 4096.0 && (v - v.round()).abs() < 1e-9)
                .map(|v| v.round() as u32);
            (qt, qv, pl)
        }
        None => (BigUint::from(16u64), BigUint::from(16u64), None),
    };

    if q_v_big.is_zero() {
        return fail("verification query count `q_V` must be >= 1".to_string());
    }

    let bound_ast = find_theorem_decl(&decls, &thm_report.theorem_name)
        .and_then(|(_, headers, _, _)| headers.bound.as_ref().map(|b| &b.node));
    let (claimed_guess_num, claimed_guess_den) = match extract_mac_guessing_fraction(
        bound_ast,
        &q_v_big,
        &q_t_big,
        &decls,
        &ir.ast.items,
        &thm_report.theorem_name,
        profile_lambda,
    ) {
        Ok(frac) => frac,
        Err(err) => return fail(format!("could not extract claimed guessing bound: {err}")),
    };

    // Fail closed immediately whenever `q_T` or `q_V` overflows `u64` (e.g. `q_V = 2^128`
    // or `18446744073709551616` in `R5-PRV-01`). When both fit in `u64`, construct the
    // `ProofCertificateV3Mac` so BOTH Rust `check_mac_cert_v3` and live Lean 4 verify
    // (or reject with a concrete counterexample) the exact BigUint guessing fraction.
    let Some(q_t) = q_t_big.to_u64() else {
        return fail(format!(
            "query count q_T = {q_t_big} exceeds u64 certificate representation (fail closed)"
        ));
    };
    let Some(q_v) = q_v_big.to_u64() else {
        return fail(format!(
            "query count q_V = {q_v_big} exceeds u64 certificate representation (fail closed)"
        ));
    };

    let mut cert = ProofCertificateV3Mac {
        schema_version: CORE_V3_MAC_SCHEMA_VERSION,
        kind: CORE_V3_MAC_KIND.to_string(),
        theorem_name: thm_report.theorem_name.clone(),
        scheme_name: claim.scheme_name.clone(),
        notion_name: claim.notion_name.clone(),
        assumption_name: claim.assumption_name.clone(),
        reduction_name: claim.reduction_name.clone(),
        tag_expr,
        verify_expr,
        checks_fresh_msg,
        tag_bits,
        q_t,
        q_v,
        claimed_guess_num,
        claimed_guess_den,
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();

    let digest = cert.core_blake3.clone();
    let trusted_base = vec![
        "Lean 4 kernel (ProofOven.Kernel.CoreV3Mac)".to_string(),
        format!(".oven -> CoreV3Mac lowering (blake3:{digest})"),
    ];

    let check = check_mac_cert_v3(&cert);
    if !check.accepted {
        let cex = find_mac_counterexample_summary(&cert);
        return V3AnySynthesisOutcome {
            certificate: Some(V3AnyCert::EufCmaMac(cert)),
            rust_accepted: false,
            failure_reason: check
                .error
                .or_else(|| Some("check_mac_cert_v3 rejected certificate".to_string())),
            core_blake3: Some(digest),
            proved_statement: None,
            trusted_base,
            counterexample_summary: Some(cex),
            slice1_outcome: None,
        };
    }

    let proved_statement = format!(
        "∀A. Adv_{notion}({scheme}, A) ≤ Adv_{assump}({red}(A)) + {qv} / 2^{bits}",
        notion = cert.notion_name,
        scheme = cert.scheme_name,
        assump = cert.assumption_name,
        red = cert.reduction_name,
        qv = cert.q_v,
        bits = cert.tag_bits,
    );

    V3AnySynthesisOutcome {
        certificate: Some(V3AnyCert::EufCmaMac(cert)),
        rust_accepted: true,
        failure_reason: None,
        core_blake3: Some(digest),
        proved_statement: Some(proved_statement),
        trusted_base,
        counterexample_summary: None,
        slice1_outcome: None,
    }
}

fn extract_mac_claim_from_ast(
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<SchemeNotionClaimInfo> {
    let (_, headers, proof, _) = find_theorem_decl(decls, theorem_name)?;
    let (scheme_name, notion_name) = find_theorem_scheme_notion(decls, theorem_name)?;
    let mut assumption_name = headers
        .assuming
        .first()
        .map(|e| format_expr_compact(&e.node))
        .unwrap_or_else(|| "PRF(F)".to_string());
    let mut reduction_name = String::new();
    let mut has_bad_event_hop = false;
    for item in proof {
        if let ProofItem::ByStrategy(strat) = &item.node {
            if strat.kind == "reduce" {
                if let Some(a) = strat.args.first() {
                    assumption_name = format_expr_compact(&a.node);
                }
                if let Some(r) = strat.args.get(1) {
                    reduction_name = format_expr_compact(&r.node);
                }
            } else if strat.kind == "bad_event" {
                has_bad_event_hop = true;
            }
        }
    }
    Some(SchemeNotionClaimInfo {
        scheme_name,
        notion_name,
        assumption_name,
        reduction_name,
        assumptions: headers
            .assuming
            .iter()
            .map(|e| format_expr_compact(&e.node))
            .collect(),
        has_bad_event_hop,
        is_hybrid_kem_dem: false,
        claimed_bound: headers
            .bound
            .as_ref()
            .map(|e| format_expr_compact(&e.node))
            .unwrap_or_default(),
    })
}

/// Certify a `ProofCertificateV3Mac` live with Lean 4 (`ProofOven.Kernel.CoreV3Mac`)
/// and audit `#print axioms security_theorem` against `V3_ALLOWED_AXIOMS`.
pub fn certify_v3_mac_with_lean(
    cert: &ProofCertificateV3Mac,
    lean_root: Option<&Path>,
) -> LeanV3CertResult {
    let lean_source = emit_lean_v3_mac_module(cert);
    run_and_audit_lean_v3(lean_source, lean_root, "v3_mac_cert", "security_theorem")
}
