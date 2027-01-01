use super::common::find_theorem_decl;
use super::slice3_sim_arith::parse_threshold_from_threat;
use super::slice3_sim_body::{lower_sim_body, validate_sim_honest_outputs};
use super::slice3_sim_proto::{FuncDelivery, ProtoViewInfo, collect_func_metadata, collect_proto_view_info_ssa};
use super::slice3_sim_views::{collect_party_real_views, collect_proof_corrupt_cases, fold_sim_views, synthesize_sim_step};
use super::unified::{V3AnyCert, V3AnySynthesisOutcome, run_and_audit_lean_v3};
use crate::certcheck_v3_bridge::{LeanV3CertResult, check_no_invalid_stdlib_assumption_shadowing, check_v3_theorem_l3_no_admit, collect_theorem_scope_decls};
use proofoven_certcheck::core_v3_sim::{CorruptionCaseCert, ProofCertificateV3Sim, SIM_V3_KIND, SIM_V3_SCHEMA_VERSION, SimExpr, check_sim_cert_v3, emit_lean_v3_sim_module, eval_sim_view_dist_rust, total_variation_distance};
use proofoven_ir::TypedIr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_prover::{SimClaimInfo, TheoremProofReport};
use proofoven_syntax::{Expr, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn extract_sim_claim_from_ast(
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<SimClaimInfo> {
    let (_, headers, proof, _) = find_theorem_decl(decls, theorem_name)?;
    let claim = headers.claim.as_ref()?;
    let Expr::Realizes { proto, func } = &claim.node else {
        return None;
    };
    let proto_name = format_expr_compact(&proto.node)
        .split('(')
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    let func_name = format_expr_compact(&func.node)
        .split('(')
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    let mut raw_cases = Vec::new();
    collect_proof_corrupt_cases(proof, &mut raw_cases);
    let mut sim_names = Vec::new();
    let mut covered_cases = Vec::new();
    for (label, _, sim_opt) in raw_cases {
        covered_cases.push(label);
        if let Some(s) = sim_opt {
            if !sim_names.contains(&s) {
                sim_names.push(s);
            }
        }
    }
    Some(SimClaimInfo {
        protocol_name: proto_name,
        functionality_name: func_name,
        threat: headers.threat.clone(),
        simulator_names: sim_names,
        covered_cases,
    })
}

fn find_sim_counterexample_summary(cert: &ProofCertificateV3Sim) -> String {
    if cert.modulus == 0 {
        return "invalid modulus 0".to_string();
    }
    let mut parts = Vec::new();
    for c in &cert.cases {
        let h_real = eval_sim_view_dist_rust(cert.modulus, 1, 0, &c.real_view);
        let h_sim = eval_sim_view_dist_rust(cert.modulus, 1, 0, &c.sim_view);
        let tvd = total_variation_distance(&h_real, &h_sim);
        parts.push(format!("{}: TVD(q={})={:.4}", c.case_name, cert.modulus, tvd));
    }
    if parts.is_empty() {
        format!(
            "0 corruption cases supplied for total_parties={}, threshold={}",
            cert.total_parties, cert.threshold
        )
    } else {
        format!("finite simulator-view TVD: {}", parts.join(", "))
    }
}

/// Lower a Slice 3 simulation `.oven` theorem (`claim: P realizes F`) into
/// `ProofCertificateV3Sim`, verify it with `check_sim_cert_v3`, and report exact
/// small-instance TVD on failure.
pub fn synthesize_v3_sim_for_theorem(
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

    // G1: Reject local shadowing of any stdlib assumption referenced by a simulation theorem.
    if let Some((_, headers, _, _)) = find_theorem_decl(&decls, &thm_report.theorem_name) {
        for a in &headers.assuming {
            let a_str = format_expr_compact(&a.node);
            if let Err(err) = check_no_invalid_stdlib_assumption_shadowing(&decls, &a_str) {
                return fail(err);
            }
        }
    }

    let sim_claim = match &thm_report.sim_claim {
        Some(c) => c.clone(),
        None => match extract_sim_claim_from_ast(&decls, &thm_report.theorem_name) {
            Some(c) => c,
            None => {
                return fail(format!(
                    "theorem `{}` is not a recognized simulation claim",
                    thm_report.theorem_name
                ));
            }
        },
    };

    let func_decl = decls.iter().find_map(|d| match &d.node {
        TopDecl::Functionality {
            name,
            parties,
            leakage,
            body,
            ..
        } if name == &sim_claim.functionality_name => {
            Some((parties.as_slice(), leakage.as_slice(), body.as_slice()))
        }
        _ => None,
    });

    let proto_decl = decls.iter().find_map(|d| match &d.node {
        TopDecl::Protocol {
            name,
            parties,
            threat,
            body,
            ..
        } if name == &sim_claim.protocol_name => {
            Some((parties.as_slice(), threat.as_deref(), body.as_slice()))
        }
        _ => None,
    });

    let (Some((func_parties, func_leakage, func_body)), Some((proto_parties, proto_threat, proto_body))) =
        (func_decl, proto_decl)
    else {
        return fail(format!(
            "protocol `{}` or functionality `{}` not found in theorem module scope",
            sim_claim.protocol_name, sim_claim.functionality_name
        ));
    };

    // DEEP-KRN-03: CoreV3Sim proves PASSIVE (semi-honest) simulation only; reject malicious/active threats!
    for th_opt in [sim_claim.threat.as_deref(), proto_threat] {
        if let Some(th) = th_opt {
            let low = th.to_ascii_lowercase();
            if low.contains("malicious") || low.contains("active") || low.contains("byzantine") {
                return fail(format!(
                    "CoreV3Sim proves passive/semi-honest simulation only; threat `{th}` requires active/malicious proof"
                ));
            }
        }
    }

    let parties: &[String] = if !func_parties.is_empty() {
        func_parties
    } else {
        proto_parties
    };
    let total_parties = parties.len() as u64;
    let party_idx_map: BTreeMap<String, u64> = parties
        .iter()
        .enumerate()
        .map(|(i, p)| (p.clone(), (i as u64) + 1))
        .collect();

    let threat = sim_claim.threat.as_deref().or(proto_threat);
    let threshold = parse_threshold_from_threat(threat, total_parties);
    if threshold == 0 || threshold >= total_parties {
        return fail(format!(
            "invalid passive corruption threshold {threshold}-of-{total_parties}"
        ));
    }

    let mut declared_leakage: Vec<String> = func_leakage.iter().map(|(n, _)| n.clone()).collect();
    let mut leaked_in_handlers: BTreeSet<String> = BTreeSet::new();
    let mut honest_inputs: BTreeMap<String, String> = BTreeMap::new();
    let mut deliveries: Vec<FuncDelivery> = Vec::new();
    collect_func_metadata(
        func_body,
        &mut declared_leakage,
        &mut leaked_in_handlers,
        &mut honest_inputs,
        &mut deliveries,
    );

    // AUD-SIM-2: Every declared leakage variable must actually be leaked by a `leak(...)` statement.
    for (leak_name, _) in func_leakage {
        if !leaked_in_handlers.contains(leak_name) {
            return fail(format!(
                "functionality `{}` declares leakage `{leak_name}` but never executes `leak({leak_name} = ...)`",
                sim_claim.functionality_name
            ));
        }
    }

    let default_honest_party = honest_inputs
        .values()
        .next()
        .cloned()
        .or_else(|| parties.first().cloned())
        .unwrap_or_else(|| "Sender".to_string());

    let mut proto_info = ProtoViewInfo {
        modulus: None,
        sample_vars: Vec::new(),
        party_assigns_lowered: BTreeMap::new(),
        party_assigns_raw: BTreeMap::new(),
        cur_env: BTreeMap::new(),
        cur_raw_env: BTreeMap::new(),
        sends_to_lowered: BTreeMap::new(),
        sends_from_lowered: BTreeMap::new(),
        party_outputs: BTreeMap::new(),
        party_outputs_lowered: BTreeMap::new(),
    };
    if let Err(err) = collect_proto_view_info_ssa(
        proto_body,
        &honest_inputs,
        &declared_leakage,
        &mut proto_info,
    ) {
        return fail(err);
    }

    let Some(proto_modulus) = proto_info.modulus else {
        return fail(format!(
            "protocol `{}` does not sample from any valid `Z(q)` distribution (q >= 2)",
            sim_claim.protocol_name
        ));
    };

    let real_sample_var = proto_info
        .sample_vars
        .first()
        .cloned()
        .unwrap_or_else(|| "pad".to_string());

    // Index declared simulators by name within theorem scope.
    let mut sim_bodies: BTreeMap<String, &[Spanned<Stmt>]> = BTreeMap::new();
    for d in &decls {
        if let TopDecl::Simulator { name, body, .. } = &d.node {
            sim_bodies.insert(name.clone(), body.as_slice());
        }
    }

    // Collect proof `case corrupt(...) using Sim:` entries from the theorem AST.
    let mut raw_cases = Vec::new();
    if let Some((_, _, proof, _)) = find_theorem_decl(&decls, &thm_report.theorem_name) {
        collect_proof_corrupt_cases(proof, &mut raw_cases);
    }

    let mut cases: Vec<CorruptionCaseCert> = Vec::new();

    for (case_label, corrupted_names, sim_name_opt) in raw_cases {
        if corrupted_names.is_empty() {
            return fail(format!("corruption case `{case_label}` names no parties"));
        }
        let mut corrupted_parties: Vec<u64> = Vec::with_capacity(corrupted_names.len());
        for p in &corrupted_names {
            let Some(&idx) = party_idx_map.get(p) else {
                return fail(format!(
                    "corruption case `{case_label}` references unknown party `{p}`"
                ));
            };
            corrupted_parties.push(idx);
        }
        corrupted_parties.sort_unstable();
        corrupted_parties.dedup();

        // DEEP-KRN-01: Single-randomness masking (`sample_vars.len() == 1`) cannot protect
        // a coalition of `>= 2` corrupted parties (e.g. 2-of-3 Shamir with 1 random scalar `r`)!
        if corrupted_parties.len() > proto_info.sample_vars.len() {
            return fail(format!(
                "case `{case_label}` corrupts {} parties, exceeding the protocol's {} independent random scalar(s) (secret reconstructed)",
                corrupted_parties.len(),
                proto_info.sample_vars.len()
            ));
        }

        let (sim_mod, sim_sample_var, sim_view) = match sim_name_opt
            .as_deref()
            .and_then(|s| sim_bodies.get(s).copied())
        {
            Some(sbody) => match lower_sim_body(sbody, &honest_inputs) {
                Ok(res) => res,
                Err(err) => return fail(format!("simulator error in `{case_label}`: {err}")),
            },
            None => {
                return fail(format!(
                    "missing simulator declaration for corruption case `{case_label}`"
                ));
            }
        };

        // AUD-SIM-1: Simulator sampling domain MUST match protocol modulus `Z(q)`!
        if sim_mod != proto_modulus {
            return fail(format!(
                "case `{case_label}` simulator samples from Z({sim_mod}), which does not match protocol modulus Z({proto_modulus})"
            ));
        }

        // DEEP-KRN-01 & DEEP-KRN-02 & RT3-1-1: Collect UNION of ALL observed views across ALL corrupted parties!
        let mut all_views: Vec<SimExpr> = Vec::new();
        for p_name in &corrupted_names {
            let p_idx = party_idx_map[p_name];
            let p_views = collect_party_real_views(
                p_name,
                p_idx,
                &proto_info,
                &deliveries,
                &honest_inputs,
            );
            if p_views.is_empty() {
                all_views.push(SimExpr::WrongSimOp {
                    tag: format!("missing_real_view:{p_name}"),
                });
            } else {
                all_views.extend(p_views);
            }
        }
        let mut raw_real_view = fold_sim_views(all_views, &case_label);

        // If simulator outputs `(declared_leakage_name, sim_var)` and the protocol's
        // real view is a single ciphertext/share expression (not already a multi-message leak Pair),
        // pair it with that declared leakage component.
        if let SimExpr::Pair { a, .. } = &sim_view {
            if let SimExpr::Leakage { name } = a.as_ref() {
                if !matches!(raw_real_view, SimExpr::Pair { .. }) {
                    raw_real_view = SimExpr::Pair {
                        a: Box::new(SimExpr::Leakage { name: name.clone() }),
                        b: Box::new(raw_real_view),
                    };
                }
            }
        }

        let step =
            synthesize_sim_step(proto_modulus, &raw_real_view, &sim_view, &default_honest_party);

        cases.push(CorruptionCaseCert {
            case_name: case_label,
            corrupted_parties,
            real_sample_var: real_sample_var.clone(),
            sim_sample_var,
            real_view: raw_real_view,
            sim_view,
            step,
        });
    }

    let final_modulus = proto_modulus;
    let mut cert = ProofCertificateV3Sim {
        schema_version: SIM_V3_SCHEMA_VERSION,
        kind: SIM_V3_KIND.to_string(),
        theorem_name: thm_report.theorem_name.clone(),
        protocol_name: sim_claim.protocol_name.clone(),
        functionality_name: sim_claim.functionality_name.clone(),
        modulus: final_modulus,
        total_parties,
        threshold,
        declared_leakage,
        cases,
        sim_blake3: String::new(),
    };
    cert.seal_sim_blake3();

    let digest = cert.sim_blake3.clone();
    let trusted_base = vec![
        "Lean 4 kernel (ProofOven.Kernel.CoreV3Sim)".to_string(),
        format!(".oven -> CoreV3Sim lowering (blake3:{digest})"),
    ];

    let check = check_sim_cert_v3(&cert);
    if !check.accepted {
        let cex = find_sim_counterexample_summary(&cert);
        return V3AnySynthesisOutcome {
            certificate: Some(V3AnyCert::Simulation(cert)),
            rust_accepted: false,
            failure_reason: check
                .error
                .or_else(|| Some("check_sim_cert_v3 rejected certificate".to_string())),
            core_blake3: Some(digest),
            proved_statement: None,
            trusted_base,
            counterexample_summary: Some(cex),
            slice1_outcome: None,
        };
    }

    // AUD-SIM-2 / DEEP-KRN-03: Verify honest party outputs match functionality deliveries
    // after `check_sim_cert_v3` so simulation mutants (like OtpNoPad) still emit their TVD
    // counterexample while broken-output protocols never pass certification.
    if let Err(err) = validate_sim_honest_outputs(
        &deliveries,
        &honest_inputs,
        &proto_info.sample_vars,
        proto_modulus,
        &proto_info.party_outputs,
        &proto_info.party_outputs_lowered,
        &proto_info.sends_to_lowered,
    ) {
        return fail(err);
    }
    if thm_report.admit_count > 0 {
        return fail(format!(
            "theorem `{}` contains {} open admit(s) (forbidden at L3)",
            thm_report.theorem_name, thm_report.admit_count
        ));
    }

    let proved_statement = format!(
        "{proto} realizes {func} (passive {t}-of-{n}, q={q}, TVD=0 across {k} corruption cases)",
        proto = cert.protocol_name,
        func = cert.functionality_name,
        t = cert.threshold,
        n = cert.total_parties,
        q = cert.modulus,
        k = cert.cases.len(),
    );

    V3AnySynthesisOutcome {
        certificate: Some(V3AnyCert::Simulation(cert)),
        rust_accepted: true,
        failure_reason: None,
        core_blake3: Some(digest),
        proved_statement: Some(proved_statement),
        trusted_base,
        counterexample_summary: None,
        slice1_outcome: None,
    }
}

/// Certify a `ProofCertificateV3Sim` live with Lean 4 (`ProofOven.Kernel.CoreV3Sim`)
/// and audit `#print axioms security_theorem` against `V3_ALLOWED_AXIOMS`.
pub fn certify_v3_sim_with_lean(
    cert: &ProofCertificateV3Sim,
    lean_root: Option<&Path>,
) -> LeanV3CertResult {
    let lean_source = emit_lean_v3_sim_module(cert);
    run_and_audit_lean_v3(lean_source, lean_root, "v3_sim_cert", "security_theorem")
}
