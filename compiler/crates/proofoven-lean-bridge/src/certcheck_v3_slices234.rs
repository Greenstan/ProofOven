//! Spec 15 Slices 2, 3, and 4 — Real `.oven -> CoreV3` AST Lowering,
//! Certificate Synthesis, Rust `proofoven-certcheck` Verification,
//! Small-Instance Counterexample Reporting, and Live Lean 4 Certification:
//!
//! - Slice 2 (`CoreV3Mac`): PRF-MAC EUF-CMA (`ProofCertificateV3Mac`)
//! - Slice 3 (`CoreV3Sim`): Isolated-Simulator Simulation (`ProofCertificateV3Sim`)
//! - Slice 4 (`CoreV3Hybrid`): Generic Functor `HybridPKE(K: KEM, D: SymEnc)` (`ProofCertificateV3Hybrid`)
//!
//! Zero hardcoding of scheme or protocol names; every certificate is faithfully
//! lowered from the user's `.oven` AST, verified by `proofoven-certcheck`, and
//! certified live with `lake env lean` under the strict axiom whitelist
//! `["propext", "Quot.sound"]`.

use crate::certcheck_v3_bridge::{
    certify_v3_with_lean, flatten_top_decls, run_lake_env_lean_source, synthesize_v3_for_theorem,
    LeanV3CertResult, V3SynthesisOutcome, V3_ALLOWED_AXIOMS,
};
use crate::runner;
use proofoven_certcheck::core_v3::{check_cert_v3_json, ProofCertificateV3};
use proofoven_certcheck::core_v3_hybrid::{
    check_hybrid_cert_v3, check_hybrid_cert_v3_json, emit_lean_v3_hybrid_module, HybridExpr,
    ProofCertificateV3Hybrid, CORE_V3_HYBRID_KIND, CORE_V3_HYBRID_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_mac::{
    check_mac_cert_v3, check_mac_cert_v3_json, emit_lean_v3_mac_module, eval_euf_cma_fin_rust,
    MacExpr, MacFinAdvStrategy, MacFinAdversary, ProofCertificateV3Mac, CORE_V3_MAC_KIND,
    CORE_V3_MAC_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_sim::{
    check_sim_cert_v3, check_sim_cert_v3_json, emit_lean_v3_sim_module, eval_sim_view_dist_rust,
    total_variation_distance, CorruptionCaseCert, ProofCertificateV3Sim, SimExpr, SimStepV3,
    SIM_V3_KIND, SIM_V3_SCHEMA_VERSION,
};
use proofoven_ir::TypedIr;
use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_prover::estimator::RefineProfile;
use proofoven_prover::{SchemeNotionClaimInfo, SimClaimInfo, TheoremProofReport};
use proofoven_syntax::{
    BinOp, Expr, Param, Pattern, ProofItem, ProtoStmt, Spanned, Stmt, TopDecl, TypeExpr, UnaryOp,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

// ============================================================================
// A. Unified V3 Certificate Enum (`V3AnyCert`) & Unified Helpers
// ============================================================================

/// Unified Spec 15 V3 certificate covering Slices 1–4.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(untagged)]
pub enum V3AnyCert {
    IndCpaDdh(ProofCertificateV3),
    EufCmaMac(ProofCertificateV3Mac),
    Simulation(ProofCertificateV3Sim),
    HybridKemDem(ProofCertificateV3Hybrid),
}

impl V3AnyCert {
    /// Return the canonical BLAKE3 digest (`core_blake3` or `sim_blake3`).
    pub fn core_blake3(&self) -> &str {
        match self {
            V3AnyCert::IndCpaDdh(c) => &c.core_blake3,
            V3AnyCert::EufCmaMac(c) => &c.core_blake3,
            V3AnyCert::Simulation(c) => &c.sim_blake3,
            V3AnyCert::HybridKemDem(c) => &c.core_blake3,
        }
    }

    /// Return the theorem (or scheme) name carried by the certificate.
    pub fn theorem_name(&self) -> &str {
        match self {
            V3AnyCert::IndCpaDdh(c) => &c.theorem_name,
            V3AnyCert::EufCmaMac(c) => &c.theorem_name,
            V3AnyCert::Simulation(c) => &c.theorem_name,
            V3AnyCert::HybridKemDem(c) => &c.scheme_name,
        }
    }

    /// Return the stable kind label for this V3 certificate variant.
    pub fn kind_label(&self) -> &'static str {
        match self {
            V3AnyCert::IndCpaDdh(_) => "ind_cpa_ddh",
            V3AnyCert::EufCmaMac(_) => "euf_cma",
            V3AnyCert::Simulation(_) => "simulation",
            V3AnyCert::HybridKemDem(_) => "hybrid_kem_dem",
        }
    }

    /// Serialize this certificate as pretty-printed JSON.
    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self)
            .map_err(|e| format!("failed to serialize V3 certificate: {e}"))
    }

    /// Strictly parse and validate a V3 certificate JSON payload by inspecting its `"kind"` field
    /// and delegating to the corresponding `proofoven-certcheck` strict JSON verifier and
    /// `#[serde(deny_unknown_fields)]` parser.
    pub fn from_json_str(raw: &str) -> Result<Self, String> {
        let val: serde_json::Value = serde_json::from_str(raw)
            .map_err(|e| format!("malformed V3 certificate JSON: {e}"))?;
        let kind = val.get("kind").and_then(|v| v.as_str());

        match kind {
            Some("euf_cma") => {
                let check = check_mac_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3Mac rejected".to_string()));
                }
                let cert: ProofCertificateV3Mac = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3Mac JSON: {e}"))?;
                Ok(V3AnyCert::EufCmaMac(cert))
            }
            Some("simulation") => {
                let check = check_sim_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3Sim rejected".to_string()));
                }
                let cert: ProofCertificateV3Sim = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3Sim JSON: {e}"))?;
                Ok(V3AnyCert::Simulation(cert))
            }
            Some("hybrid_kem_dem") => {
                let check = check_hybrid_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3Hybrid rejected".to_string()));
                }
                let cert: ProofCertificateV3Hybrid = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3Hybrid JSON: {e}"))?;
                Ok(V3AnyCert::HybridKemDem(cert))
            }
            _ => {
                let check = check_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3 rejected".to_string()));
                }
                let cert: ProofCertificateV3 = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3 JSON: {e}"))?;
                Ok(V3AnyCert::IndCpaDdh(cert))
            }
        }
    }
}

/// Unified synthesis + Rust certcheck outcome across all Spec 15 V3 slices (Slices 1–4).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct V3AnySynthesisOutcome {
    pub certificate: Option<V3AnyCert>,
    pub rust_accepted: bool,
    pub failure_reason: Option<String>,
    pub core_blake3: Option<String>,
    pub proved_statement: Option<String>,
    pub trusted_base: Vec<String>,
    pub counterexample_summary: Option<String>,
    pub slice1_outcome: Option<V3SynthesisOutcome>,
}

/// Returns `true` when `thm` targets any Spec 15 V3 semantic kernel (Slices 1–4).
pub fn theorem_targets_v3(thm: &TheoremProofReport) -> bool {
    thm.scheme_notion_claim.is_some() || thm.sim_claim.is_some()
}

/// Dispatch `.oven -> CoreV3` lowering and Rust `proofoven-certcheck` verification
/// across Slices 1–4 for `thm`.
pub fn synthesize_any_v3_for_theorem(
    ir: &TypedIr,
    thm: &TheoremProofReport,
) -> V3AnySynthesisOutcome {
    if thm.sim_claim.is_some() {
        return synthesize_v3_sim_for_theorem(ir, thm);
    }
    if let Some(claim) = &thm.scheme_notion_claim {
        if claim.is_hybrid_kem_dem {
            return synthesize_v3_hybrid_for_theorem(ir, thm);
        }
        if claim.notion_name == "EUF_CMA" {
            return synthesize_v3_mac_for_theorem(ir, thm);
        }
    } else {
        // Fallback AST dispatch when prover rejected a mutant theorem before setting claim metadata.
        let mut decls = Vec::new();
        flatten_top_decls(&ir.ast.items, &mut decls);
        if find_theorem_decl(&decls, &thm.theorem_name)
            .and_then(|(_, h, _, _)| h.claim.as_ref())
            .is_some_and(|c| matches!(c.node, Expr::Realizes { .. }))
        {
            return synthesize_v3_sim_for_theorem(ir, thm);
        }
        if let Some((sname, nname)) = find_theorem_scheme_notion(&decls, &thm.theorem_name) {
            if is_kem_dem_functor_scheme(&decls, &sname) {
                return synthesize_v3_hybrid_for_theorem(ir, thm);
            }
            if nname == "EUF_CMA" {
                return synthesize_v3_mac_for_theorem(ir, thm);
            }
        }
    }

    let s1 = synthesize_v3_for_theorem(ir, thm);
    let rust_accepted = s1.certificate.is_some()
        && s1.check_result.as_ref().is_some_and(|r| r.accepted);
    let counterexample_summary = s1.advantage_curve.as_ref().map(|curve| {
        let pts: Vec<String> = curve
            .points
            .iter()
            .map(|p| format!("q={}: adv={:.4}", p.q, p.advantage))
            .collect();
        format!("finite IND-CPA advantage curve: {}", pts.join(", "))
    });
    V3AnySynthesisOutcome {
        certificate: s1.certificate.clone().map(V3AnyCert::IndCpaDdh),
        rust_accepted,
        failure_reason: s1.failure_reason.clone(),
        core_blake3: s1.core_blake3.clone(),
        proved_statement: s1.proved_statement.clone(),
        trusted_base: s1.trusted_base.clone(),
        counterexample_summary,
        slice1_outcome: Some(s1),
    }
}

/// Certify any `V3AnyCert` live with Lean 4 (`lake env lean` + strict
/// `#print axioms` whitelist `["propext", "Quot.sound"]`).
pub fn certify_any_v3_with_lean(
    cert: &V3AnyCert,
    lean_root: Option<&Path>,
) -> LeanV3CertResult {
    match cert {
        V3AnyCert::IndCpaDdh(c) => certify_v3_with_lean(c, lean_root),
        V3AnyCert::EufCmaMac(c) => certify_v3_mac_with_lean(c, lean_root),
        V3AnyCert::Simulation(c) => certify_v3_sim_with_lean(c, lean_root),
        V3AnyCert::HybridKemDem(c) => certify_v3_hybrid_with_lean(c, lean_root),
    }
}

/// Shared live Lean 4 execution & strict `["propext", "Quot.sound"]` axiom audit helper.
pub(crate) fn run_and_audit_lean_v3(
    lean_source: String,
    lean_root: Option<&Path>,
    tmp_prefix: &str,
    expected_theorem: &str,
) -> LeanV3CertResult {
    let (exit_ok, stdout, stderr, elapsed_ms) =
        match run_lake_env_lean_source(&lean_source, lean_root, tmp_prefix) {
            Ok(res) => res,
            Err(err) => {
                return LeanV3CertResult {
                    accepted: false,
                    elapsed_ms: 0,
                    axioms: Vec::new(),
                    forbidden_axioms: Vec::new(),
                    lean_source,
                    stdout: String::new(),
                    stderr: String::new(),
                    error: Some(err),
                };
            }
        };

    let combined = if stderr.is_empty() {
        stdout.clone()
    } else if stdout.is_empty() {
        stderr.clone()
    } else {
        format!("{stdout}\n{stderr}")
    };

    let (axioms, per_theorem) = runner::parse_printed_axioms(&combined);
    let forbidden_axioms: Vec<String> = axioms
        .iter()
        .filter(|ax| !V3_ALLOWED_AXIOMS.contains(&ax.as_str()))
        .cloned()
        .collect();
    let suffix = format!(".{expected_theorem}");
    let saw_theorem = per_theorem
        .iter()
        .any(|(name, _)| name == expected_theorem || name.ends_with(&suffix));

    let mut errors = Vec::new();
    if !exit_ok {
        errors.push(format!(
            "Lean 4 kernel rejected V3 certificate (stderr: {}, stdout: {})",
            stderr.trim(),
            stdout.trim()
        ));
    }
    if !forbidden_axioms.is_empty() {
        errors.push(format!(
            "forbidden axioms detected in {expected_theorem}: [{}]",
            forbidden_axioms.join(", ")
        ));
    }
    if exit_ok && !saw_theorem {
        errors.push(format!(
            "missing `#print axioms {expected_theorem}` confirmation in Lean output"
        ));
    }

    let accepted = exit_ok && forbidden_axioms.is_empty() && saw_theorem;
    LeanV3CertResult {
        accepted,
        elapsed_ms,
        axioms,
        forbidden_axioms,
        lean_source,
        stdout,
        stderr,
        error: if errors.is_empty() {
            None
        } else {
            Some(errors.join("; "))
        },
    }
}

// ============================================================================
// Common AST Lookup Helpers
// ============================================================================

fn find_theorem_decl<'a>(
    decls: &[&'a Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<(
    &'a str,
    &'a proofoven_syntax::TheoremHeaders,
    &'a [Spanned<ProofItem>],
    &'a [Spanned<Stmt>],
)> {
    decls.iter().find_map(|d| match &d.node {
        TopDecl::Theorem {
            name,
            headers,
            proof,
            refine,
            ..
        } if name == theorem_name => Some((name.as_str(), headers, proof.as_slice(), refine.as_slice())),
        _ => None,
    })
}

fn find_theorem_scheme_notion(
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<(String, String)> {
    let (_, headers, _, _) = find_theorem_decl(decls, theorem_name)?;
    let claim = headers.claim.as_ref()?;
    let Expr::Binary {
        op: BinOp::IsNotion,
        lhs,
        rhs,
    } = &claim.node
    else {
        return None;
    };
    let Expr::Ident(sname) = &lhs.node else {
        return None;
    };
    let Expr::Ident(nname) = &rhs.node else {
        return None;
    };
    Some((sname.clone(), nname.clone()))
}

fn find_secparam_value(decls: &[&Spanned<TopDecl>], param_name: &str) -> Option<u32> {
    for d in decls {
        match &d.node {
            TopDecl::Module { params, .. } => {
                for p in params {
                    if p.name == param_name {
                        if let Some(def) = &p.default {
                            if let Expr::Int(n) = def.node {
                                if n > 0 && n <= 4096 {
                                    return Some(n as u32);
                                }
                            }
                        }
                    }
                }
            }
            TopDecl::SecParam { name, default } if name == param_name => {
                if let Some(def) = default {
                    if let Expr::Int(n) = def.node {
                        if n > 0 && n <= 4096 {
                            return Some(n as u32);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn find_refine_stmts<'a>(
    decls: &[&'a Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<&'a [Spanned<Stmt>]> {
    for d in decls {
        match &d.node {
            TopDecl::Refine { target, body } if target == theorem_name => {
                return Some(body.as_slice());
            }
            TopDecl::Theorem { name, refine, .. }
                if name == theorem_name && !refine.is_empty() =>
            {
                return Some(refine.as_slice());
            }
            _ => {}
        }
    }
    None
}

/// Compute exact base-10 decimal string for `2^exp` without external bigint crates.
fn pow2_decimal_string(exp: u32) -> String {
    let mut digits: Vec<u8> = vec![1];
    for _ in 0..exp {
        let mut carry = 0u16;
        for d in &mut digits {
            let v = (*d as u16) * 2 + carry;
            *d = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            digits.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    digits
        .into_iter()
        .rev()
        .map(|d| (b'0' + d) as char)
        .collect()
}

// ============================================================================
// B. Slice 2: `.oven -> ProofCertificateV3Mac` (`CoreV3Mac`)
// ============================================================================

fn extract_bits_width(ty: Option<&TypeExpr>, decls: &[&Spanned<TopDecl>]) -> Option<u32> {
    match ty? {
        TypeExpr::Bits(Some(expr)) => match &expr.node {
            Expr::Int(n) if *n > 0 && *n <= 4096 => Some(*n as u32),
            Expr::Ident(name) => find_secparam_value(decls, name),
            _ => None,
        },
        _ => None,
    }
}

fn lower_mac_expr_ast(
    expr: &Expr,
    key_param: &str,
    msg_param: &str,
    tag_param: Option<&str>,
    locals: &BTreeMap<String, MacExpr>,
) -> MacExpr {
    match expr {
        Expr::Ident(name) => {
            if let Some(bound) = locals.get(name) {
                return bound.clone();
            }
            if name == key_param {
                MacExpr::Key
            } else if name == msg_param {
                MacExpr::Msg
            } else if tag_param == Some(name.as_str()) {
                MacExpr::TagArg
            } else {
                MacExpr::WrongMacOp(format!("unknown_ident:{name}"))
            }
        }
        Expr::Int(n) if *n >= 0 => MacExpr::ConstTag(*n as u64),
        Expr::Bool(b) => MacExpr::ConstTag(if *b { 1 } else { 0 }),
        Expr::Bits { raw, .. } => {
            let cleaned = raw.trim_start_matches("0b").trim_start_matches("0x");
            let v = u64::from_str_radix(cleaned, 16).unwrap_or(0);
            MacExpr::ConstTag(v)
        }
        Expr::HexBytes(bytes) => MacExpr::ConstTag(bytes.first().copied().unwrap_or(0) as u64),
        Expr::Call { callee, args, .. } => {
            let is_prf_callee = match &callee.node {
                Expr::Ident(_) => true,
                Expr::Field { base, .. } => matches!(base.node, Expr::Ident(_)),
                _ => false,
            };
            if is_prf_callee && args.len() == 2 {
                let k_arg = lower_mac_expr_ast(
                    &args[0].value.node,
                    key_param,
                    msg_param,
                    tag_param,
                    locals,
                );
                let m_arg = lower_mac_expr_ast(
                    &args[1].value.node,
                    key_param,
                    msg_param,
                    tag_param,
                    locals,
                );
                MacExpr::PrfEval(Box::new(k_arg), Box::new(m_arg))
            } else {
                MacExpr::WrongMacOp(format!("call:{}", format_expr_compact(&callee.node)))
            }
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = lower_mac_expr_ast(&elems[0].node, key_param, msg_param, tag_param, locals);
            let b = lower_mac_expr_ast(&elems[1].node, key_param, msg_param, tag_param, locals);
            MacExpr::LeakPair(Box::new(a), Box::new(b))
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let l = lower_mac_expr_ast(&lhs.node, key_param, msg_param, tag_param, locals);
            let r = lower_mac_expr_ast(&rhs.node, key_param, msg_param, tag_param, locals);
            // Canonicalize `PrfEval(..) == TagArg` to `EqTag(TagArg, PrfEval(..))`.
            if matches!(r, MacExpr::TagArg) && !matches!(l, MacExpr::TagArg) {
                MacExpr::EqTag(Box::new(r), Box::new(l))
            } else {
                MacExpr::EqTag(Box::new(l), Box::new(r))
            }
        }
        other => MacExpr::WrongMacOp(format!("unsupported:{}", format_expr_compact(other))),
    }
}

fn lower_mac_method_body(
    body: &[Spanned<Stmt>],
    key_param: &str,
    msg_param: &str,
    tag_param: Option<&str>,
) -> MacExpr {
    let mut locals: BTreeMap<String, MacExpr> = BTreeMap::new();
    let mut ret_expr: Option<MacExpr> = None;

    for sp in body {
        match &sp.node {
            Stmt::Assign { pattern, value, .. } => {
                let lowered =
                    lower_mac_expr_ast(&value.node, key_param, msg_param, tag_param, &locals);
                if let Pattern::Ident(var) = pattern {
                    locals.insert(var.clone(), lowered);
                }
            }
            Stmt::Return(Some(expr)) => {
                ret_expr = Some(lower_mac_expr_ast(
                    &expr.node,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                ));
            }
            Stmt::Expr(expr) => {
                ret_expr = Some(lower_mac_expr_ast(
                    &expr.node,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                ));
            }
            _ => {}
        }
    }

    ret_expr.unwrap_or_else(|| MacExpr::WrongMacOp("missing_return".to_string()))
}

fn expr_contains_fresh_msg_guard(expr: &Expr, fresh_vars: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => matches!(inner.node, Expr::Binary { op: BinOp::In, .. }),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            expr_contains_fresh_msg_guard(&lhs.node, fresh_vars)
                || expr_contains_fresh_msg_guard(&rhs.node, fresh_vars)
        }
        Expr::Ident(v) => fresh_vars.contains(v),
        _ => false,
    }
}

fn reduction_checks_fresh_msg(decls: &[&Spanned<TopDecl>], reduction_name: &str) -> bool {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            body,
            methods,
            ..
        } if name == reduction_name => Some((body.as_slice(), methods.as_slice())),
        _ => None,
    });
    let Some((red_body, methods)) = red else {
        return false;
    };

    let stmts: &[Spanned<Stmt>] = methods
        .iter()
        .find_map(|m| match &m.node {
            TopDecl::Fn { name, body, .. } if name == "distinguish" => Some(body.as_slice()),
            _ => None,
        })
        .unwrap_or(red_body);

    let mut fresh_vars: BTreeSet<String> = BTreeSet::new();
    for sp in stmts {
        match &sp.node {
            Stmt::Assign {
                pattern: Pattern::Ident(v),
                value,
                ..
            } => {
                if expr_contains_fresh_msg_guard(&value.node, &fresh_vars) {
                    fresh_vars.insert(v.clone());
                }
            }
            Stmt::Return(Some(expr)) => {
                return expr_contains_fresh_msg_guard(&expr.node, &fresh_vars);
            }
            _ => {}
        }
    }
    false
}

fn parse_u64_param(profile: &RefineProfile, keys: &[&str]) -> Option<u64> {
    for key in keys {
        if let Some(raw) = profile.explicit_params.get(*key) {
            if let Ok(v) = raw.trim().parse::<u64>() {
                return Some(v);
            }
        }
    }
    None
}

fn eval_mac_bound_num(expr: &Expr, q_v: u64, q_t: u64) -> Option<u64> {
    match expr {
        Expr::Int(n) if *n >= 0 => Some(*n as u64),
        Expr::Ident(v) if v == "q_V" || v == "q_v" || v == "q" => Some(q_v),
        Expr::Ident(v) if v == "q_T" || v == "q_t" => Some(q_t),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let a = eval_mac_bound_num(&lhs.node, q_v, q_t)?;
            let b = eval_mac_bound_num(&rhs.node, q_v, q_t)?;
            a.checked_mul(b)
        }
        _ => None,
    }
}

fn extract_mac_guessing_fraction(
    bound_expr: Option<&Expr>,
    q_v: u64,
    q_t: u64,
    decls: &[&Spanned<TopDecl>],
) -> (String, String) {
    fn visit(
        e: &Expr,
        q_v: u64,
        q_t: u64,
        decls: &[&Spanned<TopDecl>],
    ) -> Option<(String, String)> {
        match e {
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => visit(&lhs.node, q_v, q_t, decls).or_else(|| visit(&rhs.node, q_v, q_t, decls)),
            Expr::Binary {
                op: BinOp::Div,
                lhs,
                rhs,
            } => {
                let den = match &rhs.node {
                    Expr::Binary {
                        op: BinOp::Pow,
                        lhs: base,
                        rhs: exp,
                    } if matches!(base.node, Expr::Int(2)) => {
                        let e_bits = match &exp.node {
                            Expr::Int(n) if *n >= 0 && *n <= 4096 => Some(*n as u32),
                            Expr::Ident(name) => find_secparam_value(decls, name),
                            _ => None,
                        }?;
                        pow2_decimal_string(e_bits)
                    }
                    Expr::Int(d) if *d > 0 => d.to_string(),
                    _ => return None,
                };
                let num = eval_mac_bound_num(&lhs.node, q_v, q_t)?;
                Some((num.to_string(), den))
            }
            _ => None,
        }
    }

    bound_expr
        .and_then(|e| visit(e, q_v, q_t, decls))
        .unwrap_or_else(|| ("0".to_string(), "1".to_string()))
}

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
    let mut decls = Vec::new();
    flatten_top_decls(&ir.ast.items, &mut decls);

    let claim: SchemeNotionClaimInfo = match &thm_report.scheme_notion_claim {
        Some(c) => c.clone(),
        None => match extract_mac_claim_from_ast(&decls, &thm_report.theorem_name) {
            Some(c) => c,
            None => {
                return V3AnySynthesisOutcome {
                    certificate: None,
                    rust_accepted: false,
                    failure_reason: Some(format!(
                        "theorem `{}` is not a recognized EUF-CMA MAC claim",
                        thm_report.theorem_name
                    )),
                    core_blake3: None,
                    proved_statement: None,
                    trusted_base: Vec::new(),
                    counterexample_summary: None,
                    slice1_outcome: None,
                };
            }
        },
    };

    let scheme_body = decls.iter().find_map(|d| match &d.node {
        TopDecl::Scheme { name, body, .. } if name == &claim.scheme_name => Some(body.as_slice()),
        _ => None,
    });
    let Some(scheme_body) = scheme_body else {
        return V3AnySynthesisOutcome {
            certificate: None,
            rust_accepted: false,
            failure_reason: Some(format!(
                "MAC scheme `{}` not found in module AST",
                claim.scheme_name
            )),
            core_blake3: None,
            proved_statement: None,
            trusted_base: Vec::new(),
            counterexample_summary: None,
            slice1_outcome: None,
        };
    };

    let mut tag_fn: Option<(&[Param], Option<&TypeExpr>, &[Spanned<Stmt>])> = None;
    let mut verify_fn: Option<(&[Param], &[Spanned<Stmt>])> = None;
    let mut keygen_ret: Option<&TypeExpr> = None;

    for item in scheme_body {
        if let TopDecl::Fn {
            name,
            params,
            ret,
            body,
            ..
        } = &item.node
        {
            match name.as_str() {
                "tag" => tag_fn = Some((params.as_slice(), ret.as_ref(), body.as_slice())),
                "verify" => verify_fn = Some((params.as_slice(), body.as_slice())),
                "keygen" => keygen_ret = ret.as_ref(),
                _ => {}
            }
        }
    }

    let (tag_expr, tag_bits) = match tag_fn {
        Some((params, ret, body)) => {
            let k_name = params.first().map(|p| p.name.as_str()).unwrap_or("k");
            let m_name = params.get(1).map(|p| p.name.as_str()).unwrap_or("m");
            let expr = lower_mac_method_body(body, k_name, m_name, None);
            let bits = extract_bits_width(ret, &decls)
                .or_else(|| extract_bits_width(keygen_ret, &decls))
                .or_else(|| find_secparam_value(&decls, "lambda"))
                .unwrap_or(128);
            (expr, bits)
        }
        None => (MacExpr::WrongMacOp("missing_tag_method".to_string()), 128),
    };

    let verify_expr = match verify_fn {
        Some((params, body)) => {
            let k_name = params.first().map(|p| p.name.as_str()).unwrap_or("k");
            let m_name = params.get(1).map(|p| p.name.as_str()).unwrap_or("m");
            let t_name = params.get(2).map(|p| p.name.as_str()).unwrap_or("t");
            lower_mac_method_body(body, k_name, m_name, Some(t_name))
        }
        None => MacExpr::WrongMacOp("missing_verify_method".to_string()),
    };

    let checks_fresh_msg = reduction_checks_fresh_msg(&decls, &claim.reduction_name);

    let (q_t, q_v) = match find_refine_stmts(&decls, &thm_report.theorem_name) {
        Some(stmts) => {
            let profile = RefineProfile::from_refine_stmts(stmts, &ir.ast.source);
            let qt = parse_u64_param(&profile, &["q_T", "q_t"]).unwrap_or(16);
            let qv = parse_u64_param(&profile, &["q_V", "q_v"]).unwrap_or(16);
            (qt, qv)
        }
        None => (16, 16),
    };

    let bound_ast = find_theorem_decl(&decls, &thm_report.theorem_name)
        .and_then(|(_, headers, _, _)| headers.bound.as_ref().map(|b| &b.node));
    let (claimed_guess_num, claimed_guess_den) =
        extract_mac_guessing_fraction(bound_ast, q_v, q_t, &decls);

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

// ============================================================================
// C. Slice 3: `.oven -> ProofCertificateV3Sim` (`CoreV3Sim`)
// ============================================================================

fn parse_threshold_from_threat(threat: Option<&str>, total_parties: u64) -> u64 {
    if let Some(t) = threat {
        let bytes = t.as_bytes();
        for i in 0..bytes.len() {
            if t[i..].starts_with("-of-") {
                let mut start = i;
                while start > 0 && bytes[start - 1].is_ascii_digit() {
                    start -= 1;
                }
                if start < i {
                    if let Ok(k) = t[start..i].parse::<u64>() {
                        return k;
                    }
                }
            }
        }
    }
    if total_parties >= 1 {
        1
    } else {
        0
    }
}

fn extract_z_modulus(dist: &Expr) -> Option<u64> {
    match dist {
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(name) = &callee.node {
                if (name == "Z" || name == "ZMod") && args.len() == 1 {
                    if let Expr::Int(q) = args[0].value.node {
                        if q > 1 {
                            return Some(q as u64);
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn mod_inv_u64(a: u64, m: u64) -> Option<u64> {
    if m <= 1 || a == 0 {
        return None;
    }
    let a = (a % m) as i128;
    let m_i = m as i128;
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m_i, a);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += m_i;
    }
    Some(t as u64)
}

fn collect_func_metadata(
    body: &[Spanned<ProtoStmt>],
    declared_leakage: &mut Vec<String>,
    honest_inputs: &mut BTreeMap<String, String>,
) {
    for sp in body {
        match &sp.node {
            ProtoStmt::OnHandler {
                trigger,
                args,
                body: hbody,
                ..
            } => {
                if trigger == "input" && args.len() >= 2 {
                    if let Expr::Ident(party) = &args[0].node {
                        if let Expr::Call {
                            args: ev_args, ..
                        } = &args[1].node
                        {
                            for a in ev_args {
                                if let Expr::Ident(var) = &a.value.node {
                                    honest_inputs.insert(var.clone(), party.clone());
                                }
                            }
                        } else if let Expr::Ident(var) = &args[1].node {
                            honest_inputs.insert(var.clone(), party.clone());
                        }
                    }
                }
                for st in hbody {
                    if let Stmt::Leak(leak_args) = &st.node {
                        for la in leak_args {
                            if let Some(name) = &la.name {
                                if !declared_leakage.contains(name) {
                                    declared_leakage.push(name.clone());
                                }
                            }
                        }
                    }
                }
            }
            ProtoStmt::ManualRound { body: sub, .. }
            | ProtoStmt::LoopRound { body: sub, .. }
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_func_metadata(sub, declared_leakage, honest_inputs);
            }
            _ => {}
        }
    }
}

struct ProtoViewInfo {
    modulus: Option<u64>,
    sample_vars: Vec<String>,
    party_assigns: BTreeMap<String, Vec<(String, Expr)>>,
    all_assigns: BTreeMap<String, Expr>,
    sends_to: BTreeMap<String, Vec<Expr>>,
    sends_from: BTreeMap<String, Vec<Expr>>,
}

fn collect_proto_view_info(body: &[Spanned<ProtoStmt>], info: &mut ProtoViewInfo) {
    for sp in body {
        match &sp.node {
            ProtoStmt::Stmt(Stmt::Sample { pattern, dist }) => {
                if let Some(q) = extract_z_modulus(&dist.node) {
                    info.modulus = Some(q);
                }
                if let Pattern::Ident(v) = pattern {
                    info.sample_vars.push(v.clone());
                }
            }
            ProtoStmt::PartyBlock { party, body: stmts } => {
                for st in stmts {
                    match &st.node {
                        Stmt::Sample { pattern, dist } => {
                            if let Some(q) = extract_z_modulus(&dist.node) {
                                info.modulus = Some(q);
                            }
                            if let Pattern::Ident(v) = pattern {
                                info.sample_vars.push(v.clone());
                            }
                        }
                        Stmt::Assign {
                            pattern: Pattern::Ident(v),
                            value,
                            ..
                        } => {
                            info.party_assigns
                                .entry(party.clone())
                                .or_default()
                                .push((v.clone(), value.node.clone()));
                            info.all_assigns.insert(v.clone(), value.node.clone());
                        }
                        _ => {}
                    }
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                info.sends_to
                    .entry(to.clone())
                    .or_default()
                    .push(msg.node.clone());
                info.sends_from
                    .entry(from.clone())
                    .or_default()
                    .push(msg.node.clone());
            }
            ProtoStmt::ManualRound { body: sub, .. }
            | ProtoStmt::LoopRound { body: sub, .. }
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_proto_view_info(sub, info);
            }
            _ => {}
        }
    }
}

fn lower_real_sim_expr(
    expr: &Expr,
    honest_inputs: &BTreeMap<String, String>,
    sample_vars: &BTreeSet<String>,
    declared_leakage: &[String],
    assigns: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> SimExpr {
    match expr {
        Expr::Binary {
            op: BinOp::Mod,
            lhs,
            rhs: _,
        } => lower_real_sim_expr(
            &lhs.node,
            honest_inputs,
            sample_vars,
            declared_leakage,
            assigns,
            visiting,
        ),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => SimExpr::ModAdd {
            a: Box::new(lower_real_sim_expr(
                &lhs.node,
                honest_inputs,
                sample_vars,
                declared_leakage,
                assigns,
                visiting,
            )),
            b: Box::new(lower_real_sim_expr(
                &rhs.node,
                honest_inputs,
                sample_vars,
                declared_leakage,
                assigns,
                visiting,
            )),
        },
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => SimExpr::ModMul {
            a: Box::new(lower_real_sim_expr(
                &lhs.node,
                honest_inputs,
                sample_vars,
                declared_leakage,
                assigns,
                visiting,
            )),
            b: Box::new(lower_real_sim_expr(
                &rhs.node,
                honest_inputs,
                sample_vars,
                declared_leakage,
                assigns,
                visiting,
            )),
        },
        Expr::Tuple(elems) if elems.len() == 2 => SimExpr::Pair {
            a: Box::new(lower_real_sim_expr(
                &elems[0].node,
                honest_inputs,
                sample_vars,
                declared_leakage,
                assigns,
                visiting,
            )),
            b: Box::new(lower_real_sim_expr(
                &elems[1].node,
                honest_inputs,
                sample_vars,
                declared_leakage,
                assigns,
                visiting,
            )),
        },
        Expr::Int(n) if *n >= 0 => SimExpr::ConstNat { v: *n as u64 },
        Expr::Ident(v) => {
            if let Some(party) = honest_inputs.get(v) {
                SimExpr::HonestInput {
                    party: party.clone(),
                }
            } else if sample_vars.contains(v) {
                SimExpr::SampleVar { name: v.clone() }
            } else if declared_leakage.iter().any(|l| l == v) {
                SimExpr::Leakage { name: v.clone() }
            } else if let Some(rhs) = assigns.get(v) {
                if visiting.insert(v.clone()) {
                    let res = lower_real_sim_expr(
                        rhs,
                        honest_inputs,
                        sample_vars,
                        declared_leakage,
                        assigns,
                        visiting,
                    );
                    visiting.remove(v);
                    res
                } else {
                    SimExpr::WrongSimOp {
                        tag: format!("cycle:{v}"),
                    }
                }
            } else {
                SimExpr::WrongSimOp {
                    tag: format!("unknown_real_var:{v}"),
                }
            }
        }
        other => SimExpr::WrongSimOp {
            tag: format!("unsupported_real:{}", format_expr_compact(other)),
        },
    }
}

fn lower_sim_body(
    body: &[Spanned<Stmt>],
    honest_inputs: &BTreeMap<String, String>,
) -> (Option<u64>, String, SimExpr) {
    let mut modulus: Option<u64> = None;
    let mut sim_samples: Vec<String> = Vec::new();
    let mut locals: BTreeMap<String, Expr> = BTreeMap::new();
    let mut out_expr: Option<Expr> = None;

    for sp in body {
        match &sp.node {
            Stmt::Sample { pattern, dist } => {
                if let Some(q) = extract_z_modulus(&dist.node) {
                    modulus = Some(q);
                }
                if let Pattern::Ident(v) = pattern {
                    sim_samples.push(v.clone());
                }
            }
            Stmt::Assign {
                pattern: Pattern::Ident(v),
                value,
                ..
            } => {
                locals.insert(v.clone(), value.node.clone());
            }
            Stmt::Output(expr) | Stmt::Return(Some(expr)) => {
                out_expr = Some(expr.node.clone());
            }
            Stmt::Expr(expr) => {
                if let Expr::Call { callee, args, .. } = &expr.node {
                    if matches!(&callee.node, Expr::Ident(name) if name == "output") {
                        if args.len() == 1 {
                            out_expr = Some(args[0].value.node.clone());
                        } else if args.len() == 2 {
                            out_expr = Some(Expr::Tuple(vec![
                                args[0].value.clone(),
                                args[1].value.clone(),
                            ]));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let sample_set: BTreeSet<String> = sim_samples.iter().cloned().collect();
    let sim_sample_var = sim_samples
        .first()
        .cloned()
        .unwrap_or_else(|| "sim_r".to_string());

    fn lower_sim_expr(
        expr: &Expr,
        honest_inputs: &BTreeMap<String, String>,
        sample_set: &BTreeSet<String>,
        locals: &BTreeMap<String, Expr>,
        visiting: &mut BTreeSet<String>,
    ) -> SimExpr {
        match expr {
            Expr::Binary {
                op: BinOp::Mod,
                lhs,
                ..
            } => lower_sim_expr(&lhs.node, honest_inputs, sample_set, locals, visiting),
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => SimExpr::ModAdd {
                a: Box::new(lower_sim_expr(
                    &lhs.node,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )),
                b: Box::new(lower_sim_expr(
                    &rhs.node,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )),
            },
            Expr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => SimExpr::ModMul {
                a: Box::new(lower_sim_expr(
                    &lhs.node,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )),
                b: Box::new(lower_sim_expr(
                    &rhs.node,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )),
            },
            Expr::Tuple(elems) if elems.len() == 2 => SimExpr::Pair {
                a: Box::new(lower_sim_expr(
                    &elems[0].node,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )),
                b: Box::new(lower_sim_expr(
                    &elems[1].node,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )),
            },
            Expr::Int(n) if *n >= 0 => SimExpr::ConstNat { v: *n as u64 },
            Expr::Field { base, field } => {
                // e.g. `honest.sk` or `Sender.msg` -> direct honest input violation!
                SimExpr::HonestInput {
                    party: format!("{}.{field}", format_expr_compact(&base.node)),
                }
            }
            Expr::Ident(v) => {
                if sample_set.contains(v) {
                    SimExpr::SampleVar { name: v.clone() }
                } else if let Some(party) = honest_inputs.get(v) {
                    SimExpr::HonestInput {
                        party: party.clone(),
                    }
                } else if let Some(rhs) = locals.get(v) {
                    if visiting.insert(v.clone()) {
                        let res = lower_sim_expr(rhs, honest_inputs, sample_set, locals, visiting);
                        visiting.remove(v);
                        res
                    } else {
                        SimExpr::WrongSimOp {
                            tag: format!("cycle:{v}"),
                        }
                    }
                } else {
                    // Any other identifier in a simulator is treated as a leakage reference;
                    // `sim_is_isolated` will accept it iff it is in `declared_leakage`!
                    SimExpr::Leakage { name: v.clone() }
                }
            }
            other => SimExpr::WrongSimOp {
                tag: format!("unsupported_sim:{}", format_expr_compact(other)),
            },
        }
    }

    let mut visiting = BTreeSet::new();
    let sim_view = match &out_expr {
        Some(e) => lower_sim_expr(e, honest_inputs, &sample_set, &locals, &mut visiting),
        None => SimExpr::WrongSimOp {
            tag: "missing_sim_output".to_string(),
        },
    };
    (modulus, sim_sample_var, sim_view)
}

fn select_real_view_expr_for_party(
    party: &str,
    party_idx: u64,
    proto_info: &ProtoViewInfo,
) -> Option<Expr> {
    // 1. If the party receives a message via `-> party: msg`, that's their observed view.
    if let Some(msgs) = proto_info.sends_to.get(party) {
        if let Some(first) = msgs.first() {
            return Some(first.clone());
        }
    }
    // 2. If the party computed a share specifically indexed for itself (e.g. `s1` for party 1).
    let indexed_name = format!("s{party_idx}");
    if let Some(assigns) = proto_info.party_assigns.get(party) {
        if let Some((_, rhs)) = assigns.iter().find(|(v, _)| v == &indexed_name) {
            return Some(rhs.clone());
        }
    }
    // 3. If the party sent a message (e.g. `Sender -> Receiver: ct`), use that message.
    if let Some(msgs) = proto_info.sends_from.get(party) {
        if let Some(first) = msgs.first() {
            return Some(first.clone());
        }
    }
    // 4. Fallback to first assignment in party block.
    proto_info
        .party_assigns
        .get(party)
        .and_then(|v| v.first().map(|(_, rhs)| rhs.clone()))
}

fn synthesize_sim_step(
    q: u64,
    real_view: &SimExpr,
    sim_view: &SimExpr,
    default_honest_party: &str,
) -> SimStepV3 {
    if let (SimExpr::Pair { a: ra, b: rb }, SimExpr::Pair { a: sa, b: sb }) = (real_view, sim_view)
    {
        if ra == sa {
            return SimStepV3::PairRight {
                step: Box::new(synthesize_sim_step(q, rb, sb, default_honest_party)),
            };
        }
        if rb == sb {
            return SimStepV3::PairLeft {
                step: Box::new(synthesize_sim_step(q, ra, sa, default_honest_party)),
            };
        }
    }

    if let SimExpr::ModAdd { a, b } = real_view {
        // OTP: HonestInput + SampleVar (either order)
        match (a.as_ref(), b.as_ref()) {
            (SimExpr::HonestInput { party }, SimExpr::SampleVar { .. })
            | (SimExpr::SampleVar { .. }, SimExpr::HonestInput { party }) => {
                return SimStepV3::OtpUniformMask {
                    honest_party: party.clone(),
                };
            }
            // Shamir: HonestInput + ModMul(SampleVar, ConstNat(k)) (any order)
            (SimExpr::HonestInput { party }, SimExpr::ModMul { a: ma, b: mb })
            | (SimExpr::ModMul { a: ma, b: mb }, SimExpr::HonestInput { party }) => {
                let k = match (ma.as_ref(), mb.as_ref()) {
                    (SimExpr::SampleVar { .. }, SimExpr::ConstNat { v })
                    | (SimExpr::ConstNat { v }, SimExpr::SampleVar { .. }) => Some(*v),
                    _ => None,
                };
                if let Some(party_idx) = k {
                    let inv_idx = mod_inv_u64(party_idx, q).unwrap_or(0);
                    return SimStepV3::ShamirLinearMask {
                        honest_party: party.clone(),
                        party_idx,
                        inv_idx,
                    };
                }
            }
            _ => {}
        }
    }

    SimStepV3::OtpUniformMask {
        honest_party: default_honest_party.to_string(),
    }
}

fn collect_proof_corrupt_cases(
    items: &[Spanned<ProofItem>],
    out: &mut Vec<(String, Vec<String>, Option<String>)>,
) {
    for item in items {
        if let ProofItem::Case {
            kind,
            parties,
            using,
            body,
        } = &item.node
        {
            if kind.eq_ignore_ascii_case("corrupt")
                || kind.eq_ignore_ascii_case("malicious")
                || kind.eq_ignore_ascii_case("sim")
            {
                let sim_name = using.as_ref().map(|u| {
                    let txt = format_expr_compact(&u.node);
                    txt.split('(').next().unwrap_or(&txt).trim().to_string()
                });
                let label = format!("{}({})", kind, parties.join(", "));
                out.push((label, parties.clone(), sim_name));
            }
            collect_proof_corrupt_cases(body, out);
        }
    }
}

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
    let mut decls = Vec::new();
    flatten_top_decls(&ir.ast.items, &mut decls);

    let sim_claim = match &thm_report.sim_claim {
        Some(c) => c.clone(),
        None => match extract_sim_claim_from_ast(&decls, &thm_report.theorem_name) {
            Some(c) => c,
            None => {
                return V3AnySynthesisOutcome {
                    certificate: None,
                    rust_accepted: false,
                    failure_reason: Some(format!(
                        "theorem `{}` is not a recognized simulation claim",
                        thm_report.theorem_name
                    )),
                    core_blake3: None,
                    proved_statement: None,
                    trusted_base: Vec::new(),
                    counterexample_summary: None,
                    slice1_outcome: None,
                };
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
        return V3AnySynthesisOutcome {
            certificate: None,
            rust_accepted: false,
            failure_reason: Some(format!(
                "protocol `{}` or functionality `{}` not found in module AST",
                sim_claim.protocol_name, sim_claim.functionality_name
            )),
            core_blake3: None,
            proved_statement: None,
            trusted_base: Vec::new(),
            counterexample_summary: None,
            slice1_outcome: None,
        };
    };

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

    let mut declared_leakage: Vec<String> = func_leakage.iter().map(|(n, _)| n.clone()).collect();
    let mut honest_inputs: BTreeMap<String, String> = BTreeMap::new();
    collect_func_metadata(func_body, &mut declared_leakage, &mut honest_inputs);

    let default_honest_party = honest_inputs
        .values()
        .next()
        .cloned()
        .or_else(|| parties.first().cloned())
        .unwrap_or_else(|| "Sender".to_string());

    let mut proto_info = ProtoViewInfo {
        modulus: None,
        sample_vars: Vec::new(),
        party_assigns: BTreeMap::new(),
        all_assigns: BTreeMap::new(),
        sends_to: BTreeMap::new(),
        sends_from: BTreeMap::new(),
    };
    collect_proto_view_info(proto_body, &mut proto_info);

    let real_sample_var = proto_info
        .sample_vars
        .first()
        .cloned()
        .unwrap_or_else(|| "pad".to_string());
    let real_sample_set: BTreeSet<String> = proto_info.sample_vars.iter().cloned().collect();

    // Index declared simulators by name.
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

    let mut modulus = proto_info.modulus;
    let mut cases: Vec<CorruptionCaseCert> = Vec::new();

    for (case_label, corrupted_names, sim_name_opt) in raw_cases {
        let mut corrupted_parties: Vec<u64> = corrupted_names
            .iter()
            .filter_map(|p| party_idx_map.get(p).copied())
            .collect();
        corrupted_parties.sort_unstable();
        corrupted_parties.dedup();

        let (sim_mod, sim_sample_var, sim_view) = match sim_name_opt
            .as_deref()
            .and_then(|s| sim_bodies.get(s).copied())
        {
            Some(sbody) => lower_sim_body(sbody, &honest_inputs),
            None => (
                None,
                "sim_r".to_string(),
                SimExpr::WrongSimOp {
                    tag: "missing_simulator".to_string(),
                },
            ),
        };
        if modulus.is_none() {
            modulus = sim_mod;
        }
        let q = modulus.unwrap_or(257);

        let target_party = corrupted_names.first().map(String::as_str).unwrap_or("");
        let target_idx = corrupted_parties.first().copied().unwrap_or(1);

        let mut raw_real_view =
            match select_real_view_expr_for_party(target_party, target_idx, &proto_info) {
                Some(expr) => {
                    let mut visiting = BTreeSet::new();
                    lower_real_sim_expr(
                        &expr,
                        &honest_inputs,
                        &real_sample_set,
                        &declared_leakage,
                        &proto_info.all_assigns,
                        &mut visiting,
                    )
                }
                None => SimExpr::WrongSimOp {
                    tag: format!("missing_real_view:{target_party}"),
                },
            };

        // If simulator outputs `(declared_leakage_name, sim_var)` and the protocol's
        // real view is the raw ciphertext/share expression, pair it with that declared
        // leakage component (matching the ideal functionality's `leak(...)` output).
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

        let step = synthesize_sim_step(q, &raw_real_view, &sim_view, &default_honest_party);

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

    let final_modulus = modulus.unwrap_or(257);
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

// ============================================================================
// D. Slice 4: `.oven -> ProofCertificateV3Hybrid` (`CoreV3Hybrid`)
// ============================================================================

fn type_expr_base_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named { path, .. } => path.last().map(String::as_str),
        _ => None,
    }
}

fn find_kem_dem_params(params: &[Param]) -> Option<(String, String)> {
    let mut kem: Option<String> = None;
    let mut dem: Option<String> = None;
    for p in params {
        if let Some(ty) = &p.ty {
            match type_expr_base_name(ty) {
                Some("KEM") => kem = Some(p.name.clone()),
                Some("SymEnc") | Some("Aead") | Some("AEAD") | Some("DEM") => {
                    dem = Some(p.name.clone())
                }
                _ => {}
            }
        }
    }
    match (kem, dem) {
        (Some(k), Some(d)) => Some((k, d)),
        _ => None,
    }
}

fn is_kem_dem_functor_scheme(decls: &[&Spanned<TopDecl>], scheme_name: &str) -> bool {
    decls.iter().any(|d| match &d.node {
        TopDecl::Scheme { name, params, .. } if name == scheme_name => {
            find_kem_dem_params(params).is_some()
        }
        _ => false,
    })
}

fn lower_hybrid_expr_ast(
    expr: &Expr,
    dem_var: &str,
    env: &BTreeMap<String, HybridExpr>,
) -> HybridExpr {
    match expr {
        Expr::Ident(v) => env
            .get(v)
            .cloned()
            .unwrap_or_else(|| HybridExpr::WrongHybridOp {
                tag: format!("unknown_var:{v}"),
            }),
        Expr::Int(_) | Expr::Bits { .. } | Expr::HexBytes(_) | Expr::Str(_) => {
            HybridExpr::ConstKey
        }
        Expr::Tuple(elems) if elems.len() == 2 => HybridExpr::pair(
            lower_hybrid_expr_ast(&elems[0].node, dem_var, env),
            lower_hybrid_expr_ast(&elems[1].node, dem_var, env),
        ),
        Expr::Call { callee, args, .. } => {
            if let Expr::Field { base, field } = &callee.node {
                if let Expr::Ident(obj) = &base.node {
                    if obj == dem_var && field == "encrypt" && args.len() == 2 {
                        let k = lower_hybrid_expr_ast(&args[0].value.node, dem_var, env);
                        let m = lower_hybrid_expr_ast(&args[1].value.node, dem_var, env);
                        return HybridExpr::dem_encrypt(k, m);
                    }
                }
            }
            HybridExpr::WrongHybridOp {
                tag: format!("call:{}", format_expr_compact(&callee.node)),
            }
        }
        other => HybridExpr::WrongHybridOp {
            tag: format!("unsupported:{}", format_expr_compact(other)),
        },
    }
}

fn lower_hybrid_encrypt_body(
    params: &[Param],
    body: &[Spanned<Stmt>],
    kem_var: &str,
    dem_var: &str,
) -> HybridExpr {
    let mut env: BTreeMap<String, HybridExpr> = BTreeMap::new();
    let pk_param = params.first().map(|p| p.name.as_str()).unwrap_or("pk");
    let m_param = params.get(1).map(|p| p.name.as_str()).unwrap_or("m");
    env.insert(pk_param.to_string(), HybridExpr::KemPk);
    env.insert(m_param.to_string(), HybridExpr::PlainMsg);

    let mut ret_expr: Option<HybridExpr> = None;

    for sp in body {
        match &sp.node {
            Stmt::Recv {
                pattern, source, ..
            }
            | Stmt::Assign {
                pattern,
                value: source,
                ..
            } => {
                // Check for `(c_kem, ss) <- K.encaps(pk)`
                let is_kem_encaps = matches!(
                    &source.node,
                    Expr::Call { callee, .. }
                        if matches!(
                            &callee.node,
                            Expr::Field { base, field }
                                if matches!(&base.node, Expr::Ident(obj) if obj == kem_var)
                                    && field == "encaps"
                        )
                );
                if is_kem_encaps {
                    if let Pattern::Tuple(pats) = pattern {
                        if pats.len() == 2 {
                            if let Pattern::Ident(c_kem) = &pats[0] {
                                env.insert(c_kem.clone(), HybridExpr::KemCt);
                            }
                            if let Pattern::Ident(ss) = &pats[1] {
                                env.insert(ss.clone(), HybridExpr::KemSsReal);
                            }
                            continue;
                        }
                    }
                }

                let lowered = lower_hybrid_expr_ast(&source.node, dem_var, &env);
                if let Pattern::Ident(var) = pattern {
                    env.insert(var.clone(), lowered);
                }
            }
            Stmt::Return(Some(expr)) => {
                ret_expr = Some(lower_hybrid_expr_ast(&expr.node, dem_var, &env));
            }
            Stmt::Expr(expr) => {
                ret_expr = Some(lower_hybrid_expr_ast(&expr.node, dem_var, &env));
            }
            _ => {}
        }
    }

    ret_expr.unwrap_or_else(|| HybridExpr::WrongHybridOp {
        tag: "missing_return".to_string(),
    })
}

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
    let mut decls = Vec::new();
    flatten_top_decls(&ir.ast.items, &mut decls);

    let scheme_name = thm_report
        .scheme_notion_claim
        .as_ref()
        .map(|c| c.scheme_name.clone())
        .or_else(|| find_theorem_scheme_notion(&decls, &thm_report.theorem_name).map(|(s, _)| s));

    let Some(scheme_name) = scheme_name else {
        return V3AnySynthesisOutcome {
            certificate: None,
            rust_accepted: false,
            failure_reason: Some(format!(
                "theorem `{}` does not specify a HybridPKE scheme claim",
                thm_report.theorem_name
            )),
            core_blake3: None,
            proved_statement: None,
            trusted_base: Vec::new(),
            counterexample_summary: None,
            slice1_outcome: None,
        };
    };

    let scheme_decl = decls.iter().find_map(|d| match &d.node {
        TopDecl::Scheme {
            name, params, body, ..
        } if name == &scheme_name => Some((params.as_slice(), body.as_slice())),
        _ => None,
    });
    let Some((scheme_params, scheme_body)) = scheme_decl else {
        return V3AnySynthesisOutcome {
            certificate: None,
            rust_accepted: false,
            failure_reason: Some(format!(
                "functor scheme `{scheme_name}` not found in module AST"
            )),
            core_blake3: None,
            proved_statement: None,
            trusted_base: Vec::new(),
            counterexample_summary: None,
            slice1_outcome: None,
        };
    };

    let Some((kem_var, dem_var)) = find_kem_dem_params(scheme_params) else {
        return V3AnySynthesisOutcome {
            certificate: None,
            rust_accepted: false,
            failure_reason: Some(format!(
                "scheme `{scheme_name}` does not declare `(K: KEM, D: SymEnc)` functor parameters"
            )),
            core_blake3: None,
            proved_statement: None,
            trusted_base: Vec::new(),
            counterexample_summary: None,
            slice1_outcome: None,
        };
    };

    let encrypt_fn = scheme_body.iter().find_map(|item| match &item.node {
        TopDecl::Fn {
            name, params, body, ..
        } if name == "encrypt" => Some((params.as_slice(), body.as_slice())),
        _ => None,
    });

    let real_cipher_expr = match encrypt_fn {
        Some((params, body)) => lower_hybrid_encrypt_body(params, body, &kem_var, &dem_var),
        None => HybridExpr::WrongHybridOp {
            tag: "missing_encrypt".to_string(),
        },
    };
    let h1_cipher_expr = subst_kem_ss_real_to_ideal(&real_cipher_expr);
    let ideal_cipher_expr = subst_dem_ideal_encrypt(&h1_cipher_expr);

    let thm_headers = find_theorem_decl(&decls, &thm_report.theorem_name).map(|(_, h, _, _)| h);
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
        .unwrap_or_else(|| format!("IND_CPA({kem_var})"));
    let dem_assump = assumptions
        .iter()
        .find(|a| assumption_targets_param(a, &dem_var))
        .cloned()
        .unwrap_or_else(|| format!("OT_IND({dem_var})"));

    let bound_ast = thm_headers.and_then(|h| h.bound.as_ref().map(|b| &b.node));
    let (claimed_kem_coeff, claimed_dem_coeff) =
        extract_hybrid_bound_coeffs(bound_ast, &kem_assump, &dem_assump, &kem_var, &dem_var);

    let mut cert = ProofCertificateV3Hybrid {
        schema_version: CORE_V3_HYBRID_SCHEMA_VERSION,
        kind: CORE_V3_HYBRID_KIND.to_string(),
        scheme_name: scheme_name.clone(),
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
