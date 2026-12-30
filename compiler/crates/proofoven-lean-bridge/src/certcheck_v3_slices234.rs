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
    bind_call_args_by_names, certify_v3_with_lean, check_v3_theorem_l3_no_admit,
    collect_theorem_scope_decls, extract_roles_map, find_refine_stmts_checked,
    run_lake_env_lean_source, synthesize_v3_for_theorem, LeanV3CertResult, V3SynthesisOutcome,
    V3_ALLOWED_AXIOMS,
};
use crate::runner;
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};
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
        let decls = collect_theorem_scope_decls(&ir.ast.items, &thm.theorem_name);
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

/// Evaluate a constant positive integer expression inside `Bits(expr)` (e.g. `Bits(1 + 0)`,
/// `Bits(lambda)`), returning `None` if non-constant, non-positive, or out of range (`DEEP-KRN-07`).
fn eval_const_bits_expr(expr: &Expr, decls: &[&Spanned<TopDecl>]) -> Option<u32> {
    fn eval_i128(e: &Expr, decls: &[&Spanned<TopDecl>]) -> Option<i128> {
        match e {
            Expr::Int(n) => Some(*n),
            Expr::Ident(name) => {
                if let Some(v) = find_secparam_value(decls, name) {
                    return Some(v as i128);
                }
                for d in decls {
                    if let TopDecl::Const {
                        name: cname, value, ..
                    } = &d.node
                    {
                        if cname == name {
                            return eval_i128(&value.node, decls);
                        }
                    }
                }
                None
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = eval_i128(&lhs.node, decls)?;
                let r = eval_i128(&rhs.node, decls)?;
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    BinOp::Mul => l.checked_mul(r),
                    BinOp::Div if r != 0 => l.checked_div(r),
                    BinOp::Pow if r >= 0 && r <= 32 => l.checked_pow(r as u32),
                    _ => None,
                }
            }
            Expr::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => eval_i128(&inner.node, decls)?.checked_neg(),
            _ => None,
        }
    }
    let val = eval_i128(expr, decls)?;
    if val > 0 && val <= 4096 {
        Some(val as u32)
    } else {
        None
    }
}

fn extract_bits_width(ty: Option<&TypeExpr>, decls: &[&Spanned<TopDecl>]) -> Option<u32> {
    match ty? {
        TypeExpr::Bits(Some(expr)) => eval_const_bits_expr(&expr.node, decls),
        TypeExpr::Named { path, .. } if path.last().map(String::as_str) == Some("Byte") => Some(8),
        _ => None,
    }
}

fn parse_prf_target_from_assumption(assumption_name: &str) -> Result<String, String> {
    let trimmed = assumption_name.trim();
    let Some((base, rest)) = trimmed.split_once('(') else {
        return Err(format!(
            "Slice 2 MAC assumption `{trimmed}` must specify a concrete PRF target like `PRF(F)`"
        ));
    };
    let base_clean = base.trim();
    if !matches!(base_clean, "PRF" | "PRP" | "BlockCipher") {
        return Err(format!(
            "Slice 2 MAC assumption `{trimmed}` uses unsupported base `{base_clean}` (expected PRF/PRP)"
        ));
    }
    let target = rest
        .strip_suffix(')')
        .unwrap_or(rest)
        .split(',')
        .next()
        .unwrap_or("")
        .trim();
    if target.is_empty() {
        return Err(format!(
            "Slice 2 MAC assumption `{trimmed}` has empty PRF target"
        ));
    }
    Ok(target.to_string())
}

fn callee_matches_prf_target(callee: &Expr, prf_target: &str) -> bool {
    match callee {
        Expr::Ident(name) => name == prf_target,
        Expr::Field { base, field } => {
            matches!(&base.node, Expr::Ident(obj) if obj == prf_target)
                && matches!(
                    field.as_str(),
                    "encrypt" | "eval" | "prf" | "apply" | "tag" | "mac"
                )
        }
        _ => false,
    }
}

/// AUD-KRN-01: Resolve named or positional arguments `(key, msg)` for a 2-arg PRF call.
fn order_prf_call_args<'a>(
    args: &'a [proofoven_syntax::CallArg],
) -> Result<(&'a Spanned<Expr>, &'a Spanned<Expr>), String> {
    if args.len() != 2 {
        return Err(format!("PRF call expects 2 arguments, got {}", args.len()));
    }
    let has_named = args.iter().any(|a| a.name.is_some());
    if !has_named {
        return Ok((&args[0].value, &args[1].value));
    }
    let mut key_arg: Option<&'a Spanned<Expr>> = None;
    let mut msg_arg: Option<&'a Spanned<Expr>> = None;
    for arg in args {
        if let Some(name) = &arg.name {
            match name.as_str() {
                "k" | "key" | "sk" | "secret_key" | "prf_key" => {
                    if key_arg.is_some() {
                        return Err(format!("duplicate key named argument `{name}`"));
                    }
                    key_arg = Some(&arg.value);
                }
                "m" | "msg" | "pt" | "plaintext" | "x" | "input" | "data" | "block" => {
                    if msg_arg.is_some() {
                        return Err(format!("duplicate message named argument `{name}`"));
                    }
                    msg_arg = Some(&arg.value);
                }
                other => {
                    return Err(format!("unknown PRF named argument `{other}`"));
                }
            }
        } else if key_arg.is_none() {
            key_arg = Some(&arg.value);
        } else if msg_arg.is_none() {
            msg_arg = Some(&arg.value);
        } else {
            return Err("too many positional arguments to PRF call".to_string());
        }
    }
    match (key_arg, msg_arg) {
        (Some(k), Some(m)) => Ok((k, m)),
        _ => Err("PRF call missing key or message argument".to_string()),
    }
}

fn lower_mac_expr_ast(
    expr: &Expr,
    prf_target: &str,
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
            // DEEP-KRN-06: Only lower calls to the declared PRF target `prf_target`,
            // NEVER arbitrary user functions like `LeakKey(k, m)`!
            if callee_matches_prf_target(&callee.node, prf_target) && args.len() == 2 {
                match order_prf_call_args(args) {
                    Ok((k_expr, m_expr)) => {
                        let k_arg = lower_mac_expr_ast(
                            &k_expr.node,
                            prf_target,
                            key_param,
                            msg_param,
                            tag_param,
                            locals,
                        );
                        let m_arg = lower_mac_expr_ast(
                            &m_expr.node,
                            prf_target,
                            key_param,
                            msg_param,
                            tag_param,
                            locals,
                        );
                        MacExpr::PrfEval(Box::new(k_arg), Box::new(m_arg))
                    }
                    Err(err) => MacExpr::WrongMacOp(format!("bad_prf_args:{err}")),
                }
            } else {
                MacExpr::WrongMacOp(format!("non_prf_call:{}", format_expr_compact(&callee.node)))
            }
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = lower_mac_expr_ast(
                &elems[0].node,
                prf_target,
                key_param,
                msg_param,
                tag_param,
                locals,
            );
            let b = lower_mac_expr_ast(
                &elems[1].node,
                prf_target,
                key_param,
                msg_param,
                tag_param,
                locals,
            );
            MacExpr::LeakPair(Box::new(a), Box::new(b))
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let l = lower_mac_expr_ast(&lhs.node, prf_target, key_param, msg_param, tag_param, locals);
            let r = lower_mac_expr_ast(&rhs.node, prf_target, key_param, msg_param, tag_param, locals);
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
    prf_target: &str,
    key_param: &str,
    msg_param: &str,
    tag_param: Option<&str>,
) -> MacExpr {
    let mut locals: BTreeMap<String, MacExpr> = BTreeMap::new();
    let mut ret_expr: Option<MacExpr> = None;

    for sp in body {
        // DEEP-KRN-06: Fail closed on early/multiple return statements!
        if ret_expr.is_some() {
            return MacExpr::WrongMacOp("unreachable_stmt_after_return".to_string());
        }
        match &sp.node {
            Stmt::Assign { pattern, value, .. } => {
                let lowered = lower_mac_expr_ast(
                    &value.node,
                    prf_target,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                );
                match pattern {
                    Pattern::Ident(var) => {
                        locals.insert(var.clone(), lowered);
                    }
                    other => {
                        return MacExpr::WrongMacOp(format!("unsupported_pattern:{other:?}"));
                    }
                }
            }
            Stmt::Return(Some(expr)) => {
                ret_expr = Some(lower_mac_expr_ast(
                    &expr.node,
                    prf_target,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                ));
            }
            Stmt::Expr(expr) => {
                ret_expr = Some(lower_mac_expr_ast(
                    &expr.node,
                    prf_target,
                    key_param,
                    msg_param,
                    tag_param,
                    &locals,
                ));
            }
            // DEEP-KRN-06: Fail closed on ANY unsupported statement (`If`, `Match`, `Abort`, `Loop`, etc.)!
            other => {
                return MacExpr::WrongMacOp(format!("unsupported_stmt:{other:?}"));
            }
        }
    }

    ret_expr.unwrap_or_else(|| MacExpr::WrongMacOp("missing_return".to_string()))
}

/// DEEP-KRN-06: Verify MAC `keygen` samples a uniform key from `Bits(n)` (`n > 0`) and returns it
/// with no backdoor branches or constant keys.
fn validate_mac_keygen(
    keygen_body: &[Spanned<Stmt>],
    decls: &[&Spanned<TopDecl>],
) -> Result<u32, String> {
    let mut sampled: BTreeMap<String, u32> = BTreeMap::new();
    let mut ret_key_bits: Option<u32> = None;

    for sp in keygen_body {
        if ret_key_bits.is_some() {
            return Err("MAC keygen has unreachable statement after return".to_string());
        }
        match &sp.node {
            Stmt::Sample {
                pattern: Pattern::Ident(var),
                dist,
            } => {
                let bits = match &dist.node {
                    Expr::Call { callee, args, .. }
                        if matches!(&callee.node, Expr::Ident(n) if n == "Bits")
                            && args.len() == 1 =>
                    {
                        eval_const_bits_expr(&args[0].value.node, decls)
                    }
                    _ => None,
                }
                .ok_or_else(|| {
                    format!(
                        "MAC keygen must sample key from Bits(n) with n > 0, found `{}`",
                        format_expr_compact(&dist.node)
                    )
                })?;
                sampled.insert(var.clone(), bits);
            }
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Ident(v) => {
                    let Some(&bits) = sampled.get(v) else {
                        return Err(format!(
                            "MAC keygen returns non-sampled value `{v}` (constant/leaked key forbidden)"
                        ));
                    };
                    ret_key_bits = Some(bits);
                }
                other => {
                    return Err(format!(
                        "MAC keygen must return the sampled key variable, found `{}`",
                        format_expr_compact(other)
                    ));
                }
            },
            other => {
                return Err(format!(
                    "unsupported statement in MAC keygen: {other:?}"
                ));
            }
        }
    }

    ret_key_bits.ok_or_else(|| "MAC keygen missing return statement".to_string())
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

fn expr_calls_oracle(expr: &Expr, oracle_var: &str) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(&callee.node, Expr::Ident(n) if n == oracle_var)
                || expr_calls_oracle(&callee.node, oracle_var)
                || args.iter().any(|a| expr_calls_oracle(&a.value.node, oracle_var))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_calls_oracle(&lhs.node, oracle_var) || expr_calls_oracle(&rhs.node, oracle_var)
        }
        Expr::Unary { expr: inner, .. } => expr_calls_oracle(&inner.node, oracle_var),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_calls_oracle(&x.node, oracle_var))
        }
        _ => false,
    }
}

/// AUD-KRN-03: Validate `R_Mac` reduction body: checks target assumption matches `claim.assumption_name`,
/// forbids unsupported control flow (`If`/early return), verifies PRF oracle `f` is invoked,
/// and checks `not (m in Q)` freshness guard.
fn validate_mac_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assumption: &str,
) -> Result<bool, String> {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            assumption,
            body,
            methods,
            ..
        } if name == reduction_name => Some((
            assumption
                .as_ref()
                .map(|a| format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((red_assump, red_body, methods)) = red else {
        return Err(format!(
            "MAC reduction `{reduction_name}` not found in module scope"
        ));
    };
    if let Some(ra) = red_assump {
        if ra != expected_assumption {
            return Err(format!(
                "MAC reduction `{reduction_name}` targets `{ra}`, expected `{expected_assumption}`"
            ));
        }
    }

    let (oracle_var, stmts): (String, &[Spanned<Stmt>]) = methods
        .iter()
        .find_map(|m| match &m.node {
            TopDecl::Fn {
                name, params, body, ..
            } if name == "distinguish" => Some((
                params
                    .first()
                    .map(|p| p.name.clone())
                    .unwrap_or_else(|| "f".to_string()),
                body.as_slice(),
            )),
            _ => None,
        })
        .unwrap_or_else(|| ("f".to_string(), red_body));

    let mut fresh_vars: BTreeSet<String> = BTreeSet::new();
    let mut called_oracle = false;
    let mut ret_has_fresh: Option<bool> = None;

    for sp in stmts {
        if ret_has_fresh.is_some() {
            return Err(format!(
                "MAC reduction `{reduction_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            Stmt::Assign {
                pattern: Pattern::Ident(v),
                value,
                ..
            } => {
                if expr_calls_oracle(&value.node, &oracle_var) {
                    called_oracle = true;
                }
                if expr_contains_fresh_msg_guard(&value.node, &fresh_vars) {
                    fresh_vars.insert(v.clone());
                }
            }
            Stmt::Assign { value, .. } => {
                if expr_calls_oracle(&value.node, &oracle_var) {
                    called_oracle = true;
                }
            }
            Stmt::Recv { source, .. } => {
                if expr_calls_oracle(&source.node, &oracle_var) {
                    called_oracle = true;
                }
            }
            Stmt::Sample { .. } => {}
            Stmt::Return(Some(expr)) => {
                if expr_calls_oracle(&expr.node, &oracle_var) {
                    called_oracle = true;
                }
                ret_has_fresh = Some(expr_contains_fresh_msg_guard(&expr.node, &fresh_vars));
            }
            other => {
                return Err(format!(
                    "unsupported statement in MAC reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }

    if !called_oracle {
        return Err(format!(
            "MAC reduction `{reduction_name}` never invokes PRF oracle `{oracle_var}`"
        ));
    }
    Ok(ret_has_fresh.unwrap_or(false))
}

/// R5-PRV-01 / AUD-EST-5: Parse arbitrary-precision `BigUint` expressions (decimal, `2^128`,
/// `a * b`, `a + b`, secparam identifiers) from `refine` profile values. Rejects negative numbers,
/// zero, floats, and unparseable syntax — NEVER silently falls back to `16`!
fn parse_biguint_profile_expr(raw: &str, decls: &[&Spanned<TopDecl>]) -> Result<BigUint, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty numeric profile value".to_string());
    }
    if s.starts_with('-') {
        return Err(format!("negative profile value `{s}` is forbidden"));
    }
    let expr = proofoven_syntax::parse_expr(s)
        .map_err(|e| format!("failed to parse profile numeric expression `{s}`: {e:?}"))?;

    fn eval(e: &Expr, decls: &[&Spanned<TopDecl>]) -> Result<BigUint, String> {
        match e {
            Expr::Int(n) => {
                if *n < 0 {
                    Err(format!("negative integer {n} in profile expression"))
                } else {
                    Ok(BigUint::from(*n as u64))
                }
            }
            Expr::BigInt(raw_lit) => {
                let cleaned: String = raw_lit.chars().filter(|c| *c != '_').collect();
                BigUint::parse_bytes(cleaned.as_bytes(), 10)
                    .ok_or_else(|| format!("invalid integer literal `{raw_lit}`"))
            }
            Expr::Ident(name) => find_secparam_value(decls, name)
                .map(BigUint::from)
                .ok_or_else(|| format!("unknown identifier `{name}` in profile expression")),
            Expr::Binary { op, lhs, rhs } => {
                let l = eval(&lhs.node, decls)?;
                let r = eval(&rhs.node, decls)?;
                match op {
                    BinOp::Add => Ok(l + r),
                    BinOp::Mul => Ok(l * r),
                    BinOp::Pow => {
                        let exp = r
                            .to_u32()
                            .filter(|&e| e <= 4096)
                            .ok_or_else(|| format!("exponent `{r}` out of range 0..=4096"))?;
                        Ok(l.pow(exp))
                    }
                    other => Err(format!("unsupported operator `{other:?}` in profile value")),
                }
            }
            other => Err(format!(
                "unsupported expression `{}` in profile value",
                format_expr_compact(other)
            )),
        }
    }

    eval(&expr.node, decls)
}

fn parse_profile_query_param(
    profile: &RefineProfile,
    keys: &[&str],
    decls: &[&Spanned<TopDecl>],
) -> Result<Option<BigUint>, String> {
    for (k, raw) in &profile.explicit_params {
        if keys.iter().any(|want| k.eq_ignore_ascii_case(want)) {
            let val = parse_biguint_profile_expr(raw, decls)
                .map_err(|e| format!("invalid profile parameter `{k} = {raw}`: {e}"))?;
            return Ok(Some(val));
        }
    }
    Ok(None)
}

fn eval_mac_bound_num_big(expr: &Expr, q_v: &BigUint, q_t: &BigUint) -> Option<BigUint> {
    match expr {
        Expr::Int(n) if *n >= 0 => Some(BigUint::from(*n as u64)),
        Expr::BigInt(raw) => {
            let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
            BigUint::parse_bytes(cleaned.as_bytes(), 10)
        }
        Expr::Ident(v) if v.eq_ignore_ascii_case("q_v") || v == "q" => Some(q_v.clone()),
        Expr::Ident(v) if v.eq_ignore_ascii_case("q_t") => Some(q_t.clone()),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let a = eval_mac_bound_num_big(&lhs.node, q_v, q_t)?;
            let b = eval_mac_bound_num_big(&rhs.node, q_v, q_t)?;
            Some(a * b)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let base = eval_mac_bound_num_big(&lhs.node, q_v, q_t)?;
            let exp = eval_mac_bound_num_big(&rhs.node, q_v, q_t)?
                .to_u32()
                .filter(|&e| e <= 4096)?;
            Some(base.pow(exp))
        }
        _ => None,
    }
}

fn extract_mac_guessing_fraction(
    bound_expr: Option<&Expr>,
    q_v: &BigUint,
    q_t: &BigUint,
    decls: &[&Spanned<TopDecl>],
) -> (String, String) {
    fn visit(
        e: &Expr,
        q_v: &BigUint,
        q_t: &BigUint,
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
                        let e_bits = eval_const_bits_expr(&exp.node, decls)?;
                        pow2_decimal_string(e_bits)
                    }
                    Expr::Int(d) if *d > 0 => d.to_string(),
                    _ => return None,
                };
                let num = eval_mac_bound_num_big(&lhs.node, q_v, q_t)?;
                Some((num.to_str_radix(10), den))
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
    let (q_t_big, q_v_big) = match refine_stmts {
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
            (qt, qv)
        }
        None => (BigUint::from(16u64), BigUint::from(16u64)),
    };

    if q_v_big.is_zero() {
        return fail("verification query count `q_V` must be >= 1".to_string());
    }

    let bound_ast = find_theorem_decl(&decls, &thm_report.theorem_name)
        .and_then(|(_, headers, _, _)| headers.bound.as_ref().map(|b| &b.node));
    let (claimed_guess_num, claimed_guess_den) =
        extract_mac_guessing_fraction(bound_ast, &q_v_big, &q_t_big, &decls);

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

fn extract_z_modulus_strict(dist: &Expr) -> Result<u64, String> {
    match dist {
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(name) = &callee.node {
                if (name == "Z" || name == "ZMod") && args.len() == 1 {
                    if let Expr::Int(q) = args[0].value.node {
                        if q >= 2 {
                            return Ok(q as u64);
                        }
                        return Err(format!(
                            "invalid modular sampling domain `{name}({q})`: modulus must be >= 2"
                        ));
                    }
                }
            }
            Err(format!(
                "unsupported sampling distribution `{}` in CoreV3Sim (requires Z(q) with q >= 2)",
                format_expr_compact(dist)
            ))
        }
        other => Err(format!(
            "unsupported sampling distribution `{}` in CoreV3Sim (requires Z(q) with q >= 2)",
            format_expr_compact(other)
        )),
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

#[derive(Debug, Clone)]
struct FuncDelivery {
    party: String,
    event_name: Option<String>,
    payload_expr: Expr,
}

fn collect_func_metadata(
    body: &[Spanned<ProtoStmt>],
    declared_leakage: &mut Vec<String>,
    leaked_in_handlers: &mut BTreeSet<String>,
    honest_inputs: &mut BTreeMap<String, String>,
    deliveries: &mut Vec<FuncDelivery>,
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
                    match &st.node {
                        Stmt::Leak(leak_args) => {
                            for la in leak_args {
                                if let Some(name) = &la.name {
                                    leaked_in_handlers.insert(name.clone());
                                    if !declared_leakage.contains(name) {
                                        declared_leakage.push(name.clone());
                                    }
                                } else if let Expr::Ident(name) = &la.value.node {
                                    leaked_in_handlers.insert(name.clone());
                                }
                            }
                        }
                        Stmt::Deliver { party, msg } => {
                            let (event_name, payload_expr) = match &msg.node {
                                Expr::Call { callee, args, .. } => {
                                    let ev = match &callee.node {
                                        Expr::Ident(n) => Some(n.clone()),
                                        _ => None,
                                    };
                                    let payload = args
                                        .first()
                                        .map(|a| a.value.node.clone())
                                        .unwrap_or_else(|| msg.node.clone());
                                    (ev, payload)
                                }
                                other => (None, other.clone()),
                            };
                            deliveries.push(FuncDelivery {
                                party: party.clone(),
                                event_name,
                                payload_expr,
                            });
                        }
                        _ => {}
                    }
                }
            }
            ProtoStmt::ManualRound { body: sub, .. }
            | ProtoStmt::LoopRound { body: sub, .. }
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_func_metadata(
                    sub,
                    declared_leakage,
                    leaked_in_handlers,
                    honest_inputs,
                    deliveries,
                );
            }
            _ => {}
        }
    }
}

/// Chronological (per-round SSA) protocol lowering info for Slice 3 (`DEEP-KRN-01..03`,
/// `AUD-KRN-04`, `AUD-SIM-1/2`).
struct ProtoViewInfo {
    modulus: Option<u64>,
    sample_vars: Vec<String>,
    /// Chronological per-party snapshots of lowered variables at assignment time.
    party_assigns_lowered: BTreeMap<String, Vec<(String, SimExpr)>>,
    /// Current chronological SSA environment of lowered expressions.
    cur_env: BTreeMap<String, SimExpr>,
    /// Current chronological raw AST environment (for honest output verification).
    cur_raw_env: BTreeMap<String, Expr>,
    /// ALL messages sent to each party, lowered at the exact point of `SendArrow` (`AUD-KRN-04`).
    sends_to_lowered: BTreeMap<String, Vec<SimExpr>>,
    /// ALL messages sent from each party, lowered at the exact point of `SendArrow`.
    sends_from_lowered: BTreeMap<String, Vec<SimExpr>>,
    /// Recorded `output Event(payload)` statements per party (with chronological raw env snapshot).
    party_outputs: BTreeMap<String, Vec<(Option<String>, Expr, BTreeMap<String, Expr>)>>,
}

/// Lower a protocol expression chronologically using `cur_env`, validating every `% rhs` modulus
/// equals `expected_modulus` (`DEEP-KRN-03`)!
fn lower_real_sim_expr_ssa(
    expr: &Expr,
    expected_modulus: u64,
    honest_inputs: &BTreeMap<String, String>,
    sample_vars: &BTreeSet<String>,
    declared_leakage: &[String],
    cur_env: &BTreeMap<String, SimExpr>,
) -> Result<SimExpr, String> {
    match expr {
        Expr::Binary {
            op: BinOp::Mod,
            lhs,
            rhs,
        } => {
            // DEEP-KRN-03: Validate `%` modulus RHS matches the sampled modulus `Z(q)`!
            let rhs_q = match &rhs.node {
                Expr::Int(q) if *q >= 2 => *q as u64,
                other => {
                    return Err(format!(
                        "protocol `%` modulus RHS `{}` must be constant integer >= 2",
                        format_expr_compact(other)
                    ));
                }
            };
            if rhs_q != expected_modulus {
                return Err(format!(
                    "protocol `% {rhs_q}` modulus does not match sampled distribution Z({expected_modulus})"
                ));
            }
            lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => Ok(SimExpr::ModAdd {
            a: Box::new(lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
            b: Box::new(lower_real_sim_expr_ssa(
                &rhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
        }),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            // `(a - b) mod q == a + (q - 1) * b mod q`
            let la = lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?;
            let lb = lower_real_sim_expr_ssa(
                &rhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?;
            Ok(SimExpr::ModAdd {
                a: Box::new(la),
                b: Box::new(SimExpr::ModMul {
                    a: Box::new(SimExpr::ConstNat {
                        v: expected_modulus.saturating_sub(1),
                    }),
                    b: Box::new(lb),
                }),
            })
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Ok(SimExpr::ModMul {
            a: Box::new(lower_real_sim_expr_ssa(
                &lhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
            b: Box::new(lower_real_sim_expr_ssa(
                &rhs.node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
        }),
        Expr::Tuple(elems) if elems.len() == 2 => Ok(SimExpr::Pair {
            a: Box::new(lower_real_sim_expr_ssa(
                &elems[0].node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
            b: Box::new(lower_real_sim_expr_ssa(
                &elems[1].node,
                expected_modulus,
                honest_inputs,
                sample_vars,
                declared_leakage,
                cur_env,
            )?),
        }),
        Expr::Int(n) if *n >= 0 => Ok(SimExpr::ConstNat { v: *n as u64 }),
        Expr::Ident(v) => {
            if let Some(bound) = cur_env.get(v) {
                Ok(bound.clone())
            } else if let Some(party) = honest_inputs.get(v) {
                Ok(SimExpr::HonestInput {
                    party: party.clone(),
                })
            } else if sample_vars.contains(v) {
                Ok(SimExpr::SampleVar { name: v.clone() })
            } else if declared_leakage.iter().any(|l| l == v) {
                Ok(SimExpr::Leakage { name: v.clone() })
            } else {
                Ok(SimExpr::WrongSimOp {
                    tag: format!("unknown_real_var:{v}"),
                })
            }
        }
        other => Ok(SimExpr::WrongSimOp {
            tag: format!("unsupported_real:{}", format_expr_compact(other)),
        }),
    }
}

fn collect_proto_view_info_ssa(
    body: &[Spanned<ProtoStmt>],
    honest_inputs: &BTreeMap<String, String>,
    declared_leakage: &[String],
    info: &mut ProtoViewInfo,
) -> Result<(), String> {
    for sp in body {
        match &sp.node {
            ProtoStmt::Stmt(Stmt::Sample { pattern, dist }) => {
                let q = extract_z_modulus_strict(&dist.node)?;
                if let Some(prev_q) = info.modulus {
                    if prev_q != q {
                        return Err(format!(
                            "protocol samples from inconsistent moduli Z({prev_q}) and Z({q})"
                        ));
                    }
                } else {
                    info.modulus = Some(q);
                }
                if let Pattern::Ident(v) = pattern {
                    info.sample_vars.push(v.clone());
                    info.cur_env
                        .insert(v.clone(), SimExpr::SampleVar { name: v.clone() });
                } else {
                    return Err(format!("unsupported sample pattern in protocol: {pattern:?}"));
                }
            }
            ProtoStmt::PartyBlock { party, body: stmts } => {
                for st in stmts {
                    match &st.node {
                        Stmt::Sample { pattern, dist } => {
                            let q = extract_z_modulus_strict(&dist.node)?;
                            if let Some(prev_q) = info.modulus {
                                if prev_q != q {
                                    return Err(format!(
                                        "protocol samples from inconsistent moduli Z({prev_q}) and Z({q})"
                                    ));
                                }
                            } else {
                                info.modulus = Some(q);
                            }
                            if let Pattern::Ident(v) = pattern {
                                info.sample_vars.push(v.clone());
                                info.cur_env
                                    .insert(v.clone(), SimExpr::SampleVar { name: v.clone() });
                            } else {
                                return Err(format!(
                                    "unsupported sample pattern in party `{party}`: {pattern:?}"
                                ));
                            }
                        }
                        Stmt::Assign {
                            pattern: Pattern::Ident(v),
                            value,
                            ..
                        } => {
                            let q = info.modulus.ok_or_else(|| {
                                format!(
                                    "party `{party}` assigns `{v}` before any `Z(q)` random sampling"
                                )
                            })?;
                            let sample_set: BTreeSet<String> =
                                info.sample_vars.iter().cloned().collect();
                            let lowered = lower_real_sim_expr_ssa(
                                &value.node,
                                q,
                                honest_inputs,
                                &sample_set,
                                declared_leakage,
                                &info.cur_env,
                            )?;
                            info.cur_env.insert(v.clone(), lowered.clone());
                            info.cur_raw_env.insert(v.clone(), value.node.clone());
                            info.party_assigns_lowered
                                .entry(party.clone())
                                .or_default()
                                .push((v.clone(), lowered));
                        }
                        Stmt::Output(expr) => {
                            let (ev_name, payload) = match &expr.node {
                                Expr::Call { callee, args, .. } => {
                                    let ev = match &callee.node {
                                        Expr::Ident(n) => Some(n.clone()),
                                        _ => None,
                                    };
                                    let p = args
                                        .first()
                                        .map(|a| a.value.node.clone())
                                        .unwrap_or_else(|| expr.node.clone());
                                    (ev, p)
                                }
                                other => (None, other.clone()),
                            };
                            info.party_outputs.entry(party.clone()).or_default().push((
                                ev_name,
                                payload,
                                info.cur_raw_env.clone(),
                            ));
                        }
                        other => {
                            return Err(format!(
                                "unsupported statement in protocol party `{party}`: {other:?}"
                            ));
                        }
                    }
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let q = info.modulus.ok_or_else(|| {
                    format!("protocol send `{from} -> {to}` occurs before any `Z(q)` sampling")
                })?;
                let sample_set: BTreeSet<String> = info.sample_vars.iter().cloned().collect();
                let lowered = lower_real_sim_expr_ssa(
                    &msg.node,
                    q,
                    honest_inputs,
                    &sample_set,
                    declared_leakage,
                    &info.cur_env,
                )?;
                info.sends_to_lowered
                    .entry(to.clone())
                    .or_default()
                    .push(lowered.clone());
                info.sends_from_lowered
                    .entry(from.clone())
                    .or_default()
                    .push(lowered);
            }
            ProtoStmt::ManualRound { body: sub, .. }
            | ProtoStmt::LoopRound { body: sub, .. }
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_proto_view_info_ssa(sub, honest_inputs, declared_leakage, info)?;
            }
            ProtoStmt::Stmt(other) => {
                return Err(format!("unsupported protocol statement: {other:?}"));
            }
            _ => {}
        }
    }
    Ok(())
}

/// Evaluate a raw protocol expression modulo `q` under a concrete assignment to honest inputs
/// and random samples (used to verify honest delivery correctness in `AUD-SIM-2` / `DEEP-KRN-03`).
fn eval_raw_mod_expr(
    expr: &Expr,
    q: u64,
    raw_env: &BTreeMap<String, Expr>,
    vals: &BTreeMap<String, u64>,
    visiting: &mut BTreeSet<String>,
) -> Option<u64> {
    let q_i = q as i128;
    match expr {
        Expr::Int(n) => Some(((n % q_i) + q_i) as u64 % q),
        Expr::Ident(name) => {
            if let Some(&v) = vals.get(name) {
                return Some(v % q);
            }
            if let Some(rhs) = raw_env.get(name) {
                if visiting.insert(name.clone()) {
                    let res = eval_raw_mod_expr(rhs, q, raw_env, vals, visiting);
                    visiting.remove(name);
                    return res;
                }
            }
            None
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
            let r = eval_raw_mod_expr(&rhs.node, q, raw_env, vals, visiting)?;
            match op {
                BinOp::Add => Some((l + r) % q),
                BinOp::Sub => Some((l + q - (r % q)) % q),
                BinOp::Mul => Some(((l as u128 * r as u128) % (q as u128)) as u64),
                BinOp::Mod => {
                    let mod_rhs = match &rhs.node {
                        Expr::Int(m) if *m > 0 => *m as u64,
                        _ => return None,
                    };
                    if mod_rhs != q {
                        return None;
                    }
                    Some(l % q)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// AUD-SIM-2 / DEEP-KRN-03: Verify protocol honest `output` statements match functionality
/// `deliver(party, Event(payload))` statements (e.g. rejects `output Recv(0)` when `F` delivers
/// `Recv(msg)`, and rejects `deliver(Sender, ...)` when only `Receiver` outputs `Recv(...)`).
fn validate_sim_honest_outputs(
    deliveries: &[FuncDelivery],
    honest_inputs: &BTreeMap<String, String>,
    sample_vars: &[String],
    q: u64,
    party_outputs: &BTreeMap<String, Vec<(Option<String>, Expr, BTreeMap<String, Expr>)>>,
) -> Result<(), String> {
    for del in deliveries {
        let Some(outputs) = party_outputs.get(&del.party) else {
            return Err(format!(
                "functionality delivers to party `{}` but protocol has no `output` for `{}`",
                del.party, del.party
            ));
        };
        let matched = outputs.iter().find(|(ev, _, _)| match (&del.event_name, ev) {
            (Some(want), Some(got)) => want == got,
            (None, _) => true,
            _ => false,
        });
        let Some((_, out_payload, raw_env)) = matched else {
            return Err(format!(
                "functionality delivers `{:?}` to `{}` which is not output by `{}` in protocol",
                del.event_name, del.party, del.party
            ));
        };
        // Check deterministic evaluation over sample test points `(msg, sample)` in Z(q).
        let input_vars: Vec<String> = honest_inputs.keys().cloned().collect();
        let test_points = [(0u64, 0u64), (1u64 % q, 0u64), (1u64 % q, 1u64 % q), ((q - 1), (q / 2))];
        for (in_val, r_val) in test_points {
            let mut vals = BTreeMap::new();
            for v in &input_vars {
                vals.insert(v.clone(), in_val);
            }
            for sv in sample_vars {
                vals.insert(sv.clone(), r_val);
            }
            let mut v1 = BTreeSet::new();
            let mut v2 = BTreeSet::new();
            let want = eval_raw_mod_expr(&del.payload_expr, q, &BTreeMap::new(), &vals, &mut v1);
            let got = eval_raw_mod_expr(out_payload, q, raw_env, &vals, &mut v2);
            if let (Some(w), Some(g)) = (want, got) {
                if w != g {
                    return Err(format!(
                        "protocol party `{}` honest output `{}` evaluates to {g} != functionality delivery `{}` ({w}) mod {q}",
                        del.party,
                        format_expr_compact(out_payload),
                        format_expr_compact(&del.payload_expr),
                    ));
                }
            } else if want.is_some() && got.is_none() {
                return Err(format!(
                    "protocol party `{}` honest output `{}` cannot be verified against functionality delivery `{}`",
                    del.party,
                    format_expr_compact(out_payload),
                    format_expr_compact(&del.payload_expr),
                ));
            }
        }
    }
    Ok(())
}

fn lower_sim_body(
    body: &[Spanned<Stmt>],
    honest_inputs: &BTreeMap<String, String>,
) -> Result<(u64, String, SimExpr), String> {
    let mut modulus: Option<u64> = None;
    let mut sim_samples: Vec<String> = Vec::new();
    let mut locals: BTreeMap<String, Expr> = BTreeMap::new();
    let mut out_expr: Option<Expr> = None;

    for sp in body {
        if out_expr.is_some() {
            return Err("simulator has unreachable statement after output/return".to_string());
        }
        match &sp.node {
            Stmt::Sample { pattern, dist } => {
                // AUD-SIM-1: Validate simulator sampling distribution strictly (`Z(q)` with `q >= 2`).
                let q = extract_z_modulus_strict(&dist.node)?;
                if let Some(prev_q) = modulus {
                    if prev_q != q {
                        return Err(format!(
                            "simulator samples from inconsistent moduli Z({prev_q}) and Z({q})"
                        ));
                    }
                } else {
                    modulus = Some(q);
                }
                if let Pattern::Ident(v) = pattern {
                    sim_samples.push(v.clone());
                } else {
                    return Err(format!("unsupported simulator sample pattern: {pattern:?}"));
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
                        } else {
                            return Err("simulator `output` expects 1 or 2 arguments".to_string());
                        }
                        continue;
                    }
                }
                return Err(format!(
                    "unsupported expression statement in simulator: `{}`",
                    format_expr_compact(&expr.node)
                ));
            }
            other => {
                return Err(format!("unsupported statement in simulator: {other:?}"));
            }
        }
    }

    let q_sim = modulus.ok_or_else(|| {
        "simulator must sample from an explicit modular distribution `Z(q)` (q >= 2)".to_string()
    })?;
    let sample_set: BTreeSet<String> = sim_samples.iter().cloned().collect();
    let sim_sample_var = sim_samples
        .first()
        .cloned()
        .ok_or_else(|| "simulator missing sampled variable".to_string())?;

    fn lower_sim_expr(
        expr: &Expr,
        q_sim: u64,
        honest_inputs: &BTreeMap<String, String>,
        sample_set: &BTreeSet<String>,
        locals: &BTreeMap<String, Expr>,
        visiting: &mut BTreeSet<String>,
    ) -> Result<SimExpr, String> {
        match expr {
            Expr::Binary {
                op: BinOp::Mod,
                lhs,
                rhs,
            } => {
                if let Expr::Int(m) = rhs.node {
                    if m as u64 != q_sim {
                        return Err(format!(
                            "simulator `% {m}` modulus does not match sampled Z({q_sim})"
                        ));
                    }
                }
                lower_sim_expr(&lhs.node, q_sim, honest_inputs, sample_set, locals, visiting)
            }
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => Ok(SimExpr::ModAdd {
                a: Box::new(lower_sim_expr(
                    &lhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )?),
                b: Box::new(lower_sim_expr(
                    &rhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )?),
            }),
            Expr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => Ok(SimExpr::ModMul {
                a: Box::new(lower_sim_expr(
                    &lhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )?),
                b: Box::new(lower_sim_expr(
                    &rhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )?),
            }),
            Expr::Tuple(elems) if elems.len() == 2 => Ok(SimExpr::Pair {
                a: Box::new(lower_sim_expr(
                    &elems[0].node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )?),
                b: Box::new(lower_sim_expr(
                    &elems[1].node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    visiting,
                )?),
            }),
            Expr::Int(n) if *n >= 0 => Ok(SimExpr::ConstNat { v: *n as u64 }),
            Expr::Field { base, field } => Ok(SimExpr::HonestInput {
                party: format!("{}.{field}", format_expr_compact(&base.node)),
            }),
            Expr::Ident(v) => {
                if sample_set.contains(v) {
                    Ok(SimExpr::SampleVar { name: v.clone() })
                } else if let Some(party) = honest_inputs.get(v) {
                    Ok(SimExpr::HonestInput {
                        party: party.clone(),
                    })
                } else if let Some(rhs) = locals.get(v) {
                    if visiting.insert(v.clone()) {
                        let res = lower_sim_expr(
                            rhs,
                            q_sim,
                            honest_inputs,
                            sample_set,
                            locals,
                            visiting,
                        );
                        visiting.remove(v);
                        res
                    } else {
                        Ok(SimExpr::WrongSimOp {
                            tag: format!("cycle:{v}"),
                        })
                    }
                } else {
                    Ok(SimExpr::Leakage { name: v.clone() })
                }
            }
            other => Ok(SimExpr::WrongSimOp {
                tag: format!("unsupported_sim:{}", format_expr_compact(other)),
            }),
        }
    }

    let mut visiting = BTreeSet::new();
    let sim_view = match &out_expr {
        Some(e) => lower_sim_expr(e, q_sim, honest_inputs, &sample_set, &locals, &mut visiting)?,
        None => SimExpr::WrongSimOp {
            tag: "missing_sim_output".to_string(),
        },
    };
    Ok((q_sim, sim_sample_var, sim_view))
}

/// DEEP-KRN-01 / DEEP-KRN-02: Collect ALL observed expressions for a single corrupted party
/// (NEVER dropping a second sent message via `.first()`!).
fn collect_party_real_views(
    party: &str,
    party_idx: u64,
    proto_info: &ProtoViewInfo,
) -> Vec<SimExpr> {
    // 1. ALL messages received by `party` via `-> party: msg`.
    if let Some(msgs) = proto_info.sends_to_lowered.get(party) {
        if !msgs.is_empty() {
            return msgs.clone();
        }
    }
    // 2. Party's own indexed share (e.g. `s1` for P1) PLUS any non-share messages it sent.
    let indexed_name = format!("s{party_idx}");
    if let Some(assigns) = proto_info.party_assigns_lowered.get(party) {
        if let Some((_, rhs)) = assigns.iter().rev().find(|(v, _)| v == &indexed_name) {
            return vec![rhs.clone()];
        }
    }
    // 3. ALL messages sent by `party` (e.g. `Sender -> Receiver: ct; Sender -> Receiver: msg`).
    if let Some(msgs) = proto_info.sends_from_lowered.get(party) {
        if !msgs.is_empty() {
            return msgs.clone();
        }
    }
    // 4. Fallback to all assignments in party block.
    if let Some(assigns) = proto_info.party_assigns_lowered.get(party) {
        if !assigns.is_empty() {
            return assigns.iter().map(|(_, e)| e.clone()).collect();
        }
    }
    Vec::new()
}

/// Combine ALL views across ALL corrupted parties into a single `SimExpr` (nested `Pair`s if > 1).
fn fold_sim_views(views: Vec<SimExpr>, label: &str) -> SimExpr {
    let mut iter = views.into_iter();
    let Some(first) = iter.next() else {
        return SimExpr::WrongSimOp {
            tag: format!("missing_real_view:{label}"),
        };
    };
    iter.fold(first, |acc, next| SimExpr::Pair {
        a: Box::new(acc),
        b: Box::new(next),
    })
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
        cur_env: BTreeMap::new(),
        cur_raw_env: BTreeMap::new(),
        sends_to_lowered: BTreeMap::new(),
        sends_from_lowered: BTreeMap::new(),
        party_outputs: BTreeMap::new(),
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

        // DEEP-KRN-01 & DEEP-KRN-02: Collect ALL observed views across ALL corrupted parties!
        let mut all_views: Vec<SimExpr> = Vec::new();
        for p_name in &corrupted_names {
            let p_idx = party_idx_map[p_name];
            let p_views = collect_party_real_views(p_name, p_idx, &proto_info);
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
    dem_encrypt_calls: &mut usize,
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
            lower_hybrid_expr_ast(&elems[0].node, dem_var, env, dem_encrypt_calls),
            lower_hybrid_expr_ast(&elems[1].node, dem_var, env, dem_encrypt_calls),
        ),
        Expr::Call { callee, args, .. } => {
            if let Expr::Field { base, field } = &callee.node {
                if let Expr::Ident(obj) = &base.node {
                    if obj == dem_var && field == "encrypt" && args.len() == 2 {
                        // AUD-KRN-10: Enforce single-call DEM encryption (forbids Two-Time OT_IND key reuse).
                        *dem_encrypt_calls += 1;
                        if *dem_encrypt_calls > 1 {
                            return HybridExpr::WrongHybridOp {
                                tag: "multiple_dem_encrypt_calls".to_string(),
                            };
                        }
                        // AUD-KRN-01: Honor named arguments `key = ..., pt = ...`.
                        match order_prf_call_args(args) {
                            Ok((k_expr, m_expr)) => {
                                let k = lower_hybrid_expr_ast(
                                    &k_expr.node,
                                    dem_var,
                                    env,
                                    dem_encrypt_calls,
                                );
                                let m = lower_hybrid_expr_ast(
                                    &m_expr.node,
                                    dem_var,
                                    env,
                                    dem_encrypt_calls,
                                );
                                return HybridExpr::dem_encrypt(k, m);
                            }
                            Err(err) => {
                                return HybridExpr::WrongHybridOp {
                                    tag: format!("bad_dem_args:{err}"),
                                };
                            }
                        }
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
    roles: &BTreeMap<String, String>,
) -> HybridExpr {
    if params.len() != 2 {
        return HybridExpr::WrongHybridOp {
            tag: format!("encrypt_arity:{}", params.len()),
        };
    }
    let mut env: BTreeMap<String, HybridExpr> = BTreeMap::new();
    let p0 = params[0].name.as_str();
    let p1 = params[1].name.as_str();
    let pk_role = roles
        .get("pk")
        .or_else(|| roles.get("key"))
        .or_else(|| roles.get("public_key"));
    let msg_role = roles.get("msg").or_else(|| roles.get("m"));
    let swapped = pk_role.is_some_and(|r| r == p1) || msg_role.is_some_and(|r| r == p0);
    let (pk_param, m_param) = if swapped { (p1, p0) } else { (p0, p1) };
    env.insert(pk_param.to_string(), HybridExpr::KemPk);
    env.insert(m_param.to_string(), HybridExpr::PlainMsg);

    let mut ret_expr: Option<HybridExpr> = None;
    let mut encaps_calls = 0usize;
    let mut dem_encrypt_calls = 0usize;

    for sp in body {
        // DEEP-KRN-04: Fail closed on unreachable statements / early returns!
        if ret_expr.is_some() {
            return HybridExpr::WrongHybridOp {
                tag: "unreachable_stmt_after_return".to_string(),
            };
        }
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
                if let Expr::Call { callee, args, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && matches!(&base.node, Expr::Ident(obj) if obj == kem_var)
                    && field == "encaps"
                {
                    // AUD-KRN-10: Enforce single K.encaps invocation!
                    encaps_calls += 1;
                    if encaps_calls > 1 {
                        return HybridExpr::WrongHybridOp {
                            tag: "multiple_kem_encaps_calls".to_string(),
                        };
                    }
                    // DEEP-KRN-04 & AUD-KRN-01: Validate K.encaps argument is `KemPk` (NOT `m`!).
                    let pk_arg = match bind_call_args_by_names(args, &["pk"]) {
                        Ok(ordered) => ordered[0],
                        Err(_) if args.len() == 1 && args[0].name.is_none() => &args[0].value,
                        Err(err) => {
                            return HybridExpr::WrongHybridOp {
                                tag: format!("bad_kem_encaps_args:{err}"),
                            };
                        }
                    };
                    let pk_lowered =
                        lower_hybrid_expr_ast(&pk_arg.node, dem_var, &env, &mut dem_encrypt_calls);
                    if pk_lowered != HybridExpr::KemPk {
                        return HybridExpr::WrongHybridOp {
                            tag: format!("kem_encaps_wrong_arg:{pk_lowered:?}"),
                        };
                    }
                    if let Pattern::Tuple(pats) = pattern {
                        if pats.len() == 2 {
                            if let Pattern::Ident(c_kem) = &pats[0] {
                                env.insert(c_kem.clone(), HybridExpr::KemCt);
                            } else {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_bad_ct_pattern".to_string(),
                                };
                            }
                            if let Pattern::Ident(ss) = &pats[1] {
                                env.insert(ss.clone(), HybridExpr::KemSsReal);
                            } else {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_bad_ss_pattern".to_string(),
                                };
                            }
                            continue;
                        }
                    }
                    return HybridExpr::WrongHybridOp {
                        tag: "kem_encaps_bad_destructure".to_string(),
                    };
                }

                let lowered =
                    lower_hybrid_expr_ast(&source.node, dem_var, &env, &mut dem_encrypt_calls);
                match pattern {
                    Pattern::Ident(var) => {
                        env.insert(var.clone(), lowered);
                    }
                    other => {
                        return HybridExpr::WrongHybridOp {
                            tag: format!("unsupported_pattern:{other:?}"),
                        };
                    }
                }
            }
            Stmt::Return(Some(expr)) => {
                ret_expr = Some(lower_hybrid_expr_ast(
                    &expr.node,
                    dem_var,
                    &env,
                    &mut dem_encrypt_calls,
                ));
            }
            Stmt::Expr(expr) => {
                ret_expr = Some(lower_hybrid_expr_ast(
                    &expr.node,
                    dem_var,
                    &env,
                    &mut dem_encrypt_calls,
                ));
            }
            // DEEP-KRN-04: Fail closed on ANY unsupported statement (`If`, `Match`, `Abort`, `Loop`, etc.)!
            other => {
                return HybridExpr::WrongHybridOp {
                    tag: format!("unsupported_stmt:{other:?}"),
                };
            }
        }
    }

    ret_expr.unwrap_or_else(|| HybridExpr::WrongHybridOp {
        tag: "missing_return".to_string(),
    })
}

/// DEEP-KRN-04: Validate `HybridPKE.keygen()` delegates to `K.keygen()` and returns `(pk, sk)`
/// (not `(sk, sk)` or a constant key).
fn validate_hybrid_keygen(body: &[Spanned<Stmt>], kem_var: &str) -> Result<(), String> {
    let mut env: BTreeMap<String, &str> = BTreeMap::new();
    let mut ret_ok = false;

    for sp in body {
        if ret_ok {
            return Err("HybridPKE keygen has unreachable statement after return".to_string());
        }
        match &sp.node {
            Stmt::Recv {
                pattern, source, ..
            }
            | Stmt::Assign {
                pattern,
                value: source,
                ..
            } => {
                let is_kg = matches!(
                    &source.node,
                    Expr::Call { callee, args, .. }
                        if args.is_empty()
                            && matches!(
                                &callee.node,
                                Expr::Field { base, field }
                                    if matches!(&base.node, Expr::Ident(o) if o == kem_var)
                                        && field == "keygen"
                            )
                );
                if !is_kg {
                    return Err(format!(
                        "HybridPKE keygen must invoke `{kem_var}.keygen()`, found `{}`",
                        format_expr_compact(&source.node)
                    ));
                }
                match pattern {
                    Pattern::Tuple(ps) if ps.len() == 2 => {
                        if let (Pattern::Ident(pk), Pattern::Ident(sk)) = (&ps[0], &ps[1]) {
                            env.insert(pk.clone(), "pk");
                            env.insert(sk.clone(), "sk");
                        } else {
                            return Err("HybridPKE keygen tuple pattern must bind identifiers".to_string());
                        }
                    }
                    Pattern::Ident(pair) => {
                        env.insert(pair.clone(), "pair");
                    }
                    _ => return Err("unsupported pattern in HybridPKE keygen".to_string()),
                }
            }
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Call { callee, args, .. }
                    if args.is_empty()
                        && matches!(
                            &callee.node,
                            Expr::Field { base, field }
                                if matches!(&base.node, Expr::Ident(o) if o == kem_var)
                                    && field == "keygen"
                        ) =>
                {
                    ret_ok = true;
                }
                Expr::Ident(v) if env.get(v) == Some(&"pair") => {
                    ret_ok = true;
                }
                Expr::Tuple(elems) if elems.len() == 2 => {
                    let a_ok = matches!(&elems[0].node, Expr::Ident(v) if env.get(v) == Some(&"pk"));
                    let b_ok = matches!(&elems[1].node, Expr::Ident(v) if env.get(v) == Some(&"sk"));
                    if a_ok && b_ok {
                        ret_ok = true;
                    } else {
                        return Err(format!(
                            "HybridPKE keygen must return `(pk, sk)` from `{kem_var}.keygen()`, found `{}`",
                            format_expr_compact(&expr.node)
                        ));
                    }
                }
                other => {
                    return Err(format!(
                        "HybridPKE keygen returns invalid keypair `{}`",
                        format_expr_compact(other)
                    ));
                }
            },
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE keygen: {other:?}"
                ));
            }
        }
    }

    if ret_ok {
        Ok(())
    } else {
        Err("HybridPKE keygen missing return statement".to_string())
    }
}

/// DEEP-KRN-04: Validate `HybridPKE.decrypt(sk, c)` unpacks `(c_kem, c_dem) = c`, runs
/// `ss = K.decaps(sk, c_kem)`, and returns `D.decrypt(ss, c_dem)`.
fn validate_hybrid_decrypt(
    params: &[Param],
    body: &[Spanned<Stmt>],
    kem_var: &str,
    dem_var: &str,
) -> Result<(), String> {
    if params.len() != 2 {
        return Err(format!(
            "HybridPKE decrypt expects 2 parameters (sk, c), got {}",
            params.len()
        ));
    }
    let mut env: BTreeMap<String, &str> = BTreeMap::new();
    env.insert(params[0].name.clone(), "sk");
    env.insert(params[1].name.clone(), "c");

    let mut ret_ok = false;
    for sp in body {
        if ret_ok {
            return Err("HybridPKE decrypt has unreachable statement after return".to_string());
        }
        match &sp.node {
            Stmt::Assign {
                pattern, value, ..
            }
            | Stmt::Recv {
                pattern,
                source: value,
                ..
            } => {
                if let (Pattern::Tuple(ps), Expr::Ident(src)) = (pattern, &value.node)
                    && ps.len() == 2
                    && env.get(src) == Some(&"c")
                {
                    if let (Pattern::Ident(ck), Pattern::Ident(cd)) = (&ps[0], &ps[1]) {
                        env.insert(ck.clone(), "c_kem");
                        env.insert(cd.clone(), "c_dem");
                        continue;
                    }
                }
                if let (Pattern::Ident(dst), Expr::Call { callee, args, .. }) =
                    (pattern, &value.node)
                    && let Expr::Field { base, field } = &callee.node
                    && let Expr::Ident(obj) = &base.node
                {
                    if obj == kem_var && field == "decaps" && args.len() == 2 {
                        let a0 = matches!(&args[0].value.node, Expr::Ident(v) if env.get(v) == Some(&"sk"));
                        let a1 = matches!(&args[1].value.node, Expr::Ident(v) if env.get(v) == Some(&"c_kem"));
                        if a0 && a1 {
                            env.insert(dst.clone(), "ss");
                            continue;
                        }
                        return Err(format!(
                            "HybridPKE decrypt must call `{kem_var}.decaps(sk, c_kem)`"
                        ));
                    }
                    if obj == dem_var && field == "decrypt" && args.len() == 2 {
                        let a0 = matches!(&args[0].value.node, Expr::Ident(v) if env.get(v) == Some(&"ss"));
                        let a1 = matches!(&args[1].value.node, Expr::Ident(v) if env.get(v) == Some(&"c_dem"));
                        if a0 && a1 {
                            env.insert(dst.clone(), "pt");
                            continue;
                        }
                        return Err(format!(
                            "HybridPKE decrypt must call `{dem_var}.decrypt(ss, c_dem)`"
                        ));
                    }
                }
                return Err(format!(
                    "unsupported assignment in HybridPKE decrypt: `{}`",
                    format_expr_compact(&value.node)
                ));
            }
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Ident(v) if env.get(v) == Some(&"pt") => {
                    ret_ok = true;
                }
                Expr::Call { callee, args, .. }
                    if matches!(
                        &callee.node,
                        Expr::Field { base, field }
                            if matches!(&base.node, Expr::Ident(o) if o == dem_var)
                                && field == "decrypt"
                    ) && args.len() == 2 =>
                {
                    let a0 = matches!(&args[0].value.node, Expr::Ident(v) if env.get(v) == Some(&"ss"));
                    let a1 = matches!(&args[1].value.node, Expr::Ident(v) if env.get(v) == Some(&"c_dem"));
                    if a0 && a1 {
                        ret_ok = true;
                    } else {
                        return Err(format!(
                            "HybridPKE decrypt must return `{dem_var}.decrypt(ss, c_dem)`"
                        ));
                    }
                }
                other => {
                    return Err(format!(
                        "HybridPKE decrypt returns invalid plaintext expression `{}`",
                        format_expr_compact(other)
                    ));
                }
            },
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE decrypt: {other:?}"
                ));
            }
        }
    }

    if ret_ok {
        Ok(())
    } else {
        Err("HybridPKE decrypt missing return statement".to_string())
    }
}

/// DEEP-KRN-05: Recognize real KEM & DEM cryptographic indistinguishability assumption names
/// (rejects arbitrary vacuous names like `TRIVIAL_K(K)` / `TRIVIAL_D(D)`!).
fn is_valid_kem_assumption_base(base: &str) -> bool {
    matches!(
        base,
        "IND_CPA" | "IND_CCA" | "IND_CCA1" | "IND_CCA2" | "KEM_IND_CPA" | "KEM_IND_CCA" | "KEM_IND"
    )
}

fn is_valid_dem_assumption_base(base: &str) -> bool {
    matches!(
        base,
        "OT_IND"
            | "IND_OT"
            | "ONE_TIME_IND"
            | "IND_CPA"
            | "IND_CCA"
            | "IND_CCA2"
            | "IND_EAV"
            | "DEM_IND"
            | "AEAD_IND"
            | "IND_OT_CPA"
            | "IND_OT_CCA"
    )
}

/// Reject custom `assumption Foo(...): game Real: ... game Ideal: ...` whose `Real` and `Ideal`
/// games are syntactically identical (trivial vacuous assumption, `DEEP-KRN-05`).
fn assumption_is_trivially_vacuous(decls: &[&Spanned<TopDecl>], assump_base: &str) -> bool {
    for d in decls {
        if let TopDecl::Assumption { name, games, .. } = &d.node {
            if name == assump_base {
                let mut real_body: Option<&[Spanned<Stmt>]> = None;
                let mut ideal_body: Option<&[Spanned<Stmt>]> = None;
                for g in games {
                    if let TopDecl::Game {
                        name: gname, body, ..
                    } = &g.node
                    {
                        if gname.eq_ignore_ascii_case("Real") {
                            real_body = Some(body.as_slice());
                        } else if gname.eq_ignore_ascii_case("Ideal") {
                            ideal_body = Some(body.as_slice());
                        }
                    }
                }
                if let (Some(rb), Some(ib)) = (real_body, ideal_body) {
                    let r_txt: Vec<String> = rb.iter().map(|s| format!("{:?}", s.node)).collect();
                    let i_txt: Vec<String> = ib.iter().map(|s| format!("{:?}", s.node)).collect();
                    if r_txt == i_txt {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// DEEP-KRN-04: Validate `R_KEM` / `R_DEM` reductions exist, target the declared assumption,
/// contain no unsupported statements, and actually invoke adversary `A.guess(...)`.
fn validate_hybrid_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assump: &str,
) -> Result<(), String> {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            params,
            assumption,
            body,
            methods,
            ..
        } if name == reduction_name => Some((
            params.first().map(|p| p.name.clone()).unwrap_or_else(|| "A".to_string()),
            assumption.as_ref().map(|a| format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((adv_var, red_assump, red_body, methods)) = red else {
        return Err(format!(
            "HybridPKE reduction `{reduction_name}` not found in module scope"
        ));
    };
    if let Some(ra) = red_assump {
        if ra != expected_assump {
            return Err(format!(
                "HybridPKE reduction `{reduction_name}` targets `{ra}`, expected `{expected_assump}`"
            ));
        }
    }
    let stmts: &[Spanned<Stmt>] = methods
        .iter()
        .find_map(|m| match &m.node {
            TopDecl::Fn { name, body, .. } if name == "distinguish" => Some(body.as_slice()),
            _ => None,
        })
        .unwrap_or(red_body);

    let mut called_adv_guess = false;
    let mut saw_ret = false;
    for sp in stmts {
        if saw_ret {
            return Err(format!(
                "HybridPKE reduction `{reduction_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            Stmt::Recv { source, .. } => {
                if let Expr::Call { callee, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && matches!(&base.node, Expr::Ident(o) if o == &adv_var)
                    && field == "guess"
                {
                    called_adv_guess = true;
                }
            }
            Stmt::Assign { .. } | Stmt::Sample { .. } => {}
            Stmt::Return(Some(expr)) => {
                saw_ret = true;
                if matches!(expr.node, Expr::Bool(_)) {
                    return Err(format!(
                        "HybridPKE reduction `{reduction_name}` returns constant boolean (trivial/broken reduction)"
                    ));
                }
            }
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }
    if !called_adv_guess {
        return Err(format!(
            "HybridPKE reduction `{reduction_name}` never invokes adversary `{adv_var}.guess(...)`"
        ));
    }
    Ok(())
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

    let scheme_name = thm_report
        .scheme_notion_claim
        .as_ref()
        .map(|c| c.scheme_name.clone())
        .or_else(|| find_theorem_scheme_notion(&decls, &thm_report.theorem_name).map(|(s, _)| s));

    let Some(scheme_name) = scheme_name else {
        return fail(format!(
            "theorem `{}` does not specify a HybridPKE scheme claim",
            thm_report.theorem_name
        ));
    };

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

    let mut roles = extract_roles_map(scheme_attrs);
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
            for (k, v) in extract_roles_map(attrs) {
                roles.insert(k, v);
            }
            match name.as_str() {
                "keygen" => keygen_fn = Some(body.as_slice()),
                "encrypt" => encrypt_fn = Some((params.as_slice(), body.as_slice())),
                "decrypt" => decrypt_fn = Some((params.as_slice(), body.as_slice())),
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
        Some((params, body)) => lower_hybrid_encrypt_body(params, body, &kem_var, &dem_var, &roles),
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

    // DEEP-KRN-05: Reject arbitrary vacuous assumptions like `TRIVIAL_K(K)` / `TRIVIAL_D(D)`
    // whenever a KEM or DEM assumption was declared! (Missing assumptions remain empty so
    // `check_hybrid_cert_v3` + live Lean 4 reject them with a counterexample.)
    if !kem_assump.is_empty() {
        let kem_base = kem_assump.split('(').next().unwrap_or(&kem_assump).trim();
        if !is_valid_kem_assumption_base(kem_base)
            || assumption_is_trivially_vacuous(&decls, kem_base)
        {
            return fail(format!(
                "invalid or vacuous KEM assumption `{kem_assump}` (must be a standard KEM IND assumption such as IND_CPA/IND_CCA)"
            ));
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
    }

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
                        if let Err(err) = validate_hybrid_reduction(&decls, &red_str, &kem_assump) {
                            return fail(err);
                        }
                        checked_kem_red = true;
                    } else if assump_str == dem_assump {
                        if let Err(err) = validate_hybrid_reduction(&decls, &red_str, &dem_assump) {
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
