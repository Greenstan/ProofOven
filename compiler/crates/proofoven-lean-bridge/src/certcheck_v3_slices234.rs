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
    bind_call_args_by_names, certify_v3_with_lean, check_no_invalid_stdlib_assumption_shadowing,
    check_no_invalid_stdlib_notion_shadowing, check_v3_theorem_l3_no_admit,
    collect_theorem_scope_decls, extract_assumption_real_ideal, extract_roles_map,
    find_refine_stmts_checked, normalize_assumption_name, run_lake_env_lean_source,
    stmts_eq_ignore_span, synthesize_v3_for_theorem, LeanV3CertResult, V3SynthesisOutcome,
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
use proofoven_prover::bound_algebra::{
    format_expr_compact, parse_bound_ast_lower_with_consts, ExactRat, StatTerm,
};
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
            V3AnyCert::HybridKemDem(c) => &c.theorem_name,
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
#[cfg(test)]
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
    fn eval_i128(
        e: &Expr,
        decls: &[&Spanned<TopDecl>],
        visiting: &mut BTreeSet<String>,
    ) -> Option<i128> {
        match e {
            Expr::Int(n) => Some(*n),
            Expr::Ident(name) => {
                if let Some(v) = find_secparam_value(decls, name) {
                    return Some(v as i128);
                }
                if !visiting.insert(name.clone()) {
                    return None;
                }
                let mut res = None;
                for d in decls {
                    if let TopDecl::Const {
                        name: cname, value, ..
                    } = &d.node
                    {
                        if cname == name {
                            res = eval_i128(&value.node, decls, visiting);
                            break;
                        }
                    }
                }
                visiting.remove(name);
                res
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = eval_i128(&lhs.node, decls, visiting)?;
                let r = eval_i128(&rhs.node, decls, visiting)?;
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
            } => eval_i128(&inner.node, decls, visiting)?.checked_neg(),
            _ => None,
        }
    }
    let mut visiting = BTreeSet::new();
    let val = eval_i128(expr, decls, &mut visiting)?;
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

fn is_oracle_call_on_var(expr: &Expr, oracle_var: &str, arg_var: &str) -> bool {
    matches!(
        expr,
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(n) if n == oracle_var)
                && args.len() == 1
                && matches!(&args[0].value.node, Expr::Ident(v) if v == arg_var)
    )
}

fn oracle_call_arg_ident<'a>(expr: &'a Expr, oracle_var: &str) -> Option<&'a str> {
    match expr {
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(n) if n == oracle_var) && args.len() == 1 =>
        {
            match &args[0].value.node {
                Expr::Ident(v) => Some(v.as_str()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Collect query IDs answered via `f(m_q)` inside an argument passed to `A.forge(...)`.
/// Returns `false` if the expression contains non-tag data (e.g. a constant `0x00..00` or
/// unqueried message) instead of genuine oracle responses `f(m_q)`.
fn collect_mac_answered_query_ids(
    expr: &Expr,
    oracle_var: &str,
    queried_msg_vars: &BTreeMap<String, usize>,
    query_tag_vars: &BTreeMap<String, usize>,
    out: &mut BTreeSet<usize>,
) -> bool {
    match expr {
        Expr::Ident(v) => {
            if let Some(&qid) = query_tag_vars.get(v) {
                out.insert(qid);
                true
            } else {
                false
            }
        }
        Expr::Call { .. } => {
            if let Some(arg_v) = oracle_call_arg_ident(expr, oracle_var)
                && let Some(&qid) = queried_msg_vars.get(arg_v)
            {
                out.insert(qid);
                true
            } else {
                false
            }
        }
        Expr::Tuple(elems) | Expr::List(elems) => {
            !elems.is_empty()
                && elems.iter().all(|e| {
                    collect_mac_answered_query_ids(
                        &e.node,
                        oracle_var,
                        queried_msg_vars,
                        query_tag_vars,
                        out,
                    )
                })
        }
        _ => false,
    }
}

fn is_single_forged_tag_check(
    expr: &Expr,
    oracle_var: &str,
    forged_msg: &str,
    forged_tag: &str,
    forged_oracle_tag_vars: &BTreeSet<String>,
    tag_eq_vars: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Ident(v) => tag_eq_vars.contains(v),
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let is_forged_tag = |e: &Expr| matches!(e, Expr::Ident(v) if v == forged_tag);
            let is_forged_eval = |e: &Expr| {
                is_oracle_call_on_var(e, oracle_var, forged_msg)
                    || matches!(e, Expr::Ident(v) if forged_oracle_tag_vars.contains(v))
            };
            (is_forged_tag(&lhs.node) && is_forged_eval(&rhs.node))
                || (is_forged_eval(&lhs.node) && is_forged_tag(&rhs.node))
        }
        _ => false,
    }
}

enum MacFreshConjunct {
    Valid,
    IncompleteSet,
    NotFresh,
}

fn classify_single_fresh_guard(
    expr: &Expr,
    forged_msg: &str,
    all_query_sets: &BTreeMap<String, BTreeSet<usize>>,
    valid_query_sets: &BTreeSet<String>,
    fresh_vars: &BTreeSet<String>,
    incomplete_fresh_vars: &BTreeSet<String>,
) -> MacFreshConjunct {
    match expr {
        Expr::Ident(v) if fresh_vars.contains(v) => MacFreshConjunct::Valid,
        Expr::Ident(v) if incomplete_fresh_vars.contains(v) => MacFreshConjunct::IncompleteSet,
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => match &inner.node {
            Expr::Binary {
                op: BinOp::In,
                lhs,
                rhs,
            } if matches!(&lhs.node, Expr::Ident(m) if m == forged_msg) => match &rhs.node {
                Expr::Ident(q) if valid_query_sets.contains(q) => MacFreshConjunct::Valid,
                Expr::Ident(q) if all_query_sets.contains_key(q) => MacFreshConjunct::IncompleteSet,
                _ => MacFreshConjunct::NotFresh,
            },
            _ => MacFreshConjunct::NotFresh,
        },
        _ => MacFreshConjunct::NotFresh,
    }
}

fn flatten_and_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        flatten_and_conjuncts(&lhs.node, out);
        flatten_and_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

/// AUD-KRN-03 / G4 / RT2-1-4: True EUF-CMA oracle simulation & dataflow verification for
/// `R_Mac(A)` (`for PRF(F)`):
/// - Targets `expected_assumption`,
/// - Actually simulates the MAC tagging oracle: invokes `m_q <- A.query()` (at least once),
///   computes `t_q = f(m_q)` using the challenge oracle `f`, and passes the resulting oracle
///   tag(s) into `(m, t) <- A.forge(t_q)` (rejecting constant/unanswered `A.forge(0)`!),
/// - Evaluates `f(m_star)` using the adversary's actual forgery message `m_star` and compares
///   it with `t_star`,
/// - Checks `not (m_star in Q)` on the actual forgery message `m_star` and query set `Q` tracking
///   every queried `m_q` by call-site query ID (returns `Ok(false)` when freshness guard is
///   omitted or `Q` omits a queried message so `check_mac_cert_v3` + Lean 4 reject with a
///   `ReplayForger` counterexample).
fn validate_mac_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assumption: &str,
) -> Result<bool, String> {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            params,
            assumption,
            body,
            methods,
            ..
        } if name == reduction_name => Some((
            params
                .first()
                .map(|p| p.name.clone())
                .unwrap_or_else(|| "A".to_string()),
            assumption
                .as_ref()
                .map(|a| format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((adv_var, red_assump, red_body, methods)) = red else {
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

    let mut next_query_id = 0usize;
    let mut query_sets: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut queried_msg_vars: BTreeMap<String, usize> = BTreeMap::new();
    let mut all_queried_ids: BTreeSet<usize> = BTreeSet::new();
    let mut query_tag_vars: BTreeMap<String, usize> = BTreeMap::new();
    let mut forged_pair: Option<(String, String)> = None;
    let mut forged_oracle_tag_vars: BTreeSet<String> = BTreeSet::new();
    let mut tag_eq_vars: BTreeSet<String> = BTreeSet::new();
    let mut fresh_vars: BTreeSet<String> = BTreeSet::new();
    let mut incomplete_fresh_vars: BTreeSet<String> = BTreeSet::new();
    let mut ret_verified: Option<(bool, bool)> = None;

    let clear_var = |v: &str,
                     query_sets: &mut BTreeMap<String, BTreeSet<usize>>,
                     queried_msg_vars: &mut BTreeMap<String, usize>,
                     query_tag_vars: &mut BTreeMap<String, usize>,
                     forged_pair: &mut Option<(String, String)>,
                     forged_oracle_tag_vars: &mut BTreeSet<String>,
                     tag_eq_vars: &mut BTreeSet<String>,
                     fresh_vars: &mut BTreeSet<String>,
                     incomplete_fresh_vars: &mut BTreeSet<String>| {
        query_sets.remove(v);
        queried_msg_vars.remove(v);
        query_tag_vars.remove(v);
        forged_oracle_tag_vars.remove(v);
        tag_eq_vars.remove(v);
        fresh_vars.remove(v);
        incomplete_fresh_vars.remove(v);
        if let Some((ref fm, ref ft)) = *forged_pair {
            if fm == v || ft == v {
                *forged_pair = None;
            }
        }
    };

    fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
        match pat {
            Pattern::Ident(v) => out.push(v.clone()),
            Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
                for p in ps {
                    collect_pattern_idents(p, out);
                }
            }
            Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
                out.push(base.clone());
            }
            Pattern::Wildcard | Pattern::Literal(_) => {}
        }
    }

    for sp in stmts {
        if ret_verified.is_some() {
            return Err(format!(
                "MAC reduction `{reduction_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            // RT-GW1-8: Handle `Stmt::Assign` (`=`) and `Stmt::Recv` (`<-`) identically so
            // `A.query()`, `A.forge(...)`, `f(m_q)`, and `Q` updates can NEVER diverge!
            Stmt::Assign {
                pattern,
                value: rhs,
                ..
            }
            | Stmt::Recv {
                pattern,
                source: rhs,
                ..
            } => {
                if let Expr::Call { callee, args, .. } = &rhs.node {
                    let is_adv_query = matches!(
                        &callee.node,
                        Expr::Field { base, field }
                            if matches!(&base.node, Expr::Ident(o) if o == &adv_var)
                                && matches!(field.as_str(), "query" | "choose" | "sign_query")
                    );
                    let is_adv_forge = matches!(
                        &callee.node,
                        Expr::Field { base, field }
                            if matches!(&base.node, Expr::Ident(o) if o == &adv_var)
                                && matches!(field.as_str(), "forge" | "output" | "run")
                    ) || matches!(&callee.node, Expr::Ident(o) if o == &adv_var);

                    if is_adv_query {
                        let Pattern::Ident(mq) = pattern else {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` `{adv_var}.query()` must bind a message identifier"
                            ));
                        };
                        clear_var(
                            mq,
                            &mut query_sets,
                            &mut queried_msg_vars,
                            &mut query_tag_vars,
                            &mut forged_pair,
                            &mut forged_oracle_tag_vars,
                            &mut tag_eq_vars,
                            &mut fresh_vars,
                            &mut incomplete_fresh_vars,
                        );
                        next_query_id += 1;
                        let qid = next_query_id;
                        queried_msg_vars.insert(mq.clone(), qid);
                        all_queried_ids.insert(qid);
                        continue;
                    } else if is_adv_forge {
                        // RT2-1-4: Require true EUF-CMA tagging oracle simulation BEFORE `A.forge`:
                        // at least one `m_q <- A.query()` (or `=`), every queried `m_q` answered via `f(m_q)`,
                        // and the resulting oracle tag(s) passed into `A.forge(...)` (NEVER constants!).
                        if all_queried_ids.is_empty() {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` never invokes `{adv_var}.query()` before `{adv_var}.forge(...)` (must simulate the EUF-CMA tagging oracle)"
                            ));
                        }
                        if args.is_empty() {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` `{adv_var}.forge()` must receive the oracle tag `t_q = {oracle_var}(m_q)` answering `{adv_var}.query()`"
                            ));
                        }
                        let mut answered_ids = BTreeSet::new();
                        for arg in args {
                            if !collect_mac_answered_query_ids(
                                &arg.value.node,
                                &oracle_var,
                                &queried_msg_vars,
                                &query_tag_vars,
                                &mut answered_ids,
                            ) {
                                return Err(format!(
                                    "MAC reduction `{reduction_name}` passes non-oracle tag `{}` to `{adv_var}.forge(...)` (must pass `t_q = {oracle_var}(m_q)` for queried message `m_q`)",
                                    format_expr_compact(&arg.value.node)
                                ));
                            }
                        }
                        if answered_ids.is_empty() || !all_queried_ids.is_subset(&answered_ids) {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` fails to answer every `{adv_var}.query()` with `{oracle_var}(m_q)` before `{adv_var}.forge(...)`"
                            ));
                        }

                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                if let (Pattern::Ident(m_star), Pattern::Ident(t_star)) =
                                    (&ps[0], &ps[1])
                                {
                                    if m_star == t_star {
                                        return Err(format!(
                                            "MAC reduction `{reduction_name}` binds identical forgery message and tag `{m_star}`"
                                        ));
                                    }
                                    clear_var(
                                        m_star,
                                        &mut query_sets,
                                        &mut queried_msg_vars,
                                        &mut query_tag_vars,
                                        &mut forged_pair,
                                        &mut forged_oracle_tag_vars,
                                        &mut tag_eq_vars,
                                        &mut fresh_vars,
                                        &mut incomplete_fresh_vars,
                                    );
                                    clear_var(
                                        t_star,
                                        &mut query_sets,
                                        &mut queried_msg_vars,
                                        &mut query_tag_vars,
                                        &mut forged_pair,
                                        &mut forged_oracle_tag_vars,
                                        &mut tag_eq_vars,
                                        &mut fresh_vars,
                                        &mut incomplete_fresh_vars,
                                    );
                                    forged_pair = Some((m_star.clone(), t_star.clone()));
                                    continue;
                                } else {
                                    return Err(format!(
                                        "MAC reduction `{reduction_name}` adversary forgery must bind `(m, t)` identifiers"
                                    ));
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "MAC reduction `{reduction_name}` adversary forgery must destructure `(m, t)`"
                                ));
                            }
                        }
                    }
                }

                if let Pattern::Ident(v) = pattern {
                    // Compute new provenance BEFORE clearing `v` so `Q = Q union {m_q}` reads old `Q`.
                    let new_qset: Option<BTreeSet<usize>> = match &rhs.node {
                        Expr::Set(elems) => {
                            let mut s = BTreeSet::new();
                            let mut all_ok = true;
                            for it in elems {
                                if let Expr::Ident(m) = &it.node
                                    && let Some(&qid) = queried_msg_vars.get(m)
                                {
                                    s.insert(qid);
                                } else {
                                    all_ok = false;
                                }
                            }
                            if elems.is_empty() || all_ok {
                                Some(s)
                            } else {
                                None
                            }
                        }
                        Expr::Binary {
                            op: BinOp::Union,
                            lhs,
                            rhs: union_rhs,
                        } => {
                            let update_set = |base_expr: &Expr,
                                              added_expr: &Expr,
                                              qs: &BTreeMap<String, BTreeSet<usize>>,
                                              qmsgs: &BTreeMap<String, usize>|
                             -> Option<BTreeSet<usize>> {
                                let Expr::Ident(base_q) = base_expr else {
                                    return None;
                                };
                                let mut elems = qs.get(base_q)?.clone();
                                match added_expr {
                                    Expr::Set(items) => {
                                        for it in items {
                                            if let Expr::Ident(m) = &it.node
                                                && let Some(&qid) = qmsgs.get(m)
                                            {
                                                elems.insert(qid);
                                            }
                                        }
                                    }
                                    Expr::Ident(m) => {
                                        if let Some(&qid) = qmsgs.get(m) {
                                            elems.insert(qid);
                                        }
                                    }
                                    _ => {}
                                }
                                Some(elems)
                            };
                            update_set(&lhs.node, &union_rhs.node, &query_sets, &queried_msg_vars)
                                .or_else(|| {
                                    update_set(
                                        &union_rhs.node,
                                        &lhs.node,
                                        &query_sets,
                                        &queried_msg_vars,
                                    )
                                })
                        }
                        Expr::Ident(src) => query_sets.get(src).cloned(),
                        _ => None,
                    };

                    let new_query_msg: Option<usize> = match &rhs.node {
                        Expr::Ident(src) => queried_msg_vars.get(src).copied(),
                        _ => None,
                    };

                    let new_query_tag: Option<usize> =
                        if let Some(arg_v) = oracle_call_arg_ident(&rhs.node, &oracle_var) {
                            queried_msg_vars.get(arg_v).copied()
                        } else if let Expr::Ident(src) = &rhs.node {
                            query_tag_vars.get(src).copied()
                        } else {
                            None
                        };

                    let mut new_forged_tag = false;
                    let mut new_tag_eq = false;
                    let mut new_fresh = MacFreshConjunct::NotFresh;
                    if let Some((ref fm, ref ft)) = forged_pair {
                        if is_oracle_call_on_var(&rhs.node, &oracle_var, fm)
                            || matches!(&rhs.node, Expr::Ident(src) if forged_oracle_tag_vars.contains(src))
                        {
                            new_forged_tag = true;
                        }
                        if is_single_forged_tag_check(
                            &rhs.node,
                            &oracle_var,
                            fm,
                            ft,
                            &forged_oracle_tag_vars,
                            &tag_eq_vars,
                        ) {
                            new_tag_eq = true;
                        }
                        let valid_qs: BTreeSet<String> = query_sets
                            .iter()
                            .filter(|(_, tracked)| {
                                !all_queried_ids.is_empty() && all_queried_ids.is_subset(tracked)
                            })
                            .map(|(k, _)| k.clone())
                            .collect();
                        new_fresh = classify_single_fresh_guard(
                            &rhs.node,
                            fm,
                            &query_sets,
                            &valid_qs,
                            &fresh_vars,
                            &incomplete_fresh_vars,
                        );
                    }

                    clear_var(
                        v,
                        &mut query_sets,
                        &mut queried_msg_vars,
                        &mut query_tag_vars,
                        &mut forged_pair,
                        &mut forged_oracle_tag_vars,
                        &mut tag_eq_vars,
                        &mut fresh_vars,
                        &mut incomplete_fresh_vars,
                    );

                    if let Some(qs) = new_qset {
                        query_sets.insert(v.clone(), qs);
                    }
                    if let Some(qid) = new_query_msg {
                        queried_msg_vars.insert(v.clone(), qid);
                    }
                    if let Some(qid) = new_query_tag {
                        query_tag_vars.insert(v.clone(), qid);
                    }
                    if new_forged_tag {
                        forged_oracle_tag_vars.insert(v.clone());
                    }
                    if new_tag_eq {
                        tag_eq_vars.insert(v.clone());
                    }
                    match new_fresh {
                        MacFreshConjunct::Valid => {
                            fresh_vars.insert(v.clone());
                        }
                        MacFreshConjunct::IncompleteSet => {
                            incomplete_fresh_vars.insert(v.clone());
                        }
                        MacFreshConjunct::NotFresh => {}
                    }
                } else {
                    return Err(format!(
                        "MAC reduction `{reduction_name}` has unsupported assignment pattern `{pattern:?}`"
                    ));
                }
            }
            // Opus R2-1: `Stmt::Sample` MUST clear previous provenance of every bound identifier!
            Stmt::Sample { pattern, .. } => {
                let mut bound_vars = Vec::new();
                collect_pattern_idents(pattern, &mut bound_vars);
                for v in &bound_vars {
                    clear_var(
                        v,
                        &mut query_sets,
                        &mut queried_msg_vars,
                        &mut query_tag_vars,
                        &mut forged_pair,
                        &mut forged_oracle_tag_vars,
                        &mut tag_eq_vars,
                        &mut fresh_vars,
                        &mut incomplete_fresh_vars,
                    );
                }
            }
            Stmt::Return(Some(expr)) => {
                let Some((ref fm, ref ft)) = forged_pair else {
                    return Err(format!(
                        "MAC reduction `{reduction_name}` never invokes adversary `{adv_var}` to obtain forgery `(m, t)`"
                    ));
                };
                let valid_qs: BTreeSet<String> = query_sets
                    .iter()
                    .filter(|(_, tracked)| {
                        !all_queried_ids.is_empty() && all_queried_ids.is_subset(tracked)
                    })
                    .map(|(k, _)| k.clone())
                    .collect();

                let mut conjuncts = Vec::new();
                flatten_and_conjuncts(&expr.node, &mut conjuncts);
                let mut checks_tag = false;
                let mut checks_fresh = false;
                for c in conjuncts {
                    if is_single_forged_tag_check(
                        c,
                        &oracle_var,
                        fm,
                        ft,
                        &forged_oracle_tag_vars,
                        &tag_eq_vars,
                    ) {
                        checks_tag = true;
                        continue;
                    }
                    match classify_single_fresh_guard(
                        c,
                        fm,
                        &query_sets,
                        &valid_qs,
                        &fresh_vars,
                        &incomplete_fresh_vars,
                    ) {
                        MacFreshConjunct::Valid => {
                            checks_fresh = true;
                        }
                        MacFreshConjunct::IncompleteSet => {
                            // Query set `Q` exists but omits at least one queried message `m_q`:
                            // leave `checks_fresh = false` so `check_mac_cert_v3` + Lean 4 emit
                            // a concrete `ReplayForger` counterexample!
                        }
                        MacFreshConjunct::NotFresh => {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` return expression contains invalid decision conjunct `{}`",
                                format_expr_compact(c)
                            ));
                        }
                    }
                }
                ret_verified = Some((checks_tag, checks_fresh));
            }
            other => {
                return Err(format!(
                    "unsupported statement in MAC reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }

    let Some((checks_tag, checks_fresh)) = ret_verified else {
        return Err(format!(
            "MAC reduction `{reduction_name}` missing return statement"
        ));
    };
    if !checks_tag {
        return Err(format!(
            "MAC reduction `{reduction_name}` must verify forgery tag `t == {oracle_var}(m)` using adversary `{adv_var}` output `(m, t)`"
        ));
    }
    Ok(checks_fresh)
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

fn collect_enclosing_module_params(
    items: &[Spanned<TopDecl>],
    theorem_name: &str,
    out: &mut BTreeMap<String, Expr>,
) -> bool {
    // Only match unambiguously when the bare theorem name belongs to a single module path
    // (avoiding cross-module shadowing collisions).
    fn count_matches(body: &[Spanned<TopDecl>], theorem_name: &str) -> usize {
        body.iter()
            .map(|item| match &item.node {
                TopDecl::Theorem { name, .. } => usize::from(name == theorem_name),
                TopDecl::Module { body: inner, .. } => count_matches(inner, theorem_name),
                _ => 0,
            })
            .sum()
    }
    if count_matches(items, theorem_name) != 1 {
        return false;
    }

    for item in items {
        if let TopDecl::Module { params, body, .. } = &item.node {
            if count_matches(body, theorem_name) == 1 {
                for p in params {
                    if let Some(def) = &p.default {
                        out.insert(p.name.clone(), def.node.clone());
                    }
                }
                collect_enclosing_module_params(body, theorem_name, out);
                return true;
            }
        }
    }
    false
}

fn collect_mac_bound_consts(
    items: &[Spanned<TopDecl>],
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
    profile_lambda: Option<u32>,
) -> BTreeMap<String, Expr> {
    let mut consts = BTreeMap::new();
    // Outer-to-inner module parameters so nested modules shadow enclosing defaults.
    collect_enclosing_module_params(items, theorem_name, &mut consts);
    // `collect_theorem_scope_decls` pushes inner decls before outer decls, so reverse so inner wins.
    for d in decls.iter().rev() {
        match &d.node {
            TopDecl::SecParam {
                name,
                default: Some(def),
            } => {
                consts.insert(name.clone(), def.node.clone());
            }
            TopDecl::Const { name, value, .. } => {
                consts.insert(name.clone(), value.node.clone());
            }
            _ => {}
        }
    }
    if let Some(pl) = profile_lambda {
        let should_override = match consts.get("lambda") {
            None => true,
            Some(existing) => eval_const_bits_expr(existing, decls).is_some_and(|dl| pl < dl),
        };
        if should_override {
            consts.insert("lambda".to_string(), Expr::Int(pl as i128));
        }
    }
    consts
}

fn eval_mac_numer_exact(
    expr: &Expr,
    q_v: &BigUint,
    q_t: &BigUint,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> Result<ExactRat, String> {
    match expr {
        Expr::Int(n) => Ok(ExactRat::from_i128(*n)),
        Expr::BigInt(raw) => {
            let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
            ExactRat::from_decimal_str(&cleaned)
                .ok_or_else(|| format!("invalid integer literal `{raw}` in MAC bound"))
        }
        Expr::Float(x) if x.is_finite() => Ok(ExactRat::from_f64(*x)),
        Expr::Ident(v) if v.eq_ignore_ascii_case("q_v") || v == "q" => {
            ExactRat::from_decimal_str(&q_v.to_str_radix(10))
                .ok_or_else(|| format!("failed to convert q_V={q_v} to exact rational"))
        }
        Expr::Ident(v) if v.eq_ignore_ascii_case("q_t") => {
            ExactRat::from_decimal_str(&q_t.to_str_radix(10))
                .ok_or_else(|| format!("failed to convert q_T={q_t} to exact rational"))
        }
        Expr::Ident(name) => {
            let rhs = consts
                .get(name)
                .ok_or_else(|| format!("unresolved symbol `{name}` in MAC guessing bound"))?;
            if !visiting.insert(name.clone()) {
                return Err(format!("cyclic constant `{name}` in MAC guessing bound"));
            }
            let val = eval_mac_numer_exact(rhs, q_v, q_t, consts, visiting);
            visiting.remove(name);
            val
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Ok(eval_mac_numer_exact(&inner.node, q_v, q_t, consts, visiting)?.neg()),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => Ok(eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?
            .add(&eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?)),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => Ok(eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?
            .sub(&eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?)),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Ok(eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?
            .mul(&eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?)),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            let n = eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?;
            let d = eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?;
            n.div(&d)
                .ok_or_else(|| "division by zero in MAC guessing bound".to_string())
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let base = eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?;
            let exp_r = eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?;
            let exp_i = exp_r
                .to_i64_if_int()
                .and_then(|e| i32::try_from(e).ok())
                .filter(|&e| (-4096..=4096).contains(&e))
                .ok_or_else(|| format!("unsupported exponent `{}` in MAC guessing bound", exp_r))?;
            base.pow_i32(exp_i)
                .ok_or_else(|| format!("exponent overflow `{base}^{exp_i}` in MAC guessing bound"))
        }
        other => Err(format!(
            "unsupported expression `{}` in MAC guessing bound numerator",
            format_expr_compact(other)
        )),
    }
}

fn extract_mac_guessing_fraction(
    bound_expr: Option<&Expr>,
    q_v: &BigUint,
    q_t: &BigUint,
    decls: &[&Spanned<TopDecl>],
    module_items: &[Spanned<TopDecl>],
    theorem_name: &str,
    profile_lambda: Option<u32>,
) -> Result<(String, String), String> {
    let Some(expr) = bound_expr else {
        return Err("theorem has no declared `bound:` expression".to_string());
    };
    let consts = collect_mac_bound_consts(module_items, decls, theorem_name, profile_lambda);
    let bound = parse_bound_ast_lower_with_consts(expr, &consts);
    if bound.has_negative_term() {
        return Err(format!(
            "claimed bound `{}` contains a negative term",
            bound.format_canonical()
        ));
    }
    let mut total = bound.exact_constant.clone();
    for (st, coeff) in &bound.exact_stat_terms {
        match st {
            StatTerm::Pow2Ratio { numer, pow2_sym } => {
                let exp_bits = match pow2_sym.parse::<u32>() {
                    Ok(bits) if bits <= 4096 => bits,
                    Ok(bits) => {
                        return Err(format!(
                            "exponent `2^{bits}` in `{}` exceeds Slice 2 bound limit (4096)",
                            st.format_atom()
                        ));
                    }
                    Err(_) => {
                        let resolved = consts
                            .get(pow2_sym)
                            .and_then(|e| eval_const_bits_expr(e, decls))
                            .or_else(|| find_secparam_value(decls, pow2_sym));
                        resolved.ok_or_else(|| {
                            format!(
                                "could not resolve exponent symbol `{pow2_sym}` in claimed guessing bound `{}`",
                                st.format_atom()
                            )
                        })?
                    }
                };
                let numer_ast = proofoven_syntax::parse_expr(numer).map_err(|e| {
                    format!(
                        "could not parse numerator `{numer}` in claimed guessing bound `{}`: {e:?}",
                        st.format_atom()
                    )
                })?;
                let mut visiting = BTreeSet::new();
                let numer_rat =
                    eval_mac_numer_exact(&numer_ast.node, q_v, q_t, &consts, &mut visiting)?;
                let term = coeff
                    .mul(&numer_rat)
                    .mul(&ExactRat::pow2_i32(-(exp_bits as i32)));
                if term.is_neg() {
                    return Err(format!(
                        "claimed guessing bound term `{}` evaluates to negative value {}",
                        st.format_atom(),
                        term.format_exact()
                    ));
                }
                total = total.add(&term);
            }
            StatTerm::Negl(p) => {
                return Err(format!(
                    "could not extract concrete guessing fraction from asymptotic `negl({p})`"
                ));
            }
            StatTerm::Raw(r) => {
                return Err(format!(
                    "could not extract claimed guessing bound from unparsed term `{r}`"
                ));
            }
        }
    }
    Ok((total.numerator_decimal(), total.denominator_decimal()))
}

#[cfg(test)]
mod mac_bound_extractor_tests {
    use super::*;

    fn extract_from_src(src: &str, thm_name: &str, q_v: u64) -> Result<(String, String), String> {
        let ast = proofoven_syntax::parse(src).expect("parse src");
        let decls = collect_theorem_scope_decls(&ast.items, thm_name);
        let bound_ast = find_theorem_decl(&decls, thm_name)
            .and_then(|(_, headers, _, _)| headers.bound.as_ref().map(|b| &b.node));
        let q_v_big = BigUint::from(q_v);
        let q_t_big = BigUint::from(16u64);
        extract_mac_guessing_fraction(
            bound_ast,
            &q_v_big,
            &q_t_big,
            &decls,
            &ast.items,
            thm_name,
            None,
        )
    }

    #[test]
    fn rt_7_2_mac_extractor_substitutes_lambda_and_normalizes_spellings() {
        let base = |bound: &str| {
            format!(
                r#"
level L3
module M(secparam lambda = 128):
  const TWO = 2
  theorem t
    assuming PRF(F)
    claim: Mac is EUF_CMA
    bound: {bound}
  proof:
    by reduce PRF(F) using R
"#
            )
        };
        let expected_16 = extract_from_src(&base("Adv(PRF(F)) + q_V / 2^128"), "t", 16).unwrap();
        assert_eq!(expected_16.0, "1");
        assert_eq!(expected_16.1, pow2_decimal_string(124));

        // q_V / 2^lambda substitutes enclosing module secparam lambda = 128.
        let lambda_res =
            extract_from_src(&base("Adv(PRF(F)) + q_V / 2^lambda"), "t", 16).unwrap();
        assert_eq!(lambda_res, expected_16);

        // Equivalent multiplicative / fractional spellings for q_V^2 / 2^128.
        let q_v = 1u64 << 40;
        let expected_sq =
            extract_from_src(&base("Adv(PRF(F)) + q_V^2 / 2^128"), "t", q_v).unwrap();
        assert_eq!(expected_sq.0, "1");
        assert_eq!(expected_sq.1, pow2_decimal_string(48));

        for form in [
            "Adv(PRF(F)) + 1 / 2^128 * q_V^2",
            "Adv(PRF(F)) + q_V^2 * (1 / 2^128)",
            "Adv(PRF(F)) + q_V^2 / 2^(64 + 64)",
            "Adv(PRF(F)) + q_V^2 / (2^64 * 2^64)",
            "Adv(PRF(F)) + q_V^2 * 2^(-128)",
            "Adv(PRF(F)) + (q_V / 2^64)^2",
            "Adv(PRF(F)) + q_V^3 / (q_V * 2^128)",
            "Adv(PRF(F)) + q_V / 2^128 * q_V",
            "Adv(PRF(F)) + q_V^2 / 2^64 / 2^64",
            "Adv(PRF(F)) + q_V^2 / 2^128 / 1",
            "Adv(PRF(F)) + q_V^2 / 2^128 - 0",
            "Adv(PRF(F)) + q_V^2 / 2^256 * 2^128",
            "Adv(PRF(F)) + TWO * q_V^2 / 2^129",
        ] {
            let got = extract_from_src(&base(form), "t", q_v).unwrap_or_else(|e| {
                panic!("form `{form}` failed extraction: {e}")
            });
            assert_eq!(got, expected_sq, "form `{form}` mismatched canonical fraction");
        }

        // Exact birthday form q_V * (q_V - 1) / 2^129 at q_V = 16 -> 240 / 2^129 = 15 / 2^125.
        let bday = extract_from_src(&base("Adv(PRF(F)) + q_V * (q_V - 1) / 2^129"), "t", 16)
            .expect("birthday form");
        assert_eq!(bday, ("15".to_string(), pow2_decimal_string(125)));

        // Genuinely unparseable bound returns Err (NEVER fabricates 0/1!).
        let err = extract_from_src(&base("Adv(PRF(F)) + mystery_unparsed"), "t", 16)
            .expect_err("unparsed bound must error rather than fabricate 0/1");
        assert!(err.contains("could not extract"), "unexpected err: {err}");

        // Genuinely omitted guessing term (`Adv(PRF(F))`) extracts exact 0/1.
        let zero = extract_from_src(&base("Adv(PRF(F))"), "t", 16).unwrap();
        assert_eq!(zero, ("0".to_string(), "1".to_string()));
    }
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
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_func_metadata(
                    sub,
                    declared_leakage,
                    leaked_in_handlers,
                    honest_inputs,
                    deliveries,
                );
            }
            ProtoStmt::State(_)
            | ProtoStmt::LoopRound { .. }
            | ProtoStmt::PartyBlock { .. }
            | ProtoStmt::SendArrow { .. }
            | ProtoStmt::Stmt(_) => {}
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
    /// Chronological per-party raw AST RHS expressions of assignments (`RT3-1-1`).
    party_assigns_raw: BTreeMap<String, Vec<(String, Expr)>>,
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
    /// Chronologically lowered payload of each `output` statement per party (`RT3-1-1`).
    party_outputs_lowered: BTreeMap<String, Vec<(Option<String>, SimExpr)>>,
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
                Expr::Int(q) if *q >= 2 => u64::try_from(*q).map_err(|_| {
                    format!("protocol `%` modulus RHS `{q}` overflows u64")
                })?,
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
                            info.sample_vars.retain(|s| s != v);
                            info.cur_env.insert(v.clone(), lowered.clone());
                            info.cur_raw_env.insert(v.clone(), value.node.clone());
                            info.party_assigns_lowered
                                .entry(party.clone())
                                .or_default()
                                .push((v.clone(), lowered));
                            info.party_assigns_raw
                                .entry(party.clone())
                                .or_default()
                                .push((v.clone(), value.node.clone()));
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
                            let lowered_payload = if let Some(q) = info.modulus {
                                let sample_set: BTreeSet<String> =
                                    info.sample_vars.iter().cloned().collect();
                                lower_real_sim_expr_ssa(
                                    &payload,
                                    q,
                                    honest_inputs,
                                    &sample_set,
                                    declared_leakage,
                                    &info.cur_env,
                                )?
                            } else {
                                SimExpr::WrongSimOp {
                                    tag: format!(
                                        "output_before_sample:{}",
                                        format_expr_compact(&payload)
                                    ),
                                }
                            };
                            info.party_outputs.entry(party.clone()).or_default().push((
                                ev_name.clone(),
                                payload,
                                info.cur_raw_env.clone(),
                            ));
                            info.party_outputs_lowered
                                .entry(party.clone())
                                .or_default()
                                .push((ev_name, lowered_payload));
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
            | ProtoStmt::Phase { body: sub, .. } => {
                collect_proto_view_info_ssa(sub, honest_inputs, declared_leakage, info)?;
            }
            ProtoStmt::State(_) => {
                return Err(
                    "unsupported `state:` declaration/rebinding in protocol for Slice 3 simulation lowering (fail closed)"
                        .to_string(),
                );
            }
            ProtoStmt::LoopRound { var, .. } => {
                return Err(format!(
                    "unsupported loop round `{var}` in protocol for Slice 3 simulation lowering (fail closed)"
                ));
            }
            ProtoStmt::OnHandler { trigger, .. } => {
                return Err(format!(
                    "unsupported `on {trigger}` handler in protocol for Slice 3 simulation lowering (fail closed)"
                ));
            }
            ProtoStmt::Stmt(other) => {
                return Err(format!("unsupported protocol statement: {other:?}"));
            }
        }
    }
    Ok(())
}

fn mod_pow_u64(mut base: u64, mut exp: u64, q: u64) -> u64 {
    if q == 1 {
        return 0;
    }
    let mut acc: u128 = 1;
    let q128 = q as u128;
    base %= q;
    let mut b128 = base as u128;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * b128) % q128;
        }
        b128 = (b128 * b128) % q128;
        exp >>= 1;
    }
    acc as u64
}

/// Evaluate a raw protocol expression modulo `q` under a concrete assignment to honest inputs
/// and random samples (used to verify honest delivery correctness in `AUD-SIM-2` / `DEEP-KRN-03` / `G5`).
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
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let v = eval_raw_mod_expr(&inner.node, q, raw_env, vals, visiting)?;
            Some((q - (v % q)) % q)
        }
        Expr::Binary { op, lhs, rhs } => {
            match op {
                BinOp::Add => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let r = eval_raw_mod_expr(&rhs.node, q, raw_env, vals, visiting)?;
                    Some((l + r) % q)
                }
                BinOp::Sub => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let r = eval_raw_mod_expr(&rhs.node, q, raw_env, vals, visiting)?;
                    Some((l + q - (r % q)) % q)
                }
                BinOp::Mul => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let r = eval_raw_mod_expr(&rhs.node, q, raw_env, vals, visiting)?;
                    Some(((l as u128 * r as u128) % (q as u128)) as u64)
                }
                BinOp::Pow => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let exp = match &rhs.node {
                        Expr::Int(e) if *e >= 0 && *e <= 1024 => *e as u64,
                        _ => return None,
                    };
                    Some(mod_pow_u64(l, exp, q))
                }
                BinOp::Mod => {
                    let l = eval_raw_mod_expr(&lhs.node, q, raw_env, vals, visiting)?;
                    let mod_rhs = match &rhs.node {
                        Expr::Int(m) if *m > 0 => u64::try_from(*m).ok()?,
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

/// Canonical symbolic affine normal form `constant + sum_v coeff[v] * v (mod q)` for universal
/// domain-wide honest-output verification (G5: replaces 4-point numeric probe).
#[derive(Debug, Clone, PartialEq, Eq)]
struct AffineModQ {
    constant: u64,
    coeffs: BTreeMap<String, u64>,
}

impl AffineModQ {
    fn from_const(c: i128, q: u64) -> Self {
        let q_i = q as i128;
        Self {
            constant: (((c % q_i) + q_i) % q_i) as u64,
            coeffs: BTreeMap::new(),
        }
    }

    fn from_var(name: String, q: u64) -> Self {
        let mut coeffs = BTreeMap::new();
        if q > 1 {
            coeffs.insert(name, 1);
        }
        Self {
            constant: 0,
            coeffs,
        }
    }

    fn add(&self, other: &Self, q: u64) -> Self {
        let constant = (self.constant + other.constant) % q;
        let mut coeffs = self.coeffs.clone();
        for (k, &v) in &other.coeffs {
            let sum = (coeffs.get(k).copied().unwrap_or(0) + v) % q;
            if sum == 0 {
                coeffs.remove(k);
            } else {
                coeffs.insert(k.clone(), sum);
            }
        }
        Self { constant, coeffs }
    }

    fn neg(&self, q: u64) -> Self {
        let constant = (q - (self.constant % q)) % q;
        let mut coeffs = BTreeMap::new();
        for (k, &v) in &self.coeffs {
            let nv = (q - (v % q)) % q;
            if nv != 0 {
                coeffs.insert(k.clone(), nv);
            }
        }
        Self { constant, coeffs }
    }

    fn sub(&self, other: &Self, q: u64) -> Self {
        self.add(&other.neg(q), q)
    }

    fn scale(&self, factor: u64, q: u64) -> Self {
        let f = factor as u128;
        let q128 = q as u128;
        let constant = ((self.constant as u128 * f) % q128) as u64;
        let mut coeffs = BTreeMap::new();
        for (k, &v) in &self.coeffs {
            let nv = ((v as u128 * f) % q128) as u64;
            if nv != 0 {
                coeffs.insert(k.clone(), nv);
            }
        }
        Self { constant, coeffs }
    }
}

fn lower_affine_mod_q(
    expr: &Expr,
    q: u64,
    raw_env: &BTreeMap<String, Expr>,
    known_vars: &BTreeSet<String>,
    visiting: &mut BTreeSet<String>,
) -> Option<AffineModQ> {
    match expr {
        Expr::Int(n) => Some(AffineModQ::from_const(*n, q)),
        Expr::Ident(name) => {
            if let Some(rhs) = raw_env.get(name) {
                if visiting.insert(name.clone()) {
                    let res = lower_affine_mod_q(rhs, q, raw_env, known_vars, visiting);
                    visiting.remove(name);
                    return res;
                }
                return None;
            }
            if known_vars.contains(name) {
                Some(AffineModQ::from_var(name.clone(), q))
            } else {
                None
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(lower_affine_mod_q(&inner.node, q, raw_env, known_vars, visiting)?.neg(q)),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => {
                let l = lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)?;
                let r = lower_affine_mod_q(&rhs.node, q, raw_env, known_vars, visiting)?;
                Some(l.add(&r, q))
            }
            BinOp::Sub => {
                let l = lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)?;
                let r = lower_affine_mod_q(&rhs.node, q, raw_env, known_vars, visiting)?;
                Some(l.sub(&r, q))
            }
            BinOp::Mul => {
                let l = lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)?;
                let r = lower_affine_mod_q(&rhs.node, q, raw_env, known_vars, visiting)?;
                if l.coeffs.is_empty() {
                    Some(r.scale(l.constant, q))
                } else if r.coeffs.is_empty() {
                    Some(l.scale(r.constant, q))
                } else {
                    // Non-linear multiplication (e.g. `pt * pt`) cannot be reduced to affine form.
                    None
                }
            }
            BinOp::Mod => {
                let mod_rhs = match &rhs.node {
                    Expr::Int(m) if *m > 0 => u64::try_from(*m).ok()?,
                    _ => return None,
                };
                if mod_rhs != q {
                    return None;
                }
                lower_affine_mod_q(&lhs.node, q, raw_env, known_vars, visiting)
            }
            _ => None,
        },
        _ => None,
    }
}

fn collect_free_raw_vars(
    expr: &Expr,
    raw_env: &BTreeMap<String, Expr>,
    known_vars: &BTreeSet<String>,
    visiting: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Ident(name) => {
            if let Some(rhs) = raw_env.get(name) {
                if visiting.insert(name.clone()) {
                    collect_free_raw_vars(rhs, raw_env, known_vars, visiting, out);
                    visiting.remove(name);
                }
            } else if known_vars.contains(name) {
                out.insert(name.clone());
            }
        }
        Expr::Unary { expr: inner, .. } => {
            collect_free_raw_vars(&inner.node, raw_env, known_vars, visiting, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_free_raw_vars(&lhs.node, raw_env, known_vars, visiting, out);
            collect_free_raw_vars(&rhs.node, raw_env, known_vars, visiting, out);
        }
        _ => {}
    }
}

/// AUD-SIM-2 / DEEP-KRN-03 / G5 / RT3-1-1: Universally verify protocol honest `output`
/// statements match functionality `deliver(party, Event(payload))` statements BIDIRECTIONALLY
/// over ALL of `Z(q)`!
/// 1. Forward (`deliveries ⊆ party_outputs`): every `deliver(party, ...)` is produced with
///    universally equal payload mod `q` (canonical `AffineModQ`, or exhaustive over `Z_q^k`).
/// 2. Reverse (`party_outputs ⊆ deliveries`): every protocol `output` on EVERY party must
///    either match a declared `deliver(party, ...)` OR be a bare pass-through of an already-
///    simulated received message in `sends_to_lowered[party]` (e.g. `P2: output s2` in Shamir).
///    Rejects any extra/undeclared protocol `output` such as `P2: output secret`!
fn validate_sim_honest_outputs(
    deliveries: &[FuncDelivery],
    honest_inputs: &BTreeMap<String, String>,
    sample_vars: &[String],
    q: u64,
    party_outputs: &BTreeMap<String, Vec<(Option<String>, Expr, BTreeMap<String, Expr>)>>,
    party_outputs_lowered: &BTreeMap<String, Vec<(Option<String>, SimExpr)>>,
    sends_to_lowered: &BTreeMap<String, Vec<SimExpr>>,
) -> Result<(), String> {
    let mut known_vars: BTreeSet<String> = honest_inputs.keys().cloned().collect();
    for sv in sample_vars {
        known_vars.insert(sv.clone());
    }
    let mut matched_outputs: BTreeSet<(String, usize)> = BTreeSet::new();

    for del in deliveries {
        let Some(outputs) = party_outputs.get(&del.party) else {
            return Err(format!(
                "functionality delivers to party `{}` but protocol has no `output` for `{}`",
                del.party, del.party
            ));
        };
        let matched = outputs
            .iter()
            .enumerate()
            .find(|(_, (ev, _, _))| match (&del.event_name, ev) {
                (Some(want), Some(got)) => want == got,
                (None, _) => true,
                _ => false,
            });
        let Some((out_idx, (_, out_payload, raw_env))) = matched else {
            return Err(format!(
                "functionality delivers `{:?}` to `{}` which is not output by `{}` in protocol",
                del.event_name, del.party, del.party
            ));
        };
        matched_outputs.insert((del.party.clone(), out_idx));

        // 1. Universal symbolic affine verification over Z(q).
        let mut v1 = BTreeSet::new();
        let mut v2 = BTreeSet::new();
        let want_aff = lower_affine_mod_q(&del.payload_expr, q, &BTreeMap::new(), &known_vars, &mut v1);
        let got_aff = lower_affine_mod_q(out_payload, q, raw_env, &known_vars, &mut v2);
        if let (Some(wa), Some(ga)) = (want_aff, got_aff) {
            if wa != ga {
                return Err(format!(
                    "protocol party `{}` honest output `{}` (symbolic {:?}) != functionality delivery `{}` (symbolic {:?}) mod {q}",
                    del.party,
                    format_expr_compact(out_payload),
                    ga,
                    format_expr_compact(&del.payload_expr),
                    wa,
                ));
            }
            continue;
        }

        // 2. Non-linear expression fallback: exhaustive domain verification over EVERY tuple in Z(q)^k.
        let mut active_set = BTreeSet::new();
        let mut fv1 = BTreeSet::new();
        let mut fv2 = BTreeSet::new();
        collect_free_raw_vars(&del.payload_expr, &BTreeMap::new(), &known_vars, &mut fv1, &mut active_set);
        collect_free_raw_vars(out_payload, raw_env, &known_vars, &mut fv2, &mut active_set);
        let active_vars: Vec<String> = active_set.into_iter().collect();

        let mut total_points: u128 = 1;
        let mut domain_ok = q <= 64;
        for _ in &active_vars {
            total_points = total_points.saturating_mul(q as u128);
            if total_points > 4096 {
                domain_ok = false;
                break;
            }
        }
        if !domain_ok {
            return Err(format!(
                "protocol party `{}` non-linear honest output `{}` cannot be universally verified modulo {q}",
                del.party,
                format_expr_compact(out_payload),
            ));
        }

        for idx in 0..total_points {
            let mut rem = idx;
            let mut vals = BTreeMap::new();
            for var in &active_vars {
                let v = (rem % (q as u128)) as u64;
                rem /= q as u128;
                vals.insert(var.clone(), v);
            }
            let mut ev1 = BTreeSet::new();
            let mut ev2 = BTreeSet::new();
            let want = eval_raw_mod_expr(&del.payload_expr, q, &BTreeMap::new(), &vals, &mut ev1);
            let got = eval_raw_mod_expr(out_payload, q, raw_env, &vals, &mut ev2);
            match (want, got) {
                (Some(w), Some(g)) if w == g => {}
                (Some(w), Some(g)) => {
                    return Err(format!(
                        "protocol party `{}` honest output `{}` evaluates to {g} != functionality delivery `{}` ({w}) mod {q} at {vals:?}",
                        del.party,
                        format_expr_compact(out_payload),
                        format_expr_compact(&del.payload_expr),
                    ));
                }
                _ => {
                    return Err(format!(
                        "protocol party `{}` honest output `{}` cannot be verified against functionality delivery `{}` mod {q}",
                        del.party,
                        format_expr_compact(out_payload),
                        format_expr_compact(&del.payload_expr),
                    ));
                }
            }
        }
    }

    // RT3-1-1: Reverse coverage (`party_outputs ⊆ deliveries`): reject any undeclared protocol
    // `output` statement on any party that does not match a functionality `deliver(party, ...)`
    // (allowing only bare pass-through `output share` where `share` is already in `sends_to[party]`
    // and therefore already proven simulatable with TVD = 0).
    for (party, outputs) in party_outputs {
        let received = sends_to_lowered.get(party);
        let lowered_outs = party_outputs_lowered.get(party);
        for (idx, (ev_name, out_payload, _)) in outputs.iter().enumerate() {
            if matched_outputs.contains(&(party.clone(), idx)) {
                continue;
            }
            let is_received_share_passthrough = ev_name.is_none()
                && received.is_some_and(|msgs| {
                    lowered_outs
                        .and_then(|lo| lo.get(idx))
                        .is_some_and(|(_, lowered_expr)| msgs.contains(lowered_expr))
                });
            if !is_received_share_passthrough {
                return Err(format!(
                    "protocol party `{party}` emits undeclared output `{}` with no matching `deliver({party}, ...)` in functionality",
                    format_expr_compact(out_payload)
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
    let mut sample_set: BTreeSet<String> = BTreeSet::new();
    let mut locals: BTreeMap<String, SimExpr> = BTreeMap::new();
    let mut const_ints: BTreeMap<String, i128> = BTreeMap::new();
    let mut out_view: Option<SimExpr> = None;

    fn eval_sim_const_int(
        expr: &Expr,
        const_ints: &BTreeMap<String, i128>,
        sample_set: &BTreeSet<String>,
        honest_inputs: &BTreeMap<String, String>,
    ) -> Result<i128, String> {
        match expr {
            Expr::Int(n) => Ok(*n),
            Expr::Ident(name) => {
                if sample_set.contains(name) || honest_inputs.contains_key(name) {
                    return Err(format!(
                        "simulator `%` modulus identifier `{name}` refers to a non-constant variable"
                    ));
                }
                const_ints.get(name).copied().ok_or_else(|| {
                    format!(
                        "simulator `%` modulus identifier `{name}` is not a statically bound constant integer"
                    )
                })
            }
            other => Err(format!(
                "simulator `%` modulus `{}` must be a statically known positive integer equal to sampled Z(q)",
                format_expr_compact(other)
            )),
        }
    }

    fn lower_sim_expr_seq(
        expr: &Expr,
        q_sim: Option<u64>,
        honest_inputs: &BTreeMap<String, String>,
        sample_set: &BTreeSet<String>,
        locals: &BTreeMap<String, SimExpr>,
        const_ints: &BTreeMap<String, i128>,
    ) -> Result<SimExpr, String> {
        match expr {
            Expr::Binary {
                op: BinOp::Mod,
                lhs,
                rhs,
            } => {
                let q = q_sim.ok_or_else(|| {
                    "simulator `%` modulus used before any `Z(q)` sampling".to_string()
                })?;
                let m = eval_sim_const_int(&rhs.node, const_ints, sample_set, honest_inputs)?;
                if m <= 0 || u64::try_from(m).ok() != Some(q) {
                    return Err(format!(
                        "simulator `% {m}` modulus does not match sampled Z({q})"
                    ));
                }
                lower_sim_expr_seq(&lhs.node, q_sim, honest_inputs, sample_set, locals, const_ints)
            }
            Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
            } => Ok(SimExpr::ModAdd {
                a: Box::new(lower_sim_expr_seq(
                    &lhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
                b: Box::new(lower_sim_expr_seq(
                    &rhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
            }),
            Expr::Binary {
                op: BinOp::Mul,
                lhs,
                rhs,
            } => Ok(SimExpr::ModMul {
                a: Box::new(lower_sim_expr_seq(
                    &lhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
                b: Box::new(lower_sim_expr_seq(
                    &rhs.node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
            }),
            Expr::Tuple(elems) if elems.len() == 2 => Ok(SimExpr::Pair {
                a: Box::new(lower_sim_expr_seq(
                    &elems[0].node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
                )?),
                b: Box::new(lower_sim_expr_seq(
                    &elems[1].node,
                    q_sim,
                    honest_inputs,
                    sample_set,
                    locals,
                    const_ints,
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
                } else if let Some(bound) = locals.get(v) {
                    Ok(bound.clone())
                } else {
                    Ok(SimExpr::Leakage { name: v.clone() })
                }
            }
            other => Ok(SimExpr::WrongSimOp {
                tag: format!("unsupported_sim:{}", format_expr_compact(other)),
            }),
        }
    }

    for sp in body {
        if out_view.is_some() {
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
                    // Point-in-time shadowing: sampling kills any prior constant/local binding.
                    locals.remove(v);
                    const_ints.remove(v);
                    sample_set.insert(v.clone());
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
                // Point-in-time lowering: evaluate RHS under the state *before* binding `v`,
                // then clear any prior `sample_set` membership (sample-then-assign overwrite).
                let rhs_const =
                    eval_sim_const_int(&value.node, &const_ints, &sample_set, honest_inputs).ok();
                let lowered = lower_sim_expr_seq(
                    &value.node,
                    modulus,
                    honest_inputs,
                    &sample_set,
                    &locals,
                    &const_ints,
                )?;
                sample_set.remove(v);
                locals.insert(v.clone(), lowered);
                if let Some(c) = rhs_const {
                    const_ints.insert(v.clone(), c);
                } else {
                    const_ints.remove(v);
                }
            }
            Stmt::Output(expr) | Stmt::Return(Some(expr)) => {
                out_view = Some(lower_sim_expr_seq(
                    &expr.node,
                    modulus,
                    honest_inputs,
                    &sample_set,
                    &locals,
                    &const_ints,
                )?);
            }
            Stmt::Expr(expr) => {
                if let Expr::Call { callee, args, .. } = &expr.node {
                    if matches!(&callee.node, Expr::Ident(name) if name == "output") {
                        let out_expr = if args.len() == 1 {
                            args[0].value.node.clone()
                        } else if args.len() == 2 {
                            Expr::Tuple(vec![args[0].value.clone(), args[1].value.clone()])
                        } else {
                            return Err("simulator `output` expects 1 or 2 arguments".to_string());
                        };
                        out_view = Some(lower_sim_expr_seq(
                            &out_expr,
                            modulus,
                            honest_inputs,
                            &sample_set,
                            &locals,
                            &const_ints,
                        )?);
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
    let sim_sample_var = sim_samples
        .first()
        .cloned()
        .ok_or_else(|| "simulator missing sampled variable".to_string())?;
    let sim_view = out_view.unwrap_or_else(|| SimExpr::WrongSimOp {
        tag: "missing_sim_output".to_string(),
    });
    Ok((q_sim, sim_sample_var, sim_view))
}

fn collect_raw_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            out.insert(n.clone());
        }
        Expr::Unary { expr: inner, .. } | Expr::Card(inner) | Expr::InlineSample(inner) => {
            collect_raw_expr_idents(&inner.node, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_raw_expr_idents(&lhs.node, out);
            collect_raw_expr_idents(&rhs.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_raw_expr_idents(&x.node, out);
            }
        }
        Expr::Call { callee, args, .. } => {
            collect_raw_expr_idents(&callee.node, out);
            for a in args {
                collect_raw_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_raw_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_raw_expr_idents(&base.node, out);
            collect_raw_expr_idents(&index.node, out);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_raw_expr_idents(&cond.node, out);
            collect_raw_expr_idents(&then_expr.node, out);
            collect_raw_expr_idents(&else_expr.node, out);
        }
        _ => {}
    }
}

fn expr_references_foreign_honest_input(
    expr: &Expr,
    party: &str,
    honest_inputs: &BTreeMap<String, String>,
) -> bool {
    let mut idents = BTreeSet::new();
    collect_raw_expr_idents(expr, &mut idents);
    idents
        .iter()
        .any(|id| honest_inputs.get(id).is_some_and(|owner| owner != party))
}

fn party_output_matches_delivery(
    party: &str,
    ev_name: &Option<String>,
    deliveries: &[FuncDelivery],
) -> bool {
    deliveries.iter().any(|del| {
        del.party == party
            && match (&del.event_name, ev_name) {
                (Some(want), Some(got)) => want == got,
                (None, _) => true,
                _ => false,
            }
    })
}

/// Collect local variables assigned by `party` that exist strictly to compute a declared
/// `deliver(party, ...)` output (and NEVER directly reference another party's honest input).
fn collect_delivery_only_vars(
    party: &str,
    proto_info: &ProtoViewInfo,
    deliveries: &[FuncDelivery],
    honest_inputs: &BTreeMap<String, String>,
) -> BTreeSet<String> {
    let Some(outputs) = proto_info.party_outputs.get(party) else {
        return BTreeSet::new();
    };
    let Some(raw_assigns) = proto_info.party_assigns_raw.get(party) else {
        return BTreeSet::new();
    };
    let mut local_map: BTreeMap<&str, &Expr> = BTreeMap::new();
    for (v, rhs) in raw_assigns {
        local_map.insert(v.as_str(), rhs);
    }

    let mut worklist: Vec<String> = Vec::new();
    for (ev_name, payload, _) in outputs {
        if party_output_matches_delivery(party, ev_name, deliveries)
            && !expr_references_foreign_honest_input(payload, party, honest_inputs)
        {
            let mut ids = BTreeSet::new();
            collect_raw_expr_idents(payload, &mut ids);
            worklist.extend(ids);
        }
    }

    let mut delivery_vars = BTreeSet::new();
    while let Some(var) = worklist.pop() {
        if let Some(&rhs) = local_map.get(var.as_str()) {
            if expr_references_foreign_honest_input(rhs, party, honest_inputs) {
                continue;
            }
            if delivery_vars.insert(var) {
                let mut deps = BTreeSet::new();
                collect_raw_expr_idents(rhs, &mut deps);
                worklist.extend(deps);
            }
        }
    }
    delivery_vars
}

/// DEEP-KRN-01 / DEEP-KRN-02 / RT3-1-1: Collect the UNION of ALL observed expressions for a
/// single corrupted party (received messages + sent messages + non-delivery local assignments +
/// undeclared outputs) — NEVER dropping `party_assigns_lowered` or `party_outputs_lowered` or
/// `sends_from_lowered` just because `sends_to_lowered` is non-empty!
fn collect_party_real_views(
    party: &str,
    party_idx: u64,
    proto_info: &ProtoViewInfo,
    deliveries: &[FuncDelivery],
    honest_inputs: &BTreeMap<String, String>,
) -> Vec<SimExpr> {
    let mut views: Vec<SimExpr> = Vec::new();
    let mut push_unique = |e: SimExpr| {
        if !views.contains(&e) {
            views.push(e);
        }
    };

    let owns_input = honest_inputs.values().any(|owner| owner == party);
    let sends_to = proto_info.sends_to_lowered.get(party);
    let has_sends_to = sends_to.is_some_and(|m| !m.is_empty());
    let sends_from = proto_info.sends_from_lowered.get(party);
    let indexed_name = format!("s{party_idx}");
    let delivery_vars = collect_delivery_only_vars(party, proto_info, deliveries, honest_inputs);

    // 1. Base transcript view:
    //    - All messages received by `party` (`-> party: msg`),
    //    - Otherwise `party`'s own indexed share (`s{party_idx}`) if present,
    //    - Otherwise all messages sent by `party` (`party -> ...: msg`).
    if let Some(msgs) = sends_to
        && !msgs.is_empty()
    {
        for m in msgs {
            push_unique(m.clone());
        }
    } else if let Some(assigns) = proto_info.party_assigns_lowered.get(party)
        && let Some((_, rhs)) = assigns.iter().rev().find(|(v, _)| v == &indexed_name)
    {
        push_unique(rhs.clone());
    } else if let Some(msgs) = sends_from
        && !msgs.is_empty()
    {
        for m in msgs {
            push_unique(m.clone());
        }
    }

    // 2. Union ANY messages sent by `party` when `party` also received messages (never drop!).
    if has_sends_to
        && let Some(msgs) = sends_from
    {
        for m in msgs {
            push_unique(m.clone());
        }
    }

    // 3. Union ALL local assignments in `party`'s block that are NOT purely computing a declared
    //    functionality delivery and NOT the dealer's own outgoing share generation.
    if let Some(assigns) = proto_info.party_assigns_lowered.get(party) {
        let raw_assigns = proto_info.party_assigns_raw.get(party);
        for (i, (var, lowered)) in assigns.iter().enumerate() {
            let raw_rhs = raw_assigns.and_then(|r| r.get(i)).map(|(_, e)| e);
            let refs_foreign = raw_rhs
                .is_some_and(|rhs| expr_references_foreign_honest_input(rhs, party, honest_inputs));
            if delivery_vars.contains(var) && !refs_foreign {
                continue;
            }
            let is_dealer_share_or_sent = owns_input
                && !has_sends_to
                && !refs_foreign
                && (var == &indexed_name
                    || sends_from.is_some_and(|sf| sf.contains(lowered)));
            if is_dealer_share_or_sent {
                continue;
            }
            push_unique(lowered.clone());
        }
    }

    // 4. Union ALL protocol `output` payloads on `party` that are NOT legitimate declared
    //    functionality deliveries (e.g., catches `P2: output secret` with non-zero TVD!).
    if let Some(outputs_lowered) = proto_info.party_outputs_lowered.get(party) {
        let raw_outputs = proto_info.party_outputs.get(party);
        for (i, (ev_name, lowered_out)) in outputs_lowered.iter().enumerate() {
            let raw_payload = raw_outputs.and_then(|ro| ro.get(i)).map(|(_, p, _)| p);
            let refs_foreign = raw_payload
                .is_some_and(|p| expr_references_foreign_honest_input(p, party, honest_inputs));
            if party_output_matches_delivery(party, ev_name, deliveries) && !refs_foreign {
                continue;
            }
            push_unique(lowered_out.clone());
        }
    }

    views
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HybridEncryptProv {
    Pk,
    Msg,
    EncapsPair(usize),
    CKem(usize),
    Ss(usize),
    DemCt(usize),
    MatchedCt(usize),
    MismatchedCt,
    Other,
}

fn eval_hybrid_encrypt_prov(
    expr: &Expr,
    dem_var: &str,
    prov_env: &BTreeMap<String, HybridEncryptProv>,
) -> HybridEncryptProv {
    match expr {
        Expr::Ident(v) => prov_env.get(v).copied().unwrap_or(HybridEncryptProv::Other),
        Expr::Call { callee, args, .. } => {
            if let Expr::Field { base, field } = &callee.node
                && matches!(&base.node, Expr::Ident(obj) if obj == dem_var)
                && field == "encrypt"
                && args.len() == 2
                && let Ok((k_expr, m_expr)) = order_prf_call_args(args)
            {
                let kp = eval_hybrid_encrypt_prov(&k_expr.node, dem_var, prov_env);
                let mp = eval_hybrid_encrypt_prov(&m_expr.node, dem_var, prov_env);
                if let (HybridEncryptProv::Ss(id), HybridEncryptProv::Msg) = (kp, mp) {
                    return HybridEncryptProv::DemCt(id);
                }
            }
            HybridEncryptProv::Other
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = eval_hybrid_encrypt_prov(&elems[0].node, dem_var, prov_env);
            let b = eval_hybrid_encrypt_prov(&elems[1].node, dem_var, prov_env);
            match (a, b) {
                (HybridEncryptProv::CKem(id1), HybridEncryptProv::DemCt(id2)) if id1 == id2 => {
                    HybridEncryptProv::MatchedCt(id1)
                }
                (HybridEncryptProv::CKem(_), HybridEncryptProv::DemCt(_)) => {
                    HybridEncryptProv::MismatchedCt
                }
                _ => HybridEncryptProv::Other,
            }
        }
        _ => HybridEncryptProv::Other,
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
    if params[0].name == params[1].name {
        return HybridExpr::WrongHybridOp {
            tag: "duplicate_encrypt_params".to_string(),
        };
    }
    let mut env: BTreeMap<String, HybridExpr> = BTreeMap::new();
    let mut prov_env: BTreeMap<String, HybridEncryptProv> = BTreeMap::new();
    let p0 = params[0].name.as_str();
    let p1 = params[1].name.as_str();
    let pk_role = roles
        .get("pk")
        .or_else(|| roles.get("key"))
        .or_else(|| roles.get("public_key"));
    let msg_role = roles
        .get("msg")
        .or_else(|| roles.get("m"))
        .or_else(|| roles.get("plaintext"));
    if pk_role.is_some_and(|r| r != p0) || msg_role.is_some_and(|r| r != p1) {
        return HybridExpr::WrongHybridOp {
            tag: "roles_contradict_positional_order".to_string(),
        };
    }
    let (pk_param, m_param) = (p0, p1);
    env.insert(pk_param.to_string(), HybridExpr::KemPk);
    env.insert(m_param.to_string(), HybridExpr::PlainMsg);
    prov_env.insert(pk_param.to_string(), HybridEncryptProv::Pk);
    prov_env.insert(m_param.to_string(), HybridEncryptProv::Msg);

    let mut ret_expr: Option<HybridExpr> = None;
    let mut next_encaps_id = 0usize;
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
                // Tuple destructuring of a prior `pair <- K.encaps(pk)` preserving call-site ID.
                if let (Pattern::Tuple(pats), Expr::Ident(src)) = (pattern, &source.node)
                    && pats.len() == 2
                    && let Some(HybridEncryptProv::EncapsPair(eid)) = prov_env.get(src).copied()
                {
                    if let (Pattern::Ident(c_kem), Pattern::Ident(ss)) = (&pats[0], &pats[1]) {
                        if c_kem == ss {
                            return HybridExpr::WrongHybridOp {
                                tag: "kem_encaps_duplicate_binding".to_string(),
                            };
                        }
                        env.insert(c_kem.clone(), HybridExpr::KemCt);
                        env.insert(ss.clone(), HybridExpr::KemSsReal);
                        prov_env.insert(c_kem.clone(), HybridEncryptProv::CKem(eid));
                        prov_env.insert(ss.clone(), HybridEncryptProv::Ss(eid));
                        continue;
                    }
                    return HybridExpr::WrongHybridOp {
                        tag: "kem_encaps_bad_destructure".to_string(),
                    };
                }

                // Check for `(c_kem, ss) <- K.encaps(pk)` (or `pair <- K.encaps(pk)`)
                if let Expr::Call { callee, args, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && matches!(&base.node, Expr::Ident(obj) if obj == kem_var)
                    && field == "encaps"
                {
                    // AUD-KRN-10 / RT2-1-3: Enforce single K.encaps invocation AND track unique
                    // call-site provenance ID so mismatched `(c_kem1, D.encrypt(ss2, m))` is
                    // structurally impossible!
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
                    next_encaps_id += 1;
                    let eid = next_encaps_id;
                    match pattern {
                        Pattern::Tuple(pats) if pats.len() == 2 => {
                            let Pattern::Ident(c_kem) = &pats[0] else {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_bad_ct_pattern".to_string(),
                                };
                            };
                            let Pattern::Ident(ss) = &pats[1] else {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_bad_ss_pattern".to_string(),
                                };
                            };
                            if c_kem == ss {
                                return HybridExpr::WrongHybridOp {
                                    tag: "kem_encaps_duplicate_binding".to_string(),
                                };
                            }
                            env.insert(c_kem.clone(), HybridExpr::KemCt);
                            env.insert(ss.clone(), HybridExpr::KemSsReal);
                            prov_env.insert(c_kem.clone(), HybridEncryptProv::CKem(eid));
                            prov_env.insert(ss.clone(), HybridEncryptProv::Ss(eid));
                            continue;
                        }
                        Pattern::Ident(pair_var) => {
                            env.insert(
                                pair_var.clone(),
                                HybridExpr::WrongHybridOp {
                                    tag: "raw_encaps_pair".to_string(),
                                },
                            );
                            prov_env.insert(pair_var.clone(), HybridEncryptProv::EncapsPair(eid));
                            continue;
                        }
                        _ => {
                            return HybridExpr::WrongHybridOp {
                                tag: "kem_encaps_bad_destructure".to_string(),
                            };
                        }
                    }
                }

                let prov = eval_hybrid_encrypt_prov(&source.node, dem_var, &prov_env);
                let lowered =
                    lower_hybrid_expr_ast(&source.node, dem_var, &env, &mut dem_encrypt_calls);
                match pattern {
                    Pattern::Ident(var) => {
                        env.insert(var.clone(), lowered);
                        prov_env.insert(var.clone(), prov);
                    }
                    other => {
                        return HybridExpr::WrongHybridOp {
                            tag: format!("unsupported_pattern:{other:?}"),
                        };
                    }
                }
            }
            Stmt::Return(Some(expr)) | Stmt::Expr(expr) => {
                let prov = eval_hybrid_encrypt_prov(&expr.node, dem_var, &prov_env);
                if prov == HybridEncryptProv::MismatchedCt {
                    return HybridExpr::WrongHybridOp {
                        tag: "mismatched_kem_encaps_provenance".to_string(),
                    };
                }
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HybridKeygenVal {
    Pk(usize),
    Sk(usize),
    Pair(usize),
}

/// DEEP-KRN-04 / RT2-1-3: Validate `HybridPKE.keygen()` delegates to `K.keygen()` and returns
/// a matched `(pk, sk)` pair from the SAME `K.keygen()` call (rejects `(pk1, sk2)` from two
/// independent `K.keygen()` calls, `(sk, sk)`, or constant keys).
fn validate_hybrid_keygen(body: &[Spanned<Stmt>], kem_var: &str) -> Result<(), String> {
    let mut env: BTreeMap<String, HybridKeygenVal> = BTreeMap::new();
    let mut next_kg_id = 0usize;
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
                // Support tuple destructuring `(pk, sk) = pair` preserving keygen call-site ID.
                if let (Pattern::Tuple(ps), Expr::Ident(src)) = (pattern, &source.node)
                    && ps.len() == 2
                    && let Some(HybridKeygenVal::Pair(id)) = env.get(src).copied()
                {
                    if let (Pattern::Ident(pk), Pattern::Ident(sk)) = (&ps[0], &ps[1]) {
                        if pk == sk {
                            return Err(
                                "HybridPKE keygen tuple pattern must bind distinct `(pk, sk)` identifiers"
                                    .to_string(),
                            );
                        }
                        env.insert(pk.clone(), HybridKeygenVal::Pk(id));
                        env.insert(sk.clone(), HybridKeygenVal::Sk(id));
                        continue;
                    }
                    return Err("HybridPKE keygen tuple pattern must bind identifiers".to_string());
                }
                // Support pure variable alias preserving call-site ID.
                if let (Pattern::Ident(dst), Expr::Ident(src)) = (pattern, &source.node)
                    && let Some(&val) = env.get(src)
                {
                    env.insert(dst.clone(), val);
                    continue;
                }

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
                next_kg_id += 1;
                let id = next_kg_id;
                match pattern {
                    Pattern::Tuple(ps) if ps.len() == 2 => {
                        if let (Pattern::Ident(pk), Pattern::Ident(sk)) = (&ps[0], &ps[1]) {
                            if pk == sk {
                                return Err(
                                    "HybridPKE keygen tuple pattern must bind distinct `(pk, sk)` identifiers"
                                        .to_string(),
                                );
                            }
                            env.insert(pk.clone(), HybridKeygenVal::Pk(id));
                            env.insert(sk.clone(), HybridKeygenVal::Sk(id));
                        } else {
                            return Err("HybridPKE keygen tuple pattern must bind identifiers".to_string());
                        }
                    }
                    Pattern::Ident(pair) => {
                        env.insert(pair.clone(), HybridKeygenVal::Pair(id));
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
                Expr::Ident(v) if matches!(env.get(v), Some(HybridKeygenVal::Pair(_))) => {
                    ret_ok = true;
                }
                Expr::Tuple(elems) if elems.len() == 2 => {
                    let a = match &elems[0].node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    let b = match &elems[1].node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    if let (Some(HybridKeygenVal::Pk(id1)), Some(HybridKeygenVal::Sk(id2))) = (a, b)
                        && id1 == id2
                    {
                        ret_ok = true;
                    } else {
                        return Err(format!(
                            "HybridPKE keygen must return matched `(pk, sk)` from the same `{kem_var}.keygen()` call, found `{}`",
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HybridDecryptVal {
    Sk,
    Ciphertext(usize),
    CKem(usize),
    CDem(usize),
    Ss { ct_id: usize },
    Pt { ct_id: usize },
}

/// DEEP-KRN-04 / RT2-1-3: Validate `HybridPKE.decrypt(sk, c)` unpacks `(c_kem, c_dem) = c`
/// from the input ciphertext tuple, runs `ss = K.decaps(sk, c_kem)`, and returns
/// `D.decrypt(ss, c_dem)` using the matching `ss` and `c_dem` from that same tuple.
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
    if params[0].name == params[1].name {
        return Err("HybridPKE decrypt parameters `(sk, c)` must be distinct".to_string());
    }
    let mut env: BTreeMap<String, HybridDecryptVal> = BTreeMap::new();
    env.insert(params[0].name.clone(), HybridDecryptVal::Sk);
    env.insert(params[1].name.clone(), HybridDecryptVal::Ciphertext(0));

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
                    && let Some(HybridDecryptVal::Ciphertext(ct_id)) = env.get(src).copied()
                {
                    if let (Pattern::Ident(ck), Pattern::Ident(cd)) = (&ps[0], &ps[1]) {
                        if ck == cd {
                            return Err(
                                "HybridPKE decrypt ciphertext unpack must bind distinct `(c_kem, c_dem)`"
                                    .to_string(),
                            );
                        }
                        env.insert(ck.clone(), HybridDecryptVal::CKem(ct_id));
                        env.insert(cd.clone(), HybridDecryptVal::CDem(ct_id));
                        continue;
                    }
                }
                if let (Pattern::Ident(dst), Expr::Ident(src)) = (pattern, &value.node)
                    && let Some(&val) = env.get(src)
                {
                    env.insert(dst.clone(), val);
                    continue;
                }
                if let (Pattern::Ident(dst), Expr::Call { callee, args, .. }) =
                    (pattern, &value.node)
                    && let Expr::Field { base, field } = &callee.node
                    && let Expr::Ident(obj) = &base.node
                {
                    if obj == kem_var && field == "decaps" && args.len() == 2 {
                        let a0 = match &args[0].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        let a1 = match &args[1].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        if let (Some(HybridDecryptVal::Sk), Some(HybridDecryptVal::CKem(ct_id))) =
                            (a0, a1)
                        {
                            env.insert(dst.clone(), HybridDecryptVal::Ss { ct_id });
                            continue;
                        }
                        return Err(format!(
                            "HybridPKE decrypt must call `{kem_var}.decaps(sk, c_kem)`"
                        ));
                    }
                    if obj == dem_var && field == "decrypt" && args.len() == 2 {
                        let a0 = match &args[0].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        let a1 = match &args[1].value.node {
                            Expr::Ident(v) => env.get(v).copied(),
                            _ => None,
                        };
                        if let (
                            Some(HybridDecryptVal::Ss { ct_id: id1 }),
                            Some(HybridDecryptVal::CDem(id2)),
                        ) = (a0, a1)
                            && id1 == id2
                        {
                            env.insert(dst.clone(), HybridDecryptVal::Pt { ct_id: id1 });
                            continue;
                        }
                        return Err(format!(
                            "HybridPKE decrypt must call `{dem_var}.decrypt(ss, c_dem)` using matched `(ss, c_dem)`"
                        ));
                    }
                }
                return Err(format!(
                    "unsupported assignment in HybridPKE decrypt: `{}`",
                    format_expr_compact(&value.node)
                ));
            }
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Ident(v) if env.get(v) == Some(&HybridDecryptVal::Pt { ct_id: 0 }) => {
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
                    let a0 = match &args[0].value.node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    let a1 = match &args[1].value.node {
                        Expr::Ident(v) => env.get(v).copied(),
                        _ => None,
                    };
                    if let (
                        Some(HybridDecryptVal::Ss { ct_id: id1 }),
                        Some(HybridDecryptVal::CDem(id2)),
                    ) = (a0, a1)
                        && id1 == id2
                    {
                        ret_ok = true;
                    } else {
                        return Err(format!(
                            "HybridPKE decrypt must return `{dem_var}.decrypt(ss, c_dem)` using matched `(ss, c_dem)`"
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

/// G1: Reject custom `assumption Foo(...): game Real: ... game Ideal: ...` whose `Real` and
/// `Ideal` games are span-free structurally identical (NEVER `format!("{:?}", s.node)` on
/// `Spanned` ASTs!).
fn assumption_is_trivially_vacuous(decls: &[&Spanned<TopDecl>], assump_base: &str) -> bool {
    let want_norm = normalize_assumption_name(assump_base);
    for d in decls {
        if let TopDecl::Assumption { name, games, .. } = &d.node {
            if normalize_assumption_name(name) == want_norm {
                match extract_assumption_real_ideal(games) {
                    Ok((Some(rb), Some(ib))) => {
                        if stmts_eq_ignore_span(rb, ib) {
                            return true;
                        }
                    }
                    Err(_) => {
                        // Opus R2-2: Duplicate game names inside an assumption fail closed!
                        return true;
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DemMsgChoice {
    Msg0,
    Msg1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DemGameVal {
    Key(usize),
    FreshBits(usize),
    Msg0(usize),
    Msg1(usize),
    Enc {
        key_id: usize,
        choose_id: usize,
        msg_kind: DemMsgChoice,
    },
    UniformCt(usize),
    NonChallenge,
    Guess {
        ct_prov: Box<DemGameVal>,
        chose_before_guess: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DemGameChallengeKind {
    EncryptMsg0,
    EncryptMsg1,
    UniformRandom,
}

/// RT2-1-1: SSA per-variable value-provenance checker for local DEM assumptions (`OT_IND(D)`).
/// Every variable's provenance is captured immutably at call sites (`A.choose()`, `D.encrypt()`,
/// `A.guess()`), so dead post-guess `D.encrypt(k, m0/m1)` or variable overwrites can NEVER
/// retroactively alter the returned adversary guess provenance!
fn validate_dem_ind_game(
    game_name: &str,
    dem_param: &str,
    adv_param: &str,
    body: &[Spanned<Stmt>],
    decls: &[&Spanned<TopDecl>],
) -> Result<DemGameChallengeKind, String> {
    let mut env: BTreeMap<String, DemGameVal> = BTreeMap::new();
    let mut next_id = 0usize;
    let mut has_choose = false;
    let mut leaked_key_ids: BTreeSet<usize> = BTreeSet::new();
    let mut used_as_enc_key_ids: BTreeSet<usize> = BTreeSet::new();
    let mut returned_kind: Option<DemGameChallengeKind> = None;

    for sp in body {
        if returned_kind.is_some() {
            return Err(format!(
                "DEM assumption game `{game_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            Stmt::Sample {
                pattern: Pattern::Ident(v),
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
                };
                if bits.is_some_and(|b| b >= 128) {
                    next_id += 1;
                    env.insert(v.clone(), DemGameVal::FreshBits(next_id));
                } else if matches!(
                    &dist.node,
                    Expr::Field { base, field }
                        if matches!(&base.node, Expr::Ident(o) if o == dem_param)
                            && matches!(field.as_str(), "Key" | "KeySpace")
                ) {
                    next_id += 1;
                    env.insert(v.clone(), DemGameVal::Key(next_id));
                } else if matches!(
                    &dist.node,
                    Expr::Field { base, field }
                        if matches!(&base.node, Expr::Ident(o) if o == dem_param)
                            && matches!(field.as_str(), "Ciphertext" | "CtSpace")
                ) {
                    next_id += 1;
                    env.insert(v.clone(), DemGameVal::UniformCt(next_id));
                } else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` sample must be `Bits(n)` with n >= 128 (or `{dem_param}.Key`), found `{}`",
                        format_expr_compact(&dist.node)
                    ));
                }
            }
            Stmt::Recv {
                pattern, source, ..
            }
            | Stmt::Assign {
                pattern,
                value: source,
                ..
            } => {
                // Pure alias binding preserves immutable SSA provenance.
                if let (Pattern::Ident(dst), Expr::Ident(src)) = (pattern, &source.node) {
                    let val = env
                        .get(src)
                        .cloned()
                        .unwrap_or(DemGameVal::NonChallenge);
                    env.insert(dst.clone(), val);
                    continue;
                }
                let Expr::Call { callee, args, .. } = &source.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` has unsupported statement `{}`",
                        format_expr_compact(&source.node)
                    ));
                };
                let Expr::Field { base, field } = &callee.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` expects method call, found `{}`",
                        format_expr_compact(&source.node)
                    ));
                };
                let Expr::Ident(obj) = &base.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` expects identifier receiver"
                    ));
                };
                if obj == dem_param && field == "keygen" && args.is_empty() {
                    if let Pattern::Ident(v) = pattern {
                        next_id += 1;
                        env.insert(v.clone(), DemGameVal::Key(next_id));
                    } else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` keygen must bind identifier"
                        ));
                    }
                } else if obj == adv_param && field == "choose" {
                    if !args.is_empty() {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{adv_param}.choose()` must take 0 arguments (cannot leak secret key)"
                        ));
                    }
                    match pattern {
                        Pattern::Tuple(ps) if ps.len() == 2 => {
                            if let (Pattern::Ident(m0), Pattern::Ident(m1)) = (&ps[0], &ps[1]) {
                                if m0 == m1 {
                                    return Err(format!(
                                        "DEM assumption game `{game_name}` `{adv_param}.choose()` must bind two distinct messages"
                                    ));
                                }
                                next_id += 1;
                                let cid = next_id;
                                env.insert(m0.clone(), DemGameVal::Msg0(cid));
                                env.insert(m1.clone(), DemGameVal::Msg1(cid));
                                has_choose = true;
                            } else {
                                return Err(format!(
                                    "DEM assumption game `{game_name}` `{adv_param}.choose()` must bind message identifiers"
                                ));
                            }
                        }
                        _ => {
                            return Err(format!(
                                "DEM assumption game `{game_name}` `{adv_param}.choose()` must return `(m0, m1)`"
                            ));
                        }
                    }
                } else if obj == dem_param && field == "encrypt" && args.len() == 2 {
                    let Pattern::Ident(cv) = pattern else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{dem_param}.encrypt` must bind ciphertext identifier"
                        ));
                    };
                    let key_id = match &args[0].value.node {
                        Expr::Ident(k) => match env.get(k) {
                            Some(DemGameVal::Key(kid)) | Some(DemGameVal::FreshBits(kid)) => {
                                Some(*kid)
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    let Some(kid) = key_id else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{dem_param}.encrypt` must use a freshly sampled `>= 128`-bit key"
                        ));
                    };
                    used_as_enc_key_ids.insert(kid);
                    let enc_val = match &args[1].value.node {
                        Expr::Ident(m) => match env.get(m) {
                            Some(DemGameVal::Msg0(cid)) => DemGameVal::Enc {
                                key_id: kid,
                                choose_id: *cid,
                                msg_kind: DemMsgChoice::Msg0,
                            },
                            Some(DemGameVal::Msg1(cid)) => DemGameVal::Enc {
                                key_id: kid,
                                choose_id: *cid,
                                msg_kind: DemMsgChoice::Msg1,
                            },
                            _ => DemGameVal::NonChallenge,
                        },
                        _ => DemGameVal::NonChallenge,
                    };
                    env.insert(cv.clone(), enc_val);
                } else if obj == adv_param && matches!(field.as_str(), "guess" | "distinguish") {
                    if args.len() != 1 {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{adv_param}.{field}` expects 1 ciphertext argument"
                        ));
                    }
                    let Pattern::Ident(gv) = pattern else {
                        return Err(format!(
                            "DEM assumption game `{game_name}` `{adv_param}.{field}` must bind guess identifier"
                        ));
                    };
                    // Capture argument's SSA provenance AT THIS EXACT CALL SITE!
                    let arg_prov = match &args[0].value.node {
                        Expr::Ident(v) => match env.get(v) {
                            Some(DemGameVal::FreshBits(id)) => {
                                leaked_key_ids.insert(*id);
                                if used_as_enc_key_ids.contains(id) {
                                    DemGameVal::NonChallenge
                                } else {
                                    DemGameVal::UniformCt(*id)
                                }
                            }
                            Some(DemGameVal::Key(id)) => {
                                leaked_key_ids.insert(*id);
                                DemGameVal::NonChallenge
                            }
                            Some(other) => other.clone(),
                            None => DemGameVal::NonChallenge,
                        },
                        _ => DemGameVal::NonChallenge,
                    };
                    env.insert(
                        gv.clone(),
                        DemGameVal::Guess {
                            ct_prov: Box::new(arg_prov),
                            chose_before_guess: has_choose,
                        },
                    );
                } else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` has unsupported call `{obj}.{field}(...)`"
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                let Expr::Ident(ret_var) = &expr.node else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` must return adversary guess variable, found `{}`",
                        format_expr_compact(&expr.node)
                    ));
                };
                let Some(DemGameVal::Guess {
                    ct_prov,
                    chose_before_guess,
                }) = env.get(ret_var)
                else {
                    return Err(format!(
                        "DEM assumption game `{game_name}` returns `{ret_var}` which is not an adversary guess from `{adv_param}.guess(c)`"
                    ));
                };
                if !*chose_before_guess {
                    return Err(format!(
                        "DEM assumption game `{game_name}` calls `{adv_param}.guess(...)` before `{adv_param}.choose()`"
                    ));
                }
                let kind = match ct_prov.as_ref() {
                    DemGameVal::Enc {
                        key_id,
                        msg_kind,
                        ..
                    } => {
                        if leaked_key_ids.contains(key_id) {
                            return Err(format!(
                                "DEM assumption game `{game_name}` leaked its encryption key to `{adv_param}`"
                            ));
                        }
                        match msg_kind {
                            DemMsgChoice::Msg0 => DemGameChallengeKind::EncryptMsg0,
                            DemMsgChoice::Msg1 => DemGameChallengeKind::EncryptMsg1,
                        }
                    }
                    DemGameVal::UniformCt(_) => DemGameChallengeKind::UniformRandom,
                    _ => {
                        return Err(format!(
                            "DEM assumption game `{game_name}` passed non-challenge ciphertext to `{adv_param}.guess(...)` (must be `{dem_param}.encrypt(k, m0/m1)` or fresh uniform `Bits(>=128)`)"
                        ));
                    }
                };
                returned_kind = Some(kind);
            }
            other => {
                return Err(format!(
                    "unsupported statement in DEM assumption game `{game_name}`: {other:?}"
                ));
            }
        }
    }

    returned_kind.ok_or_else(|| {
        format!("DEM assumption game `{game_name}` missing return statement")
    })
}

/// G1 / RT2-1-1: Semantically validate any locally-declared DEM assumption (e.g. `assumption OT_IND(D):`).
fn validate_local_dem_assumption(
    decls: &[&Spanned<TopDecl>],
    dem_base: &str,
) -> Result<(), String> {
    let want_norm = normalize_assumption_name(dem_base);
    for d in decls {
        if let TopDecl::Assumption {
            name,
            params,
            body,
            games,
            ..
        } = &d.node
        {
            if normalize_assumption_name(name) != want_norm {
                continue;
            }
            if !body.is_empty() {
                return Err(format!(
                    "local DEM assumption `{name}` has unexpected top-level body statements"
                ));
            }
            let dem_param = params
                .first()
                .map(|p| p.name.as_str())
                .ok_or_else(|| format!("local DEM assumption `{name}` missing DEM parameter"))?;
            let mut seen_game_names: BTreeSet<String> = BTreeSet::new();
            let mut real_game: Option<(&str, &[Spanned<Stmt>])> = None;
            let mut ideal_game: Option<(&str, &[Spanned<Stmt>])> = None;
            for g in games {
                if let TopDecl::Game {
                    name: gname,
                    params: gparams,
                    body: gbody,
                    ..
                } = &g.node
                {
                    let low = gname.to_ascii_lowercase();
                    if !seen_game_names.insert(low.clone()) {
                        return Err(format!(
                            "local DEM assumption `{name}` declares duplicate game `{gname}` (case-insensitive collision)"
                        ));
                    }
                    let adv = gparams
                        .first()
                        .map(|p| p.name.as_str())
                        .unwrap_or("A");
                    if low == "real" {
                        real_game = Some((adv, gbody.as_slice()));
                    } else if low == "ideal" {
                        ideal_game = Some((adv, gbody.as_slice()));
                    }
                }
            }
            let (Some((r_adv, r_body)), Some((i_adv, i_body))) = (real_game, ideal_game) else {
                return Err(format!(
                    "local DEM assumption `{name}` must define both `game Real` and `game Ideal`"
                ));
            };
            if stmts_eq_ignore_span(r_body, i_body) {
                return Err(format!(
                    "local DEM assumption `{name}` is vacuous (`Real` and `Ideal` games are identical)"
                ));
            }
            let r_kind = validate_dem_ind_game("Real", dem_param, r_adv, r_body, decls)?;
            let i_kind = validate_dem_ind_game("Ideal", dem_param, i_adv, i_body, decls)?;
            let distinguishes = matches!(
                (r_kind, i_kind),
                (
                    DemGameChallengeKind::EncryptMsg0,
                    DemGameChallengeKind::EncryptMsg1
                ) | (
                    DemGameChallengeKind::EncryptMsg1,
                    DemGameChallengeKind::EncryptMsg0
                ) | (
                    DemGameChallengeKind::EncryptMsg0 | DemGameChallengeKind::EncryptMsg1,
                    DemGameChallengeKind::UniformRandom
                ) | (
                    DemGameChallengeKind::UniformRandom,
                    DemGameChallengeKind::EncryptMsg0 | DemGameChallengeKind::EncryptMsg1
                )
            );
            if !distinguishes {
                return Err(format!(
                    "local DEM assumption `{name}` does not distinguish `D.encrypt(k, m0)` from `D.encrypt(k, m1)` (or uniform random)"
                ));
            }
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KemGameSsKind {
    Real,
    Random,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KemGameVal {
    Pk(usize),
    Sk(usize),
    CKem { keygen_id: usize, encaps_id: usize },
    SsReal { keygen_id: usize, encaps_id: usize },
    SsRand(usize),
    Out { ss_kind: KemGameSsKind },
    Other,
}

/// G1 / RT2-1-1: Semantically validate any locally-declared KEM assumption (e.g. local
/// `assumption IND_CPA(K)` shadowing stdlib `IND_CPA`) using SSA call-site provenance tracking.
/// Rejects vacuous `return false`, dead post-guess `K.encaps`/`Sample`, and mismatched
/// `(pk1, c_kem2, ss)` tuples!
fn validate_local_kem_assumption(
    decls: &[&Spanned<TopDecl>],
    kem_base: &str,
) -> Result<(), String> {
    check_no_invalid_stdlib_notion_shadowing(decls, kem_base)?;
    let want_norm = normalize_assumption_name(kem_base);
    for d in decls {
        if let TopDecl::Assumption {
            name,
            params,
            body,
            games,
            ..
        } = &d.node
        {
            if normalize_assumption_name(name) != want_norm {
                continue;
            }
            if !body.is_empty() {
                return Err(format!(
                    "local KEM assumption `{name}` shadows stdlib `{kem_base}` with unexpected body statements"
                ));
            }
            let kem_param = params
                .first()
                .map(|p| p.name.as_str())
                .ok_or_else(|| format!("local KEM assumption `{name}` missing KEM parameter"))?;
            let mut seen_game_names: BTreeSet<String> = BTreeSet::new();
            let mut real_game: Option<(&str, &[Spanned<Stmt>])> = None;
            let mut ideal_game: Option<(&str, &[Spanned<Stmt>])> = None;
            for g in games {
                if let TopDecl::Game {
                    name: gname,
                    params: gparams,
                    body: gbody,
                    ..
                } = &g.node
                {
                    let low = gname.to_ascii_lowercase();
                    if !seen_game_names.insert(low.clone()) {
                        return Err(format!(
                            "local KEM assumption `{name}` declares duplicate game `{gname}` (case-insensitive collision)"
                        ));
                    }
                    let adv = gparams
                        .first()
                        .map(|p| p.name.as_str())
                        .unwrap_or("A");
                    if low == "real" {
                        real_game = Some((adv, gbody.as_slice()));
                    } else if low == "ideal" {
                        ideal_game = Some((adv, gbody.as_slice()));
                    }
                }
            }
            let (Some((r_adv, r_body)), Some((i_adv, i_body))) = (real_game, ideal_game) else {
                return Err(format!(
                    "local KEM assumption `{name}` shadows stdlib `{kem_base}` without both `Real` and `Ideal` games"
                ));
            };
            if stmts_eq_ignore_span(r_body, i_body) {
                return Err(format!(
                    "local KEM assumption `{name}` shadows stdlib `{kem_base}` with identical vacuous `Real`/`Ideal` games"
                ));
            }

            let check_kem_game =
                |gname: &str, adv: &str, stmts: &[Spanned<Stmt>]| -> Result<KemGameSsKind, String> {
                    let mut env: BTreeMap<String, KemGameVal> = BTreeMap::new();
                    let mut next_id = 0usize;
                    let mut returned_kind: Option<KemGameSsKind> = None;

                    for sp in stmts {
                        if returned_kind.is_some() {
                            return Err(format!(
                                "local KEM assumption `{name}.{gname}` has unreachable statement after return"
                            ));
                        }
                        match &sp.node {
                            Stmt::Sample {
                                pattern: Pattern::Ident(v),
                                dist,
                            } => {
                                let valid_ss_dist = match &dist.node {
                                    Expr::Call { callee, args, .. }
                                        if matches!(&callee.node, Expr::Ident(n) if n == "Bits")
                                            && args.len() == 1 =>
                                    {
                                        eval_const_bits_expr(&args[0].value.node, decls)
                                            .is_some_and(|b| b >= 128)
                                    }
                                    Expr::Field { base, field }
                                        if matches!(&base.node, Expr::Ident(o) if o == kem_param)
                                            && matches!(field.as_str(), "SharedSecret" | "Key") =>
                                    {
                                        true
                                    }
                                    _ => false,
                                };
                                if !valid_ss_dist {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` samples invalid shared-secret distribution `{}`",
                                        format_expr_compact(&dist.node)
                                    ));
                                }
                                next_id += 1;
                                env.insert(v.clone(), KemGameVal::SsRand(next_id));
                            }
                            Stmt::Recv {
                                pattern, source, ..
                            }
                            | Stmt::Assign {
                                pattern,
                                value: source,
                                ..
                            } => {
                                if let (Pattern::Ident(dst), Expr::Ident(src)) =
                                    (pattern, &source.node)
                                {
                                    let val = env.get(src).copied().unwrap_or(KemGameVal::Other);
                                    env.insert(dst.clone(), val);
                                    continue;
                                }
                                let Expr::Call { callee, args, .. } = &source.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` has unsupported statement"
                                    ));
                                };
                                let Expr::Field { base, field } = &callee.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` expects method call"
                                    ));
                                };
                                let Expr::Ident(obj) = &base.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` expects ident receiver"
                                    ));
                                };
                                if obj == kem_param && field == "keygen" && args.is_empty() {
                                    if let Pattern::Tuple(ps) = pattern
                                        && ps.len() == 2
                                        && let Pattern::Ident(pk) = &ps[0]
                                    {
                                        next_id += 1;
                                        let kg_id = next_id;
                                        env.insert(pk.clone(), KemGameVal::Pk(kg_id));
                                        if let Pattern::Ident(sk) = &ps[1] {
                                            if sk == pk {
                                                return Err(format!(
                                                    "local KEM assumption `{name}.{gname}` `{kem_param}.keygen()` must bind distinct `(pk, sk)`"
                                                ));
                                            }
                                            env.insert(sk.clone(), KemGameVal::Sk(kg_id));
                                        }
                                    } else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{kem_param}.keygen()` must bind `(pk, sk)`"
                                        ));
                                    }
                                } else if obj == kem_param
                                    && matches!(field.as_str(), "encaps" | "encapsulate")
                                    && args.len() == 1
                                {
                                    let Some(KemGameVal::Pk(kg_id)) = (match &args[0].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    }) else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{kem_param}.{field}` must pass `pk` from `{kem_param}.keygen()`"
                                        ));
                                    };
                                    if let Pattern::Tuple(ps) = pattern
                                        && ps.len() == 2
                                        && let (Pattern::Ident(ck), Pattern::Ident(ss)) =
                                            (&ps[0], &ps[1])
                                        && ck != ss
                                    {
                                        next_id += 1;
                                        let enc_id = next_id;
                                        env.insert(
                                            ck.clone(),
                                            KemGameVal::CKem {
                                                keygen_id: kg_id,
                                                encaps_id: enc_id,
                                            },
                                        );
                                        env.insert(
                                            ss.clone(),
                                            KemGameVal::SsReal {
                                                keygen_id: kg_id,
                                                encaps_id: enc_id,
                                            },
                                        );
                                    } else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{kem_param}.{field}` must bind distinct `(c_kem, ss)`"
                                        ));
                                    }
                                } else if obj == adv
                                    && matches!(field.as_str(), "distinguish" | "guess")
                                    && args.len() == 3
                                {
                                    let Pattern::Ident(ov) = pattern else {
                                        return Err(format!(
                                            "local KEM assumption `{name}.{gname}` `{adv}.{field}` must bind output identifier"
                                        ));
                                    };
                                    let a0 = match &args[0].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    };
                                    let a1 = match &args[1].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    };
                                    let a2 = match &args[2].value.node {
                                        Expr::Ident(v) => env.get(v).copied(),
                                        _ => None,
                                    };
                                    let out_val = match (a0, a1, a2) {
                                        (
                                            Some(KemGameVal::Pk(kg0)),
                                            Some(KemGameVal::CKem {
                                                keygen_id: kg1,
                                                encaps_id: enc1,
                                            }),
                                            Some(KemGameVal::SsReal {
                                                keygen_id: kg2,
                                                encaps_id: enc2,
                                            }),
                                        ) if kg0 == kg1 && kg0 == kg2 && enc1 == enc2 => {
                                            KemGameVal::Out {
                                                ss_kind: KemGameSsKind::Real,
                                            }
                                        }
                                        (
                                            Some(KemGameVal::Pk(kg0)),
                                            Some(KemGameVal::CKem { keygen_id: kg1, .. }),
                                            Some(KemGameVal::SsRand(_)),
                                        ) if kg0 == kg1 => KemGameVal::Out {
                                            ss_kind: KemGameSsKind::Random,
                                        },
                                        _ => KemGameVal::Other,
                                    };
                                    env.insert(ov.clone(), out_val);
                                } else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` has unsupported call `{obj}.{field}(...)`"
                                    ));
                                }
                            }
                            Stmt::Return(Some(expr)) => {
                                let Expr::Ident(ret_var) = &expr.node else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` must return adversary output variable"
                                    ));
                                };
                                let Some(KemGameVal::Out { ss_kind }) = env.get(ret_var).copied()
                                else {
                                    return Err(format!(
                                        "local KEM assumption `{name}.{gname}` returns `{ret_var}` which is not a valid `{adv}.distinguish(pk, c_kem, ss)` result with matched `(pk, c_kem, ss)` provenance"
                                    ));
                                };
                                returned_kind = Some(ss_kind);
                            }
                            other => {
                                return Err(format!(
                                    "unsupported statement in local KEM assumption `{name}.{gname}`: {other:?}"
                                ));
                            }
                        }
                    }
                    returned_kind.ok_or_else(|| {
                        format!(
                            "local KEM assumption `{name}.{gname}` missing return statement"
                        )
                    })
                };

            let r_real = check_kem_game("Real", r_adv, r_body)?;
            let i_real = check_kem_game("Ideal", i_adv, i_body)?;
            if r_real == i_real {
                return Err(format!(
                    "local KEM assumption `{name}` does not distinguish real `ss` from fresh random `ss'`"
                ));
            }
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KemRedVal {
    Pk,
    CKem,
    Ss,
    Msg0(usize),
    Msg1(usize),
    Coin(usize),
    SelectedMsg {
        coin_id: usize,
        choose_id: usize,
    },
    CDem {
        coin_id: usize,
        choose_id: usize,
    },
    ChallengeCt {
        coin_id: usize,
        choose_id: usize,
    },
    Guess {
        coin_id: usize,
        choose_id: usize,
    },
    WinBit {
        coin_id: usize,
        choose_id: usize,
    },
}

fn eval_kem_red_expr(
    expr: &Expr,
    env: &BTreeMap<String, KemRedVal>,
) -> Option<KemRedVal> {
    match expr {
        Expr::Ident(v) => env.get(v).copied(),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let coin_id = match &cond.node {
                Expr::Ident(v) => match env.get(v) {
                    Some(KemRedVal::Coin(bid)) => Some(*bid),
                    _ => None,
                },
                Expr::Unary {
                    op: UnaryOp::Not,
                    expr: inner,
                } => match &inner.node {
                    Expr::Ident(v) => match env.get(v) {
                        Some(KemRedVal::Coin(bid)) => Some(*bid),
                        _ => None,
                    },
                    _ => None,
                },
                Expr::Binary {
                    op: BinOp::Eq | BinOp::Ne,
                    lhs,
                    rhs,
                } => {
                    let coin_of = |e: &Expr| match e {
                        Expr::Ident(v) => match env.get(v) {
                            Some(KemRedVal::Coin(bid)) => Some(*bid),
                            _ => None,
                        },
                        _ => None,
                    };
                    let is_bit_lit = |e: &Expr| matches!(e, Expr::Int(0 | 1) | Expr::Bool(_));
                    if let Some(bid) = coin_of(&lhs.node)
                        && is_bit_lit(&rhs.node)
                    {
                        Some(bid)
                    } else if let Some(bid) = coin_of(&rhs.node)
                        && is_bit_lit(&lhs.node)
                    {
                        Some(bid)
                    } else {
                        None
                    }
                }
                _ => None,
            }?;
            let tv = eval_kem_red_expr(&then_expr.node, env)?;
            let ev = eval_kem_red_expr(&else_expr.node, env)?;
            match (tv, ev) {
                (KemRedVal::Msg0(c1), KemRedVal::Msg1(c2))
                | (KemRedVal::Msg1(c1), KemRedVal::Msg0(c2))
                    if c1 == c2 =>
                {
                    Some(KemRedVal::SelectedMsg {
                        coin_id,
                        choose_id: c1,
                    })
                }
                _ => None,
            }
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = eval_kem_red_expr(&elems[0].node, env)?;
            let b = eval_kem_red_expr(&elems[1].node, env)?;
            if let (
                KemRedVal::CKem,
                KemRedVal::CDem {
                    coin_id,
                    choose_id,
                },
            ) = (a, b)
            {
                Some(KemRedVal::ChallengeCt { coin_id, choose_id })
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let l = eval_kem_red_expr(&lhs.node, env)?;
            let r = eval_kem_red_expr(&rhs.node, env)?;
            match (l, r) {
                (
                    KemRedVal::Guess {
                        coin_id: id1,
                        choose_id,
                    },
                    KemRedVal::Coin(id2),
                )
                | (
                    KemRedVal::Coin(id2),
                    KemRedVal::Guess {
                        coin_id: id1,
                        choose_id,
                    },
                ) if id1 == id2 => Some(KemRedVal::WinBit {
                    coin_id: id1,
                    choose_id,
                }),
                _ => None,
            }
        }
        _ => None,
    }
}

/// DEEP-KRN-04 / G4 / RT2-1-2: Instance-ID provenance verification for Slice 4 `R_KEM(A)`
/// (`for IND_CPA(K)`):
/// - Calls `(m0, m1) <- A.choose(pk)` using challenge `pk` (assigns `choose_id`),
/// - Samples `b <-$ Bool` (assigns unique `coin_id`),
/// - Computes `c_dem <- D.encrypt(ss, if b then m1 else m0)` requiring matching `choose_id` and
///   recording `coin_id`,
/// - Calls `b2 <- A.guess((c_kem, c_dem))` propagating `(coin_id, choose_id)` into `Guess`,
/// - Returns `b2 == b` proving `b2`'s `coin_id` equals `b`'s `coin_id` (rejects two-coin `b1`/`b_fresh`!).
fn validate_hybrid_kem_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assump: &str,
    dem_var: &str,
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
            params
                .first()
                .map(|p| p.name.clone())
                .unwrap_or_else(|| "A".to_string()),
            assumption.as_ref().map(|a| format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((adv_var, red_assump, red_body, methods)) = red else {
        return Err(format!(
            "HybridPKE KEM reduction `{reduction_name}` not found in module scope"
        ));
    };
    if let Some(ra) = red_assump {
        if ra != expected_assump {
            return Err(format!(
                "HybridPKE KEM reduction `{reduction_name}` targets `{ra}`, expected `{expected_assump}`"
            ));
        }
    }
    let Some((dist_params, stmts)) = methods.iter().find_map(|m| match &m.node {
        TopDecl::Fn {
            name, params, body, ..
        } if name == "distinguish" => Some((params.as_slice(), body.as_slice())),
        _ => None,
    }) else {
        if red_body.is_empty() {
            return Err(format!(
                "HybridPKE KEM reduction `{reduction_name}` missing `distinguish(pk, c_kem, ss)` method"
            ));
        }
        return Err(format!(
            "HybridPKE KEM reduction `{reduction_name}` must define `distinguish(pk, c_kem, ss)`"
        ));
    };
    if dist_params.len() != 3 {
        return Err(format!(
            "HybridPKE KEM reduction `{reduction_name}.distinguish` expects 3 parameters `(pk, c_kem, ss)`, got {}",
            dist_params.len()
        ));
    }

    let mut env: BTreeMap<String, KemRedVal> = BTreeMap::new();
    env.insert(dist_params[0].name.clone(), KemRedVal::Pk);
    env.insert(dist_params[1].name.clone(), KemRedVal::CKem);
    env.insert(dist_params[2].name.clone(), KemRedVal::Ss);

    let mut next_id = 0usize;
    let mut returned_win = false;

    for sp in stmts {
        if returned_win {
            return Err(format!(
                "HybridPKE KEM reduction `{reduction_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            Stmt::Sample {
                pattern: Pattern::Ident(v),
                dist,
            } => {
                let is_bool = matches!(&dist.node, Expr::Ident(n) if n == "Bool")
                    || matches!(
                        &dist.node,
                        Expr::Call { callee, args, .. }
                            if matches!(&callee.node, Expr::Ident(n) if n == "Bits")
                                && args.len() == 1
                                && matches!(args[0].value.node, Expr::Int(1))
                    );
                if !is_bool {
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` must sample coin `b <-$ Bool`, found `{}`",
                        format_expr_compact(&dist.node)
                    ));
                }
                next_id += 1;
                env.insert(v.clone(), KemRedVal::Coin(next_id));
            }
            Stmt::Recv {
                pattern, source, ..
            }
            | Stmt::Assign {
                pattern,
                value: source,
                ..
            } => {
                if let Expr::Call { callee, args, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && let Expr::Ident(obj) = &base.node
                {
                    if obj == &adv_var && field == "choose" {
                        let pk_ok = args.len() == 1
                            && eval_kem_red_expr(&args[0].value.node, &env) == Some(KemRedVal::Pk);
                        if !pk_ok {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` must call `{adv_var}.choose(pk)` with challenge `pk`"
                            ));
                        }
                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                if let (Pattern::Ident(m0), Pattern::Ident(m1)) = (&ps[0], &ps[1]) {
                                    if m0 == m1 {
                                        return Err(format!(
                                            "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.choose(pk)` must bind distinct `(m0, m1)`"
                                        ));
                                    }
                                    next_id += 1;
                                    let cid = next_id;
                                    env.insert(m0.clone(), KemRedVal::Msg0(cid));
                                    env.insert(m1.clone(), KemRedVal::Msg1(cid));
                                    continue;
                                }
                            }
                            _ => {}
                        }
                        return Err(format!(
                            "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.choose(pk)` must bind `(m0, m1)`"
                        ));
                    }
                    if obj == dem_var && field == "encrypt" && args.len() == 2 {
                        let k_ok =
                            eval_kem_red_expr(&args[0].value.node, &env) == Some(KemRedVal::Ss);
                        let m_val = eval_kem_red_expr(&args[1].value.node, &env);
                        if !k_ok {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{dem_var}.encrypt` must use challenge shared secret `ss`"
                            ));
                        }
                        let Some(KemRedVal::SelectedMsg { coin_id, choose_id }) = m_val else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{dem_var}.encrypt` must encrypt bit-selected message `if b then m1 else m0` using matched `(m0, m1)` from `{adv_var}.choose(pk)`"
                            ));
                        };
                        let Pattern::Ident(cv) = pattern else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{dem_var}.encrypt` must bind ciphertext identifier"
                            ));
                        };
                        env.insert(cv.clone(), KemRedVal::CDem { coin_id, choose_id });
                        continue;
                    }
                    if obj == &adv_var && field == "guess" {
                        let ct_ids = match args.as_slice() {
                            [single] => match eval_kem_red_expr(&single.value.node, &env) {
                                Some(KemRedVal::ChallengeCt { coin_id, choose_id }) => {
                                    Some((coin_id, choose_id))
                                }
                                _ => None,
                            },
                            [a, b] => match (
                                eval_kem_red_expr(&a.value.node, &env),
                                eval_kem_red_expr(&b.value.node, &env),
                            ) {
                                (
                                    Some(KemRedVal::CKem),
                                    Some(KemRedVal::CDem { coin_id, choose_id }),
                                ) => Some((coin_id, choose_id)),
                                _ => None,
                            },
                            _ => None,
                        };
                        let Some((coin_id, choose_id)) = ct_ids else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.guess` must receive `(c_kem, c_dem)`"
                            ));
                        };
                        let Pattern::Ident(gv) = pattern else {
                            return Err(format!(
                                "HybridPKE KEM reduction `{reduction_name}` `{adv_var}.guess` must bind guess identifier"
                            ));
                        };
                        env.insert(gv.clone(), KemRedVal::Guess { coin_id, choose_id });
                        continue;
                    }
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` has unexpected call `{obj}.{field}(...)`"
                    ));
                }

                // Pure intermediate binding (e.g. `m_b = if b then m1 else m0`, `ct = (c_kem, c_dem)`, `win = b2 == b`).
                if let Pattern::Ident(v) = pattern
                    && let Some(val) = eval_kem_red_expr(&source.node, &env)
                {
                    env.insert(v.clone(), val);
                } else {
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` has unsupported binding `{}`",
                        format_expr_compact(&source.node)
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                if !matches!(
                    eval_kem_red_expr(&expr.node, &env),
                    Some(KemRedVal::WinBit { .. })
                ) {
                    return Err(format!(
                        "HybridPKE KEM reduction `{reduction_name}` must return `b2 == b` comparing adversary guess against the SAME sampled coin `b` used in `{dem_var}.encrypt`, found `{}`",
                        format_expr_compact(&expr.node)
                    ));
                }
                returned_win = true;
            }
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE KEM reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }

    if !returned_win {
        return Err(format!(
            "HybridPKE KEM reduction `{reduction_name}` missing valid return statement"
        ));
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DemRedVal {
    CDem,
    KemPair(usize),
    KemPk(usize),
    KemSk(usize),
    CKem {
        keygen_id: usize,
        encaps_id: usize,
    },
    KemSs {
        keygen_id: usize,
        encaps_id: usize,
    },
    ChallengeCt {
        keygen_id: usize,
        encaps_id: usize,
    },
    Guess {
        keygen_id: usize,
        encaps_id: usize,
    },
}

fn eval_dem_red_expr(
    expr: &Expr,
    env: &BTreeMap<String, DemRedVal>,
) -> Option<DemRedVal> {
    match expr {
        Expr::Ident(v) => env.get(v).copied(),
        Expr::Tuple(elems) if elems.len() == 2 => {
            let a = eval_dem_red_expr(&elems[0].node, env)?;
            let b = eval_dem_red_expr(&elems[1].node, env)?;
            if let (
                DemRedVal::CKem {
                    keygen_id,
                    encaps_id,
                },
                DemRedVal::CDem,
            ) = (a, b)
            {
                Some(DemRedVal::ChallengeCt {
                    keygen_id,
                    encaps_id,
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

/// DEEP-KRN-04 / G4 / RT2-1-2: Instance-ID provenance verification for Slice 4 `R_DEM(A)`
/// (`for OT_IND(D)`):
/// - Calls `(pk, sk) <- K.keygen()` (assigning unique `keygen_id`),
/// - Calls `(c_kem, _) <- K.encaps(pk)` STRICTLY passing `KemPk(keygen_id)` (NEVER `sk`!) and
///   assigning unique `encaps_id` paired with `keygen_id`,
/// - Calls `b2 <- A.guess((c_kem, c_dem))` STRICTLY passing BOTH `CKem { keygen_id, encaps_id }`
///   and challenge `c_dem`, binding `b2 -> Guess { keygen_id, encaps_id }`,
/// - Returns `b2` verified to have `Guess { .. }` provenance at the return site.
fn validate_hybrid_dem_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assump: &str,
    kem_var: &str,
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
            params
                .first()
                .map(|p| p.name.clone())
                .unwrap_or_else(|| "A".to_string()),
            assumption.as_ref().map(|a| format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((adv_var, red_assump, red_body, methods)) = red else {
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}` not found in module scope"
        ));
    };
    if let Some(ra) = red_assump {
        if ra != expected_assump {
            return Err(format!(
                "HybridPKE DEM reduction `{reduction_name}` targets `{ra}`, expected `{expected_assump}`"
            ));
        }
    }
    let Some((dist_params, stmts)) = methods.iter().find_map(|m| match &m.node {
        TopDecl::Fn {
            name, params, body, ..
        } if name == "distinguish" => Some((params.as_slice(), body.as_slice())),
        _ => None,
    }) else {
        if red_body.is_empty() {
            return Err(format!(
                "HybridPKE DEM reduction `{reduction_name}` missing `distinguish(c_dem)` method"
            ));
        }
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}` must define `distinguish(c_dem)`"
        ));
    };
    if dist_params.len() != 1 {
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}.distinguish` expects 1 parameter `(c_dem)`, got {}",
            dist_params.len()
        ));
    }

    let mut env: BTreeMap<String, DemRedVal> = BTreeMap::new();
    env.insert(dist_params[0].name.clone(), DemRedVal::CDem);

    let mut next_id = 0usize;
    let mut returned_guess = false;

    for sp in stmts {
        if returned_guess {
            return Err(format!(
                "HybridPKE DEM reduction `{reduction_name}` has unreachable statement after return"
            ));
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
                // Tuple destructuring of a prior `pair <- K.keygen()` preserving `keygen_id`.
                if let (Pattern::Tuple(ps), Expr::Ident(src)) = (pattern, &source.node)
                    && ps.len() == 2
                    && let Some(DemRedVal::KemPair(kg_id)) = env.get(src).copied()
                {
                    if let Pattern::Ident(pk) = &ps[0] {
                        env.insert(pk.clone(), DemRedVal::KemPk(kg_id));
                        if let Pattern::Ident(sk) = &ps[1] {
                            if sk == pk {
                                return Err(format!(
                                    "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` must bind distinct `(pk, sk)`"
                                ));
                            }
                            env.insert(sk.clone(), DemRedVal::KemSk(kg_id));
                        }
                        continue;
                    }
                }

                if let Expr::Call { callee, args, .. } = &source.node
                    && let Expr::Field { base, field } = &callee.node
                    && let Expr::Ident(obj) = &base.node
                {
                    if obj == kem_var && field == "keygen" && args.is_empty() {
                        next_id += 1;
                        let kg_id = next_id;
                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                let Pattern::Ident(pk) = &ps[0] else {
                                    return Err(format!(
                                        "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` must bind `pk` identifier"
                                    ));
                                };
                                env.insert(pk.clone(), DemRedVal::KemPk(kg_id));
                                match &ps[1] {
                                    Pattern::Ident(sk) => {
                                        if sk == pk {
                                            return Err(format!(
                                                "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` must bind distinct `(pk, sk)`"
                                            ));
                                        }
                                        env.insert(sk.clone(), DemRedVal::KemSk(kg_id));
                                    }
                                    Pattern::Wildcard => {}
                                    _ => {
                                        return Err(format!(
                                            "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` has invalid secret key pattern"
                                        ));
                                    }
                                }
                            }
                            Pattern::Ident(pair) => {
                                env.insert(pair.clone(), DemRedVal::KemPair(kg_id));
                            }
                            _ => {
                                return Err(format!(
                                    "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.keygen()` has unsupported pattern"
                                ));
                            }
                        }
                        continue;
                    }
                    if obj == kem_var
                        && matches!(field.as_str(), "encaps" | "encapsulate")
                        && args.len() == 1
                    {
                        let Some(DemRedVal::KemPk(kg_id)) =
                            eval_dem_red_expr(&args[0].value.node, &env)
                        else {
                            return Err(format!(
                                "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must pass public key `pk` from `{kem_var}.keygen()` (NEVER `sk` or other value; got `{}`)",
                                format_expr_compact(&args[0].value.node)
                            ));
                        };
                        next_id += 1;
                        let enc_id = next_id;
                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                let Pattern::Ident(ck) = &ps[0] else {
                                    return Err(format!(
                                        "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must bind `c_kem` identifier"
                                    ));
                                };
                                env.insert(
                                    ck.clone(),
                                    DemRedVal::CKem {
                                        keygen_id: kg_id,
                                        encaps_id: enc_id,
                                    },
                                );
                                match &ps[1] {
                                    Pattern::Ident(ss) => {
                                        if ss == ck {
                                            return Err(format!(
                                                "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must bind distinct `(c_kem, ss)`"
                                            ));
                                        }
                                        env.insert(
                                            ss.clone(),
                                            DemRedVal::KemSs {
                                                keygen_id: kg_id,
                                                encaps_id: enc_id,
                                            },
                                        );
                                    }
                                    Pattern::Wildcard => {}
                                    _ => {
                                        return Err(format!(
                                            "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` has invalid shared-secret pattern"
                                        ));
                                    }
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "HybridPKE DEM reduction `{reduction_name}` `{kem_var}.{field}` must destructure `(c_kem, ss)`"
                                ));
                            }
                        }
                        continue;
                    }
                    if obj == &adv_var && field == "guess" {
                        let ids = match args.as_slice() {
                            [single] => match eval_dem_red_expr(&single.value.node, &env) {
                                Some(DemRedVal::ChallengeCt {
                                    keygen_id,
                                    encaps_id,
                                }) => Some((keygen_id, encaps_id)),
                                _ => None,
                            },
                            [a, b] => match (
                                eval_dem_red_expr(&a.value.node, &env),
                                eval_dem_red_expr(&b.value.node, &env),
                            ) {
                                (
                                    Some(DemRedVal::CKem {
                                        keygen_id,
                                        encaps_id,
                                    }),
                                    Some(DemRedVal::CDem),
                                ) => Some((keygen_id, encaps_id)),
                                _ => None,
                            },
                            _ => None,
                        };
                        let Some((keygen_id, encaps_id)) = ids else {
                            return Err(format!(
                                "HybridPKE DEM reduction `{reduction_name}` `{adv_var}.guess` must receive `(c_kem, c_dem)`"
                            ));
                        };
                        let Pattern::Ident(gv) = pattern else {
                            return Err(format!(
                                "HybridPKE DEM reduction `{reduction_name}` `{adv_var}.guess` must bind guess identifier"
                            ));
                        };
                        env.insert(
                            gv.clone(),
                            DemRedVal::Guess {
                                keygen_id,
                                encaps_id,
                            },
                        );
                        continue;
                    }
                    return Err(format!(
                        "HybridPKE DEM reduction `{reduction_name}` has unexpected call `{obj}.{field}(...)`"
                    ));
                }

                // Pure intermediate binding (e.g. `ct = (c_kem, c_dem)`).
                if let Pattern::Ident(v) = pattern
                    && let Some(val) = eval_dem_red_expr(&source.node, &env)
                {
                    env.insert(v.clone(), val);
                } else {
                    return Err(format!(
                        "HybridPKE DEM reduction `{reduction_name}` has unsupported binding `{}`",
                        format_expr_compact(&source.node)
                    ));
                }
            }
            Stmt::Return(Some(expr)) => {
                if !matches!(
                    eval_dem_red_expr(&expr.node, &env),
                    Some(DemRedVal::Guess { .. })
                ) {
                    return Err(format!(
                        "HybridPKE DEM reduction `{reduction_name}` must return adversary guess `b2` from `{adv_var}.guess((c_kem, c_dem))`, found `{}`",
                        format_expr_compact(&expr.node)
                    ));
                }
                returned_guess = true;
            }
            other => {
                return Err(format!(
                    "unsupported statement in HybridPKE DEM reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }

    if !returned_guess {
        return Err(format!(
            "HybridPKE DEM reduction `{reduction_name}` missing return statement"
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
