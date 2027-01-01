//! Concurrent ROS attack detector for interactive 3-move linear protocols.

use super::ast_utils::{
    callee_name, collect_expr_refs, collect_pattern_names, collect_proto_details,
    collect_top_decls,
};
use super::fp_eval::substitute_expr_locals;
use super::RosFinding;
use proofoven_ir::TypedIr;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

/// Detector for concurrent ROS attacks on interactive 3-move linear identification
/// and blind-signature protocols (e.g., Schnorr / Okamoto-Schnorr).
#[derive(Debug, Default, Clone)]
pub struct ConcurrentRosDetector;

impl ConcurrentRosDetector {
    pub fn new() -> Self {
        Self
    }

    /// Analyze all `TopDecl::Protocol` declarations in `source` and `ir` for concurrent ROS risk.
    pub fn analyze(&self, source: &SourceFile, ir: &TypedIr) -> Vec<RosFinding> {
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };
        let decls = collect_top_decls(items);

        for decl in decls {
            if let TopDecl::Protocol {
                attrs,
                name,
                params,
                requires,
                threat,
                body,
                ..
            } = &decl.node
            {
                if let Some(finding) =
                    analyze_protocol_for_ros(name, attrs, params, requires, threat.as_deref(), body)
                {
                    findings.push(finding);
                }
            }
        }

        findings
    }
}

fn analyze_protocol_for_ros(
    name: &str,
    attrs: &[Attr],
    params: &[Param],
    requires: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
) -> Option<RosFinding> {
    let mut all_stmts = Vec::new();
    let mut send_arrows = Vec::new();
    let mut state_entries = Vec::new();
    let mut parties = BTreeSet::new();

    collect_proto_details(
        body,
        &mut all_stmts,
        &mut send_arrows,
        &mut state_entries,
        &mut parties,
    );

    // Step 1: Identify interactive 3-move linear Schnorr-like structure:
    //   - Nonce sampling: `r <-$ Z_q`
    //   - Commitment: `A = g^r` (or `r * G`)
    //   - Linear response: `z = r + c * sk` (or `r - c * sk`, `c * sk + r`)
    //   - Bidirectional interactive message flow (e.g., P -> V and V -> P), NOT 1-round non-interactive Fiat-Shamir (`DEEP-SLV-11`)
    //   - Challenge dataflow check: only a domain-separated hash feeding INTO the challenge `c` counts (`DEEP-AUX-10`, `DEEP-SLV-11`)
    let mut sampled_nonces: BTreeSet<String> = BTreeSet::new();
    let mut committed_nonces: BTreeSet<String> = BTreeSet::new();
    let mut challenge_exprs_from_response: Vec<Expr> = Vec::new();
    let mut local_exprs: BTreeMap<String, Expr> = BTreeMap::new();
    let mut const_assign_vars: BTreeSet<String> = BTreeSet::new();
    let mut has_recv = false;
    let mut send_pairs: BTreeSet<(&str, &str)> = BTreeSet::new();
    for (from, to, _) in &send_arrows {
        if from != to {
            send_pairs.insert((*from, *to));
        }
    }
    let has_bidirectional_exchange = send_pairs
        .iter()
        .any(|&(a, b)| send_pairs.contains(&(b, a)));

    let param_names: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
    let state_vars: BTreeSet<String> = state_entries.iter().map(|(k, _)| (*k).to_string()).collect();

    for stmt in &all_stmts {
        match &stmt.node {
            Stmt::Sample { pattern, .. } => {
                let mut names = Vec::new();
                collect_pattern_names(pattern, &mut names);
                for n in names {
                    sampled_nonces.insert(n);
                }
            }
            Stmt::Recv { .. } => {
                has_recv = true;
            }
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if matches!(
                    value.node,
                    Expr::Int(_)
                        | Expr::BigInt(_)
                        | Expr::Float(_)
                        | Expr::Bool(_)
                        | Expr::Str(_)
                        | Expr::Bits { .. }
                        | Expr::HexBytes(_)
                ) {
                    const_assign_vars.insert(var.clone());
                }
                local_exprs.insert(var.clone(), value.node.clone());
            }
            _ => {}
        }
    }

    for stmt in &all_stmts {
        if let Stmt::Assign { value, .. } = &stmt.node {
            if let Some(nonce) = extract_commitment_nonce(&value.node, &sampled_nonces) {
                committed_nonces.insert(nonce);
            }
        }
    }
    let mut committed_elements: BTreeSet<String> = committed_nonces.clone();
    for stmt in &all_stmts {
        if let Stmt::Assign {
            pattern: Pattern::Ident(var),
            value,
            ..
        } = &stmt.node
        {
            if extract_commitment_nonce(&value.node, &sampled_nonces).is_some() {
                committed_elements.insert(var.clone());
            }
        }
    }
    // Fresh session-specific sampled values (distinct from the commitment nonce(s)).
    let session_sampled_vars: BTreeSet<String> = sampled_nonces
        .difference(&committed_nonces)
        .cloned()
        .collect();

    for stmt in &all_stmts {
        if let Stmt::Assign { value, .. } = &stmt.node {
            if is_linear_schnorr_response(&value.node, &sampled_nonces, &committed_nonces) {
                if let Expr::Binary { lhs, rhs, .. } = &value.node {
                    if let Expr::Binary { op: BinOp::Mul, lhs: ml, rhs: mr } = &rhs.node {
                        challenge_exprs_from_response.push(ml.node.clone());
                        challenge_exprs_from_response.push(mr.node.clone());
                    } else if let Expr::Binary { op: BinOp::Mul, lhs: ml, rhs: mr } = &lhs.node {
                        challenge_exprs_from_response.push(ml.node.clone());
                        challenge_exprs_from_response.push(mr.node.clone());
                    }
                }
            }
        }
    }

    let has_linear_response = !challenge_exprs_from_response.is_empty();
    let has_interactive_exchange = has_bidirectional_exchange || has_recv;
    let is_three_move_linear =
        !committed_nonces.is_empty() && has_linear_response && has_interactive_exchange;
    if !is_three_move_linear {
        return None;
    }

    // Dataflow-only session binding check (`DS:EXT-GW5-202`):
    // static protocol parameters and literal constants NEVER count as fresh per-session
    // domain bindings regardless of identifier spelling (`tag` vs `dom` vs `sid`).
    let has_session_domain_binding = challenge_exprs_from_response.iter().any(|ce| {
        let inlined = substitute_expr_locals(ce, &local_exprs, 8);
        expr_has_session_domain_binding(
            &inlined,
            &param_names,
            &const_assign_vars,
            &session_sampled_vars,
            &state_vars,
            &committed_elements,
        )
    });

    // Step 2: If the challenge itself is bound by per-session domain-separated hash / transcript, clean.
    if has_session_domain_binding {
        return None;
    }

    // Step 3: Determine concurrency posture.
    let mut explicit_max_concurrency: Option<i128> = None;
    let mut explicit_concurrent_flag = false;
    let mut explicit_single_session = false;

    for attr in attrs {
        let aname = attr.name.to_ascii_lowercase();
        match aname.as_str() {
            "max_concurrency" | "concurrency" | "parallel_sessions" => {
                if let Some(arg) = attr.args.first() {
                    if let Expr::Int(v) = arg.value.node {
                        explicit_max_concurrency = Some(v);
                    }
                } else {
                    explicit_concurrent_flag = true;
                }
            }
            "concurrent" | "ros_exposed" => {
                explicit_concurrent_flag = true;
            }
            "sequential" | "single_session" => {
                explicit_single_session = true;
            }
            _ => {}
        }
    }

    for p in params {
        if p.name.eq_ignore_ascii_case("max_concurrency") {
            if let Some(def) = &p.default {
                if let Expr::Int(v) = def.node {
                    explicit_max_concurrency = Some(v);
                }
            }
        }
    }

    for (k, v) in &state_entries {
        if k.eq_ignore_ascii_case("max_concurrency") {
            if let Expr::Int(n) = v.node {
                explicit_max_concurrency = Some(n);
            }
        }
    }

    for req in requires {
        if let Some(n) = extract_max_concurrency_from_expr(&req.node) {
            explicit_max_concurrency = Some(n);
        }
    }

    // Decide concurrency from the structured threat grammar and explicit
    // protocol/round concurrency annotations (never substring matching).
    let parsed_threat = threat
        .map(proofoven_ir::threat::parse_structured_threat)
        .and_then(|r| r.ok());
    let threat_concurrent = parsed_threat.as_ref().is_some_and(|p| {
        p.corruption_modes.iter().any(|m| {
            matches!(
                m,
                proofoven_ir::threat::ThreatMode::Concurrent
                    | proofoven_ir::threat::ThreatMode::DepthBoundedParallel
            )
        })
    });
    let threat_sequential = parsed_threat.as_ref().is_some_and(|p| {
        p.corruption_modes
            .contains(&proofoven_ir::threat::ThreatMode::Sequential)
    });

    if explicit_single_session || threat_sequential || explicit_max_concurrency == Some(1) {
        return None;
    }

    let concurrency_evidence = if let Some(mc) = explicit_max_concurrency {
        if mc > 1 {
            format!("max_concurrency = {mc} (> 1)")
        } else {
            return None;
        }
    } else if explicit_concurrent_flag {
        "concurrent sessions enabled via protocol attribute".to_string()
    } else if threat_concurrent {
        format!(
            "structured threat model `{}` permits concurrent/ROS sessions",
            threat.unwrap_or("")
        )
    } else {
        // Single-session by default: no concurrency evidence means no ROS finding.
        return None;
    };

    Some(RosFinding {
        code: "E_PROTO_CONCURRENT_ROS".to_string(),
        severity: "error".to_string(),
        target: name.to_string(),
        message: format!(
            "Protocol `{name}` is vulnerable to the Wagner / Benhamouda et al. concurrent ROS \
             (Random inhomogeneities in a Overdetermined Solvable system of linear equations) attack: \
             an adversary opening ell >= log2(q) parallel sessions against a 3-move linear Schnorr-like \
             response (`z = r + c * sk`) can forge a valid signature/transcript in polynomial time ({concurrency_evidence})."
        ),
        concurrency_evidence,
        repair_hint: "Bind each session with a per-session domain-separated hash / Fiat-Shamir transcript \
             (`c = H(\"domain\", sid, pk, A, msg)`), enforce deterministic nonce derivation, or adopt \
             two-round MuSig2-style nonlinear commitment binding (`R = R1 * R2^b`, `b = H(sid, R1, R2, msg)`)."
            .to_string(),
    })
}

fn extract_commitment_nonce(expr: &Expr, sampled_nonces: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::Pow,
            rhs,
            ..
        } => {
            if let Expr::Ident(r) = &rhs.node
                && sampled_nonces.contains(r)
            {
                return Some(r.clone());
            }
            None
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            if let Expr::Ident(r) = &lhs.node {
                if sampled_nonces.contains(r) {
                    return Some(r.clone());
                }
            }
            if let Expr::Ident(r) = &rhs.node {
                if sampled_nonces.contains(r) {
                    return Some(r.clone());
                }
            }
            None
        }
        _ => None,
    }
}

fn is_linear_schnorr_response(
    expr: &Expr,
    sampled_nonces: &BTreeSet<String>,
    committed_nonces: &BTreeSet<String>,
) -> bool {
    let Expr::Binary { op, lhs, rhs } = expr else {
        return false;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub) {
        return false;
    }
    let has_nonce_and_mul = |a: &Expr, b: &Expr| -> bool {
        let a_is_nonce = matches!(a, Expr::Ident(n) if sampled_nonces.contains(n) || committed_nonces.contains(n));
        let b_is_mul = matches!(b, Expr::Binary { op: BinOp::Mul, .. });
        a_is_nonce && b_is_mul
    };
    has_nonce_and_mul(&lhs.node, &rhs.node) || has_nonce_and_mul(&rhs.node, &lhs.node)
}

/// Check whether a challenge expression contains a domain-separated hash bound to a
/// genuine per-session dataflow value (NOT a static protocol parameter, NOT a literal
/// constant, NOT the commitment nonce itself, and NOT linearly blinded via `H(...) + b`)
/// (`DS:EXT-GW5-202`). Zero identifier-name heuristics.
fn expr_has_session_domain_binding(
    expr: &Expr,
    param_names: &BTreeSet<String>,
    const_assign_vars: &BTreeSet<String>,
    session_sampled_vars: &BTreeSet<String>,
    state_vars: &BTreeSet<String>,
    committed_elements: &BTreeSet<String>,
) -> bool {
    match expr {
        // Linearly offset / blinded challenges (`H(...) + b` or `b + H(...)`) are vulnerable
        // to Wagner / blind-Schnorr ROS attacks regardless of hash arguments.
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub,
            ..
        } => false,
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            let is_hash = cname == "h"
                || cname.contains("hash")
                || cname.contains("sha")
                || cname.contains("blake")
                || cname.contains("poseidon")
                || cname.contains("ro")
                || cname.contains("transcript")
                || cname.contains("musig");
            if is_hash {
                let mut arg_refs = BTreeSet::new();
                for arg in args {
                    collect_expr_refs(&arg.value.node, &mut arg_refs);
                }
                let has_fresh_session_input = arg_refs.iter().any(|v| {
                    !param_names.contains(v)
                        && !const_assign_vars.contains(v)
                        && !committed_elements.contains(v)
                        && (session_sampled_vars.contains(v) || state_vars.contains(v))
                });
                if has_fresh_session_input {
                    return true;
                }
            }
            args.iter().any(|a| {
                expr_has_session_domain_binding(
                    &a.value.node,
                    param_names,
                    const_assign_vars,
                    session_sampled_vars,
                    state_vars,
                    committed_elements,
                )
            })
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_session_domain_binding(
                &lhs.node,
                param_names,
                const_assign_vars,
                session_sampled_vars,
                state_vars,
                committed_elements,
            ) || expr_has_session_domain_binding(
                &rhs.node,
                param_names,
                const_assign_vars,
                session_sampled_vars,
                state_vars,
                committed_elements,
            )
        }
        Expr::Unary { expr: inner, .. } => expr_has_session_domain_binding(
            &inner.node,
            param_names,
            const_assign_vars,
            session_sampled_vars,
            state_vars,
            committed_elements,
        ),
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => es.iter().any(|e| {
            expr_has_session_domain_binding(
                &e.node,
                param_names,
                const_assign_vars,
                session_sampled_vars,
                state_vars,
                committed_elements,
            )
        }),
        _ => false,
    }
}

fn extract_max_concurrency_from_expr(expr: &Expr) -> Option<i128> {
    if let Expr::Binary { op, lhs, rhs } = expr {
        if matches!(op, BinOp::Eq | BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt) {
            if let (Expr::Ident(id), Expr::Int(n)) = (&lhs.node, &rhs.node) {
                if id.eq_ignore_ascii_case("max_concurrency") {
                    return Some(*n);
                }
            }
        }
    }
    None
}
