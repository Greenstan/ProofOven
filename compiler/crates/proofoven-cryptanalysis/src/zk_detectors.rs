//! Picus-style under-constrained ZK circuit detector and concurrent ROS protocol detector.

use proofoven_ir::TypedIr;
use proofoven_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Finding emitted by `UnderConstrainedCircuitDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub witness_var: String,
    pub message: String,
    pub counterexample: Option<String>,
    pub repair_hint: String,
}

/// Finding emitted by `ConcurrentRosDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RosFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub message: String,
    pub concurrency_evidence: String,
    pub repair_hint: String,
}

/// Picus-style static detector for under-constrained ZK circuits (`zk_tx`, `@circuit` functions,
/// and ZK circuit protocols).
#[derive(Debug, Default, Clone)]
pub struct UnderConstrainedCircuitDetector;

impl UnderConstrainedCircuitDetector {
    pub fn new() -> Self {
        Self
    }

    /// Analyze all `zk_tx`, circuit `fn`, and circuit `protocol` declarations in `source` and `ir`.
    pub fn analyze(&self, source: &SourceFile, ir: &TypedIr) -> Vec<ZkFinding> {
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };
        let decls = collect_top_decls(items);

        for decl in decls {
            match &decl.node {
                TopDecl::ZkTx {
                    name,
                    public_params,
                    private_params,
                    requires,
                    ..
                } => {
                    let pub_names: Vec<String> =
                        public_params.iter().map(|p| p.name.clone()).collect();
                    let priv_names: Vec<String> =
                        private_params.iter().map(|p| p.name.clone()).collect();
                    analyze_circuit(name, &pub_names, &priv_names, requires, &mut findings);
                }
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    ret,
                    body,
                    ..
                } if is_circuit_fn(attrs, name, ret) => {
                    let (pub_names, priv_names) = partition_fn_circuit_params(params);
                    analyze_circuit(name, &pub_names, &priv_names, body, &mut findings);
                }
                TopDecl::Protocol {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } if is_circuit_proto(attrs, name) => {
                    let (pub_names, priv_names) = partition_fn_circuit_params(params);
                    let mut stmts = Vec::new();
                    collect_proto_stmts_as_stmts(body, &mut stmts);
                    analyze_circuit(name, &pub_names, &priv_names, &stmts, &mut findings);
                }
                _ => {}
            }
        }

        findings
    }
}

fn is_circuit_fn(attrs: &[Attr], name: &str, ret: &Option<TypeExpr>) -> bool {
    if attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
        )
    }) {
        return true;
    }
    if matches!(ret, Some(TypeExpr::Circuit { .. })) {
        return true;
    }
    let lower = name.to_ascii_lowercase();
    lower.contains("circuit") || lower.starts_with("zk_") || lower.contains("r1cs") || lower.contains("plonk")
}

fn is_circuit_proto(attrs: &[Attr], name: &str) -> bool {
    if attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "circuit" | "zk_circuit" | "r1cs" | "plonk"
        )
    }) {
        return true;
    }
    let lower = name.to_ascii_lowercase();
    lower.contains("circuit") || lower.contains("zk_circuit")
}

fn partition_fn_circuit_params(params: &[Param]) -> (Vec<String>, Vec<String>) {
    let mut public_names = Vec::new();
    let mut private_names = Vec::new();

    for p in params {
        let lower = p.name.to_ascii_lowercase();
        let ty_is_private = p.ty.as_ref().is_some_and(type_mentions_private);
        let ty_is_public = p.ty.as_ref().is_some_and(type_mentions_public);

        if ty_is_public
            || lower.starts_with("pub_")
            || matches!(
                lower.as_str(),
                "root" | "nullifier" | "recipient" | "commitment" | "new_commit" | "pk" | "stmt" | "public_input"
            )
        {
            public_names.push(p.name.clone());
        } else if ty_is_private
            || lower.starts_with("priv_")
            || lower.starts_with("wit_")
            || lower.starts_with("secret")
            || is_amount_like(&p.name)
            || matches!(
                lower.as_str(),
                "sk" | "witness" | "note" | "path" | "blinding" | "nonce" | "preimage" | "salt"
            )
        {
            private_names.push(p.name.clone());
        } else {
            public_names.push(p.name.clone());
        }
    }

    (public_names, private_names)
}

fn type_mentions_private(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            l.contains("private") || l.contains("witness") || l.contains("secret")
        }),
        _ => false,
    }
}

fn type_mentions_public(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            l.contains("public")
        }),
        _ => false,
    }
}

fn analyze_circuit(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    stmts: &[Spanned<Stmt>],
    findings: &mut Vec<ZkFinding>,
) {
    let priv_set: BTreeSet<&str> = private_params.iter().map(|s| s.as_str()).collect();

    // 1. Track local variable dependencies through assignments so intermediate wires count.
    let mut local_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut constraint_exprs: Vec<&Expr> = Vec::new();
    let mut arith_vars: BTreeSet<String> = BTreeSet::new();
    let mut range_checked_vars: BTreeSet<String> = BTreeSet::new();

    collect_circuit_info(
        stmts,
        &mut local_deps,
        &mut constraint_exprs,
        &mut arith_vars,
        &mut range_checked_vars,
    );

    // Compute transitive closure of local_deps.
    let expanded_deps = expand_dependencies(&local_deps);

    // Split top-level conjunctions (`and`) into individual constraint equations and deduplicate.
    let mut equations: Vec<&Expr> = Vec::new();
    for expr in &constraint_exprs {
        split_conjuncts(expr, &mut equations);
    }

    let mut unique_eq_keys: BTreeSet<String> = BTreeSet::new();
    let mut constrained_vars: BTreeSet<String> = BTreeSet::new();
    for eq in &equations {
        unique_eq_keys.insert(canonical_expr_key(eq));
        let mut refs = BTreeSet::new();
        collect_expr_refs(eq, &mut refs);
        for r in refs {
            constrained_vars.insert(r.clone());
            if let Some(deps) = expanded_deps.get(&r) {
                constrained_vars.extend(deps.iter().cloned());
            }
        }
    }

    // Expand arithmetic and range-checked sets through local dependencies too.
    let mut expanded_arith = arith_vars.clone();
    for v in &arith_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_arith.extend(deps.iter().cloned());
        }
    }
    let mut expanded_range_checked = range_checked_vars.clone();
    for v in &range_checked_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_range_checked.extend(deps.iter().cloned());
        }
    }

    let num_constraints = unique_eq_keys.len();
    let num_private = private_params.len();

    // Check 1: Completely unconstrained private witness (E_ZK_UNCONSTRAINED_WITNESS)
    for w in private_params {
        if !constrained_vars.contains(w) {
            findings.push(ZkFinding {
                code: "E_ZK_UNCONSTRAINED_WITNESS".to_string(),
                severity: "error".to_string(),
                target: target.to_string(),
                witness_var: w.clone(),
                message: format!(
                    "Private witness `{w}` in `{target}` never appears in any require/verify/assert constraint; \
                     an attacker can substitute arbitrary values for `{w}` without invalidating the proof."
                ),
                counterexample: Some(format!(
                    "Dual-witness counterexample for `{target}`: with identical public inputs, \
                     w1 = ({w} = 0) and w2 = ({w} = 1) both satisfy all {num_constraints} constraint(s)."
                )),
                repair_hint: format!(
                    "Bind private witness `{w}` in a deterministic `require:` equality or commitment check."
                ),
            });
        }
    }

    // Check 2: Under-determined constraint system (E_ZK_UNDERDETERMINED_SYSTEM)
    if num_private > 0 && num_constraints < num_private {
        let dof = num_private - num_constraints;
        findings.push(ZkFinding {
            code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
            severity: "error".to_string(),
            target: target.to_string(),
            witness_var: private_params.join(", "),
            message: format!(
                "Circuit `{target}` is under-determined: {num_constraints} independent constraint equation(s) \
                 for {num_private} private witness variable(s) (dof = {dof} degree(s) of freedom), \
                 creating concrete witness malleability risk."
            ),
            counterexample: Some(format!(
                "Under-determined system on `{target}`: {num_constraints} eq(s) < {num_private} private var(s) \
                 (dof = {dof}); at least {dof} witness coordinate(s) can vary freely while all constraints hold."
            )),
            repair_hint: format!(
                "Add at least {dof} independent constraint equation(s) in `require:` so all {num_private} private witnesses are uniquely determined."
            ),
        });
    }

    // Check 3: Missing range / non-negativity check on balance/amount witnesses (W_ZK_MISSING_RANGE_CHECK)
    let mut candidate_amount_vars: BTreeSet<String> = BTreeSet::new();
    for w in private_params {
        if is_amount_like(w) {
            candidate_amount_vars.insert(w.clone());
        }
    }
    // Also detect field accesses on private witnesses like `note.value` or `tx.amount`.
    for v in &expanded_arith {
        if let Some((base, field)) = v.split_once('.') {
            if priv_set.contains(base) && is_amount_like(field) {
                candidate_amount_vars.insert(v.clone());
            }
        }
    }

    for v in candidate_amount_vars {
        let used_in_arith = expanded_arith.contains(&v);
        let has_range = expanded_range_checked.contains(&v);
        if used_in_arith && !has_range {
            findings.push(ZkFinding {
                code: "W_ZK_MISSING_RANGE_CHECK".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: v.clone(),
                message: format!(
                    "Private balance/amount witness `{v}` in `{target}` is used in field arithmetic \
                     without a `<` / `<=` / `range_check` / `in_range` bound (field wrap-around / inflation risk)."
                ),
                counterexample: Some(format!(
                    "Field wrap-around counterexample for `{target}`: setting `{v} = p - 1` (≡ -1 mod p) \
                     passes unchecked field arithmetic and can inflate output balances."
                )),
                repair_hint: format!(
                    "Add a non-negativity and upper-bound range check such as `0 <= {v}` and `{v} < 2^64` (or `range_check({v}, 64)`)."
                ),
            });
        }
    }

    // Check 4: Missing public-input binding (W_ZK_UNBOUND_PUBLIC)
    for p in public_params {
        if !constrained_vars.contains(p) {
            findings.push(ZkFinding {
                code: "W_ZK_UNBOUND_PUBLIC".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: p.clone(),
                message: format!(
                    "Public input `{p}` in `{target}` is not referenced in any `require`/`verify`/`assert` constraint; \
                     an attacker can alter `{p}` (e.g., front-run recipient/nullifier/root) without breaking proof verification."
                ),
                counterexample: Some(format!(
                    "Unbound public input on `{target}`: changing `{p}` from `v1` to `v2` leaves all {num_constraints} constraint(s) satisfied."
                )),
                repair_hint: format!(
                    "Constrain public parameter `{p}` inside `require:` (e.g., bind `{p}` into a hash, commitment, or equality constraint)."
                ),
            });
        }
    }
}

fn collect_circuit_info<'a>(
    stmts: &'a [Spanned<Stmt>],
    local_deps: &mut BTreeMap<String, BTreeSet<String>>,
    constraint_exprs: &mut Vec<&'a Expr>,
    arith_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                let mut rhs_refs = BTreeSet::new();
                collect_expr_refs(&value.node, &mut rhs_refs);
                collect_arith_and_range(&value.node, arith_vars, range_checked_vars);
                let mut lhs_names = Vec::new();
                collect_pattern_names(pattern, &mut lhs_names);
                for name in lhs_names {
                    local_deps
                        .entry(name)
                        .or_default()
                        .extend(rhs_refs.iter().cloned());
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                constraint_exprs.push(&cond.node);
                collect_arith_and_range(&cond.node, arith_vars, range_checked_vars);
            }
            Stmt::Expr(e) => {
                if is_constraint_expr(&e.node) {
                    constraint_exprs.push(&e.node);
                }
                collect_arith_and_range(&e.node, arith_vars, range_checked_vars);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_arith_and_range(&cond.node, arith_vars, range_checked_vars);
                collect_circuit_info(
                    then_branch,
                    local_deps,
                    constraint_exprs,
                    arith_vars,
                    range_checked_vars,
                );
                if let Some(eb) = else_branch {
                    collect_circuit_info(
                        eb,
                        local_deps,
                        constraint_exprs,
                        arith_vars,
                        range_checked_vars,
                    );
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_circuit_info(
                    body,
                    local_deps,
                    constraint_exprs,
                    arith_vars,
                    range_checked_vars,
                );
            }
            Stmt::Match { arms, .. } => {
                for (_, arm_body) in arms {
                    collect_circuit_info(
                        arm_body,
                        local_deps,
                        constraint_exprs,
                        arith_vars,
                        range_checked_vars,
                    );
                }
            }
            _ => {}
        }
    }
}

fn is_constraint_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::In
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Iff
        ),
        Expr::Call { .. } => true,
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        _ => false,
    }
}

fn split_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        split_conjuncts(&lhs.node, out);
        split_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

fn collect_arith_and_range(
    expr: &Expr,
    arith_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
            ) {
                collect_expr_refs(&lhs.node, arith_vars);
                collect_expr_refs(&rhs.node, arith_vars);
            }
            if matches!(
                op,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In
            ) {
                collect_expr_refs(&lhs.node, range_checked_vars);
                collect_expr_refs(&rhs.node, range_checked_vars);
            }
            collect_arith_and_range(&lhs.node, arith_vars, range_checked_vars);
            collect_arith_and_range(&rhs.node, arith_vars, range_checked_vars);
        }
        Expr::Unary { expr: inner, .. } => {
            collect_arith_and_range(&inner.node, arith_vars, range_checked_vars);
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            let is_range_fn = cname.contains("range")
                || cname.contains("in_range")
                || cname.contains("nonneg")
                || cname.contains("non_neg")
                || cname.contains("bit_decomp")
                || cname.contains("to_bits")
                || cname.contains("check_bound");
            for arg in args {
                if is_range_fn {
                    collect_expr_refs(&arg.value.node, range_checked_vars);
                }
                collect_arith_and_range(&arg.value.node, arith_vars, range_checked_vars);
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_arith_and_range(&e.node, arith_vars, range_checked_vars);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_arith_and_range(&cond.node, arith_vars, range_checked_vars);
            collect_arith_and_range(&then_expr.node, arith_vars, range_checked_vars);
            collect_arith_and_range(&else_expr.node, arith_vars, range_checked_vars);
        }
        _ => {}
    }
}

fn is_amount_like(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "amount" | "value" | "balance" | "fee" | "delta"
    ) {
        return true;
    }
    lower.split(['_', '.']).any(|tok| {
        matches!(
            tok,
            "amount" | "value" | "balance" | "fee" | "delta"
        )
    })
}

fn expand_dependencies(
    direct: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut expanded = direct.clone();
    for _ in 0..8 {
        let mut changed = false;
        let keys: Vec<String> = expanded.keys().cloned().collect();
        for k in keys {
            let current = expanded.get(&k).cloned().unwrap_or_default();
            let mut next = current.clone();
            for dep in &current {
                if let Some(sub) = expanded.get(dep) {
                    next.extend(sub.iter().cloned());
                }
            }
            if next.len() != current.len() {
                expanded.insert(k, next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    expanded
}

// ---------------------------------------------------------------------------
// Concurrent ROS Detector (Wagner / Benhamouda et al. parallel-session attack)
// ---------------------------------------------------------------------------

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

    // Step 1: Identify Schnorr-like 3-move linear structure:
    //   - Nonce sampling: `r <-$ Z_q`
    //   - Commitment: `A = g^r` (or `r * G`)
    //   - Linear response: `z = r + c * sk` (or `r - c * sk`, `c * sk + r`)
    let mut sampled_nonces: BTreeSet<String> = BTreeSet::new();
    let mut committed_nonces: BTreeSet<String> = BTreeSet::new();
    let mut has_linear_response = false;
    let mut has_session_domain_binding = false;
    let mut has_interactive_exchange = !send_arrows.is_empty();

    // Check attributes for explicit MuSig2 / session-bound / domain-bound annotations.
    if attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "musig2" | "domain_bound" | "session_bound" | "fiat_shamir"
        )
    }) {
        has_session_domain_binding = true;
    }

    for stmt in &all_stmts {
        match &stmt.node {
            Stmt::Sample { pattern, .. } => {
                let mut names = Vec::new();
                collect_pattern_names(pattern, &mut names);
                for n in names {
                    sampled_nonces.insert(n);
                }
            }
            Stmt::Send { .. } | Stmt::Recv { .. } => {
                has_interactive_exchange = true;
            }
            _ => {}
        }
    }

    for stmt in &all_stmts {
        if let Stmt::Assign { value, .. } = &stmt.node {
            // Check for commitment `g^r` or `r * G`
            if let Some(nonce) = extract_commitment_nonce(&value.node, &sampled_nonces) {
                committed_nonces.insert(nonce);
            }
            // Check for linear response `r + c * sk` or `c * sk + r` or `r - c * sk`
            if is_linear_schnorr_response(&value.node, &sampled_nonces, &committed_nonces) {
                has_linear_response = true;
            }
            // Check for per-session domain-separated hash / Fiat-Shamir / MuSig2 transcript binding
            if expr_has_session_domain_binding(&value.node) {
                has_session_domain_binding = true;
            }
        }
        if let Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } = &stmt.node {
            if expr_has_session_domain_binding(&cond.node) {
                has_session_domain_binding = true;
            }
        }
    }

    for (_, _, msg) in &send_arrows {
        if expr_has_session_domain_binding(&msg.node) {
            has_session_domain_binding = true;
        }
    }

    let is_three_move_linear =
        !committed_nonces.is_empty() && has_linear_response && has_interactive_exchange;
    if !is_three_move_linear {
        return None;
    }

    // Step 2: If protected by per-session domain-separated hash / transcript binding, clean.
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

    let threat_lower = threat.unwrap_or("").to_ascii_lowercase();
    let threat_mentions_ros_or_concurrent = threat_lower.contains("concurrent")
        || threat_lower.contains("ros")
        || threat_lower.contains("parallel")
        || threat_lower.contains("multi_session")
        || threat_lower.contains("multi-session");
    let threat_mentions_sequential = (threat_lower.contains("sequential")
        || threat_lower.contains("single_session")
        || threat_lower.contains("single-session"))
        && !threat_mentions_ros_or_concurrent;

    if explicit_single_session || threat_mentions_sequential || explicit_max_concurrency == Some(1) {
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
    } else if threat_mentions_ros_or_concurrent {
        format!(
            "threat model `{}` permits concurrent/ROS sessions",
            threat.unwrap_or("")
        )
    } else if parties.len() >= 2 || send_arrows.len() >= 2 {
        "interactive 3-move linear protocol without single-session guard or per-session transcript binding".to_string()
    } else {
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
            if let Expr::Ident(r) = &rhs.node {
                if sampled_nonces.contains(r) || is_nonce_like(r) {
                    return Some(r.clone());
                }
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
        let a_is_nonce = matches!(a, Expr::Ident(n) if sampled_nonces.contains(n) || committed_nonces.contains(n) || is_nonce_like(n));
        let b_is_mul = matches!(b, Expr::Binary { op: BinOp::Mul, .. });
        a_is_nonce && b_is_mul
    };
    has_nonce_and_mul(&lhs.node, &rhs.node) || has_nonce_and_mul(&rhs.node, &lhs.node)
}

fn is_nonce_like(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    matches!(l.as_str(), "r" | "k" | "nonce" | "rand")
        || l.starts_with("r_")
        || l.starts_with("k_")
        || l.contains("nonce")
}

fn expr_has_session_domain_binding(expr: &Expr) -> bool {
    match expr {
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
                let mut has_domain_str = false;
                for arg in args {
                    if matches!(arg.value.node, Expr::Str(_)) {
                        has_domain_str = true;
                    }
                    collect_expr_refs(&arg.value.node, &mut arg_refs);
                }
                let has_session_var = arg_refs.iter().any(|v| {
                    let l = v.to_ascii_lowercase();
                    l == "sid"
                        || l.contains("session")
                        || l.contains("domain")
                        || l.contains("transcript")
                        || l == "ctx"
                        || l == "tag"
                        || l == "nonce_set"
                });
                if has_session_var || (has_domain_str && args.len() >= 3) {
                    return true;
                }
            }
            args.iter()
                .any(|a| expr_has_session_domain_binding(&a.value.node))
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_session_domain_binding(&lhs.node)
                || expr_has_session_domain_binding(&rhs.node)
        }
        Expr::Unary { expr: inner, .. } => expr_has_session_domain_binding(&inner.node),
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            es.iter().any(|e| expr_has_session_domain_binding(&e.node))
        }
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

// ---------------------------------------------------------------------------
// Shared AST traversal utilities
// ---------------------------------------------------------------------------

pub(crate) fn collect_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                out.extend(collect_top_decls(body));
            }
            _ => {}
        }
    }
    out
}

fn collect_proto_stmts_as_stmts(body: &[Spanned<ProtoStmt>], out: &mut Vec<Spanned<Stmt>>) {
    for ps in body {
        match &ps.node {
            ProtoStmt::Stmt(s) => out.push(Spanned::new(s.clone(), ps.span)),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                out.extend(body.iter().cloned());
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_stmts_as_stmts(body, out);
            }
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn collect_proto_details<'a>(
    body: &'a [Spanned<ProtoStmt>],
    stmts: &mut Vec<Spanned<Stmt>>,
    send_arrows: &mut Vec<(&'a str, &'a str, &'a Spanned<Expr>)>,
    state_entries: &mut Vec<(&'a str, &'a Spanned<Expr>)>,
    parties: &mut BTreeSet<&'a str>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(entries) => {
                for (k, v) in entries {
                    state_entries.push((k.as_str(), v));
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_details(body, stmts, send_arrows, state_entries, parties);
            }
            ProtoStmt::PartyBlock { party, body } => {
                parties.insert(party.as_str());
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                parties.insert(from.as_str());
                parties.insert(to.as_str());
                send_arrows.push((from.as_str(), to.as_str(), msg));
            }
            ProtoStmt::OnHandler { body, .. } => {
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::Stmt(s) => {
                stmts.push(Spanned::new(s.clone(), ps.span));
            }
        }
    }
}

pub(crate) fn collect_pattern_names(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

pub(crate) fn collect_expr_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                out.insert(b.clone());
                out.insert(format!("{b}.{field}"));
            } else {
                collect_expr_refs(&base.node, out);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_expr_refs(&inner.node, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Range { start: lhs, end: rhs, .. } => {
            collect_expr_refs(&lhs.node, out);
            collect_expr_refs(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_refs(&callee.node, out);
            for (_, u) in using {
                collect_expr_refs(&u.node, out);
            }
            for a in args {
                collect_expr_refs(&a.value.node, out);
            }
        }
        Expr::Index { base, index } => {
            collect_expr_refs(&base.node, out);
            collect_expr_refs(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_refs(&base.node, out);
            if let Some(s) = start {
                collect_expr_refs(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_refs(&k.node, out);
                collect_expr_refs(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_expr_refs(&elem.node, out);
            collect_expr_refs(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_refs(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_refs(&cond.node, out);
            collect_expr_refs(&then_expr.node, out);
            collect_expr_refs(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_refs(&proto.node, out);
            collect_expr_refs(&func.node, out);
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_expr_refs(&e.node, out),
            LambdaBody::Block(_) => {}
        },
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(crate) fn callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{}", callee_name(&base.node), field),
        _ => String::new(),
    }
}

fn canonical_expr_key(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => format!("I({v})"),
        Expr::BigInt(s) => format!("BI({s})"),
        Expr::Float(f) => format!("F({f})"),
        Expr::Bool(b) => format!("B({b})"),
        Expr::Str(s) => format!("S({s})"),
        Expr::Bits { raw, .. } => format!("Bits({raw})"),
        Expr::HexBytes(b) => format!("Hex({b:?})"),
        Expr::Ident(s) => format!("Id({s})"),
        Expr::Unary { op, expr } => format!("U({op:?},{})", canonical_expr_key(&expr.node)),
        Expr::Binary { op, lhs, rhs } => format!(
            "Bin({op:?},{},{})",
            canonical_expr_key(&lhs.node),
            canonical_expr_key(&rhs.node)
        ),
        Expr::Call { callee, args, .. } => {
            let a: Vec<String> = args
                .iter()
                .map(|x| canonical_expr_key(&x.value.node))
                .collect();
            format!("Call({},{})", canonical_expr_key(&callee.node), a.join(","))
        }
        Expr::Field { base, field } => format!("Fld({},{field})", canonical_expr_key(&base.node)),
        Expr::Index { base, index } => format!(
            "Idx({},{})",
            canonical_expr_key(&base.node),
            canonical_expr_key(&index.node)
        ),
        Expr::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Tup({})", parts.join(","))
        }
        Expr::List(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Lst({})", parts.join(","))
        }
        Expr::Set(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Set({})", parts.join(","))
        }
        other => format!("{other:?}"),
    }
}
