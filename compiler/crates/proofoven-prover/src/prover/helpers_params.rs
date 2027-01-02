use std::collections::BTreeMap;

use proofoven_syntax::{
    BinOp,
    Expr,
    HopStrategy,
    Param,
    ProofItem,
    Span,
    Spanned,
    TheoremHeaders,
    TopDecl,
    TypeExpr,
};

use crate::bound_algebra::{canonical_assump_name, format_expr_compact, parse_bound_ast_with_consts};
use crate::game_lower::expr_eq_ignore_span;

use super::helpers_decls::collect_decls;
use super::helpers_builtins::split_assump_base_and_params;

pub(super) struct ParsedHCoeffArgs {
    pub(super) has_named_bad: bool,
    pub(super) has_named_ratio: bool,
    pub(super) bad_expr: Option<String>,
    pub(super) ratio_expr: Option<String>,
}

pub(super) fn parse_hcoeff_detail(detail: &str) -> ParsedHCoeffArgs {
    let mut out = ParsedHCoeffArgs {
        has_named_bad: false,
        has_named_ratio: false,
        bad_expr: None,
        ratio_expr: None,
    };
    for part in detail.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        if let Some((k, v)) = part.split_once('=').or_else(|| part.split_once(':')) {
            let key = k.trim().to_ascii_lowercase();
            let val = v.trim().to_string();
            if key.starts_with("bad") || key == "eps2" || key == "pr_bad" {
                out.has_named_bad = true;
                out.bad_expr = Some(val);
            } else if key.starts_with("ratio") || key == "eps1" || key == "good" {
                out.has_named_ratio = true;
                out.ratio_expr = Some(val);
            }
        } else if out.bad_expr.is_none() {
            out.bad_expr = Some(part.to_string());
        } else if out.ratio_expr.is_none() {
            out.ratio_expr = Some(part.to_string());
        }
    }
    out
}

pub(super) fn looks_like_bound_expr(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() {
        return false;
    }
    t.chars().any(|c| c.is_ascii_digit() || matches!(c, '/' | '^' | '+' | '-' | '*'))
        || t.starts_with("Adv")
        || t.starts_with("negl")
}

pub(super) fn is_unchopped_merkle_damgard(name: &str) -> bool {
    let tokens = proofoven_ir::assumptions::assumption_tokens(name);
    let base_compact = crate::estimator::normalize_ident_key(
        name.split('(').next().unwrap_or(name).trim(),
    );
    let has_tok = |kw: &str| tokens.iter().any(|t| t == kw);
    let is_md = (has_tok("merkle") && has_tok("damgard"))
        || base_compact.starts_with("merkledamgard")
        || base_compact.starts_with("plainmd")
        || base_compact.starts_with("mditer")
        || base_compact == "md";
    if !is_md {
        return false;
    }
    // Exact token/id checks (never substring): HMAC/NMAC are standard defenses against
    // Merkle-Damgard length extension, unlike the plain construction.
    let has_defense = has_tok("chop")
        || base_compact.starts_with("chop")
        || (has_tok("prefix") && has_tok("free"))
        || base_compact.starts_with("prefixfree")
        || (has_tok("wide") && has_tok("pipe"))
        || base_compact.starts_with("widepipe")
        || has_tok("hmac")
        || base_compact.starts_with("hmac")
        || has_tok("nmac")
        || base_compact.starts_with("nmac")
        || has_tok("haifa")
        || has_tok("sponge")
        || has_tok("keccak");
    !has_defense
}

pub(super) fn is_ideal_ro_target(name: &str) -> bool {
    let tokens = proofoven_ir::assumptions::assumption_tokens(name);
    let base_compact = crate::estimator::normalize_ident_key(
        name.split('(').next().unwrap_or(name).trim(),
    );
    let has_tok = |kw: &str| tokens.iter().any(|t| t == kw);
    has_tok("idealro")
        || base_compact.starts_with("idealro")
        || (has_tok("random") && has_tok("oracle"))
        || base_compact.starts_with("randomoracle")
        || has_tok("xof")
        || base_compact == "ro"
}

pub(super) fn extract_indiff_simulator(strategy: &HopStrategy, headers: &TheoremHeaders) -> Option<String> {
    if let Some(a0) = strategy.args.first() {
        let txt = format_expr_compact(&a0.node);
        if !txt.trim().is_empty() {
            return Some(txt);
        }
    }
    if let Some(claim) = &headers.claim {
        if let Expr::Indiff {
            simulator: Some(sim),
            ..
        } = &claim.node
        {
            let txt = format_expr_compact(&sim.node);
            if !txt.trim().is_empty() {
                return Some(txt);
            }
        }
    }
    None
}

pub(super) fn infer_u64_param_from_strategy(strategy: &HopStrategy, keys: &[&str], default: u64) -> u64 {
    // 1. Explicit `k=v` or `k:v` inside `strategy.detail`.
    for part in strategy.detail.split([',', ';']).map(str::trim) {
        if let Some((k, v)) = part.split_once('=').or_else(|| part.split_once(':')) {
            let kl = k.trim().to_ascii_lowercase();
            if keys.iter().any(|cand| kl == *cand) {
                if let Ok(n) = v.trim().parse::<u64>() {
                    if n > 0 {
                        return n;
                    }
                }
            }
        }
    }
    // 2. Named call arguments recorded as comma-separated keys in `strategy.detail`
    //    paired with trailing values in `strategy.args`.
    let detail_keys: Vec<String> = strategy
        .detail
        .split(',')
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty() && !s.contains('=') && !s.contains(':'))
        .collect();
    if !detail_keys.is_empty() && strategy.args.len() >= detail_keys.len() {
        let offset = strategy.args.len() - detail_keys.len();
        for (idx, dk) in detail_keys.iter().enumerate() {
            if keys.iter().any(|cand| dk == cand) {
                if let Expr::Int(n) = strategy.args[offset + idx].node {
                    if n > 0 {
                        return n as u64;
                    }
                }
            }
        }
    }
    default
}

fn strip_quoted_strings(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut quoted = String::new();
    let mut chars = text.chars();
    let mut in_quote = false;
    while let Some(c) = chars.next() {
        if in_quote {
            if c == '\\' {
                quoted.push(c);
                if let Some(esc) = chars.next() {
                    quoted.push(esc);
                }
            } else if c == '"' {
                in_quote = false;
                quoted.clear();
                out.push(' ');
            } else {
                quoted.push(c);
            }
        } else if c == '"' {
            in_quote = true;
            quoted.clear();
            out.push(' ');
        } else {
            out.push(c);
        }
    }
    if in_quote {
        // Unclosed quote: preserve trailing text so keywords like `QPT` are not swallowed.
        out.push_str(&quoted);
    }
    out
}

pub(super) fn is_quantum_threat_text(text: &str) -> bool {
    if let Ok(parsed) = proofoven_ir::threat::parse_structured_threat(text) {
        return parsed.adversary_class == Some(proofoven_ir::threat::AdversaryClass::Qpt)
            || parsed
                .corruption_modes
                .contains(&proofoven_ir::threat::ThreatMode::Quantum)
            || parsed
                .models
                .iter()
                .any(|(m, _)| *m == proofoven_ir::threat::IdealizedModel::Qrom);
    }
    let stripped = strip_quoted_strings(text);
    let low = stripped.to_ascii_lowercase();
    low.contains("quantum")
        || low
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|tok| matches!(tok, "qpt" | "qrom" | "pq"))
}

pub(super) fn flatten_assumption_disjunction<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::BitOr | BinOp::Or,
        lhs,
        rhs,
    } = expr
    {
        flatten_assumption_disjunction(&lhs.node, out);
        flatten_assumption_disjunction(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

pub(super) fn is_pq_safe_disjunct_expr(expr: &Expr) -> bool {
    proofoven_ir::assumptions::is_pq_safe_disjunct_base(&format_expr_compact(expr))
}

pub(super) fn disjunct_matches_assumption(expr: &Expr, assump_name: &str) -> bool {
    let cname = canonical_assump_name(&format_expr_compact(expr));
    let target = canonical_assump_name(assump_name);
    if cname.eq_ignore_ascii_case(&target) {
        return true;
    }
    let (cb, _) = split_assump_base_and_params(&cname);
    let (tb, _) = split_assump_base_and_params(&target);
    proofoven_ir::assumptions::normalize_ident_key(cb)
        == proofoven_ir::assumptions::normalize_ident_key(tb)
}

/// Structural PQ hybrid guard (`AUD-QUANT-01`): returns `true` only if `headers.assuming`
/// contains a `|` disjunction that includes `assump_name` together with at least one other
/// disjunct whose catalog metadata is neither Shor-broken nor cryptanalytically broken.
pub(super) fn is_assumption_pq_hybrid_guarded(assump_name: &str, headers: &TheoremHeaders) -> bool {
    for a in &headers.assuming {
        if !matches!(
            a.node,
            Expr::Binary {
                op: BinOp::BitOr | BinOp::Or,
                ..
            }
        ) {
            continue;
        }
        let mut branches = Vec::new();
        flatten_assumption_disjunction(&a.node, &mut branches);
        if branches.len() < 2 {
            continue;
        }
        let contains_target = branches
            .iter()
            .any(|b| disjunct_matches_assumption(b, assump_name));
        let has_pq_other = branches
            .iter()
            .any(|b| !disjunct_matches_assumption(b, assump_name) && is_pq_safe_disjunct_expr(b));
        if contains_target && has_pq_other {
            return true;
        }
    }
    false
}

pub(super) fn has_any_pq_hybrid_disjunction(headers: &TheoremHeaders) -> bool {
    for a in &headers.assuming {
        if !matches!(
            a.node,
            Expr::Binary {
                op: BinOp::BitOr | BinOp::Or,
                ..
            }
        ) {
            continue;
        }
        let mut branches = Vec::new();
        flatten_assumption_disjunction(&a.node, &mut branches);
        if branches.len() >= 2 && branches.iter().any(|b| is_pq_safe_disjunct_expr(b)) {
            return true;
        }
    }
    false
}

pub(super) fn contains_decl_span(items: &[Spanned<TopDecl>], target_span: Span) -> bool {
    for item in items {
        if item.span == target_span {
            return true;
        }
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if contains_decl_span(body, target_span) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Collect module-scoped declarations for a theorem/lemma (`AUD-EST-7`):
/// top-level non-module items plus only the enclosing module chain (never sibling modules).
pub(super) fn scoped_decls_for_theorem<'a>(
    items: &'a [Spanned<TopDecl>],
    thm_span: Span,
) -> (Vec<&'a Spanned<TopDecl>>, Vec<Spanned<TopDecl>>) {
    let mut decls = Vec::new();
    let mut scoped_items = Vec::new();
    let mut enclosing_modules = Vec::new();
    for item in items {
        if let TopDecl::Module { body, .. } = &item.node {
            if contains_decl_span(body, thm_span) {
                enclosing_modules.push(item);
            }
        } else {
            scoped_items.push(item.clone());
            decls.push(item);
            match &item.node {
                TopDecl::Algebra { body, .. }
                | TopDecl::Scheme { body, .. }
                | TopDecl::Impl { body, .. } => {
                    collect_decls(body, &mut decls);
                }
                _ => {}
            }
        }
    }
    for m in enclosing_modules {
        scoped_items.push(m.clone());
        collect_decls(std::slice::from_ref(m), &mut decls);
    }
    (decls, scoped_items)
}

pub(super) fn collect_non_exact_perfect_tactics(
    items: &[Spanned<ProofItem>],
    default_span: Span,
    _is_l3: bool,
) -> Vec<(String, Span)> {
    pub(super) fn walk(items: &[Spanned<ProofItem>], _default_span: Span, out: &mut Vec<(String, Span)>) {
        for item in items {
            match &item.node {
                ProofItem::Case { body, .. } => walk(body, item.span, out),
                ProofItem::HopChain { hops, .. } => {
                    for step in hops {
                        let k = step.strategy.kind.as_str();
                        // R2-UX-04: Zero-loss `stat_tvd` / `renyi` on `===` is an unverified
                        // gap (ParBaked/Underbaked), NEVER a Burnt `E_PROVER_PERF_NONZERO_BOUND`!
                        let zero_loss_stat = matches!(k, "stat_tvd" | "renyi")
                            && step
                                .loss
                                .as_ref()
                                .or(step.strategy.loss.as_deref())
                                .is_some_and(|l| {
                                    parse_bound_ast_with_consts(&l.node, &BTreeMap::new()).is_zero()
                                });
                        if !matches!(k, "egg" | "rewrite" | "canonicalize" | "reduce")
                            && !zero_loss_stat
                        {
                            out.push((k.to_string(), step.target.span));
                        }
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    let k = strat.kind.as_str();
                    let zero_loss_stat = matches!(k, "stat_tvd" | "renyi")
                        && strat.loss.as_deref().is_some_and(|l| {
                            parse_bound_ast_with_consts(&l.node, &BTreeMap::new()).is_zero()
                        });
                    if !matches!(k, "egg" | "rewrite" | "canonicalize" | "reduce")
                        && !zero_loss_stat
                    {
                        out.push((k.to_string(), item.span));
                    }
                }
                ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
            }
        }
    }
    let mut out = Vec::new();
    walk(items, default_span, &mut out);
    out
}

pub(super) fn normalize_case_key(kind: &str, parties: &[String]) -> String {
    let args = parties
        .iter()
        .map(|p| p.trim())
        .collect::<Vec<_>>()
        .join(",");
    format!("case_{}({args})", kind.to_ascii_lowercase())
}

pub(super) fn claim_is_syntactically_reflexive(claim: Option<&Spanned<Expr>>) -> bool {
    let Some(c) = claim else {
        return false;
    };
    match &c.node {
        Expr::Binary {
            op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
            lhs,
            rhs,
        } => expr_eq_ignore_span(&lhs.node, &rhs.node),
        _ => false,
    }
}

pub(super) fn is_scheme_kind_param(param: &Param) -> bool {
    let Some(TypeExpr::Named { path, .. }) = &param.ty else {
        return false;
    };
    let Some(last) = path.last() else {
        return false;
    };
    matches!(
        last.trim().to_ascii_lowercase().as_str(),
        "kem" | "symenc" | "aead" | "pke" | "mac" | "sig" | "hash" | "blockcipher"
    )
}
