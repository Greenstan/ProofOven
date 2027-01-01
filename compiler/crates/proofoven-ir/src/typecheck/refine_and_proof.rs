use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::format_expr;

fn eval_small_int_expr(e: &Expr) -> Option<i64> {
    match e {
        Expr::Int(n) => Some(*n as i64),
        Expr::Unary { op: UnaryOp::Neg, expr } => eval_small_int_expr(&expr.node).map(|v| -v),
        _ => None,
    }
}

fn parse_refine_kv_pairs(text: &str, out: &mut BTreeMap<String, String>) {
    for part in text.split(',') {
        let trimmed = part.trim();
        if let Some((k, v)) = trimmed.split_once('=') {
            let key = k.trim();
            let val = v.trim();
            if !key.is_empty() && !val.is_empty() {
                out.insert(key.to_string(), val.to_string());
            }
        }
    }
}

fn parse_signed_i64(s: &str) -> Option<i64> {
    let cleaned = s.trim().replace('_', "");
    cleaned.parse::<i64>().ok()
}

fn check_refine_threshold_stmts(
    target: &str,
    stmts: &[Spanned<Stmt>],
    default_n: Option<i64>,
    fallback_span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut kv: BTreeMap<String, String> = BTreeMap::new();
    let mut kv_spans: BTreeMap<String, Span> = BTreeMap::new();

    for s in stmts {
        let Stmt::Assign { pattern: Pattern::Ident(key), value, .. } = &s.node else {
            continue;
        };
        match key.as_str() {
            "profile" | "params" => {
                if let Expr::Map(entries) = &value.node {
                    for (ek, ev) in entries {
                        let k = match &ek.node {
                            Expr::Str(t) => t.clone(),
                            other => format_expr(other),
                        };
                        let v = match &ev.node {
                            Expr::Str(t) => t.clone(),
                            Expr::Int(n) => n.to_string(),
                            other => format_expr(other),
                        };
                        kv_spans.insert(k.clone(), ek.span);
                        kv.insert(k, v);
                    }
                } else {
                    let text = match &value.node {
                        Expr::Str(t) => t.clone(),
                        other => format_expr(other),
                    };
                    let mut local = BTreeMap::new();
                    parse_refine_kv_pairs(&text, &mut local);
                    for (k, v) in local {
                        kv_spans.insert(k.clone(), s.span);
                        kv.insert(k, v);
                    }
                }
            }
            "target" | "estimators" => {}
            other => {
                let val_str = match &value.node {
                    Expr::Str(t) => t.clone(),
                    _ => {
                        if let Some(n) = eval_small_int_expr(&value.node) {
                            n.to_string()
                        } else {
                            format_expr(&value.node)
                        }
                    }
                };
                kv_spans.insert(other.to_string(), s.span);
                kv.insert(other.to_string(), val_str);
            }
        }
    }

    // Lattice parameter blocks use `q` (and sometimes `t` for plaintext modulus in BFV/BGV),
    // so treat bare `t` as a threshold only when lattice modulus `q` is not set.
    let is_lattice_block = kv.contains_key("q") || kv.contains_key("eta") || kv.contains_key("sigma");
    let thresh_key = if kv.contains_key("threshold") {
        Some("threshold")
    } else if !is_lattice_block && kv.contains_key("t") {
        Some("t")
    } else {
        None
    };

    let Some(tk) = thresh_key else {
        return;
    };
    let Some(t_val) = kv.get(tk).and_then(|v| parse_signed_i64(v)) else {
        return;
    };
    let span = kv_spans.get(tk).copied().unwrap_or(fallback_span);

    let n_val = ["n", "parties", "signers", "total"]
        .iter()
        .find_map(|k| kv.get(*k).and_then(|v| parse_signed_i64(v)))
        .or(default_n);

    if t_val < 1 {
        diags.push(
            DiagnosticEnvelope::error(
                "E_REFINE_INVALID_THRESHOLD",
                OvenVerdict::Underbaked,
                span,
                format!(
                    "refine '{target}' has invalid threshold {tk} = {t_val}: threshold must be at least 1"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair("Set threshold `t` (or `threshold`) to an integer satisfying `1 <= t <= n`."),
        );
    } else if let Some(n) = n_val {
        if n < 1 || t_val > n {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_REFINE_INVALID_THRESHOLD",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "refine '{target}' has invalid threshold {tk} = {t_val} for n = {n}: requires 1 <= {tk} <= n"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair(format!(
                    "Ensure threshold satisfies `1 <= {tk} <= n` (e.g. lower `{tk}` to at most {n} or increase `n` to at least {t_val})."
                )),
            );
        }
    }
}

pub(super) fn check_proof_aliases_and_simulators(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut simulators: BTreeSet<String> = BTreeSet::new();
    for decl in decls {
        if let TopDecl::Simulator { name, .. } = &decl.node {
            simulators.insert(name.clone());
        }
    }
    fn check_strategy(
        strat: &HopStrategy,
        span: Span,
        simulators: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        if strat.kind == "rewrite" {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    "proof tactic alias `rewrite` is deprecated; use canonical `egg`",
                )
                .with_repair("Replace `by rewrite` with `by egg`."),
            );
        }
        for arg in &strat.args {
            let raw_arg = match &arg.node {
                Expr::Ident(id) => id.clone(),
                other => format_expr(other),
            };
            if matches!(raw_arg.as_str(), "auto" | "game_equiv" | "game_lower") {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_DEPRECATED_ATTR",
                        arg.span,
                        format!(
                            "proof tactic argument alias `{raw_arg}` is deprecated; use canonical `canonicalize` instead"
                        ),
                    )
                    .with_repair(
                        "Use `by canonicalize` instead of passing the legacy alias argument.",
                    ),
                );
            }
        }
        let _ = simulators;
    }
    fn walk(
        items: &[Spanned<ProofItem>],
        simulators: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for item in items {
            match &item.node {
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                } => {
                    let label = format!("{}({})", kind, parties.join(", "));
                    if let Some(sim_expr) = using {
                        let sim_txt = match &sim_expr.node {
                            Expr::Ident(id) => id.clone(),
                            Expr::Call { callee, .. } => match &callee.node {
                                Expr::Ident(id) => id.clone(),
                                other => format_expr(other),
                            },
                            other => format_expr(other),
                        };
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if !simulators.contains(sim_base) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_NAME_UNDEFINED",
                                    OvenVerdict::Underbaked,
                                    sim_expr.span,
                                    format!(
                                        "case '{label}' uses undeclared simulator '{sim_base}'"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `simulator {sim_base} for ... realizing ...:` in scope, or use a declared simulator."
                                )),
                            );
                        }
                    }
                    walk(body, simulators, diags);
                }
                ProofItem::HopChain { hops, .. } => {
                    for step in hops {
                        let valid_target =
                            crate::protocol_check::is_valid_decl_ref_expr(&step.target.node)
                                || matches!(&step.target.node, Expr::Index { .. });
                        if !valid_target {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    step.target.span,
                                    format!(
                                        "hop arrow `~>` target must be a game identifier or expression, got `{}`",
                                        format_expr(&step.target.node)
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(
                                    "Specify a declared game identifier or parameterized game call after `~>` (e.g. `G0 ~> G1 by eq`).",
                                ),
                            );
                        }
                        check_strategy(&step.strategy, step.target.span, simulators, diags);
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    check_strategy(strat, item.span, simulators, diags);
                }
                ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
            }
        }
    }
    for decl in decls {
        match &decl.node {
            TopDecl::Theorem { proof, .. } | TopDecl::Lemma { proof, .. } => {
                walk(proof, &simulators, diags);
            }
            _ => {}
        }
    }
}

pub(super) fn check_refine_targets_and_thresholds(
    items: &[Spanned<TopDecl>],
    all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut known_targets: BTreeSet<String> = BTreeSet::new();
    let mut default_n: Option<i64> = None;

    for decl in all_decls {
        match &decl.node {
            TopDecl::Theorem { name, .. }
            | TopDecl::Lemma { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Scheme { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. } => {
                known_targets.insert(name.clone());
            }
            TopDecl::Module { name, params, .. } => {
                known_targets.insert(name.clone());
                for p in params {
                    if matches!(p.name.as_str(), "n" | "parties" | "signers" | "total") {
                        if let Some(def) = &p.default {
                            if let Some(val) = eval_small_int_expr(&def.node) {
                                default_n = Some(val);
                            }
                        }
                    }
                }
            }
            TopDecl::Import(items) => {
                for it in items {
                    if let Some(alias) = &it.alias {
                        known_targets.insert(alias.clone());
                    } else if !it.group.is_empty() {
                        for g in &it.group {
                            known_targets.insert(g.clone());
                        }
                    } else if let Some(last) = it.path.last() {
                        known_targets.insert(last.clone());
                    }
                }
            }
            _ => {}
        }
    }

    check_refine_targets_in_scope(items, &known_targets, default_n, diags);
}

fn check_refine_targets_in_scope(
    items: &[Spanned<TopDecl>],
    known_targets: &BTreeSet<String>,
    default_n: Option<i64>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Kimi:RT-5-13: duplicate-refine tracking is scoped per module/block so distinct
    // module-local theorems `M1.t` and `M2.t` can each have `refine t:`.
    let mut seen_refine_targets: BTreeMap<String, Span> = BTreeMap::new();
    for decl in items {
        match &decl.node {
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                check_refine_targets_in_scope(body, known_targets, default_n, diags);
            }
            TopDecl::Refine { target, body } => {
                if let Some(prev_span) = seen_refine_targets.get(target) {
                    let mut d = DiagnosticEnvelope::error(
                        "E_DUPLICATE_DECL",
                        OvenVerdict::Raw,
                        decl.span,
                        format!("duplicate refine block for target '{target}'"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Merge the two `refine {target}:` blocks into one or remove the duplicate."
                    ));
                    d.secondary_spans
                        .push((*prev_span, format!("first refine block for '{target}'")));
                    diags.push(d);
                } else {
                    seen_refine_targets.insert(target.clone(), decl.span);
                }
                let resolved = known_targets.contains(target)
                    || target
                        .rsplit_once('.')
                        .is_some_and(|(_, suffix)| known_targets.contains(suffix));
                if !resolved {
                    let suggestion = if known_targets.is_empty() {
                        "Declare a matching `theorem`, `lemma`, `protocol`, or `scheme` before refining it."
                            .to_string()
                    } else {
                        let sample: Vec<&str> =
                            known_targets.iter().take(6).map(String::as_str).collect();
                        format!(
                            "Check spelling of '{target}'; declared target symbols in scope include: {}.",
                            sample.join(", ")
                        )
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_REFINE_UNKNOWN_TARGET",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "refine block targets unknown symbol '{target}' (no matching theorem, lemma, protocol, scheme, or module in scope)"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(suggestion),
                    );
                }
                check_refine_threshold_stmts(target, body, default_n, decl.span, diags);
            }
            TopDecl::Theorem { name, refine, .. } if !refine.is_empty() => {
                check_refine_threshold_stmts(name, refine, default_n, decl.span, diags);
            }
            _ => {}
        }
    }
}

// ===========================================================================
// 13. Cross-Party Private Variable Scoping & Wire Tuple Arity Checking
// ===========================================================================

