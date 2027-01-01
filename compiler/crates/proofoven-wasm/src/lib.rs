#![forbid(unsafe_code)]

use proofoven_cryptanalysis::plugin_registry::{DetectorRegistry, PluginFinding};
use proofoven_cryptanalysis::symbolic_msr::{analyze_ir_symbolic, MsrBudget, SymbolicProtocolReport};
use proofoven_cryptanalysis::witness::{
    AccessModel, AnalysisReport, AttackGoal, AttackWitness,
};
use proofoven_cryptanalysis::zk_detectors::UnderConstrainedCircuitDetector;
use proofoven_cryptanalysis::{
    attack_summary, run_l1_falsifier, verify_oven_trace_equiv, AttackOptions, EquivBudget,
    EquivVerdict,
};
use proofoven_eval::{eval_expr, roast_file, run_tests, EvalOptions, EvalSession, Value};
use proofoven_ir::assumptions::is_known_std_notion;
use proofoven_ir::diag_registry::lookup_diagnostic;
use proofoven_ir::{
    lookup_primitive, lower_and_check, resolve_primitive, resolve_program_stubs, BurnCause,
    DiagnosticEnvelope, OvenVerdict, PrimitiveInfo, PrimitiveKind, PrimitiveStatus,
    RankedCandidate, RejectedCandidate, ResolveOptions, ResolveOutcome, ResolveQuery, Severity,
    ThreatLevel, TypedIr,
};
use proofoven_latex::{export_latex, LatexStyle};
use proofoven_certcheck::{
    check_certificate, check_certificate_json, CertCheckResult, CheckLimits, ProofCertificateV1,
};
use proofoven_lean_bridge::{emit_certcheck_v1, emit_lean_certificate};
use proofoven_prover::{
    check_infoflow, lookup_std_notion, prove_ir, ComplexityEstimate, HopStatus, ProverConfig,
    ProverReport, TheoremProofReport, STD_NOTIONS_V1,
};
use proofoven_syntax::{
    parse, parse_expr, BinOp, Expr, LambdaBody, Level, Param, ParseError, ProofItem, ProtoStmt,
    SourceFile, Span, Spanned, Stmt, StubLaw, TopDecl, TypeExpr,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use wasm_bindgen::prelude::*;

#[derive(Serialize)]
struct WasmDiag {
    code: String,
    severity: String,
    message: String,
    line: usize,
    col: usize,
    hint: Option<String>,
}

fn byte_offset_to_line_col(source: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(source.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for (i, ch) in source.char_indices() {
        if i >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

fn parse_errors_to_diags(source: &str, errs: &[ParseError]) -> Vec<WasmDiag> {
    errs.iter()
        .map(|e| {
            let (line, col) = byte_offset_to_line_col(source, e.span.start);
            WasmDiag {
                code: "E_SYN_PARSE".to_string(),
                severity: "error".to_string(),
                message: e.message.clone(),
                line,
                col,
                hint: None,
            }
        })
        .collect()
}

fn env_diags_to_wasm(source: &str, diags: &[DiagnosticEnvelope]) -> Vec<WasmDiag> {
    diags
        .iter()
        .map(|d| {
            let (line, col) = byte_offset_to_line_col(source, d.primary_span.start);
            let severity = match d.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
                Severity::Note => "info",
            }
            .to_string();
            let hint = if d.repair_recipe.is_empty() {
                None
            } else {
                Some(d.repair_recipe.join(" "))
            };
            WasmDiag {
                code: d.code.clone(),
                severity,
                message: d.message.clone(),
                line,
                col,
                hint,
            }
        })
        .collect()
}

fn parse_seed(seed_hex: &str) -> u64 {
    let trimmed = seed_hex.trim();
    if trimmed.is_empty() {
        return 0x5052_4F4F_4630_3031;
    }
    let stripped = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    u64::from_str_radix(stripped, 16).unwrap_or(0x5052_4F4F_4630_3031)
}

fn to_json<T: Serialize>(v: &T) -> String {
    serde_json::to_string(v).unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#))
}

#[derive(Serialize)]
struct CheckResponse {
    ok: bool,
    blake3: Option<String>,
    level: Option<String>,
    diagnostics: Vec<WasmDiag>,
    protocols: usize,
    theorems: usize,
    functions: usize,
}

#[wasm_bindgen]
pub fn check(source: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&CheckResponse {
                ok: false,
                blake3: None,
                level: None,
                diagnostics: parse_errors_to_diags(source, &errs),
                protocols: 0,
                theorems: 0,
                functions: 0,
            });
        }
    };
    let compiled = lower_and_check(ast);
    let mut env_diags = compiled.diagnostics.clone();
    env_diags.extend(DetectorRegistry::validate_oven_plugins(&compiled.ir.ast));
    env_diags.extend(validate_claim_notion_resolution(
        &compiled.ir.ast,
        &compiled.ir,
    ));
    env_diags = dedup_env_diags(env_diags);
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &env_diags);
    let diagnostics = env_diags_to_wasm(source, &env_diags);
    let has_errors = has_s1_err || diagnostics.iter().any(|d| d.severity == "error");
    to_json(&CheckResponse {
        ok: !has_errors,
        blake3: Some(compiled.ir.blake3_digest.clone()),
        level: Some(format!("{:?}", compiled.ir.level)),
        diagnostics,
        protocols: compiled.ir.proto_items.len(),
        theorems: compiled.ir.theorem_items.len(),
        functions: compiled.ir.bitword_items.len(),
    })
}

#[derive(Serialize)]
struct RoastResponse {
    ok: bool,
    logs: Vec<String>,
    warnings: Vec<String>,
    outputs: serde_json::Value,
    party_views: serde_json::Value,
    trace: serde_json::Value,
    tests: serde_json::Value,
    expr_result: Option<String>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn roast(source: &str, seed_hex: &str, expr: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&RoastResponse {
                ok: false,
                logs: vec![],
                warnings: vec![],
                outputs: serde_json::Value::Null,
                party_views: serde_json::Value::Array(vec![]),
                trace: serde_json::Value::Array(vec![]),
                tests: serde_json::Value::Array(vec![]),
                expr_result: None,
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast.clone());
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    let diagnostics = env_diags_to_wasm(source, &compiled.diagnostics);
    if has_s1_err {
        return to_json(&RoastResponse {
            ok: false,
            logs: vec![],
            warnings: vec![],
            outputs: serde_json::Value::Null,
            party_views: serde_json::Value::Array(vec![]),
            trace: serde_json::Value::Array(vec![]),
            tests: serde_json::Value::Array(vec![]),
            expr_result: None,
            diagnostics,
            error: Some("Static check failed in .oven source".to_string()),
        });
    }

    let mut opts = EvalOptions::default();
    opts.allow_io = false;
    opts.max_steps = 5_000_000;
    if seed_hex.trim().eq_ignore_ascii_case("os") {
        opts = opts.with_os_entropy();
    } else {
        opts.seed = parse_seed(seed_hex);
    }

    let report = match roast_file(&ast, opts.clone()) {
        Ok(r) => r,
        Err(err) => {
            return to_json(&RoastResponse {
                ok: false,
                logs: vec![],
                warnings: vec![],
                outputs: serde_json::Value::Null,
                party_views: serde_json::Value::Array(vec![]),
                trace: serde_json::Value::Array(vec![]),
                tests: serde_json::Value::Array(vec![]),
                expr_result: None,
                diagnostics,
                error: Some(err),
            });
        }
    };

    let (tests_val, test_err) = match run_tests(&ast, opts.clone()) {
        Ok(ts) => {
            let failing: Vec<String> = ts
                .iter()
                .filter(|t| !t.passed)
                .map(|t| {
                    let status = if t.inconclusive {
                        "inconclusive"
                    } else {
                        "failed"
                    };
                    match &t.error {
                        Some(msg) => format!("{} ({status}: {msg})", t.name),
                        None => format!("{} ({status})", t.name),
                    }
                })
                .collect();
            let err = if failing.is_empty() {
                None
            } else {
                Some(format!("Test(s) did not pass: {}", failing.join("; ")))
            };
            (
                serde_json::to_value(ts).unwrap_or(serde_json::Value::Array(vec![])),
                err,
            )
        }
        Err(e) => (serde_json::Value::Array(vec![]), Some(e)),
    };

    let mut expr_result = None;
    let mut expr_err = None;
    if !expr.trim().is_empty() {
        match parse_expr(expr) {
            Ok(parsed_expr) => match eval_expr(Some(&ast), &parsed_expr, opts) {
                Ok(val) => expr_result = Some(val.last_value.to_display_string()),
                Err(e) => expr_err = Some(e),
            },
            Err(errs) => {
                expr_err = Some(
                    errs.into_iter()
                        .map(|e| e.message)
                        .collect::<Vec<_>>()
                        .join("; "),
                );
            }
        }
    }

    let mut combined_logs = report.prints;
    combined_logs.extend(report.logs);
    let views: Vec<_> = report.party_views.into_values().collect();

    let combined_err = expr_err.or(test_err);
    to_json(&RoastResponse {
        ok: !has_s1_err && combined_err.is_none(),
        logs: combined_logs,
        warnings: report.warnings,
        outputs: serde_json::Value::String(report.last_value.to_display_string()),
        party_views: serde_json::to_value(views).unwrap_or(serde_json::Value::Array(vec![])),
        trace: serde_json::to_value(report.trace).unwrap_or(serde_json::Value::Array(vec![])),
        tests: tests_val,
        expr_result,
        diagnostics,
        error: combined_err,
    })
}

#[derive(Serialize)]
struct BakeResponse {
    ok: bool,
    verdict: String,
    diagnostics: Vec<WasmDiag>,
    report: serde_json::Value,
    lean_code: Option<String>,
    error: Option<String>,
}

/// Fold every `Severity::Error` diagnostic into an accumulated `OvenVerdict`, taking the
/// worst (highest-severity) verdict impact. Any `Severity::Error` whose declared
/// `verdict_impact` is non-failing (`Baked`/`Proofed`/`NoClaims`/`ParBaked`) is promoted
/// fail-closed to `OvenVerdict::Raw` so an error diagnostic can NEVER yield a passing verdict.
fn fold_error_diagnostics(base: OvenVerdict, diags: &[DiagnosticEnvelope]) -> (OvenVerdict, bool) {
    let mut worst = base;
    let mut has_error = false;
    for d in diags {
        if d.severity == Severity::Error {
            has_error = true;
            let impact = match d.verdict_impact {
                OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked => OvenVerdict::Raw,
                failing => failing,
            };
            if impact > worst {
                worst = impact;
            }
        }
    }
    (worst, has_error)
}

/// Return true if `v` represents a failing bake outcome (`Raw`, `Burnt`, `BurntWeak`, `Underbaked`).
fn is_failing_verdict(v: OvenVerdict) -> bool {
    matches!(
        v,
        OvenVerdict::Raw
            | OvenVerdict::Burnt
            | OvenVerdict::BurntWeak
            | OvenVerdict::Underbaked
    )
}

/// Cap browser WASM verdicts: the browser build never runs the Lean 4 kernel, so it
/// can never award `Baked`. Clean results without theorems/protocols report `NoClaims`,
/// and clean results with claims report `Proofed`.
fn cap_wasm_verdict(v: OvenVerdict, has_claims: bool) -> OvenVerdict {
    match v {
        OvenVerdict::Baked => {
            if has_claims {
                OvenVerdict::Proofed
            } else {
                OvenVerdict::NoClaims
            }
        }
        other => other,
    }
}

/// Validate caller-supplied `target_bits`, rejecting non-finite or negative values
/// (including `-0.0`) instead of silently coercing them to `128.0`.
fn validate_target_bits(target_bits: f64) -> Result<f64, String> {
    if !target_bits.is_finite() || target_bits < 0.0 || target_bits.is_sign_negative() {
        return Err(format!(
            "invalid target_bits `{target_bits}`: must be finite and non-negative"
        ));
    }
    Ok(target_bits)
}

fn invalid_target_bits_diag(msg: &str) -> WasmDiag {
    WasmDiag {
        code: "E_ATTR_INVALID_ARG".to_string(),
        severity: "error".to_string(),
        message: msg.to_string(),
        line: 1,
        col: 1,
        hint: Some("Pass a finite non-negative target_bits value (e.g. 128.0).".to_string()),
    }
}

fn dedup_env_diags(diags: Vec<DiagnosticEnvelope>) -> Vec<DiagnosticEnvelope> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(diags.len());
    for d in diags {
        let key = (
            d.code.clone(),
            d.primary_span.start,
            d.primary_span.end,
            d.message.clone(),
        );
        if seen.insert(key) {
            out.push(d);
        }
    }
    out
}

fn expr_claim_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => expr_claim_name(&base.node).map(|b| format!("{b}.{field}")),
        Expr::Call { callee, .. } => expr_claim_name(&callee.node),
        _ => None,
    }
}

fn collect_games_in_ast(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Game { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Assumption { games, .. } => collect_games_in_ast(games, out),
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_games_in_ast(body, out),
            _ => {}
        }
    }
}

fn collect_scheme_names_in_ast_qualified(
    items: &[Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeSet<String>,
) {
    for item in items {
        match &item.node {
            TopDecl::Scheme { name, body, .. } => {
                out.insert(name.clone());
                if !prefix.is_empty() {
                    out.insert(format!("{}.{name}", prefix.join(".")));
                }
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_scheme_names_in_ast_qualified(body, &next, out);
            }
            TopDecl::SchemeAlias { name, .. } => {
                out.insert(name.clone());
                if !prefix.is_empty() {
                    out.insert(format!("{}.{name}", prefix.join(".")));
                }
            }
            TopDecl::Module { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_scheme_names_in_ast_qualified(body, &next, out);
            }
            TopDecl::Algebra { body, .. } | TopDecl::Impl { body, .. } => {
                collect_scheme_names_in_ast_qualified(body, prefix, out);
            }
            _ => {}
        }
    }
}

struct NotionClaimLoc {
    theorem_name: String,
    scheme_name: String,
    notion_raw: String,
    scheme_span: Span,
    notion_span: Span,
}

fn collect_notion_claims_in_ast(
    items: &[Spanned<TopDecl>],
    out: &mut BTreeMap<String, NotionClaimLoc>,
) {
    for item in items {
        match &item.node {
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                if let Some(claim) = &headers.claim
                    && let Expr::Binary {
                        op: BinOp::IsNotion,
                        lhs,
                        rhs,
                    } = &claim.node
                {
                    let scheme_name =
                        expr_claim_name(&lhs.node).unwrap_or_else(|| "<scheme>".to_string());
                    let notion_raw =
                        expr_claim_name(&rhs.node).unwrap_or_else(|| "<notion>".to_string());
                    out.insert(
                        name.clone(),
                        NotionClaimLoc {
                            theorem_name: name.clone(),
                            scheme_name,
                            notion_raw,
                            scheme_span: lhs.span,
                            notion_span: rhs.span,
                        },
                    );
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_notion_claims_in_ast(body, out),
            _ => {}
        }
    }
}

/// Strictly resolve every `claim: S is N` notion and scheme name against
/// `is_known_std_notion` / `std.notions` / declared games and declared schemes,
/// matching CLI `check` and `bake` parity.
fn validate_claim_notion_resolution(ast: &SourceFile, ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut locs = BTreeMap::new();
    collect_notion_claims_in_ast(&ast.items, &mut locs);
    if locs.is_empty() {
        return Vec::new();
    }
    let mut declared_games = BTreeSet::new();
    collect_games_in_ast(&ast.items, &mut declared_games);
    let mut scheme_names = BTreeSet::new();
    for s in &ir.schemes {
        scheme_names.insert(s.name.clone());
        scheme_names.insert(s.qualified_name.clone());
    }
    collect_scheme_names_in_ast_qualified(&ast.items, &[], &mut scheme_names);

    let registered_list = STD_NOTIONS_V1
        .iter()
        .map(|n| n.name)
        .collect::<Vec<_>>()
        .join(", ");

    let mut diags = Vec::new();
    for loc in locs.values() {
        let scheme_ok = if loc.scheme_name.contains('.') {
            scheme_names.contains(&loc.scheme_name)
        } else {
            let scheme_leaf = loc.scheme_name.rsplit('.').next().unwrap_or(&loc.scheme_name);
            scheme_names.contains(&loc.scheme_name)
                || scheme_names
                    .iter()
                    .any(|n| n == scheme_leaf || n.rsplit('.').next() == Some(scheme_leaf))
        };
        if !scheme_ok {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNBOUND_GAME",
                    OvenVerdict::Underbaked,
                    loc.scheme_span,
                    format!(
                        "claim scheme '{}' in '{}' (`{} is {}`) does not resolve to any declared `scheme` in scope",
                        loc.scheme_name, loc.theorem_name, loc.scheme_name, loc.notion_raw
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Declare `scheme {} is <Kind>:` in scope before stating `claim: {} is {}`.",
                    loc.scheme_name, loc.scheme_name, loc.notion_raw
                )),
            );
        }

        let raw = loc.notion_raw.trim();
        let stripped = raw.strip_prefix("std.notions.").unwrap_or(raw);
        let is_std = is_known_std_notion(raw) || lookup_std_notion(raw).is_some();
        let is_declared_game = declared_games.iter().any(|g| {
            g == raw
                || g.eq_ignore_ascii_case(raw)
                || g == stripped
                || g.eq_ignore_ascii_case(stripped)
        });
        if !is_std && !is_declared_game {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNKNOWN_NOTION",
                    OvenVerdict::Underbaked,
                    loc.notion_span,
                    format!(
                        "unknown security notion '{}' in claim `{} is {}` (not registered in std.notions and not a declared `game` notion in scope); registered std.notions are: {}",
                        raw, loc.scheme_name, raw, registered_list
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Use a registered std.notions notion (e.g. IND_CPA, IND_CCA2, EUF_CMA, PRP, SPRP) or declare `game {raw}:` in scope."
                )),
            );
        }
    }
    diags
}

fn ast_has_user_plugins(items: &[Spanned<TopDecl>]) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::Detector { .. } | TopDecl::AttackModel { .. } => true,
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Scheme { body, .. }
        | TopDecl::Impl { body, .. } => ast_has_user_plugins(body),
        _ => false,
    })
}

fn ast_has_circuit_items(items: &[Spanned<TopDecl>]) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::ZkTx { .. } => true,
        TopDecl::Fn { attrs, .. } => attrs.iter().any(|a| {
            matches!(
                a.name.to_ascii_lowercase().as_str(),
                "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
            )
        }),
        TopDecl::Protocol { attrs, .. } => attrs.iter().any(|a| {
            matches!(
                a.name.to_ascii_lowercase().as_str(),
                "circuit" | "zk_circuit" | "r1cs" | "plonk"
            )
        }),
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Scheme { body, .. }
        | TopDecl::Impl { body, .. } => ast_has_circuit_items(body),
        _ => false,
    })
}

fn ast_has_inline_tests_or_schemes(items: &[Spanned<TopDecl>]) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::Test { .. } | TopDecl::Property { .. } | TopDecl::Scheme { .. } => true,
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Impl { body, .. } => ast_has_inline_tests_or_schemes(body),
        _ => false,
    })
}

fn expr_walk(expr: &Expr, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    if pred(expr) {
        return true;
    }
    match expr {
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_walk(&expr.node, pred),
        Expr::Binary { lhs, rhs, .. } => {
            expr_walk(&lhs.node, pred) || expr_walk(&rhs.node, pred)
        }
        Expr::Call { callee, using, args } => {
            expr_walk(&callee.node, pred)
                || using.iter().any(|(_, e)| expr_walk(&e.node, pred))
                || args.iter().any(|a| expr_walk(&a.value.node, pred))
        }
        Expr::Field { base, .. } => expr_walk(&base.node, pred),
        Expr::Index { base, index } => {
            expr_walk(&base.node, pred) || expr_walk(&index.node, pred)
        }
        Expr::Slice { base, start, end } => {
            expr_walk(&base.node, pred)
                || start.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
                || end.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Expr::Range { start, end, .. } => {
            expr_walk(&start.node, pred) || expr_walk(&end.node, pred)
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            elems.iter().any(|e| expr_walk(&e.node, pred))
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|(k, v)| expr_walk(&k.node, pred) || expr_walk(&v.node, pred)),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            expr_walk(&elem.node, pred)
                || expr_walk(&iter.node, pred)
                || filter.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => expr_walk(&e.node, pred),
            LambdaBody::Block(stmts) => stmts_walk(stmts, pred),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_walk(&cond.node, pred)
                || expr_walk(&then_expr.node, pred)
                || expr_walk(&else_expr.node, pred)
        }
        Expr::Realizes { proto, func } => {
            expr_walk(&proto.node, pred) || expr_walk(&func.node, pred)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            expr_walk(&construction.node, pred)
                || expr_walk(&ideal.node, pred)
                || simulator.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => false,
    }
}

fn stmt_walk(stmt: &Stmt, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    match stmt {
        Stmt::Assign { value, .. } => expr_walk(&value.node, pred),
        Stmt::Sample { dist, .. } => expr_walk(&dist.node, pred),
        Stmt::Recv { source, .. } => expr_walk(&source.node, pred),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => expr_walk(&cond.node, pred),
        Stmt::Print(es) | Stmt::Log(es) => es.iter().any(|e| expr_walk(&e.node, pred)),
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => expr_walk(&e.node, pred),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => expr_walk(&msg.node, pred),
        Stmt::Leak(args) | Stmt::Plot { args } => {
            args.iter().any(|a| expr_walk(&a.value.node, pred))
        }
        Stmt::Return(opt) | Stmt::Break(opt) => {
            opt.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Stmt::For { iter, body, .. } => {
            expr_walk(&iter.node, pred) || stmts_walk(body, pred)
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            expr_walk(&cond.node, pred)
                || expected_iters
                    .as_ref()
                    .is_some_and(|e| expr_walk(&e.node, pred))
                || stmts_walk(body, pred)
        }
        Stmt::Loop { body } => stmts_walk(body, pred),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_walk(&cond.node, pred)
                || stmts_walk(then_branch, pred)
                || else_branch.as_ref().is_some_and(|b| stmts_walk(b, pred))
        }
        Stmt::Match { scrutinee, arms } => {
            expr_walk(&scrutinee.node, pred)
                || arms.iter().any(|(_, b)| stmts_walk(b, pred))
        }
        Stmt::StepRound { round } => expr_walk(&round.node, pred),
        Stmt::Time { expr, iters, .. } => {
            expr_walk(&expr.node, pred)
                || iters.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Stmt::BigO { target, vary } => {
            expr_walk(&target.node, pred)
                || vary.iter().any(|(_, e)| expr_walk(&e.node, pred))
        }
        Stmt::Abort(_) | Stmt::Continue => false,
    }
}

fn stmts_walk(stmts: &[Spanned<Stmt>], pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    stmts.iter().any(|s| stmt_walk(&s.node, pred))
}

fn proto_stmts_walk(stmts: &[Spanned<ProtoStmt>], pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    stmts.iter().any(|s| match &s.node {
        ProtoStmt::State(fields) => fields.iter().any(|(_, e)| expr_walk(&e.node, pred)),
        ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
            proto_stmts_walk(body, pred)
        }
        ProtoStmt::LoopRound { range, body, .. } => {
            expr_walk(&range.node, pred) || proto_stmts_walk(body, pred)
        }
        ProtoStmt::PartyBlock { body, .. } => stmts_walk(body, pred),
        ProtoStmt::SendArrow { msg, .. } => expr_walk(&msg.node, pred),
        ProtoStmt::OnHandler {
            args, guard, body, ..
        } => {
            args.iter().any(|e| expr_walk(&e.node, pred))
                || guard.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
                || stmts_walk(body, pred)
        }
        ProtoStmt::Stmt(st) => stmt_walk(st, pred),
    })
}

fn ast_has_diff_construct(items: &[Spanned<TopDecl>]) -> bool {
    let mut is_diff_call = |e: &Expr| -> bool {
        if let Expr::Call { callee, .. } = e {
            match &callee.node {
                Expr::Ident(name) => name.eq_ignore_ascii_case("diff"),
                Expr::Field { field, .. } => field.eq_ignore_ascii_case("diff"),
                _ => false,
            }
        } else {
            false
        }
    };
    items.iter().any(|item| match &item.node {
        TopDecl::Protocol { body, oracles, .. } => {
            proto_stmts_walk(body, &mut is_diff_call)
                || oracles
                    .iter()
                    .any(|(_, e)| expr_walk(&e.node, &mut is_diff_call))
        }
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Scheme { body, .. }
        | TopDecl::Impl { body, .. } => ast_has_diff_construct(body),
        _ => false,
    })
}

fn registered_plugin_diag_code(code: &str, is_error: bool) -> String {
    if lookup_diagnostic(code).is_some() {
        code.to_string()
    } else if is_error {
        "E_DET_USER_PLUGIN".to_string()
    } else {
        "W_HEURISTIC_FINDING".to_string()
    }
}

fn plugin_finding_to_diag(f: &PluginFinding) -> (DiagnosticEnvelope, bool) {
    let sev_low = f.severity.trim().to_ascii_lowercase();
    let is_error =
        f.reexecuted_verified || matches!(sev_low.as_str(), "error" | "critical" | "burnt");
    let code = registered_plugin_diag_code(&f.code, is_error);
    let msg = format!("[plugin `{}` on `{}`] {}", f.strategy_id, f.target, f.message);
    let mut d = if is_error {
        DiagnosticEnvelope::error(code, OvenVerdict::Burnt, Span::default(), msg)
            .with_cause(BurnCause::AttackWitness)
    } else if matches!(sev_low.as_str(), "info" | "note") {
        let mut note = DiagnosticEnvelope::warning(code, Span::default(), msg);
        note.severity = Severity::Note;
        note
    } else {
        DiagnosticEnvelope::warning(code, Span::default(), msg)
    };
    if let Some(ref hint) = f.repair_hint
        && !hint.is_empty()
    {
        d = d.with_repair(hint.clone());
    }
    (d, is_error)
}

fn promote_verdict(cur: OvenVerdict, next: OvenVerdict) -> OvenVerdict {
    if next > cur { next } else { cur }
}

/// Run ZK/AC4 circuit detectors, user `detector`/`attack_model` plugins, and
/// `verify_oven_trace_equiv` (when `diff` protocol constructs are present),
/// folding findings into `analysis`. Shared by `run_wasm_stage1_stage2_gate` and `attack`.
fn run_extra_cryptanalysis_checks(ir: &TypedIr, analysis: &mut AnalysisReport) {
    let attack_opts = AttackOptions::default();

    // 1. Validate & execute user `detector` / `attack_model` plugins.
    if ast_has_user_plugins(&ir.ast.items) {
        let mut registry = DetectorRegistry::new();
        let (loaded_count, schema_diags) = registry.load_oven_plugins_checked(&ir.ast);
        for d in schema_diags {
            if d.severity == Severity::Error {
                analysis.verdict = promote_verdict(analysis.verdict, d.verdict_impact);
            }
            analysis.diagnostics.push(d);
        }
        if loaded_count > 0 {
            let report = registry.run_filtered_many_with_options(
                &ir.ast,
                ir,
                None,
                &[],
                Some(attack_opts),
            );
            for f in &report.findings {
                let (diag, is_error) = plugin_finding_to_diag(f);
                if is_error {
                    let witness = AttackWitness {
                        attack_id: format!("PLG-{}", f.code),
                        attack_class: "UserPluginFinding".to_string(),
                        target_name: f.target.clone(),
                        summary: format!("[{}] {}", f.strategy_id, f.message),
                        reexecuted_verified: f.reexecuted_verified,
                        trace_steps: vec![format!(
                            "User plugin `{}` matched `{}` (severity={})",
                            f.strategy_id, f.target, f.severity
                        )],
                        recovered_secret: None,
                        observed_advantage: Some(1.0),
                        claimed_bound: None,
                        goal: Some(AttackGoal::PolicyViolation),
                        access_model: Some(AccessModel::StaticAudit),
                        queries: None,
                        data_bytes: None,
                        repair_recipe: f
                            .repair_hint
                            .iter()
                            .filter(|h| !h.is_empty())
                            .cloned()
                            .collect(),
                        diagnostic: diag.clone(),
                    };
                    analysis.witnesses.push(witness);
                    analysis.verdict = promote_verdict(analysis.verdict, OvenVerdict::Burnt);
                }
                analysis.diagnostics.push(diag);
            }
        }
    }

    // 2. Run 3-tier AC4-style F_p + SAT dual-witness ZK circuit analysis on `zk_tx` / `@circuit`.
    if !ir.zktx_items.is_empty() || ast_has_circuit_items(&ir.ast.items) {
        let zk_findings = UnderConstrainedCircuitDetector::new().analyze(&ir.ast, ir);
        for f in zk_findings {
            let span = ir
                .zktx_items
                .iter()
                .find(|z| z.name == f.target)
                .map(|z| z.span)
                .unwrap_or_default();
            let sev_low = f.severity.trim().to_ascii_lowercase();
            let is_error = matches!(sev_low.as_str(), "error" | "critical" | "burnt");
            let code = if !f.code.trim().is_empty() {
                f.code.clone()
            } else if is_error {
                "E_ZK_UNCONSTRAINED_WITNESS".to_string()
            } else {
                "W_HEURISTIC_FINDING".to_string()
            };
            let mut msg = format!("ZK circuit `{}`: {}", f.target, f.message);
            if let Some(ref ce) = f.counterexample {
                msg.push_str(&format!(" (counterexample: {ce})"));
            }
            if is_error {
                let mut diag = DiagnosticEnvelope::error(code, OvenVerdict::Burnt, span, msg)
                    .with_cause(BurnCause::AttackWitness);
                if !f.repair_hint.is_empty() {
                    diag = diag.with_repair(f.repair_hint.clone());
                }
                let witness = AttackWitness {
                    attack_id: format!("ZK-{}", f.code),
                    attack_class: "ZkCircuitDefect".to_string(),
                    target_name: f.target.clone(),
                    summary: f.message.clone(),
                    reexecuted_verified: f.counterexample.is_some(),
                    trace_steps: vec![format!(
                        "UnderConstrainedCircuitDetector flagged `{}` on witness `{}`",
                        f.target, f.witness_var
                    )],
                    recovered_secret: f.counterexample.clone(),
                    observed_advantage: Some(1.0),
                    claimed_bound: Some(0.0),
                    goal: Some(AttackGoal::SoundnessBreak),
                    access_model: Some(AccessModel::StaticAudit),
                    queries: None,
                    data_bytes: None,
                    repair_recipe: if f.repair_hint.is_empty() {
                        Vec::new()
                    } else {
                        vec![f.repair_hint.clone()]
                    },
                    diagnostic: diag.clone(),
                };
                analysis.witnesses.push(witness);
                analysis.diagnostics.push(diag);
                analysis.verdict = promote_verdict(analysis.verdict, OvenVerdict::Burnt);
            } else {
                let mut diag = DiagnosticEnvelope::warning(code, span, msg);
                if !f.repair_hint.is_empty() {
                    diag = diag.with_repair(f.repair_hint.clone());
                }
                analysis.diagnostics.push(diag);
            }
        }
    }

    // 3. Run trace-equivalence verification when `diff` protocol constructs are present.
    if ast_has_diff_construct(&ir.ast.items) {
        match verify_oven_trace_equiv(ir, &EquivBudget::default()) {
            Ok(results) => {
                for (protocol, verdict) in results {
                    match verdict {
                        EquivVerdict::Equivalent { .. } => {}
                        EquivVerdict::Distinguished(trace) => {
                            let diag = DiagnosticEnvelope::error(
                                "E_CA_ATTACK_VERIFIED",
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "Protocol `{protocol}` failed trace equivalence: distinguishing trace found ({trace:?})."
                                ),
                            )
                            .with_cause(BurnCause::AttackWitness)
                            .with_repair(
                                "Ensure `diff(...)` branches remain observationally indistinguishable to the adversary.",
                            );
                            let witness = AttackWitness {
                                attack_id: "EQUIV-DISTINGUISHED".to_string(),
                                attack_class: "TraceEquivalenceBreak".to_string(),
                                target_name: protocol,
                                summary: "Observational/trace-equivalence distinguisher found"
                                    .to_string(),
                                reexecuted_verified: true,
                                trace_steps: vec![format!("{trace:?}")],
                                recovered_secret: None,
                                observed_advantage: Some(1.0),
                                claimed_bound: Some(0.0),
                                goal: Some(AttackGoal::Distinguisher),
                                access_model: Some(AccessModel::ActiveProtocol),
                                queries: None,
                                data_bytes: None,
                                repair_recipe: vec![
                                    "Remove observable differences between left and right `diff(...)` branches."
                                        .to_string(),
                                ],
                                diagnostic: diag.clone(),
                            };
                            analysis.witnesses.push(witness);
                            analysis.diagnostics.push(diag);
                            analysis.verdict = promote_verdict(analysis.verdict, OvenVerdict::Burnt);
                        }
                        EquivVerdict::Inconclusive { reason, .. } => {
                            let diag = DiagnosticEnvelope::error(
                                "W_ATTACK_INCONCLUSIVE",
                                OvenVerdict::Underbaked,
                                Span::default(),
                                format!(
                                    "Protocol `{protocol}` trace equivalence was inconclusive: {reason}"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap);
                            analysis.diagnostics.push(diag);
                            analysis.verdict =
                                promote_verdict(analysis.verdict, OvenVerdict::Underbaked);
                        }
                    }
                }
            }
            Err(err) => {
                let diag = DiagnosticEnvelope::error(
                    "W_ATTACK_INCONCLUSIVE",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!("Trace equivalence verification failed: {err}"),
                )
                .with_cause(BurnCause::CapabilityGap);
                analysis.diagnostics.push(diag);
                analysis.verdict = promote_verdict(analysis.verdict, OvenVerdict::Underbaked);
            }
        }
    }
}

fn find_theorem_decl<'a>(
    items: &'a [Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<&'a TopDecl> {
    for item in items {
        match &item.node {
            TopDecl::Theorem { name, .. } | TopDecl::Lemma { name, .. }
                if name == theorem_name =>
            {
                return Some(&item.node);
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(found) = find_theorem_decl(body, theorem_name) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn proof_items_walk(items: &[Spanned<ProofItem>], pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    items.iter().any(|item| match &item.node {
        ProofItem::Case { using, body, .. } => {
            using.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
                || proof_items_walk(body, pred)
        }
        ProofItem::Game { base, body, .. } => {
            base.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
                || stmts_walk(body, pred)
        }
        ProofItem::HopChain { start, hops } => {
            expr_walk(&start.node, pred)
                || hops.iter().any(|h| {
                    expr_walk(&h.target.node, pred)
                        || h.loss.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
                        || h.strategy.args.iter().any(|e| expr_walk(&e.node, pred))
                        || h.strategy
                            .loss
                            .as_ref()
                            .is_some_and(|e| expr_walk(&e.node, pred))
                })
        }
        ProofItem::ByStrategy(strategy) => {
            strategy.args.iter().any(|e| expr_walk(&e.node, pred))
                || strategy
                    .loss
                    .as_ref()
                    .is_some_and(|e| expr_walk(&e.node, pred))
        }
        ProofItem::CheckBound { lhs, rhs } => {
            expr_walk(&lhs.node, pred) || expr_walk(&rhs.node, pred)
        }
        ProofItem::Stmt(st) => stmt_walk(st, pred),
    })
}

fn ident_matches_target(ident: &str, target: &str) -> bool {
    ident == target || ident.rsplit('.').next() == Some(target)
}

fn text_has_ident_token(text: &str, target: &str) -> bool {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|tok| tok == target)
}

fn theorem_references_target(
    ast: &SourceFile,
    thm: &TheoremProofReport,
    target_name: &str,
) -> bool {
    if thm
        .sim_claim
        .as_ref()
        .is_some_and(|sc| ident_matches_target(&sc.protocol_name, target_name))
    {
        return true;
    }
    if thm
        .scheme_notion_claim
        .as_ref()
        .is_some_and(|sc| ident_matches_target(&sc.scheme_name, target_name))
    {
        return true;
    }
    if thm.hops.iter().any(|h| {
        text_has_ident_token(&h.from_game, target_name)
            || text_has_ident_token(&h.to_game, target_name)
    }) {
        return true;
    }
    let Some(decl) = find_theorem_decl(&ast.items, &thm.theorem_name) else {
        return false;
    };
    let (headers, proof) = match decl {
        TopDecl::Theorem { headers, proof, .. } | TopDecl::Lemma { headers, proof, .. } => {
            (headers, proof)
        }
        _ => return false,
    };
    let mut matches_target = |e: &Expr| -> bool {
        match e {
            Expr::Ident(s) => ident_matches_target(s, target_name),
            Expr::Field { field, .. } => field == target_name,
            _ => false,
        }
    };
    headers
        .claim
        .as_ref()
        .is_some_and(|c| expr_walk(&c.node, &mut matches_target))
        || headers
            .requires
            .iter()
            .any(|e| expr_walk(&e.node, &mut matches_target))
        || headers
            .assuming
            .iter()
            .any(|e| expr_walk(&e.node, &mut matches_target))
        || proof_items_walk(proof, &mut matches_target)
}

fn theorem_passes_without_admit(thm: &TheoremProofReport) -> bool {
    thm.admit_count == 0
        && !is_failing_verdict(thm.verdict)
        && thm.verdict != OvenVerdict::ParBaked
        && !thm.hops.iter().any(|h| {
            matches!(
                h.status,
                HopStatus::Admitted | HopStatus::Failed | HopStatus::Inconclusive
            )
        })
}

/// Per-target `R2-UX-02` empty-proof gate: every `protocol` with security headers
/// (`threat`/`realizes`/`assuming`/`requires`) and every `zk_tx` must be individually
/// covered by a passing 0-admit theorem referencing that target (no bypass via an
/// unrelated decoy lemma).
fn collect_r2_ux_02_empty_proof_diags(
    ir: &TypedIr,
    report: &ProverReport,
) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    for proto in &ir.proto_items {
        let has_security_header = proto.threat.is_some()
            || proto.realizes.is_some()
            || !proto.assuming.is_empty()
            || !proto.requires.is_empty();
        if !has_security_header {
            continue;
        }
        let covered = report
            .theorems
            .iter()
            .any(|t| theorem_passes_without_admit(t) && theorem_references_target(&ir.ast, t, &proto.name));
        if !covered {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_EMPTY_PROOF",
                    OvenVerdict::Underbaked,
                    proto.span,
                    format!(
                        "Protocol `{}` declares security headers (`threat`/`assuming`/`realizes`/`requires`) but has no passing 0-admit theorem proving it; cannot award PROOFED.",
                        proto.name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Add a passing 0-admit `theorem` referencing protocol `{}`.",
                    proto.name
                )),
            );
        }
    }
    for z in &ir.zktx_items {
        let covered = report
            .theorems
            .iter()
            .any(|t| theorem_passes_without_admit(t) && theorem_references_target(&ir.ast, t, &z.name));
        if !covered {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_EMPTY_PROOF",
                    OvenVerdict::Underbaked,
                    z.span,
                    format!(
                        "ZK contract `zk_tx {}` has no passing 0-admit soundness theorem; cannot award PROOFED.",
                        z.name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Add a passing 0-admit soundness `theorem` referencing `zk_tx {}`.",
                    z.name
                )),
            );
        }
    }
    diags
}

/// `S17-A-06` gate: WASM does not run CoreV3 / Lean certification, so any theorem retaining
/// `HopStatus::Inconclusive` fails closed as `Underbaked` (`E_PROVER_UNCHECKED_TACTIC`).
fn collect_s17_a_06_inconclusive_diags(report: &ProverReport) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    for thm in &report.theorems {
        if thm.hops.iter().any(|h| h.status == HopStatus::Inconclusive) {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNCHECKED_TACTIC",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "Theorem `{}` retains inconclusive hop(s) that were not certified in WASM; failing closed as Underbaked.",
                        thm.theorem_name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(
                    "Verify the deferred hop(s) with the native CLI at `level L3` (Stage 4 CoreV3 / Lean).",
                ),
            );
        }
    }
    diags
}

/// Outcome of the shared fail-closed Stage 1 (preheat/typecheck/infoflow) + Stage 2
/// (L1 falsifier, ZK/AC4, user plugins, inline tests, trace equivalence) gate used by all
/// WASM `bake*` entrypoints (`S17-A-05`, `FAM-21`).
struct WasmPreProverOutcome {
    failed: bool,
    verdict: OvenVerdict,
    diagnostics: Vec<WasmDiag>,
    stage2_report: Option<serde_json::Value>,
}

fn run_wasm_stage1_stage2_gate(
    source: &str,
    compiled: &proofoven_ir::CompileResult,
) -> WasmPreProverOutcome {
    let mut stage1_env = compiled.diagnostics.clone();
    stage1_env.extend(DetectorRegistry::validate_oven_plugins(&compiled.ir.ast));
    stage1_env.extend(validate_claim_notion_resolution(
        &compiled.ir.ast,
        &compiled.ir,
    ));
    stage1_env = dedup_env_diags(stage1_env);

    let mut all_diags = env_diags_to_wasm(source, &stage1_env);
    let (stage1_verdict, stage1_has_errors) =
        fold_error_diagnostics(OvenVerdict::Baked, &stage1_env);

    // If Stage 1 produced syntax/type/structural `Raw` errors, fail closed immediately
    // before running Stage 2 on ill-typed IR.
    if stage1_verdict == OvenVerdict::Raw {
        return WasmPreProverOutcome {
            failed: true,
            verdict: stage1_verdict,
            diagnostics: all_diags,
            stage2_report: None,
        };
    }

    // Stage 1b: Fast Owl-style information-flow pre-pass.
    let infoflow_report = check_infoflow(&compiled.ir.ast, &compiled.ir);
    let infoflow_diags: Vec<DiagnosticEnvelope> = infoflow_report
        .findings
        .iter()
        .map(|f| {
            let msg = format!(
                "[protocol `{}`] secret `{}` flows to sink `{}`: {} (hint: {})",
                f.protocol, f.variable, f.sink, f.message, f.repair_hint
            );
            if f.code == "E_INFOFLOW_SECRET_LEAK" {
                DiagnosticEnvelope::error(&f.code, OvenVerdict::Underbaked, f.span, msg)
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair(f.repair_hint.clone())
            } else {
                DiagnosticEnvelope::warning(&f.code, f.span, msg)
            }
        })
        .collect();
    all_diags.extend(env_diags_to_wasm(source, &infoflow_diags));
    let (after_infoflow_verdict, infoflow_has_errors) =
        fold_error_diagnostics(stage1_verdict, &infoflow_diags);

    // Stage 2: run L1 falsifier attacks, ZK/AC4 circuit analysis, user plugins, and
    // trace equivalence (when `diff` protocol constructs are present).
    let mut analysis = run_l1_falsifier(&compiled.ir);
    run_extra_cryptanalysis_checks(&compiled.ir, &mut analysis);

    // Stage 2b: inline tests & scheme auto-properties (non-I/O, bounded steps).
    let mut test_diags = Vec::new();
    if ast_has_inline_tests_or_schemes(&compiled.ir.ast.items) || !compiled.ir.schemes.is_empty() {
        let mut opts = EvalOptions::default();
        opts.allow_io = false;
        opts.max_steps = 5_000_000;
        opts.seed = 0x5052_4F4F_4630_3031;
        match run_tests(&compiled.ir.ast, opts) {
            Ok(outcomes) => {
                for t in outcomes {
                    if t.passed {
                        continue;
                    }
                    if t.inconclusive {
                        let reason = t
                            .error
                            .unwrap_or_else(|| "test/property inconclusive".to_string());
                        test_diags.push(DiagnosticEnvelope::error(
                            "W_ATTACK_INCONCLUSIVE",
                            OvenVerdict::Underbaked,
                            Span::default(),
                            format!(
                                "Inline test/property `{}` was inconclusive: {reason}",
                                t.name
                            ),
                        ));
                    } else {
                        let detail = t
                            .error
                            .unwrap_or_else(|| "assertion failed".to_string());
                        let ce = t
                            .shrunk_counterexample
                            .map(|c| format!(" (counterexample: {c})"))
                            .unwrap_or_default();
                        test_diags.push(
                            DiagnosticEnvelope::error(
                                "E_TEST_FAILED",
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "Inline test/property `{}` failed: {detail}{ce}",
                                    t.name
                                ),
                            )
                            .with_cause(BurnCause::AttackWitness),
                        );
                    }
                }
            }
            Err(err) => {
                test_diags.push(DiagnosticEnvelope::error(
                    "E_TEST_FAILED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!("Inline test/property runner failed: {err}"),
                ));
            }
        }
    }

    let mut stage2_env = dedup_env_diags(analysis.diagnostics.clone());
    stage2_env.extend(test_diags);
    all_diags.extend(env_diags_to_wasm(source, &stage2_env));

    let (mut combined_verdict, stage2_has_errors) =
        fold_error_diagnostics(after_infoflow_verdict, &stage2_env);
    // DEEP-AUX-08: `run_l1_falsifier` honestly returns `Underbaked` / `NoClaims` when no
    // attack witness is found (bounded L1 cannot prove security). Only hard Stage 2 failures
    // (`Burnt`, `BurntWeak`, `Raw`), error diagnostics, verified witnesses, or
    // `W_ATTACK_INCONCLUSIVE` should block Stage 3 from running.
    let stage2_inconclusive = stage2_env
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    if matches!(
        analysis.verdict,
        OvenVerdict::Raw | OvenVerdict::Burnt | OvenVerdict::BurntWeak
    ) {
        combined_verdict = promote_verdict(combined_verdict, analysis.verdict);
    }
    if stage2_inconclusive {
        combined_verdict = promote_verdict(combined_verdict, OvenVerdict::Underbaked);
    }
    if analysis.witnesses.iter().any(|w| w.reexecuted_verified) {
        combined_verdict = promote_verdict(combined_verdict, OvenVerdict::Burnt);
    }

    let failed = stage1_has_errors
        || infoflow_has_errors
        || stage2_has_errors
        || stage2_inconclusive
        || is_failing_verdict(combined_verdict);
    let stage2_report = if failed {
        Some(serde_json::json!({
            "attack_witnesses": analysis.witnesses,
            "horizon": analysis.horizon,
        }))
    } else {
        None
    };

    WasmPreProverOutcome {
        failed,
        verdict: combined_verdict,
        diagnostics: all_diags,
        stage2_report,
    }
}

#[wasm_bindgen]
pub fn bake_l2(source: &str, target_bits: f64, quantum: bool) -> String {
    let target_bits = match validate_target_bits(target_bits) {
        Ok(v) => v,
        Err(msg) => {
            return to_json(&BakeResponse {
                ok: false,
                verdict: "Raw".to_string(),
                diagnostics: vec![invalid_target_bits_diag(&msg)],
                report: serde_json::Value::Null,
                lean_code: None,
                error: Some(msg),
            });
        }
    };

    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&BakeResponse {
                ok: false,
                verdict: "Raw".to_string(),
                diagnostics: parse_errors_to_diags(source, &errs),
                report: serde_json::Value::Null,
                lean_code: None,
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let gate = run_wasm_stage1_stage2_gate(source, &compiled);
    let mut all_diags = gate.diagnostics;
    if gate.failed {
        return to_json(&BakeResponse {
            ok: false,
            verdict: format!("{:?}", gate.verdict),
            diagnostics: all_diags,
            report: gate.stage2_report.unwrap_or(serde_json::Value::Null),
            lean_code: None,
            error: None,
        });
    }

    let mut cfg = ProverConfig::default();
    cfg.target_bits = target_bits;
    cfg.quantum = quantum;

    let report = prove_ir(&compiled.ir, &cfg);
    let mut stage3_env = report.diagnostics.clone();
    stage3_env.extend(collect_s17_a_06_inconclusive_diags(&report));
    stage3_env.extend(collect_r2_ux_02_empty_proof_diags(&compiled.ir, &report));
    stage3_env = dedup_env_diags(stage3_env);
    all_diags.extend(env_diags_to_wasm(source, &stage3_env));

    let (folded_verdict, stage3_has_errors) =
        fold_error_diagnostics(report.verdict, &stage3_env);
    let has_claims =
        !compiled.ir.theorem_items.is_empty() || !compiled.ir.proto_items.is_empty();
    let final_verdict = cap_wasm_verdict(folded_verdict, has_claims);
    let ok = !stage3_has_errors && !is_failing_verdict(final_verdict);
    let lean_code = if ok {
        Some(emit_lean_certificate(&compiled.ir, &report))
    } else {
        None
    };

    to_json(&BakeResponse {
        ok,
        verdict: format!("{final_verdict:?}"),
        diagnostics: all_diags,
        report: serde_json::to_value(&report).unwrap_or(serde_json::Value::Null),
        lean_code,
        error: None,
    })
}

#[derive(Serialize)]
struct AttackResponse {
    ok: bool,
    verdict: String,
    summary: String,
    witnesses: serde_json::Value,
    horizon: serde_json::Value,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn attack(source: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&AttackResponse {
                ok: false,
                verdict: "RAW".to_string(),
                summary: "Parse failed".to_string(),
                witnesses: serde_json::Value::Array(vec![]),
                horizon: serde_json::Value::Null,
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let (s1_only_verdict, has_s1_err) =
        fold_error_diagnostics(OvenVerdict::Baked, &compiled.diagnostics);
    let mut analysis = run_l1_falsifier(&compiled.ir);
    if s1_only_verdict != OvenVerdict::Raw {
        run_extra_cryptanalysis_checks(&compiled.ir, &mut analysis);
    }
    let summary = attack_summary(&analysis);
    let mut all_env = compiled.diagnostics.clone();
    all_env.extend(analysis.diagnostics.clone());
    all_env = dedup_env_diags(all_env);
    let all_diags = env_diags_to_wasm(source, &all_env);

    let (folded_s1, _) = fold_error_diagnostics(analysis.verdict, &compiled.diagnostics);
    let (final_verdict, has_s2_err) = fold_error_diagnostics(folded_s1, &analysis.diagnostics);
    let has_inconclusive = analysis
        .diagnostics
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    let has_verified_witness = analysis.witnesses.iter().any(|w| w.reexecuted_verified);
    let ok = !has_s1_err
        && !has_s2_err
        && !has_inconclusive
        && !has_verified_witness
        && !matches!(
            final_verdict,
            OvenVerdict::Raw | OvenVerdict::Burnt | OvenVerdict::BurntWeak
        );

    to_json(&AttackResponse {
        ok,
        verdict: format!("{final_verdict:?}"),
        summary,
        witnesses: serde_json::to_value(&analysis.witnesses).unwrap_or(serde_json::Value::Array(vec![])),
        horizon: serde_json::to_value(&analysis.horizon).unwrap_or(serde_json::Value::Null),
        diagnostics: all_diags,
        error: None,
    })
}

#[derive(Serialize)]
struct EstimateResponse {
    ok: bool,
    estimates: serde_json::Value,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn estimate(source: &str, target_bits: f64, quantum: bool) -> String {
    let target_bits = match validate_target_bits(target_bits) {
        Ok(v) => v,
        Err(msg) => {
            return to_json(&EstimateResponse {
                ok: false,
                estimates: serde_json::Value::Array(vec![]),
                diagnostics: vec![invalid_target_bits_diag(&msg)],
                error: Some(msg),
            });
        }
    };

    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&EstimateResponse {
                ok: false,
                estimates: serde_json::Value::Array(vec![]),
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let cfg = ProverConfig {
        target_bits,
        quantum,
        strict_l3: false,
        ..ProverConfig::default()
    };

    let mut prover_report = prove_ir(&compiled.ir, &cfg);
    let mut all_env = compiled.diagnostics.clone();
    all_env.extend(validate_claim_notion_resolution(
        &compiled.ir.ast,
        &compiled.ir,
    ));

    let mut has_admit = false;
    let mut has_failing_thm = false;
    let mut extra_diags = Vec::new();
    for thm in &mut prover_report.theorems {
        let thm_has_inconc = thm
            .hops
            .iter()
            .any(|h| h.status == HopStatus::Inconclusive);
        let thm_has_admit = thm.admit_count > 0
            || thm.hops.iter().any(|h| h.status == HopStatus::Admitted);
        if thm_has_admit {
            has_admit = true;
        }
        if thm_has_inconc {
            thm.verdict = promote_verdict(thm.verdict, OvenVerdict::Underbaked);
            prover_report.verdict = promote_verdict(prover_report.verdict, OvenVerdict::Underbaked);
            extra_diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNCHECKED_TACTIC",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "Theorem `{}` retains inconclusive hop(s) that were not certified in WASM; security estimate is unverified.",
                        thm.theorem_name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap),
            );
        }
        if is_failing_verdict(thm.verdict) {
            has_failing_thm = true;
        }
        if (thm_has_inconc || thm_has_admit || is_failing_verdict(thm.verdict))
            && let Some(est) = thm.complexity.as_mut()
        {
            est.meets_target = false;
        }
        extra_diags.extend(thm.diagnostics.clone());
    }

    let omitted_diags = collect_r2_ux_02_empty_proof_diags(&compiled.ir, &prover_report);
    let has_omitted_proof = !omitted_diags.is_empty();

    all_env.extend(prover_report.diagnostics.clone());
    all_env.extend(extra_diags);
    all_env.extend(omitted_diags);
    all_env = dedup_env_diags(all_env);

    let estimates: Vec<ComplexityEstimate> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();
    let any_below_target = estimates.iter().any(|e| !e.meets_target);
    let (folded_verdict, has_any_err) = fold_error_diagnostics(prover_report.verdict, &all_env);
    let ok = !has_any_err
        && !has_admit
        && !has_omitted_proof
        && !has_failing_thm
        && !any_below_target
        && !is_failing_verdict(folded_verdict)
        && folded_verdict != OvenVerdict::ParBaked;

    to_json(&EstimateResponse {
        ok,
        estimates: serde_json::to_value(&estimates).unwrap_or(serde_json::Value::Array(vec![])),
        diagnostics: env_diags_to_wasm(source, &all_env),
        error: None,
    })
}

#[derive(Serialize)]
struct CookLatexResponse {
    ok: bool,
    tex: Option<String>,
    tikz: Option<String>,
    bigo_table: Option<String>,
    bibtex: Option<String>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn cook_latex(source: &str, style: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&CookLatexResponse {
                ok: false,
                tex: None,
                tikz: None,
                bigo_table: None,
                bibtex: None,
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let latex_style = match style.to_ascii_lowercase().as_str() {
        "algorithm2e" => LatexStyle::Algorithm2e,
        "tikz" => LatexStyle::Tikz,
        _ => LatexStyle::Cryptocode,
    };

    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    match export_latex(&compiled.ir, latex_style, false) {
        Ok(bundle) => to_json(&CookLatexResponse {
            ok: !has_s1_err,
            tex: Some(bundle.tex),
            tikz: Some(bundle.tikz),
            bigo_table: Some(bundle.bigo_table),
            bibtex: Some(bundle.bibtex),
            diagnostics: env_diags_to_wasm(source, &compiled.diagnostics),
            error: if has_s1_err {
                Some("Static check failed; LaTeX output may be incomplete".to_string())
            } else {
                None
            },
        }),
        Err(err) => to_json(&CookLatexResponse {
            ok: false,
            tex: None,
            tikz: None,
            bigo_table: None,
            bibtex: None,
            diagnostics: env_diags_to_wasm(source, &compiled.diagnostics),
            error: Some(err),
        }),
    }
}

// ===========================================================================
// Pillar 6.6 Property-Directed Primitive Resolver (byte-identical JSON parity
// with `oven resolve --json`)
// ===========================================================================

const LAW_CHECK_TRIALS: usize = 6;
const LAW_BASE_SEED: u64 = 0x5052_4F4F_4630_3031;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct LawRejection {
    candidate: String,
    law_name: String,
    trial: usize,
    inputs: BTreeMap<String, String>,
    reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct ResolvedStubJson {
    stub_name: String,
    query: ResolveQuery,
    outcome: ResolveOutcome,
    law_rejections: Vec<LawRejection>,
    using_flag: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
struct ResolveJsonReport {
    ok: bool,
    level: String,
    allow_legacy: bool,
    quantum: bool,
    entries: Vec<ResolvedStubJson>,
    emit_using: Vec<String>,
    diagnostics: Vec<DiagnosticEnvelope>,
    error: Option<String>,
}

fn wasm_level_name(level: Level) -> &'static str {
    match level {
        Level::L0 => "L0",
        Level::L1 => "L1",
        Level::L2 => "L2",
        Level::L3 => "L3",
    }
}

fn stdlib_namespace_for_primitive(name: &str) -> &'static str {
    match name {
        "P256" | "P384" | "Ristretto255" | "BLS12_381" => "std.ec",
        "RSA_OAEP" | "RSA_PSS" => "std.pk",
        "SigmaBullets" => "std.zk",
        "TraitorTracing" | "BroadcastEnc" | "IPFE" | "ABE" | "PuncturedPRF" | "VDF" | "TLP"
        | "FROST" | "AdaptorSig" | "PathORAM" => "std.adv",
        "CBC_MAC" | "TripleDES" | "AES_CBC_NoMAC" | "MD5" | "SHA1" | "DES" | "DoubleDES"
        | "RC4" | "AES_ECB" | "TextbookRSA" | "CRC32" => "std.legacy",
        "Caesar" | "Vigenere" | "Affine" | "Substitution" | "Hill" | "RailFence" => {
            "std.classical"
        }
        _ => "std.crypto",
    }
}

fn runtime_eval_name(name: &str) -> &str {
    match name {
        "ChaCha20Poly1305" => "ChaCha20_Poly1305",
        other => other,
    }
}

fn collect_stub_laws(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, Vec<StubLaw>>) {
    for item in items {
        match &item.node {
            TopDecl::Stub {
                name, constraints, ..
            } => {
                if !constraints.laws.is_empty() {
                    out.insert(name.clone(), constraints.laws.clone());
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_stub_laws(body, out),
            _ => {}
        }
    }
}

#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let w = self.next_u64().to_le_bytes();
            let take = (len - out.len()).min(8);
            out.extend_from_slice(&w[..take]);
        }
        out
    }
}

fn format_value_short(v: &Value) -> String {
    match v {
        Value::Bytes(bs) => {
            let mut hex = String::with_capacity(2 + bs.len() * 2);
            hex.push_str("0x");
            for b in bs {
                hex.push_str(&format!("{b:02x}"));
            }
            hex
        }
        other => other.to_display_string(),
    }
}

fn synth_param_value(
    param: &Param,
    info: Option<&PrimitiveInfo>,
    trial: usize,
    rng: &mut SplitMix64,
) -> Value {
    let lower = param.name.to_ascii_lowercase();
    let ty_is_int = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path
                .last()
                .is_some_and(|s| matches!(s.as_str(), "Int" | "Nat" | "i64" | "u64" | "BigInt"))
    );
    let ty_is_bool = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path.last().is_some_and(|s| matches!(s.as_str(), "Bool" | "bool"))
    );
    let ty_is_str = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path.last().is_some_and(|s| matches!(s.as_str(), "Str" | "String"))
    );

    if ty_is_bool {
        return Value::Bool((rng.next_u64() & 1) == 1);
    }
    if ty_is_int {
        return Value::Int(((rng.next_u64() % 1000) + 1) as i128);
    }
    if ty_is_str {
        let len = [4, 8, 12, 16, 20, 24][trial % 6];
        let s: String = rng
            .next_bytes(len)
            .into_iter()
            .map(|b| (b'a' + (b % 26)) as char)
            .collect();
        return Value::Str(s);
    }

    let key_bytes = info
        .map(|i| (i.signature.key_bits as usize) / 8)
        .filter(|&n| n > 0)
        .unwrap_or(32);
    let nonce_bytes = info
        .map(|i| (i.signature.nonce_bits as usize) / 8)
        .filter(|&n| n > 0)
        .unwrap_or(12);
    let kind = info.map(|i| i.kind);
    let prim_name = info.map(|i| i.name).unwrap_or("");

    if matches!(lower.as_str(), "k" | "key" | "sk" | "k1" | "k2")
        || lower.starts_with("key_")
    {
        return Value::Bytes(rng.next_bytes(key_bytes));
    }
    if matches!(lower.as_str(), "n" | "nonce" | "iv" | "n1" | "n2")
        || lower.starts_with("nonce_")
    {
        return Value::Bytes(rng.next_bytes(nonce_bytes));
    }
    if matches!(lower.as_str(), "ad" | "aad") {
        let len = if trial == 0 { 0 } else { (trial * 7) % 32 + 1 };
        return Value::Bytes(rng.next_bytes(len));
    }
    if prim_name == "Paillier"
        && (lower == "m" || lower == "m1" || lower == "m2" || lower == "x" || lower == "y")
    {
        return Value::Int(((rng.next_u64() % 50) + 1) as i128);
    }
    if matches!(kind, Some(PrimitiveKind::BlockCipher))
        && matches!(lower.as_str(), "m" | "pt" | "x" | "block")
    {
        let block_len = if prim_name == "DES" || prim_name == "TripleDES" || prim_name == "DoubleDES"
        {
            8
        } else {
            16
        };
        return Value::Bytes(rng.next_bytes(block_len));
    }

    let msg_len = [16, 0, 1, 32, 47, 64][trial % 6];
    Value::Bytes(rng.next_bytes(msg_len))
}

fn build_law_preamble(stub_name: &str, cand: &RankedCandidate, info: Option<&PrimitiveInfo>) -> String {
    let rt_name = runtime_eval_name(&cand.name);
    let mut src = String::new();
    let ns = stdlib_namespace_for_primitive(rt_name);
    src.push_str(&format!("import {ns}.{rt_name}\n"));
    if stub_name != rt_name {
        src.push_str(&format!("import {ns}.{rt_name} as {stub_name}\n"));
    }

    let key_bits = info.map(|i| i.signature.key_bits).unwrap_or(0);
    let nonce_bits = info.map(|i| i.signature.nonce_bits).unwrap_or(0);
    let out_bits = info.map(|i| i.signature.tag_or_out_bits).unwrap_or(0);
    src.push_str(&format!("key_len = {key_bits}\n"));
    src.push_str(&format!("nonce_len = {nonce_bits}\n"));
    src.push_str(&format!("tag_len = {out_bits}\n"));
    src.push_str(&format!("out_len = {out_bits}\n"));
    src.push_str(&format!("classical_bits = {}\n", cand.classical_bits));
    src.push_str(&format!("quantum_bits = {}\n", cand.quantum_bits));

    match cand.kind {
        PrimitiveKind::Aead => {
            src.push_str(&format!(
                "fn enc(k, n, m, ad):\n  return {rt_name}.encrypt(k, n, ad, m)\n\
                 fn dec(k, n, ct_tag, ad):\n  (ct, tag) = ct_tag\n  return {rt_name}.decrypt(k, n, ad, ct, tag)\n"
            ));
        }
        PrimitiveKind::Hash => {
            if rt_name == "Poseidon2" || rt_name == "Ascon" {
                src.push_str(&format!(
                    "fn hash(m):\n  return {rt_name}.hash(m)\nfn H(m):\n  return {rt_name}.hash(m)\n"
                ));
            } else {
                src.push_str(&format!(
                    "fn hash(m):\n  return {rt_name}(m)\nfn H(m):\n  return {rt_name}(m)\n"
                ));
            }
        }
        PrimitiveKind::Mac => {
            if rt_name == "HMAC_SHA256" {
                src.push_str(
                    "fn mac(k, m):\n  return HMAC_SHA256(k, m)\n\
                     fn verify(k, m, t):\n  return HMAC_SHA256(k, m) == t\n",
                );
            } else {
                src.push_str(&format!(
                    "fn mac(k, m):\n  return {rt_name}.mac(k, m)\n\
                     fn verify(k, m, t):\n  return {rt_name}.verify(k, m, t)\n"
                ));
            }
        }
        PrimitiveKind::BlockCipher => {
            src.push_str(&format!(
                "fn enc(k, m):\n  return {rt_name}.encrypt(k, m)\n\
                 fn dec(k, c):\n  return {rt_name}.decrypt(k, c)\n"
            ));
        }
        PrimitiveKind::StreamCipher | PrimitiveKind::SymEncMode => {
            src.push_str(&format!(
                "fn enc(k, n, m):\n  return {rt_name}.encrypt(k, n, m)\n\
                 fn dec(k, n, c):\n  return {rt_name}.decrypt(k, n, c)\n"
            ));
        }
        PrimitiveKind::Kem => {
            src.push_str(&format!(
                "fn keygen():\n  return {rt_name}.keygen()\n\
                 fn encaps(ek):\n  return {rt_name}.encaps(ek)\n\
                 fn decaps(dk, ct):\n  return {rt_name}.decaps(dk, ct)\n"
            ));
        }
        PrimitiveKind::Pke => {
            src.push_str(&format!(
                "fn keygen():\n  return {rt_name}.keygen()\n\
                 fn enc(pk, m):\n  return {rt_name}.encrypt(pk, m)\n\
                 fn dec(sk, c):\n  return {rt_name}.decrypt(sk, c)\n"
            ));
        }
        _ => {}
    }
    src
}

fn check_candidate_laws(
    stub_name: &str,
    cand: &RankedCandidate,
    laws: &[StubLaw],
) -> Result<(), LawRejection> {
    if laws.is_empty() {
        return Ok(());
    }
    if cand.is_combinator {
        return Err(LawRejection {
            candidate: cand.name.clone(),
            law_name: laws[0].name.clone(),
            trial: 0,
            inputs: BTreeMap::new(),
            reason: "combinator recipe is not directly executable for behavioral law verification"
                .to_string(),
        });
    }
    if !cand.runtime_backed {
        return Err(LawRejection {
            candidate: cand.name.clone(),
            law_name: laws[0].name.clone(),
            trial: 0,
            inputs: BTreeMap::new(),
            reason: "metadata-only primitive is not runtime-backed in proofoven-eval; cannot verify behavioral law"
                .to_string(),
        });
    }

    let info = lookup_primitive(&cand.name);
    let preamble_src = build_law_preamble(stub_name, cand, info);
    let preamble_ast = match parse(&preamble_src) {
        Ok(ast) => ast,
        Err(errs) => {
            return Err(LawRejection {
                candidate: cand.name.clone(),
                law_name: laws[0].name.clone(),
                trial: 0,
                inputs: BTreeMap::new(),
                reason: format!("internal law harness parse error: {errs:?}"),
            });
        }
    };

    for (law_idx, law) in laws.iter().enumerate() {
        let trials = if law.params.is_empty() {
            1
        } else {
            LAW_CHECK_TRIALS
        };
        let mut rng = SplitMix64(
            LAW_BASE_SEED
                ^ ((law_idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                ^ (cand.name.len() as u64),
        );

        for trial in 0..trials {
            let mut opts = EvalOptions::default();
            opts.allow_io = false;
            opts.max_steps = 500_000;
            opts.seed = LAW_BASE_SEED.wrapping_add((law_idx as u64) * 100 + trial as u64);

            let mut session = EvalSession::new(opts);
            if let Err(err) = session.load_file(&preamble_ast) {
                return Err(LawRejection {
                    candidate: cand.name.clone(),
                    law_name: law.name.clone(),
                    trial,
                    inputs: BTreeMap::new(),
                    reason: format!("law harness setup failed: {err}"),
                });
            }

            let mut bound_inputs = BTreeMap::new();
            for p in &law.params {
                let val = synth_param_value(p, info, trial, &mut rng);
                bound_inputs.insert(p.name.clone(), format_value_short(&val));
                session.define_local(p.name.clone(), val);
            }

            match session.eval_expr(&law.expr) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!("law `{}` evaluated to `false`", law.name),
                    });
                }
                Ok(other) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!(
                            "law `{}` returned non-boolean value `{}`",
                            law.name,
                            other.to_display_string()
                        ),
                    });
                }
                Err(err) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!("law `{}` raised runtime error: {err}", law.name),
                    });
                }
            }
        }
    }

    Ok(())
}

/// Resolve constrained Pillar 6.6 `stub` declarations in `.oven` source, returning
/// byte-identical deterministic JSON matching `oven resolve --json`.
#[wasm_bindgen]
pub fn resolve(src: &str, allow_legacy: bool, quantum: bool) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            let msg = errs
                .iter()
                .map(|e| e.message.clone())
                .collect::<Vec<_>>()
                .join("; ");
            return to_json(&ResolveJsonReport {
                ok: false,
                level: "L1".to_string(),
                allow_legacy,
                quantum,
                entries: Vec::new(),
                emit_using: Vec::new(),
                diagnostics: Vec::new(),
                error: Some(format!("Syntax error in .oven source: {msg}")),
            });
        }
    };

    let opts = ResolveOptions {
        allow_legacy,
        allow_combinators: true,
        require_runtime_backed: false,
        strict: false,
        auto_resolve: false,
    };
    let base_report = resolve_program_stubs(&ast, &opts);
    let mut stub_laws = BTreeMap::new();
    collect_stub_laws(&ast.items, &mut stub_laws);

    let mut entries = Vec::new();
    let mut emit_using = Vec::new();
    let mut diagnostics = Vec::new();

    for d in &base_report.diagnostics {
        if d.code == "E_L3_UNPINNED_AUTO_RESOLVE" {
            diagnostics.push(d.clone());
        }
    }

    for raw_entry in base_report.entries {
        let mut query = raw_entry.query;
        let mut outcome = if quantum && matches!(query.threat, None | Some(ThreatLevel::Ppt)) {
            query.threat = Some(ThreatLevel::Qpt);
            resolve_primitive(&query)
        } else {
            raw_entry.outcome
        };

        let mut law_rejections = Vec::new();
        if let Some(laws) = stub_laws.get(&raw_entry.stub_name)
            && !laws.is_empty()
            && let ResolveOutcome::Resolved { candidates } = outcome
        {
            let mut surviving = Vec::new();
            for cand in candidates {
                match check_candidate_laws(&raw_entry.stub_name, &cand, laws) {
                    Ok(()) => surviving.push(cand),
                    Err(rej) => law_rejections.push(rej),
                }
            }
            if surviving.is_empty() {
                let mut mus = Vec::new();
                for r in &law_rejections {
                    let tag = format!("law:{}", r.law_name);
                    if !mus.contains(&tag) {
                        mus.push(tag);
                    }
                }
                let rejected_near_misses: Vec<RejectedCandidate> = law_rejections
                    .iter()
                    .map(|r| {
                        let inputs_fmt = if r.inputs.is_empty() {
                            String::new()
                        } else {
                            let pairs: Vec<String> = r
                                .inputs
                                .iter()
                                .map(|(k, v)| format!("{k}={v}"))
                                .collect();
                            format!(" [counterexample: {}]", pairs.join(", "))
                        };
                        let info = lookup_primitive(&r.candidate);
                        RejectedCandidate {
                            name: r.candidate.clone(),
                            kind: info.map(|i| i.kind).unwrap_or(PrimitiveKind::Aead),
                            is_combinator: false,
                            status: info.map(|i| i.status).unwrap_or(PrimitiveStatus::Recommended),
                            failed_constraints: vec![format!("{}{}", r.reason, inputs_fmt)],
                        }
                    })
                    .collect();
                outcome = ResolveOutcome::NoMatch {
                    code: "E_RESOLVE_NO_MATCH".to_string(),
                    minimal_unsat_subset: mus,
                    rejected_near_misses,
                    reason: format!(
                        "All runtime-backed candidates failed behavioral law check(s) for stub `{}`",
                        raw_entry.stub_name
                    ),
                };
            } else {
                for (idx, c) in surviving.iter_mut().enumerate() {
                    c.rank = idx + 1;
                }
                outcome = ResolveOutcome::Resolved {
                    candidates: surviving,
                };
            }
        }

        match &outcome {
            ResolveOutcome::Resolved { candidates } => {
                if let Some(top) = candidates.first() {
                    emit_using.push(format!("--using {}={}", raw_entry.stub_name, top.name));
                }
            }
            ResolveOutcome::Impossible {
                code,
                theorem_ref,
                reason,
            } => {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        code.clone(),
                        OvenVerdict::Burnt,
                        raw_entry.span,
                        format!(
                            "stub '{}' specifies a theoretically impossible primitive ({theorem_ref}): {reason}",
                            raw_entry.stub_name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Relax the contradictory cryptographic requirements in the stub specification."),
                );
            }
            ResolveOutcome::LegacyOnly { code, reason, .. } => {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        code.clone(),
                        OvenVerdict::BurntWeak,
                        raw_entry.span,
                        format!("stub '{}': {reason}", raw_entry.stub_name),
                    )
                    .with_cause(BurnCause::WeakBitSecurity)
                    .with_repair("Upgrade the stub requirements to match a modern Recommended primitive, or pass --allow-legacy for educational analysis."),
                );
            }
            ResolveOutcome::NoMatch {
                code,
                minimal_unsat_subset,
                reason,
                ..
            } => {
                let mut d = DiagnosticEnvelope::error(
                    code.clone(),
                    OvenVerdict::Underbaked,
                    raw_entry.span,
                    format!("stub '{}': {reason}", raw_entry.stub_name),
                )
                .with_cause(BurnCause::CapabilityGap);
                if !minimal_unsat_subset.is_empty() {
                    d = d.with_repair(format!(
                        "Relax at least one constraint in the minimal unsatisfiable subset: [{}]",
                        minimal_unsat_subset.join(", ")
                    ));
                }
                diagnostics.push(d);
            }
        }

        let using_flag = outcome
            .candidates()
            .first()
            .map(|top| format!("--using {}={}", raw_entry.stub_name, top.name));
        entries.push(ResolvedStubJson {
            stub_name: raw_entry.stub_name,
            query,
            outcome,
            law_rejections,
            using_flag,
        });
    }

    let ok = diagnostics.is_empty();
    to_json(&ResolveJsonReport {
        ok,
        level: wasm_level_name(base_report.level).to_string(),
        allow_legacy,
        quantum,
        entries,
        emit_using,
        diagnostics,
        error: None,
    })
}

// ===========================================================================
// Pillar 6.2 Observational / Trace Equivalence Verifier (`trace_equiv`)
// ===========================================================================

#[derive(Serialize)]
struct TraceEquivEntry {
    protocol: String,
    status: String,
    verdict: EquivVerdict,
}

#[derive(Serialize)]
struct TraceEquivResponse {
    ok: bool,
    all_equivalent: bool,
    entries: Vec<TraceEquivEntry>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

/// Run the Pillar 6.2 observational / trace-equivalence engine on `.oven` protocol source.
#[wasm_bindgen]
pub fn trace_equiv(src: &str) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&TraceEquivResponse {
                ok: false,
                all_equivalent: false,
                entries: Vec::new(),
                diagnostics: parse_errors_to_diags(src, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    let diagnostics = env_diags_to_wasm(src, &compiled.diagnostics);
    match verify_oven_trace_equiv(&compiled.ir, &EquivBudget::default()) {
        Ok(results) => {
            let entries: Vec<TraceEquivEntry> = results
                .into_iter()
                .map(|(protocol, verdict)| {
                    let status = match &verdict {
                        EquivVerdict::Equivalent { .. } => "equivalent",
                        EquivVerdict::Distinguished(_) => "distinguished",
                        EquivVerdict::Inconclusive { .. } => "inconclusive",
                    }
                    .to_string();
                    TraceEquivEntry {
                        protocol,
                        status,
                        verdict,
                    }
                })
                .collect();
            let all_equivalent = !entries.is_empty()
                && entries.iter().all(|e| e.status == "equivalent");
            to_json(&TraceEquivResponse {
                ok: !has_s1_err,
                all_equivalent: !has_s1_err && all_equivalent,
                entries,
                diagnostics,
                error: None,
            })
        }
        Err(err) => to_json(&TraceEquivResponse {
            ok: false,
            all_equivalent: false,
            entries: Vec::new(),
            diagnostics,
            error: Some(err),
        }),
    }
}

// ===========================================================================
// Native Symbolic MSR Engine (`symbolic_msr`, EXPERIMENTAL — Spec 17 W5 / S17-A-04)
// ===========================================================================

#[derive(Serialize)]
struct SymbolicMsrResponse {
    ok: bool,
    engine_id: &'static str,
    trust_level: &'static str,
    experimental_warning: &'static str,
    reports: Vec<SymbolicProtocolReport>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

/// Run the native bounded symbolic MSR engine (`proofoven-cryptanalysis::symbolic_msr`)
/// on `.oven` protocol source. Always badged `EXPERIMENTAL` (not a replacement for
/// reference Tamarin `1.12.0` / ProVerif `2.05`).
#[wasm_bindgen]
pub fn symbolic_msr(src: &str) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&SymbolicMsrResponse {
                ok: false,
                engine_id: "native-symbolic-msr",
                trust_level: "EXPERIMENTAL",
                experimental_warning:
                    "EXPERIMENTAL native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.",
                reports: Vec::new(),
                diagnostics: parse_errors_to_diags(src, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    let diagnostics = env_diags_to_wasm(src, &compiled.diagnostics);
    if has_s1_err {
        return to_json(&SymbolicMsrResponse {
            ok: false,
            engine_id: "native-symbolic-msr",
            trust_level: "EXPERIMENTAL",
            experimental_warning:
                "EXPERIMENTAL native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.",
            reports: Vec::new(),
            diagnostics,
            error: Some("Stage 1 static/type check failed".to_string()),
        });
    }

    let reports = analyze_ir_symbolic(&compiled.ir, &MsrBudget::default());
    to_json(&SymbolicMsrResponse {
        ok: true,
        engine_id: "native-symbolic-msr",
        trust_level: "EXPERIMENTAL",
        experimental_warning:
            "EXPERIMENTAL native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.",
        reports,
        diagnostics,
        error: None,
    })
}

// ===========================================================================
// Phase 7 Pure-Rust L3 Certificate Verification in WebAssembly (`verify_cert`,
// `bake_and_certify_rust`)
// ===========================================================================

/// Verify a canonical `ProofCertificateV1` JSON string in WebAssembly using pure-Rust
/// `proofoven-certcheck`, returning byte-identical deterministic JSON `CertCheckResult`.
#[wasm_bindgen]
pub fn verify_cert(cert_json: &str) -> String {
    let result = check_certificate_json(cert_json);
    to_json(&result)
}

#[derive(Serialize)]
struct BakeCertifyRustResponse {
    ok: bool,
    verdict: String,
    certified_rust: bool,
    level: String,
    blake3_digest: Option<String>,
    proof_pure_digest: Option<String>,
    certificates: Vec<ProofCertificateV1>,
    cert_results: Vec<CertCheckResult>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

/// Run the full ProofOven bake pipeline (`parse` -> `lower_and_check` -> L1 falsifier ->
/// game-hop prover -> `emit_certcheck_v1` -> pure-Rust `proofoven-certcheck`) in WebAssembly!
#[wasm_bindgen]
pub fn bake_and_certify_rust(src: &str, quantum: bool) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&BakeCertifyRustResponse {
                ok: false,
                verdict: "Raw".to_string(),
                certified_rust: false,
                level: "L0".to_string(),
                blake3_digest: None,
                proof_pure_digest: None,
                certificates: Vec::new(),
                cert_results: Vec::new(),
                diagnostics: parse_errors_to_diags(src, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let level = compiled.ir.level;
    let level_str = wasm_level_name(level).to_string();
    let blake3_digest = Some(compiled.ir.blake3_digest.clone());
    let proof_pure_digest = Some(compiled.ir.proof_pure_digest.clone());

    // Stages 1 + 2: shared fail-closed preheat/typecheck + L1 falsifier gate (`S17-A-05`).
    let gate = run_wasm_stage1_stage2_gate(src, &compiled);
    let mut all_diags = gate.diagnostics;
    if gate.failed {
        return to_json(&BakeCertifyRustResponse {
            ok: false,
            verdict: format!("{:?}", gate.verdict),
            certified_rust: false,
            level: level_str,
            blake3_digest,
            proof_pure_digest,
            certificates: Vec::new(),
            cert_results: Vec::new(),
            diagnostics: all_diags,
            error: None,
        });
    }

    // Stage 3: Prover
    let cfg = ProverConfig {
        target_bits: 128.0,
        quantum,
        strict_l3: level == Level::L3,
        ..ProverConfig::default()
    };
    let report = prove_ir(&compiled.ir, &cfg);
    let mut stage3_env = report.diagnostics.clone();
    stage3_env.extend(collect_s17_a_06_inconclusive_diags(&report));
    stage3_env.extend(collect_r2_ux_02_empty_proof_diags(&compiled.ir, &report));
    stage3_env = dedup_env_diags(stage3_env);
    all_diags.extend(env_diags_to_wasm(src, &stage3_env));

    let (folded_verdict, stage3_has_errors) =
        fold_error_diagnostics(report.verdict, &stage3_env);

    // Stage 4: Pure-Rust `proofoven-certcheck` certification
    let certificates = emit_certcheck_v1(&compiled.ir, &report, level == Level::L3);
    let limits = CheckLimits::default();
    let cert_results: Vec<CertCheckResult> = certificates
        .iter()
        .map(|c| check_certificate(c, &limits))
        .collect();

    let all_certs_accepted =
        !cert_results.is_empty() && cert_results.iter().all(|r| r.accepted);
    let has_claims =
        !compiled.ir.theorem_items.is_empty() || !compiled.ir.proto_items.is_empty();

    let (verdict, certified_rust, ok) = if stage3_has_errors || is_failing_verdict(folded_verdict) {
        (format!("{folded_verdict:?}"), false, false)
    } else if folded_verdict != OvenVerdict::Baked {
        (format!("{folded_verdict:?}"), false, true)
    } else if level == Level::L3 {
        // Spec 15 §6 (F1): `Baked` / `certified_rust = true` is reserved for V3 semantic
        // certificates (Slice 1). Structural V1 certificates remain checked via `cert_results`
        // but cap the interim verdict at `Proofed` (or `NoClaims` if claimless).
        // Fail closed when L3 produces 0 certificates (matching CLI Stage 4 semantics).
        if cert_results.is_empty() {
            let missing_diag = DiagnosticEnvelope::error(
                "E_CERT_MISSING",
                OvenVerdict::Underbaked,
                proofoven_syntax::Span::default(),
                "L3 certification produced 0 certificates; failing closed as Underbaked.",
            );
            all_diags.extend(env_diags_to_wasm(src, &[missing_diag]));
            ("Underbaked".to_string(), false, false)
        } else if !all_certs_accepted {
            ("Burnt".to_string(), false, false)
        } else {
            let capped = cap_wasm_verdict(OvenVerdict::Baked, has_claims);
            (format!("{capped:?}"), false, true)
        }
    } else {
        let capped = cap_wasm_verdict(OvenVerdict::Baked, has_claims);
        (format!("{capped:?}"), false, true)
    };

    to_json(&BakeCertifyRustResponse {
        ok,
        verdict,
        certified_rust,
        level: level_str,
        blake3_digest,
        proof_pure_digest,
        certificates,
        cert_results,
        diagnostics: all_diags,
        error: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wasm_verify_cert_byte_identical_parity_with_certcheck() {
        let l3_src = r#"
level L3
game Real_Mask:
  k <-$ Bits(256)
  y = (x xor k) xor k
  return y

game Ideal_Mask:
  k <-$ Bits(256)
  y = x
  return y

theorem mask_cancel_wasm
  claim: Real_Mask ~= Ideal_Mask
  bound: 0
proof:
  Real_Mask ~> Ideal_Mask by egg | loss: 0
"#;
        let baked_json = bake_and_certify_rust(l3_src, false);
        let baked: serde_json::Value = serde_json::from_str(&baked_json).expect("valid JSON");
        assert_eq!(baked["ok"], true, "baked: {baked}");
        // Spec 15 F1: interim L3 verdict is Proofed (not Baked) until V3 semantic certificates land.
        assert_eq!(baked["verdict"], "Proofed");
        assert_eq!(baked["certified_rust"], false);
        assert_eq!(baked["cert_results"][0]["accepted"], true);

        // Extract canonical certificate JSON and assert byte-identical parity with `proofoven_certcheck::check_certificate_json`.
        let valid_cert_json = serde_json::to_string(&baked["certificates"][0]).unwrap();
        let direct_valid = serde_json::to_string(&check_certificate_json(&valid_cert_json)).unwrap();
        let wasm_valid = verify_cert(&valid_cert_json);
        assert_eq!(
            wasm_valid, direct_valid,
            "proofoven_wasm::verify_cert must be byte-identical to proofoven_certcheck::check_certificate_json on valid cert"
        );

        // Tamper certificate (mutate claimed_bound to 0 without resealing) and verify byte-identical rejection.
        let mut tampered_val = baked["certificates"][0].clone();
        tampered_val["rigor_level"] = serde_json::json!("L2");
        let tampered_json = serde_json::to_string(&tampered_val).unwrap();
        let direct_tampered =
            serde_json::to_string(&check_certificate_json(&tampered_json)).unwrap();
        let wasm_tampered = verify_cert(&tampered_json);
        assert_eq!(
            wasm_tampered, direct_tampered,
            "proofoven_wasm::verify_cert must be byte-identical to proofoven_certcheck::check_certificate_json on tampered cert"
        );
        let parsed_tampered: serde_json::Value = serde_json::from_str(&wasm_tampered).unwrap();
        assert_eq!(parsed_tampered["accepted"], false);
        assert_eq!(parsed_tampered["diagnostic_code"], "E_CERT_RIGOR_LEVEL");

        // Malformed JSON byte-identical parity.
        let malformed = "{not valid json";
        let direct_mal = serde_json::to_string(&check_certificate_json(malformed)).unwrap();
        let wasm_mal = verify_cert(malformed);
        assert_eq!(wasm_mal, direct_mal);
    }

    #[test]
    fn wasm_bake_and_certify_rust_rejects_l3_admit() {
        let admit_src = r#"
level L3
theorem broken_admit_l3
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by admit("unproved gap")
"#;
        let out: serde_json::Value =
            serde_json::from_str(&bake_and_certify_rust(admit_src, false)).expect("valid JSON");
        assert_eq!(out["certified_rust"], false);
        assert_ne!(out["verdict"], "Baked");
    }

    #[test]
    fn wasm_resolve_handles_positive_quantum_impossible_and_laws() {
        let pos_src = r#"
level L1
stub Channel : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]
  view: [stateless, public_nonce]
  law roundtrip(k, n, m, ad): dec(k, n, enc(k, n, m, ad), ad) == m
  law nonce96: nonce_len == 96
"#;
        let out: serde_json::Value =
            serde_json::from_str(&resolve(pos_src, false, true)).expect("valid JSON");
        assert_eq!(out["ok"], true);
        assert_eq!(out["quantum"], true);
        let cands = out["entries"][0]["outcome"]["candidates"].as_array().unwrap();
        assert!(cands.iter().any(|c| c["name"] == "ChaCha20_Poly1305"));
        assert!(!cands.iter().any(|c| c["name"] == "Ascon"));

        let imp_src = r#"
level L1
stub Bad:
  properties: [DETERMINISTIC, IND_CPA]
"#;
        let imp: serde_json::Value =
            serde_json::from_str(&resolve(imp_src, false, false)).expect("valid JSON");
        assert_eq!(imp["ok"], false);
        assert_eq!(imp["entries"][0]["outcome"]["code"], "E_RESOLVE_IMPOSSIBLE_SPEC");
    }

    #[test]
    fn wasm_trace_equiv_distinguishes_key_leak_and_accepts_indist() {
        let eq_src = r#"level L1
protocol SecureEncDiff:
  round 1:
    Alice:
      k <-$ Z_q
      r <-$ Z_q
      ct = senc(diff((m0, r), (m1, r)), k)
    Alice -> Bob: ct
"#;
        let eq: serde_json::Value =
            serde_json::from_str(&trace_equiv(eq_src)).expect("valid JSON");
        assert_eq!(eq["ok"], true);
        assert_eq!(eq["all_equivalent"], true);

        let leak_src = r#"level L1
protocol BrokenHashDiff:
  round 1:
    Alice:
      tag = H(diff(m0, m1))
    Alice -> Bob: tag
"#;
        let leak: serde_json::Value =
            serde_json::from_str(&trace_equiv(leak_src)).expect("valid JSON");
        assert_eq!(leak["ok"], true);
        assert_eq!(leak["all_equivalent"], false);
        assert_eq!(leak["entries"][0]["status"], "distinguished");
    }

    #[test]
    fn s17_a_05_bake_l2_and_certify_rust_fail_closed_on_stage1_errors() {
        // 1. Stage 1 type/undefined-identifier error (`Raw`): must NEVER return ok: true / "Proofed".
        let ill_typed = r#"
level L2
fn broken(x: Int) -> Int:
  return undefined_var + x
"#;
        let l2_raw: serde_json::Value =
            serde_json::from_str(&bake_l2(ill_typed, 128.0, false)).expect("valid JSON");
        assert_eq!(l2_raw["ok"], false, "bake_l2 must fail closed on Stage 1 error: {l2_raw}");
        assert_ne!(l2_raw["verdict"], "Proofed");
        assert_ne!(l2_raw["verdict"], "Baked");
        assert!(l2_raw["lean_code"].is_null(), "failing bake_l2 must not emit lean_code");

        let rust_raw: serde_json::Value =
            serde_json::from_str(&bake_and_certify_rust(ill_typed, false)).expect("valid JSON");
        assert_eq!(rust_raw["ok"], false, "bake_and_certify_rust must fail closed: {rust_raw}");
        assert_eq!(rust_raw["certified_rust"], false);
        assert_ne!(rust_raw["verdict"], "Proofed");
        assert_ne!(rust_raw["verdict"], "Baked");

        // 2. Stage 1 `Burnt` error (`E_TYPE_NONCE_REUSE` two-time pad):
        // previously dropped by BOTH `bake_l2` and `bake_and_certify_rust`!
        let nonce_reuse = r#"
level L2
fn ttp(m1: Bits(128), m2: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  return (c1, c2)
"#;
        let l2_burnt: serde_json::Value =
            serde_json::from_str(&bake_l2(nonce_reuse, 128.0, false)).expect("valid JSON");
        assert_eq!(l2_burnt["ok"], false, "bake_l2 must fail closed on Stage 1 Burnt: {l2_burnt}");
        assert_eq!(l2_burnt["verdict"], "Burnt");
        assert!(l2_burnt["lean_code"].is_null());

        let rust_burnt: serde_json::Value =
            serde_json::from_str(&bake_and_certify_rust(nonce_reuse, false)).expect("valid JSON");
        assert_eq!(
            rust_burnt["ok"], false,
            "bake_and_certify_rust must fold Stage 1 Burnt errors: {rust_burnt}"
        );
        assert_eq!(rust_burnt["verdict"], "Burnt");
        assert_eq!(rust_burnt["certified_rust"], false);
    }

    #[test]
    fn s17_a_05_bake_l2_runs_stage2_l1_falsifier_on_broken_cipher() {
        // Broken 8-bit toy cipher with ZERO Stage 1 errors: Stage 2 L1 falsifier (`BRK-22`)
        // MUST catch it and burn the specification instead of returning `ok: true` / `"Proofed"`.
        let broken_cipher = r#"
level L2
fn toy_enc(k: Byte, m: Byte) -> Byte:
  return ((m xor k) + 90) % 256
"#;
        let chk: serde_json::Value =
            serde_json::from_str(&check(broken_cipher)).expect("valid JSON");
        assert_eq!(
            chk["ok"], true,
            "fixture must pass Stage 1 cleanly so Stage 2 is exercised: {chk}"
        );

        let l2_out: serde_json::Value =
            serde_json::from_str(&bake_l2(broken_cipher, 128.0, false)).expect("valid JSON");
        assert_eq!(
            l2_out["ok"], false,
            "bake_l2 must run Stage 2 L1 falsifier and fail closed on broken cipher: {l2_out}"
        );
        assert_eq!(l2_out["verdict"], "Burnt");
        assert!(l2_out["lean_code"].is_null());
        assert!(
            l2_out["report"]["attack_witnesses"]
                .as_array()
                .is_some_and(|ws| !ws.is_empty()),
            "expected concrete Stage 2 attack witness in bake_l2 report: {l2_out}"
        );

        let rust_out: serde_json::Value =
            serde_json::from_str(&bake_and_certify_rust(broken_cipher, false)).expect("valid JSON");
        assert_eq!(rust_out["ok"], false);
        assert_eq!(rust_out["verdict"], "Burnt");
        assert_eq!(rust_out["certified_rust"], false);
    }

    #[test]
    fn s17_a_05_bake_l2_and_certify_rust_fail_closed_on_underbaked_and_burnt_weak() {
        // L2 theorem claiming 128-bit target with a weak 32-bit bound / underbaked reduction.
        let broken_thm = r#"
level L3
theorem broken_admit
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by admit("missing")
"#;
        let l2_out: serde_json::Value =
            serde_json::from_str(&bake_l2(broken_thm, 128.0, false)).expect("valid JSON");
        assert_eq!(
            l2_out["ok"], false,
            "bake_l2 must return ok: false on L3 admit (Underbaked/Burnt): {l2_out}"
        );
        assert!(l2_out["lean_code"].is_null());
        assert_ne!(l2_out["verdict"], "Proofed");
        assert_ne!(l2_out["verdict"], "Baked");

        let rust_out: serde_json::Value =
            serde_json::from_str(&bake_and_certify_rust(broken_thm, false)).expect("valid JSON");
        assert_eq!(rust_out["ok"], false);
        assert_eq!(rust_out["certified_rust"], false);
    }

    #[test]
    fn rt_wasm_01_non_bake_entrypoints_return_ok_false_on_stage1_errors() {
        let stage1_err = "@correctness(1.5)\nscheme S is SymEnc:\n  fn enc(k: Bits[128], m: Bits[128]) -> Bits[128]:\n    return m\n";
        for (name, raw) in [
            ("attack", attack(stage1_err)),
            ("estimate", estimate(stage1_err, 128.0, false)),
            ("cook_latex", cook_latex(stage1_err, "cryptocode")),
            ("trace_equiv", trace_equiv(stage1_err)),
        ] {
            let v: serde_json::Value = serde_json::from_str(&raw).expect("valid JSON");
            assert_eq!(
                v["ok"], false,
                "wasm entrypoint `{name}` must return ok: false on Stage 1 error: {v}"
            );
        }

        let inconclusive_src = "level L2\nfn f(a: Int, k: Int) -> Int:\n  return a ^ k\n";
        let inc: serde_json::Value =
            serde_json::from_str(&attack(inconclusive_src)).expect("valid JSON");
        assert_eq!(
            inc["ok"], false,
            "wasm `attack` must return ok: false on W_ATTACK_INCONCLUSIVE: {inc}"
        );
        assert_eq!(inc["verdict"], "Underbaked");
    }

    #[test]
    fn hw_w2_wasm_l3_zero_certs_and_estimate_below_target_fail_closed() {
        // L3 file with zero theorems/certificates must fail closed (never ok: true, Proofed).
        let l3_no_certs = "level L3\nfn id(x: Bits(128)) -> Bits(128):\n  return x\n";
        let res: serde_json::Value =
            serde_json::from_str(&bake_and_certify_rust(l3_no_certs, false)).expect("valid JSON");
        assert_eq!(res["ok"], false, "L3 with 0 certs must fail closed: {res}");
        assert_eq!(res["verdict"], "Underbaked", "L3 with 0 certs must be Underbaked: {res}");
        assert_eq!(res["certified_rust"], false);
        assert_eq!(res["cert_results"].as_array().unwrap().len(), 0);

        // Estimate returning below-target concrete bits must report ok: false.
        let weak_src = r#"
level L2
module WeakEst(secparam lambda = 64):
  game G0:
    return 0
  game G1:
    return 1
  theorem weak_thm
    claim: G0 ~= G1
    bound: 1 / 2^64
  proof:
    G0 ~> G1 by stat_tvd | loss: 1 / 2^64
  refine weak_thm:
    target: classical 128 bits
"#;
        let est: serde_json::Value =
            serde_json::from_str(&estimate(weak_src, 128.0, false)).expect("valid JSON");
        assert_eq!(est["ok"], false, "estimate below target must return ok: false: {est}");
    }
}
